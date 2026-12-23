/-
The edges between the resolutions of a crossing and the difference of its two dots.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.EdgeFactor
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.AdjointKernels

/-!
# Morphisms between kernels through which the difference of two dots factors

Let `K → A → B` or `A → B → K` begin a distinguished triangle of kernels, let the transform of `K`
exchange two dots and let that of `A`, respectively of `B`, keep them.  Then at the transform of an
object their difference factors through the transform of `A → B`, behind it or in front of it.  So
an edge of the cube at a crossing kills only what the difference of the dots there kills, or
reaches all that it reaches.

## Main results

* `KernelCalculus.CautisKamnitzer.exists_app_eq_map_comp`
* `KernelCalculus.CautisKamnitzer.exists_app_eq_comp_map`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

/-- At each object of the second place `T` takes the first two maps of a distinguished triangle to
those of such a triangle. -/
def KeepsTriangles {K C D : Type*} [Category* K] [Category* C] [Category* D]
    [Limits.HasZeroObject K] [Preadditive K] [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive]
    [Pretriangulated K]
    [Limits.HasZeroObject D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (T : K ⥤ C ⥤ D) : Prop :=
  ∀ ⦃A B Z : K⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ Z⦄ ⦃h : Z ⟶ A⟦(1 : ℤ)⟧⦄, Triangle.mk f g h ∈ distTriang K →
    ∀ Y : C, ∃ δ, Triangle.mk ((T.map f).app Y) ((T.map g).app Y) δ ∈ distTriang D

/-- The transforms keep triangles of kernels. -/
theorem keepsTriangles_fourierMukai {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) : KeepsTriangles (fourierMukai X X) :=
  fun _ _ _ _ _ _ hT Y => exists_distTriang_fourierMukai_app Y hT

variable {N n : ℕ} {hn : n + 2 ≤ N} {d : ℤ} {w : Fin 2 → ℤ}

/-- So do those between the varieties `Y_k`. -/
theorem keepsTriangles_selfTransform : KeepsTriangles (selfTransform hn d w) :=
  letI := wordOrder (n + 2)
  keepsTriangles_fourierMukai (chartDiagram hn d w)

variable {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w}
  {Y : DerivedCategory (chartDiagram hn d w).Modules}
  {K A B : DerivedCategory (crossingProduct hn d w).Modules}

/-- **The difference of the dots factors behind a map of kernels**, after a kernel that exchanges
the dots and out of one that keeps them. -/
theorem exists_app_eq_map_comp {q : K ⟶ A} {δ : A ⟶ B} {h : B ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk q δ h ∈ distTriang _)
    (hK : TransformsDot hn d w K θ θ' Y) (hK' : TransformsDot hn d w K θ' θ Y)
    (hA : TransformsDot hn d w A θ θ Y) (hA' : TransformsDot hn d w A θ' θ' Y) :
    ∃ g, (θ - θ').app (((selfTransform hn d w).obj A).obj Y) =
      ((selfTransform hn d w).map δ).app Y ≫ g := by
  obtain ⟨k, hT'⟩ := keepsTriangles_selfTransform hT Y
  exact Pretriangulated.exists_eq_mor₂_comp (R := ℂ) (isUnit_iff_ne_zero.2 two_ne_zero) (θ - θ')
    (map_app_comp_eq_neg_of_transformsDot hK hK') (map_app_comp_eq_of_transformsDot hA hA')
    ((selfTransform hn d w).map q) (selfTransformDotShiftIso_naturality q Y).symm hT'

/-- **The difference of the dots factors in front of a map of kernels**, into a kernel that keeps
the dots and before one that exchanges them. -/
theorem exists_app_eq_comp_map {δ : A ⟶ B} {j : B ⟶ K} {h : K ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk δ j h ∈ distTriang _)
    (hK : TransformsDot hn d w K θ θ' Y) (hK' : TransformsDot hn d w K θ' θ Y)
    (hB : TransformsDot hn d w B θ θ Y) (hB' : TransformsDot hn d w B θ' θ' Y) :
    ∃ g, (θ - θ').app (((selfTransform hn d w).obj B).obj Y) =
      g ≫ (dotShift hn d w).map (((selfTransform hn d w).map δ).app Y) := by
  obtain ⟨k, hT'⟩ := keepsTriangles_selfTransform hT ((dotShift hn d w).obj Y)
  obtain ⟨r, hr⟩ := Pretriangulated.exists_eq_comp_mor₁ (R := ℂ)
    (isUnit_iff_ne_zero.2 two_ne_zero) (θ - θ')
    (map_app_comp_eq_neg_of_transformsDot hK hK') (map_app_comp_eq_of_transformsDot hB hB')
    ((selfTransform hn d w).map j) (selfTransformDotShiftIso_naturality j Y) hT'
  refine ⟨r ≫ ((selfTransformDotShiftIso hn d w).hom.app A).app Y, ?_⟩
  rw [← map_app_comp_eq_of_transformsDot hB hB', hr, Category.assoc, Category.assoc]
  exact congrArg (r ≫ ·) (selfTransformDotShiftIso_naturality δ Y)

end KernelCalculus.CautisKamnitzer

end
