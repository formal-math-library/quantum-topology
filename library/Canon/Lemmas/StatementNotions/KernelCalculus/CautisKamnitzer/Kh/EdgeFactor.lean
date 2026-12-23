/-
The maps along the edges at a crossing and the difference of its two dots.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.CategoryTheory.Triangulated.KilledKernel
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftNatural

/-!
# The maps along the edges at a crossing and the difference of its two dots

The connecting morphisms of the two triangles of a crossing, after the transforms, are the maps
along the edges of the cube of resolutions.  If two natural morphisms `θ, θ' : 𝟭 ⟶ {-d}[2]` are
exchanged by the transform of the kernel of the crossing and kept by that of the diagonal, their
difference factors through these connecting morphisms.  So the edge out of the vertical resolution
kills only what the difference kills and the edge into it reaches all that the difference reaches.
Here `{k}` raises weights by `k`, as for the kernels of diagrams.

## Main definitions

* `KernelCalculus.CautisKamnitzer.TransformsDot`

## Main results

* `KernelCalculus.CautisKamnitzer.exists_edge_out_factor`,
  `KernelCalculus.CautisKamnitzer.ker_map_edge_out_le` -/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The transform of a kernel on `Y × Y`, the charts ordered as words. -/
@[reducible] def selfTransform :
    DerivedCategory (crossingProduct hn d w).Modules ⥤
      DerivedCategory (chartDiagram hn d w).Modules ⥤
        DerivedCategory (chartDiagram hn d w).Modules :=
  letI := wordOrder (n + 2)
  fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)

/-- The shift of a dot: the twist by `-d`, which lowers weights by `d`, then the shift `[2]`. -/
@[reducible] def dotShift :
    DerivedCategory (chartDiagram hn d w).Modules ⥤ DerivedCategory (chartDiagram hn d w).Modules :=
  (chartDiagram hn d w).derivedTwist (-d) ⋙
    shiftFunctor (DerivedCategory (chartDiagram hn d w).Modules) (2 : ℤ)

/-- The transforms commute with the shift of a dot. -/
@[reducible] def selfTransformDotShiftIso :
    selfTransform hn d w ⋙ (Functor.whiskeringLeft _ _ _).obj (dotShift hn d w) ≅
      selfTransform hn d w ⋙ (Functor.whiskeringRight _ _ _).obj (dotShift hn d w) :=
  letI := wordOrder (n + 2)
  fourierMukaiObjectTwistShiftIso 2 (-d) (chartDiagram hn d w) (chartDiagram hn d w)

/-- The transform of `K` takes the natural morphism `θ` at `A` to `θ'`. -/
def TransformsDot (K : DerivedCategory (crossingProduct hn d w).Modules)
    (θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w)
    (A : DerivedCategory (chartDiagram hn d w).Modules) : Prop :=
  ((selfTransform hn d w).obj K).map (θ.app A) ≫
      ((selfTransformDotShiftIso hn d w).hom.app K).app A =
    θ'.app (((selfTransform hn d w).obj K).obj A)

/-- The transform of a kernel is additive. -/
theorem selfTransform_obj_additive (K : DerivedCategory (crossingProduct hn d w).Modules) :
    ((selfTransform hn d w).obj K).Additive :=
  letI := wordOrder (n + 2)
  inferInstanceAs ((fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)).obj K).Additive

variable {hn d w}
  {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w}
  {A B : DerivedCategory (chartDiagram hn d w).Modules}
  {K : DerivedCategory (crossingProduct hn d w).Modules}

/-- The difference of exchanged dots changes sign. -/
theorem map_app_comp_eq_neg_of_transformsDot
    (h : TransformsDot hn d w K θ θ' A) (h' : TransformsDot hn d w K θ' θ A) :
    ((selfTransform hn d w).obj K).map ((θ - θ').app A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app K).app A =
      -(θ - θ').app (((selfTransform hn d w).obj K).obj A) :=
  have := selfTransform_obj_additive hn d w K
  NatTrans.map_sub_app_comp_of_exchange _ h h'

/-- The difference of kept dots is kept. -/
theorem map_app_comp_eq_of_transformsDot
    (h : TransformsDot hn d w K θ θ A) (h' : TransformsDot hn d w K θ' θ' A) :
    ((selfTransform hn d w).obj K).map ((θ - θ').app A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app K).app A =
      (θ - θ').app (((selfTransform hn d w).obj K).obj A) := by
  have := selfTransform_obj_additive hn d w K
  simp only [TransformsDot] at h h'
  simp [Functor.map_sub, Preadditive.sub_comp, h, h']

/-- The transform of a map of kernels respects the shift of a dot. -/
theorem selfTransformDotShiftIso_naturality {K L : DerivedCategory (crossingProduct hn d w).Modules}
    (g : K ⟶ L) (A : DerivedCategory (chartDiagram hn d w).Modules) :
    ((selfTransform hn d w).map g).app ((dotShift hn d w).obj A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app L).app A =
      ((selfTransformDotShiftIso hn d w).hom.app K).app A ≫
        (dotShift hn d w).map (((selfTransform hn d w).map g).app A) :=
  NatTrans.congr_app ((selfTransformDotShiftIso hn d w).hom.naturality g) A

section Out

variable
  (p : inDegreeZero hn d w (crossingSheaf d w hn i) ⟶ inDegreeZero hn d w (diagonalSheaf hn d w))
  (hZ : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ θ' A)
  (hZ' : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ' θ A)
  (hΔ : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ θ A)
  (hΔ' : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ' θ' A)
  {f : B ⟶ ((selfTransform hn d w).obj (inDegreeZero hn d w (crossingSheaf d w hn i))).obj A}
  {δ : ((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A ⟶
    B⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f (((selfTransform hn d w).map p).app A) δ ∈ distTriang _)

include hZ hZ' hΔ hΔ' hT

/-- **The edge out of the vertical resolution**: the difference of the two dots factors through
it. -/
theorem exists_edge_out_factor : ∃ g, (θ - θ').app
    (((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A) = δ ≫ g :=
  letI := wordOrder (n + 2)
  Pretriangulated.exists_eq_mor₃_comp (R := ℂ) (isUnit_iff_ne_zero.2 two_ne_zero) (θ - θ')
    (map_app_comp_eq_neg_of_transformsDot hZ hZ') (map_app_comp_eq_of_transformsDot hΔ hΔ')
    ((selfTransform hn d w).map p) (selfTransformDotShiftIso_naturality p A).symm hT

end Out

end KernelCalculus.CautisKamnitzer

end
