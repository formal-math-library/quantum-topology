/-
The squares of the two dots at a crossing.
-/
import Canon.Lemmas.Khovanov.MarkedBasis
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Components
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.EdgeLarge
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.KernelComposition

/-!
# The squares of the two dots at a crossing

The difference of the two dots at a crossing factors through the edge out of the vertical
resolution, whose target comes from the transform of the cap.  There the sum of the two dots
vanishes.  So in every functor to vector spaces that forgets their shift the two dots have one
square.

## Main definitions

* `KernelCalculus.CautisKamnitzer.dotOperator`

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_capComponentTransform_shift_iso`: the target comes from
  the cap.
* `KernelCalculus.CautisKamnitzer.dotOperator_sq_eq`: neighbouring dots have one square.
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

variable {N n : ℕ} {hn : n + 2 ≤ N} {d : ℤ} {w : Fin 2 → ℤ} (i : Fin (n + 1))

/-- A dot as an operator on the value of a functor that forgets its shift. -/
@[reducible] def dotOperator {H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ}
    (e : dotShift hn d w ⋙ H ⟶ H)
    (θ : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w)
    (A : DerivedCategory (chartDiagram hn d w).Modules) : Module.End ℂ (H.obj A) :=
  (H.map (θ.app A) ≫ e.app A).hom

/-- Dots commute with the values of morphisms. -/
theorem dotOperator_naturality
    {H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ}
    (e : dotShift hn d w ⋙ H ⟶ H)
    (θ : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w)
    {A B : DerivedCategory (chartDiagram hn d w).Modules} (f : A ⟶ B) :
    (H.map f).hom ∘ₗ dotOperator e θ A = dotOperator e θ B ∘ₗ (H.map f).hom := by
  have h := (Functor.whiskerRight θ H ≫ e).naturality f
  exact (congrArg ModuleCat.Hom.hom h).symm

variable {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w}

attribute [local instance] wordOrder in
/-- **The target of the edge out of the vertical resolution comes from the transform of the cap.**
-/
theorem nonempty_capComponentTransform_shift_iso
    (A : DerivedCategory (chartDiagram hn d w).Modules) :
    Nonempty ((((selfTransform hn d w).obj
        (inDegreeZero hn d w (capComponentSheaf hn d w i))).obj A)⟦(1 : ℤ)⟧ ≅
      ((fourierMukai (chartDiagram (show n ≤ N by omega) d w) (chartDiagram hn d w)).obj
          (capObject hn (show n ≤ N by omega) d w i)).obj
        ((((fourierMukai (chartDiagram hn d w) (chartDiagram (show n ≤ N by omega) d w)).obj
          (cupObject hn (show n ≤ N by omega) d w i)).obj A)⟦(1 : ℤ)⟧)) := by
  obtain ⟨c⟩ := nonempty_capObject_conv_cupObject hn (show n ≤ N by omega) d w i
  have h : Nonempty (_ ≅ _) := ⟨(shiftFunctor _ (1 : ℤ)).mapIso
    (((selfTransform hn d w).mapIso (((shiftTwistZeroIso _).app _).symm ≪≫ c.symm)).app A)⟩
  have h' : Nonempty (_ ≅ _) := ⟨(fourierMukaiConvolutionObjIso (chartDiagram hn d w)
    (chartDiagram (show n ≤ N by omega) d w) (chartDiagram hn d w)
    (capObject hn (show n ≤ N by omega) d w i)
    (cupObject hn (show n ≤ N by omega) d w i)).appShift (1 : ℤ) A⟩
  simp -implicitDefEqProofs only [selfTransform, kernelComp, kernelConvolution,
    ← StatementNotions.functorValue_eq] at h h' ⊢
  exact h.elim fun a => h'.map fun b => a ≪≫ b

/-- **The two dots at a crossing have one square** where the transform of the diagonal gives the
object back and their sum vanishes on what comes from the cap. -/
theorem dotOperator_sq_eq {A : DerivedCategory (chartDiagram hn d w).Modules}
    (hZ : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ θ' A)
    (hZ' : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ' θ A)
    (hΔ : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ θ A)
    (hΔ' : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ' θ' A)
    (u : ((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A ≅ A)
    (hcap : letI := wordOrder n
      letI := wordOrder (n + 2)
      (θ + θ').app (((fourierMukai (chartDiagram (show n ≤ N by omega) d w)
          (chartDiagram hn d w)).obj (capObject hn (show n ≤ N by omega) d w i)).obj
        ((((fourierMukai (chartDiagram hn d w) (chartDiagram (show n ≤ N by omega) d w)).obj
          (cupObject hn (show n ≤ N by omega) d w i)).obj A)⟦(1 : ℤ)⟧)) = 0)
    (H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ) [H.Additive]
    (e : dotShift hn d w ⋙ H ⟶ H)
    (hcomm : Commute (dotOperator e θ A) (dotOperator e θ' A)) :
    dotOperator e θ A * dotOperator e θ A = dotOperator e θ' A * dotOperator e θ' A := by
  let _ := wordOrder n
  let _ := wordOrder (n + 2)
  obtain ⟨j, p, δ₀, hT₀⟩ := exists_distTriang_crossing hn d w i
  obtain ⟨δ, hT⟩ := keepsTriangles_selfTransform hT₀ A
  obtain ⟨g, hg⟩ := exists_edge_out_factor i p hZ hZ' hΔ hΔ' hT
  obtain ⟨c⟩ := nonempty_capComponentTransform_shift_iso i A
  -- the operator out of `A` through the edge
  let r := u.inv ≫ δ ≫ c.hom
  have hr : (θ - θ').app A = r ≫ c.inv ≫ g ≫ (dotShift hn d w).map u.hom := by
    have h : u.inv ≫ (θ - θ').app (((selfTransform hn d w).obj
        (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A) =
        (θ - θ').app A ≫ (dotShift hn d w).map u.inv :=
      (θ - θ').naturality u.inv
    simp only [r, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% hg, reassoc_of% h, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hsum : ∀ B, H.map ((θ + θ').app B) ≫ e.app B =
      H.map (θ.app B) ≫ e.app B + H.map (θ'.app B) ≫ e.app B := fun B => by
    simp [Functor.map_add, Preadditive.add_comp]
  have key : (dotOperator e θ' A) * (dotOperator e θ' A) =
      (-dotOperator e θ' A) * (-dotOperator e θ' A) := by simp
  rw [key]
  refine KhovanovB.CubeCommutes.sq_eq_sq_of_ker_le _ _ hcomm.neg_right (H.map r).hom ?_ ?_
  · intro v hv
    have h : dotOperator e (θ - θ') A = dotOperator e θ A + -dotOperator e θ' A := by
      simp [dotOperator, sub_eq_add_neg]
    rw [← h, LinearMap.mem_ker]
    show (H.map ((θ - θ').app A) ≫ e.app A).hom v = 0
    rw [hr, Functor.map_comp, Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hv, map_zero]
  · have hz : dotOperator e θ (((fourierMukai (chartDiagram (show n ≤ N by omega) d w)
        (chartDiagram hn d w)).obj (capObject hn (show n ≤ N by omega) d w i)).obj
        ((((fourierMukai (chartDiagram hn d w) (chartDiagram (show n ≤ N by omega) d w)).obj
          (cupObject hn (show n ≤ N by omega) d w i)).obj A)⟦(1 : ℤ)⟧)) =
        -dotOperator e θ' _ := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← ModuleCat.hom_add, ← hsum, hcap, Functor.map_zero, Limits.zero_comp, ModuleCat.hom_zero]
    rw [dotOperator_naturality, hz, LinearMap.neg_comp, ← dotOperator_naturality,
      LinearMap.comp_neg]

end KernelCalculus.CautisKamnitzer

end
