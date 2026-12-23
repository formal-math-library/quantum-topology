import Canon.Lemmas.TuraevViro.GluedPairing
import Mathlib.Data.Sym.Sym2

/-!
# Contraction over the interior 2-cells

The evaluations of the interior 2-cells contract a product over all sides to a product over the
free 2-cells. One side of every interior 2-cell has to be named first; the result does not depend
on it.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.contractInterior`: the contraction.

## Main results

* `TuraevViro.CombinatorialThreeManifold.contractInterior_tprod`: its value, for any choice of
  the side that comes first.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

variable (M : CombinatorialThreeManifold) (b : M.FirstSides)

/-- A set that holds one side of every interior 2-cell and no free 2-cell. -/
def SideChoice : Type :=
  {chosen : Set (Σ p, M.Face p) // (∀ i ∈ chosen, M.partner b i ≠ i) ∧
    ∀ i, M.partner b i ≠ i → (i ∈ chosen ↔ M.partner b i ∉ chosen)}

variable {M b} in
/-- The chosen sides. -/
def SideChoice.chosen (S : M.SideChoice b) : Set (Σ p, M.Face p) :=
  S.1

variable {M b} in
/-- A chosen side is interior. -/
theorem SideChoice.partner_ne (S : M.SideChoice b) : ∀ i ∈ S.chosen, M.partner b i ≠ i :=
  S.2.1

variable {M b} in
/-- Exactly one side of every interior 2-cell is chosen. -/
theorem SideChoice.mem_iff (S : M.SideChoice b) :
    ∀ i, M.partner b i ≠ i → (i ∈ S.chosen ↔ M.partner b i ∉ S.chosen) :=
  S.2.2

/-- One side of every interior 2-cell can be chosen. -/
theorem nonempty_sideChoice : Nonempty (M.SideChoice b) := by
  refine ⟨⟨{i | M.partner b i ≠ i ∧ (s(i, M.partner b i)).out.1 = i}, fun i hi => hi.1,
    fun i hi => ?_⟩⟩
  simp only [Set.mem_ofPred_eq, M.involutive_partner b i]
  rw [show s(M.partner b i, i) = s(i, M.partner b i) from Sym2.eq_swap]
  rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(i, M.partner b i)) with h | h <;>
    simp [h, hi, Ne.symm hi]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]
  (o : M.EdgeOrientation) (X : M.toCellGluing.MEdge → C)

/-- The contraction of the two sides of every interior 2-cell by its evaluation, for a given
choice of first sides among the two. -/
noncomputable def contractAlong (S : M.SideChoice b) :
    (⨂[k] i : Σ p, M.Face p, M.faceColours o b X i) →ₗ[k]
      ⨂[k] t : M.BoundaryFace, M.faceColours o b X t.1 :=
  (PiTensorProduct.reindex k (fun t : {i // M.partner b i = i} => M.faceColours o b X t.1)
      (Equiv.subtypeEquivRight (M.partner_eq_self_iff b))).toLinearMap ∘ₗ
    PiTensorProduct.pairContraction (M.partner b) S.chosen (M.involutive_partner b) S.partner_ne
      S.mem_iff (fun s => M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2))

/-- The contraction on a product: the product of the evaluations, times the free factors. -/
theorem contractAlong_tprod (S : M.SideChoice b) (ψ : ∀ i, M.faceColours o b X i) :
    M.contractAlong b k o X S (⨂ₜ[k] i, ψ i) =
      (∏ᶠ s : S.chosen, M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2) (ψ s.1)
        (ψ (M.partner b s.1))) • ⨂ₜ[k] t : M.BoundaryFace, ψ t.1 := by
  have h := PiTensorProduct.pairContraction_tprod (k := k) (V := fun i => M.faceColours o b X i)
    (M.partner b) S.chosen (M.involutive_partner b) S.partner_ne S.mem_iff
    (fun s => M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2)) ψ
  unfold contractAlong
  erw [LinearMap.comp_apply, h, map_smul]
  exact congrArg _ (PiTensorProduct.reindex_tprod _ _)

/-- The contraction of every interior 2-cell by its evaluation. -/
noncomputable def contractInterior :
    (⨂[k] i : Σ p, M.Face p, M.faceColours o b X i) →ₗ[k]
      ⨂[k] t : M.BoundaryFace, M.faceColours o b X t.1 :=
  M.contractAlong b k o X (Classical.choice (M.nonempty_sideChoice b))

/-- The evaluations of one 2-cell from its two sides agree. -/
theorem sidePairing_eq [MonoidalPreadditive C] [MonoidalLinear k C]
    (ψ : ∀ i, M.faceColours o b X i) {i j : Σ p, M.Face p} (hj : M.partner b i = j)
    (h : M.partner b i ≠ i) (h' : M.partner b j ≠ j) :
    M.sidePairing o b X k j h' (ψ j) (ψ (M.partner b j)) =
      M.sidePairing o b X k i h (ψ i) (ψ (M.partner b i)) := by
  subst hj
  exact M.sidePairing_comm o b X k i h h' (ψ i) _ _ (by rw [M.involutive_partner b i])

/-- **The contraction does not depend on which of the two sides comes first.** -/
theorem contractInterior_tprod [MonoidalPreadditive C] [MonoidalLinear k C] (S : M.SideChoice b)
    (ψ : ∀ i, M.faceColours o b X i) :
    M.contractInterior b k o X (⨂ₜ[k] i, ψ i) =
      (∏ᶠ s : S.chosen, M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2) (ψ s.1)
        (ψ (M.partner b s.1))) • ⨂ₜ[k] t : M.BoundaryFace, ψ t.1 := by
  classical
  rw [contractInterior, contractAlong_tprod]
  generalize Classical.choice (M.nonempty_sideChoice b) = T
  congr 1
  have hσ : ∀ i, M.partner b (M.partner b i) = i := M.involutive_partner b
  let f : T.chosen → S.chosen := fun t =>
    if h : t.1 ∈ S.chosen then ⟨t.1, h⟩ else ⟨M.partner b t.1, by
      by_contra h'
      exact h ((S.mem_iff _ (T.partner_ne _ t.2)).2 h')⟩
  refine finprod_eq_of_bijective f ⟨fun t t' he => ?_, fun s => ?_⟩ fun t => ?_
  · have he' := congrArg Subtype.val he
    by_cases h : t.1 ∈ S.chosen <;> by_cases h' : t'.1 ∈ S.chosen <;>
      simp only [f, h, h', dite_true, dite_false] at he'
    · exact Subtype.ext he'
    · exact absurd (he' ▸ t.2) ((T.mem_iff _ (T.partner_ne _ t'.2)).1 t'.2)
    · exact absurd (he'.symm ▸ t'.2) ((T.mem_iff _ (T.partner_ne _ t.2)).1 t.2)
    · exact Subtype.ext ((M.involutive_partner b).injective he')
  · by_cases h : s.1 ∈ T.chosen
    · exact ⟨⟨s.1, h⟩, by simp [f]⟩
    · have h' : M.partner b s.1 ∈ T.chosen := by
        by_contra h'
        exact h ((T.mem_iff _ (S.partner_ne _ s.2)).2 h')
      have h'' := (S.mem_iff _ (S.partner_ne _ s.2)).1 s.2
      exact ⟨⟨_, h'⟩, Subtype.ext (by simp [f, h'', hσ])⟩
  · have key : ∀ (j : Σ p, M.Face p) (hj : M.partner b j ≠ j),
        (j = t.1 ∨ j = M.partner b t.1) →
          M.sidePairing o b X k t.1 (T.partner_ne t.1 t.2) (ψ t.1) (ψ (M.partner b t.1)) =
            M.sidePairing o b X k j hj (ψ j) (ψ (M.partner b j)) := by
      rintro j hj (rfl | rfl)
      · rfl
      · exact (M.sidePairing_eq b k o X ψ rfl (T.partner_ne t.1 t.2) hj).symm
    refine key _ _ ?_
    by_cases h : t.1 ∈ S.chosen
    · exact Or.inl (by simp [f, h])
    · exact Or.inr (by simp [f, h])

end TuraevViro.CombinatorialThreeManifold
