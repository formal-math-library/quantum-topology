/-
Families of elements satisfying the relations of the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.Representation

/-!
# Current data

`QuantumGroup.GTL.IsCurrentData C ħ Ξ Y` says that the families `Ξ i r`, `Y ε i r` of elements of
an algebra satisfy all relations of the Yangian except the Serre relations; with these relations
too, they are the images of the generators under a representation.
-/

noncomputable section

namespace QuantumGroup.GTL

open Yangian

variable {I : Type*} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The families `Ξ` and `Y` satisfy the relations of the Yangian other than the Serre relations,
with `Ξ` for the `ξ_{i,r}` and `Y` for the `x^±_{i,r}`. -/
structure IsCurrentData (C : CartanDatum I) (ħ : ℂ) (Ξ : I → ℕ → A) (Y : Bool → I → ℕ → A) :
    Prop where
  /-- The `Ξ i r` commute. -/
  xi_commute (i j : I) (r s : ℕ) : Commute (Ξ i r) (Ξ j s)
  /-- The weight relation. -/
  weight (ε : Bool) (i j : I) (s : ℕ) :
    Ξ i 0 * Y ε j s - Y ε j s * Ξ i 0 = (sgn ε * C.pairing i j) • Y ε j s
  /-- The exchange relation between `Ξ` and `Y`. -/
  xi_exchange (ε : Bool) (i j : I) (r s : ℕ) :
    Ξ i (r + 1) * Y ε j s - Ξ i r * Y ε j (s + 1) -
        (sgn ε * shift C ħ i j) • (Ξ i r * Y ε j s) =
      Y ε j s * Ξ i (r + 1) - Y ε j (s + 1) * Ξ i r +
        (sgn ε * shift C ħ i j) • (Y ε j s * Ξ i r)
  /-- The exchange relation between families of the same sign. -/
  x_exchange (ε : Bool) (i j : I) (r s : ℕ) :
    Y ε i (r + 1) * Y ε j s - Y ε i r * Y ε j (s + 1) -
        (sgn ε * shift C ħ i j) • (Y ε i r * Y ε j s) =
      Y ε j s * Y ε i (r + 1) - Y ε j (s + 1) * Y ε i r +
        (sgn ε * shift C ħ i j) • (Y ε j s * Y ε i r)
  /-- The commutator of opposite families at one node. -/
  commutator (i : I) (r s : ℕ) :
    Y true i r * Y false i s - Y false i s * Y true i r = Ξ i (r + s)
  /-- Opposite families at different nodes commute. -/
  commute_of_ne (i j : I) (h : i ≠ j) (r s : ℕ) : Commute (Y true i r) (Y false j s)

variable {C : CartanDatum I} {ħ : ℂ}

/-- The images of the generators under a representation form current data. -/
theorem isCurrentData_hom (ρ : Yangian C ħ →ₐ[ℂ] A) : IsCurrentData C ħ (xiSeq ρ) (xSeq ρ) where
  xi_commute := xiSeq_commute ρ
  weight ε i j s := by rw [xiSeq_zero_mul_xSeq, add_sub_cancel_left]
  xi_exchange := xiSeq_exchange ρ
  x_exchange := xSeq_exchange ρ
  commutator i r s := by simp [xSeq_commutator]
  commute_of_ne i j h r s := sub_eq_zero.1 (by simp [xSeq_commutator, h])

/-- The symmetrised Serre sum of a family. -/
def serreSum (C : CartanDatum I) (Y : Bool → I → ℕ → A) (ε : Bool) (i j : I)
    (rs : Fin (C.serreExp i j) → ℕ) (s : ℕ) : A :=
  ∑ π : Equiv.Perm (Fin (C.serreExp i j)),
    (List.ofFn fun k => Y ε i (rs (π k))).foldr (fun a b => a * b - b * a) (Y ε j s)

/-- Current data satisfying the Serre relations come from a representation. -/
theorem IsCurrentData.exists_hom {Ξ : I → ℕ → A} {Y : Bool → I → ℕ → A}
    (h : IsCurrentData C ħ Ξ Y)
    (hserre : ∀ ε i j, i ≠ j → ∀ rs s, serreSum C Y ε i j rs s = 0) :
    ∃ Δ : Yangian C ħ →ₐ[ℂ] A, xiSeq Δ = Ξ ∧ xSeq Δ = Y := by
  set f : Yangian.Gen I → A := fun g => match g with
    | .x ε i r => Y ε i r
    | .xi i r => Ξ i r
  set F : FreeAlgebra ℂ (Yangian.Gen I) →ₐ[ℂ] A := FreeAlgebra.lift ℂ f
  have hF : ∀ g, F (free g) = f g := fun g => FreeAlgebra.lift_ι_apply f g
  have hfold : ∀ (l : List (FreeAlgebra ℂ (Yangian.Gen I))) (b : FreeAlgebra ℂ (Yangian.Gen I)),
      F (l.foldr (fun a b => ⁅a, b⁆) b) = (l.map F).foldr (fun a b => a * b - b * a) (F b) := by
    intro l b
    induction l with
    | nil => rfl
    | cons a l ih => simp [Ring.lie_def, ← ih]
  have hrel : ∀ ⦃a b⦄, Rel C ħ a b → F a = F b := by
    rintro a b hab
    cases hab with
    | xi_xi i j r s => simp [Ring.lie_def, hF, f, (h.xi_commute i j r s).eq]
    | xi_zero_x ε i j s => simp [Ring.lie_def, hF, f, h.weight]
    | xi_x ε i j r s =>
      have := h.xi_exchange ε i j r s
      rw [show sgn ε * ħ * (C.pairing i j : ℂ) / 2 = sgn ε * shift C ħ i j by rw [shift]; ring]
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hF, f, smul_add]
      linear_combination (norm := abel) this
    | x_x ε i j r s =>
      have := h.x_exchange ε i j r s
      rw [show sgn ε * ħ * (C.pairing i j : ℂ) / 2 = sgn ε * shift C ħ i j by rw [shift]; ring]
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hF, f, smul_add]
      linear_combination (norm := abel) this
    | xPlus_xMinus i r s => simp [Ring.lie_def, hF, f, h.commutator]
    | xPlus_xMinus_of_ne i j hne r s =>
      simp [Ring.lie_def, hF, f, (h.commute_of_ne i j hne r s).eq]
    | serre ε i j hne rs s =>
      rw [map_sum, map_zero, ← hserre ε i j hne rs s]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [hfold, List.map_ofFn, hF]
      congr
      funext k
      exact hF _
  refine ⟨RingQuot.liftAlgHom ℂ ⟨F, hrel⟩, ?_, ?_⟩
  · funext i r
    exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ F hrel _).trans (hF _)
  · funext ε i r
    exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ F hrel _).trans (hF _)

end QuantumGroup.GTL

end
