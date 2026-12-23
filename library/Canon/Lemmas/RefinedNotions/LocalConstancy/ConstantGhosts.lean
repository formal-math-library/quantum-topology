/-
Functionals of three constant ghosts of the plane vanish, and closed functionals of degree three
are exact.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Contraction
import Canon.Lemmas.RefinedNotions.LocalConstancy.PoincareHomotopy

/-!
# Functionals of constant ghosts

Where the forms among the fields have been replaced by constants, a functional of degree three sees
at least three constants in odd degree, and two of them have the same direction: a symmetric
functional vanishes there.  With Poincaré's homotopy it follows that closed functionals of degree
three over a convex open subset of the plane are exact.

## Main results

* `BVTheory.koszulSign_swap_of_eq`: the sign of the transposition of two equal letters.
* `BVTheory.IsExteriorOn.exists_opDerivationSmooth_eq`: closed functionals of degree three are
  exact.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

/-- The sign of the transposition of two equal letters. -/
theorem koszulSign_swap_of_eq {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {α : Fin k → Fin E.size}
    {i j : Fin k} (hij : i ≠ j) (h : α i = α j) :
    koszulSign (Equiv.swap i j) α = (-1 : ℝ) ^ (E.degree (α i) * E.degree (α i)) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = 2 + l := ⟨k - 2, by omega⟩
  have hpq : Fin.castAdd l (0 : Fin 2) ≠ Fin.castAdd l 1 := by simp [Fin.ext_iff]
  -- a permutation that puts the two letters in front
  obtain ⟨θ, hp, hq⟩ : ∃ θ : Equiv.Perm (Fin (2 + l)), θ (Fin.castAdd l 0) = i ∧
      θ (Fin.castAdd l 1) = j := by
    let τ : Equiv.Perm (Fin (2 + l)) := Equiv.swap (Fin.castAdd l 0) i
    have h1 : τ (Fin.castAdd l 0) = i := Equiv.swap_apply_left _ _
    refine ⟨Equiv.swap (τ (Fin.castAdd l 1)) j * τ, ?_, Equiv.swap_apply_left _ _⟩
    rw [Equiv.Perm.mul_apply, h1,
      Equiv.swap_apply_of_ne_of_ne (fun e => hpq (τ.injective (h1.trans e))) hij]
  have hconj : Equiv.swap i j = θ * blockPerm (Equiv.swap 0 1) 1 * θ⁻¹ := by
    have e : blockPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin l)) =
        Equiv.swap (Fin.castAdd l 0) (Fin.castAdd l 1) := by
      refine Equiv.ext fun x => ?_
      induction x using Fin.addCases with
      | left x => fin_cases x <;> simp
      | right x =>
        rw [blockPerm_natAdd, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
        omega
    rw [e, Equiv.mul_swap_eq_swap_mul, hp, hq, mul_inv_cancel_right]
  have happ : α ∘ θ = Fin.append ![α i, α i] fun m => α (θ (Fin.natAdd 2 m)) := by
    funext x
    induction x using Fin.addCases with
    | left x => fin_cases x <;> simp [hp, hq, h]
    | right x => simp
  have hα : α ∘ (θ * blockPerm (Equiv.swap (0 : Fin 2) 1) 1 : Equiv.Perm (Fin (2 + l))) =
      α ∘ θ := by
    rw [Equiv.Perm.coe_mul, ← comp_assoc, happ, append_comp_blockPerm]
    congr 1
    funext x
    fin_cases x <;> simp
  have h1 : koszulSign θ α * koszulSign θ⁻¹ (α ∘ θ) = 1 := by
    rw [← koszulSign_mul, mul_inv_cancel, koszulSign_one]
  rw [hconj, koszulSign_mul, koszulSign_mul, hα, mul_right_comm, h1, one_mul, happ,
    koszulSign_blockPerm, koszulSign_one, mul_one]
  simp [koszulSign, Fin.prod_univ_two]

namespace IsExteriorOn

variable {k : ℕ} {E : FieldBundle 2 (EuclideanSpace ℝ (Fin 2))} {Q R : FieldOp E}
  {g : Fin 2 → Fin 4 → Fin E.size} {a : EuclideanSpace ℝ (Fin 2)}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- A map of fields applied in the places of a list keeps arrays smooth. -/
theorem isSmoothKernel_foldr (hR : IsProperFieldMap R) (L : List (Fin k)) {w : Kernel E k}
    (hw : IsSmoothKernel w) : IsSmoothKernel (L.foldr (applyAt 0 R) w) := by
  induction L with
  | nil => exact hw
  | cons i L ih => exact hR.isSmoothKernel_applyAt 0 i ih

/-- An array to which the constant part has been taken in the places of a list does not depend on
the points at these places where the letter is a constant. -/
theorem foldr_congr (hR : IsProperFieldMap R) (ha : a ∈ V)
    (hRV : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u →
      ∀ x ∈ V, R u x = constantPart g a u x) (L : List (Fin k)) {w : Kernel E k}
    (hw : IsSmoothKernel w) {x x' : Fin k → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, x j ∈ V)
    (hx' : ∀ j, x' j ∈ V) {α : Fin k → Fin E.size}
    (h : ∀ j, x j = x' j ∨ j ∈ L ∧ α j ∈ range fun i => g i 0) :
    L.foldr (applyAt 0 R) w x α = L.foldr (applyAt 0 R) w x' α := by
  induction L generalizing x x' with
  | nil => rw [funext fun j => (h j).resolve_right (by simp)]
  | cons i L ih =>
    set s := L.foldr (applyAt 0 R) w
    have hs : ContDiff ℝ ∞ s := isSmoothKernel_iff_contDiff.1 (isSmoothKernel_foldr hR L hw)
    have e : ∀ y : Fin k → EuclideanSpace ℝ (Fin 2), (∀ j, y j ∈ V) → applyAt 0 R i s y α =
        constantPart g a (fun z c => s (update y i z) (update α i c)) (y i) (α i) := fun y hy => by
      rw [applyAt, zero_mul, zpow_zero, one_mul,
        hRV (fun z c => s (update y i z) (update α i c)) (contDiff_pi.2 fun c =>
          (contDiff_pi.1 hs (update α i c)).comp (contDiff_update ∞ y i)) _ (hy i)]
    rw [List.foldr_cons, e x hx, e x' hx', constantPart, constantPart]
    have hup : ∀ y : Fin k → EuclideanSpace ℝ (Fin 2), (∀ j, y j ∈ V) →
        ∀ j, update y i a j ∈ V := fun y hy j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [update_self]
      · rw [update_of_ne hj]
        exact hy j
    split_ifs with h1 h2
    · rw [update_eq_self]
      refine ih (hup x hx) (hup x' hx') fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact .inl (by rw [update_self, update_self])
      · rw [update_of_ne hj, update_of_ne hj]
        exact (h j).imp_right fun h => ⟨(List.mem_cons.1 h.1).resolve_left hj, h.2⟩
    · rfl
    · rw [update_eq_self, update_eq_self, update_eq_self]
      exact ih hx hx' fun j => (h j).imp_right fun h =>
        ⟨(List.mem_cons.1 h.1).resolve_left fun e => h1 (by rw [← e]; exact h.2), h.2⟩

/-- **Three constant ghosts.**  A symmetric functional of degree three vanishes on the arrays to
which the constant part has been taken in every place. -/
theorem apply_foldr_eq_zero (h : IsExteriorOn Q g) (hpos : ∀ b, b ∉ range (fun i => g i 0) →
      0 ≤ E.degree b) (hR : IsProperFieldMap R) (ha : a ∈ V) (hV : IsOpen V)
    (hRV : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u →
      ∀ x ∈ V, R u x = constantPart g a u x) {F : Functional E k} (hF : F ∈ observableTerms E k U 3)
    (hFV : distSupport F ⊆ univ.pi fun _ => V) {w : Kernel E k} (hw : IsSmoothKernel w) :
    F ((List.finRange k).foldr (applyAt 0 R) w) = 0 := by
  classical
  set W := (List.finRange k).foldr (applyAt 0 R) w
  have hW : IsSmoothKernel W := isSmoothKernel_foldr hR _ hw
  have hFc : IsCompact (distSupport F) := hF.2.1.isCompact_distSupport
  -- the parts of the array with one word
  let part : (Fin k → Fin E.size) → Kernel E k := fun α x β => if β = α then W x β else 0
  have hpart : ∀ α, IsSmoothKernel (part α) := fun α => contMDiff_pi_space.2 fun β => by
    by_cases hβ : β = α
    · simpa [part, hβ] using contMDiff_pi_space.1 hW α
    · simpa [part, hβ] using contMDiff_const
  have hsum : W = ∑ α, part α := by
    funext x β
    simp [part, Finset.sum_apply]
  rw [hsum, hF.1.map_sum hFc _ fun α _ => hpart α]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : E.wordDegree α + 3 = 0
  · -- two of the letters are the same constant
    obtain ⟨i, hi, j, hj, hij, he⟩ : ∃ i ∈ Finset.univ.filter fun j => α j ∈ range fun i => g i 0,
        ∃ j ∈ Finset.univ.filter fun j => α j ∈ range fun i => g i 0, i ≠ j ∧ α i = α j := by
      refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (t := Finset.univ.image fun i => g i 0) ?_ fun j hj => ?_
      · have h1 : -(Finset.univ.filter fun j => α j ∈ range fun i => g i 0).card ≤
            E.wordDegree α := by
          rw [FieldBundle.wordDegree, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · obtain ⟨i, hi⟩ := hj
            simp [← hi, h.degree_eq]
          · simpa using hpos _ hj
        have h2 := Finset.card_image_le (s := Finset.univ) (f := fun i => g i 0)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      · simpa using hj
    have hπ : α ∘ Equiv.swap i j = α := by
      funext l
      rw [comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, he]
      · rw [h2, he]
      · rfl
    have hsgn : koszulSign (Equiv.swap i j) α = -1 := by
      obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hi).2
      rw [koszulSign_swap_of_eq hij he, ← hl, h.degree_eq]
      norm_num
    have e : F (reindex (Equiv.swap i j) (part α)) = F ((-1 : ℝ) • part α) := by
      refine hF.1.apply_congr hFc ((hpart α).reindex _) ((hpart α).const_smul _) fun x hx => ?_
      filter_upwards [(isOpen_set_pi finite_univ fun _ _ => hV).mem_nhds (hFV hx)] with y hy
      funext β
      show koszulSign (Equiv.swap i j) β * (if β ∘ Equiv.swap i j = α then
        W (y ∘ Equiv.swap i j) (β ∘ Equiv.swap i j) else 0) = -1 * if β = α then W y β else 0
      by_cases hβ : β = α
      · rw [hβ, if_pos hπ, if_pos rfl, hπ, hsgn]
        congr 1
        refine foldr_congr hR ha hRV _ hw (fun l => hy _ trivial) (fun l => hy l trivial)
          fun l => ?_
        by_cases hl : l = i ∨ l = j
        · exact .inr ⟨List.mem_finRange l, by
            rcases hl with rfl | rfl
            exacts [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]⟩
        · rw [not_or] at hl
          exact .inl (congrArg y (Equiv.swap_apply_of_ne_of_ne hl.1 hl.2))
      · have hβ' : β ∘ Equiv.swap i j ≠ α := fun e => hβ (by
          rw [← hπ, ← e, comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one,
            comp_id])
        rw [if_neg hβ, if_neg hβ', mul_zero, mul_zero]
    rw [hF.2.2.1.apply_reindex hF.1 hFc _ (hpart α),
      hF.1.map_smul _ _ ((isAdmissible_iff hFc).2 (hpart α))] at e
    linarith
  · refine hF.2.2.2.apply_eq_zero hF.1 hFc (hpart α) fun x β hβ => ?_
    have : β ≠ α := fun e => hα (e ▸ hβ)
    simp [part, this]

/-- **Closed functionals of degree three are exact** over a convex open subset of the plane. -/
theorem exists_opDerivationSmooth_eq (h : IsExteriorOn Q g)
    (hpos : ∀ b, b ∉ range (fun i => g i 0) → 0 ≤ E.degree b) (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 2) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hE : ∀ x, E.proj x = 1) (hU : Convex ℝ U) (hUo : IsOpen U) (ha : a ∈ U) {F : Functional E k}
    (hF : F ∈ observableTerms E k U 3) (hdF : opDerivationSmooth Q F = 0) :
    ∃ G ∈ observableTerms E k U 2, opDerivationSmooth Q G = F := by
  obtain ⟨C, -, hC, hFC⟩ := hF.2.1
  obtain ⟨H, hH, hH', hHU, V, hV, hCV, hR⟩ :=
    h.exists_homotopy hQ hE hU ha (hC.union isCompact_singleton)
  exact BVTheory.exists_opDerivationSmooth_eq hQ hQ2 hH hH' hUo hHU hF hdF fun w hw =>
    h.apply_foldr_eq_zero hpos (hQ.isProperFieldMap.homotopyRemainder hH) (hCV (.inr rfl)) hV hR hF
      (hFC.trans (pi_mono fun _ _ => subset_union_left.trans hCV)) hw

end IsExteriorOn

end BVTheory
