import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Maps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Faces, potentials and planarity

The intersection form vanishes on the cycles exactly when every cycle is the difference across the
edges of a function of the faces, which is planarity by Euler's formula. A functional vanishes on
the cycles exactly when it is the difference of a potential along the edges.
-/

noncomputable section

open Function Finset

namespace Canon.PairedPoints

variable {Q : Type*} (G : PairedPoints Q) (τ : Equiv.Perm Q)

open Classical in
/-- The incidence of a point with the crossing of another, counted twice off the crossings. -/
def incidence (y x : Q) : ℚ := (if x = y then 1 else 0) + if x = G.mate y then 1 else 0

lemma incidence_mate (y x : Q) : G.incidence y (G.mate x) = G.incidence y x := by
  classical
  have h : ∀ a b, G.mate a = G.mate b ↔ a = b := fun a b =>
    ⟨fun h => by simpa [G.mate_mate] using congrArg G.mate h, congrArg _⟩
  have h₁ : G.mate x = y ↔ x = G.mate y := by rw [← h, G.mate_mate]
  simp only [incidence, h₁, h]
  exact add_comm _ _

lemma netFlow_single (y x : Q) :
    G.netFlow τ y (Finsupp.single x 1) = G.incidence y x - G.incidence y (τ x) := by
  classical
  simp only [netFlow_apply, incidence, Finsupp.single_apply, Equiv.eq_symm_apply]
  ring

/-- A functional that vanishes on cycles is the difference of a potential along the edges. -/
theorem exists_potential_of_vanishing {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : (Q →₀ ℚ) →ₗ[ℚ] M) (hL : ∀ c ∈ G.cycles τ, L c = 0) :
    ∃ H : Q → M, (∀ x, H (G.mate x) = H x) ∧
      ∀ x, L (Finsupp.single x 1) = H x - H (τ x) := by
  set B : (Q →₀ ℚ) →ₗ[ℚ] Q → ℚ := LinearMap.pi fun q => G.netFlow τ q
  have hker : LinearMap.ker B ≤ LinearMap.ker L := fun c hc => LinearMap.mem_ker.2
    (hL c ((G.mem_cycles τ).2 fun q => congrFun (LinearMap.mem_ker.1 hc) q))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend
    (((LinearMap.ker B).liftQ L hker) ∘ₗ B.quotKerEquivRange.symm.toLinearMap)
  have hF : ∀ c, F (B c) = L c := fun c => by
    have := LinearMap.congr_fun hF ⟨B c, LinearMap.mem_range_self B c⟩
    simp at this
    exact this
  refine ⟨fun x => F fun y => G.incidence y x, fun x => by simp only [G.incidence_mate], fun x => ?_⟩
  rw [← hF, ← map_sub]
  exact congrArg F (funext fun y => G.netFlow_single τ y x)

/-- A functional that is the difference of a potential along the edges vanishes on cycles. -/
theorem vanishing_of_potential {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : (Q →₀ ℚ) →ₗ[ℚ] M) (H : Q → M) (hH : ∀ x, H (G.mate x) = H x)
    (hL : ∀ x, L (Finsupp.single x 1) = H x - H (τ x)) {c : Q →₀ ℚ} (hc : c ∈ G.cycles τ) :
    L c = 0 := by
  classical
  let T := c.support ∪ c.support.image τ
  let S := T ∪ T.image G.mate
  have hT : ∀ x, x ∉ T → c x = 0 ∧ c (τ.symm x) = 0 := fun x hx => by
    simp only [T, mem_union, mem_image, Finsupp.mem_support_iff, not_or, not_not] at hx
    exact ⟨hx.1, by_contra fun h => hx.2 ⟨_, h, τ.apply_symm_apply x⟩⟩
  have hS : ∀ x ∈ S, G.mate x ∈ S := fun x hx => by
    simp only [S, mem_union, mem_image] at hx ⊢
    rcases hx with h | ⟨y, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩
    · exact Or.inl (by rwa [G.mate_mate])
  have h₁ : L c = ∑ x ∈ S, c x • (H x - H (τ x)) := by
    conv_lhs => rw [← c.sum_single]
    rw [Finsupp.sum, map_sum]
    have hsub : c.support ⊆ S := fun x hx => mem_union_left _ (mem_union_left _ hx)
    rw [← sum_subset hsub fun x _ hx => by simp [Finsupp.notMem_support_iff.1 hx]]
    refine sum_congr rfl fun x _ => ?_
    rw [← hL, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h₂ : ∑ x ∈ S, c x • H (τ x) = ∑ x ∈ S, c (τ.symm x) • H x := by
    rw [← sum_subset (s₁ := c.support.image τ) (s₂ := S)
      (f := fun x => c (τ.symm x) • H x)
      (fun x hx => mem_union_left _ (mem_union_right _ hx)) fun x _ hx => by
        rw [show c (τ.symm x) = 0 from by_contra fun h => hx (mem_image.2
          ⟨_, Finsupp.mem_support_iff.2 h, τ.apply_symm_apply x⟩), zero_smul],
      sum_image fun a _ b _ h => τ.injective h]
    simp only [Equiv.symm_apply_apply]
    exact (sum_subset (fun x hx => mem_union_left _ (mem_union_left _ hx)) fun x _ hx => by
      simp [Finsupp.notMem_support_iff.1 hx]).symm
  have h₃ : L c = ∑ x ∈ S, (c x - c (τ.symm x)) • H x := by
    simp only [h₁, smul_sub, sum_sub_distrib, h₂, sub_smul]
  have h₄ : ∑ x ∈ S, (c x - c (τ.symm x)) • H x =
      ∑ x ∈ S, (c (G.mate x) - c (τ.symm (G.mate x))) • H x :=
    sum_bij' (fun x _ => G.mate x) (fun x _ => G.mate x) hS hS (fun x _ => G.mate_mate x)
      (fun x _ => G.mate_mate x) fun x _ => by rw [G.mate_mate, hH]
  have h₅ : L c + L c = 0 := by
    nth_rw 2 [h₃]
    rw [h₃]
    nth_rw 2 [h₄]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    have := (G.mem_cycles τ).1 hc x
    rw [netFlow_apply] at this
    rw [← add_smul, show c x - c (τ.symm x) + (c (G.mate x) - c (τ.symm (G.mate x))) = 0 by
      linarith, zero_smul]
  exact (smul_eq_zero.1 (two_smul ℚ (L c) ▸ h₅)).resolve_left two_ne_zero

/-- The intersection number of a unit flow out of an end with a flow, seen at its crossing. -/
def endTerm : Q × Bool → (Q →₀ ℚ) → ℚ
  | (q, true), z => G.weight q * (G.totalFlow q z - G.turnFlow τ q z) -
      G.weight (G.mate q) * G.turnFlow τ (G.mate q) z
  | (q, false), z => G.weight (G.mate q) * G.totalFlow (G.mate q) z

/-- The intersection number of one edge with a flow is read off at its two ends. -/
lemma inter_single (x : Q) (z : Q →₀ ℚ) :
    G.inter τ (Finsupp.single x 1) z =
      G.endTerm τ (x, true) z - G.endTerm τ (τ x, false) z := by
  classical
  have hm : ∀ a b, G.mate a = b ↔ a = G.mate b := fun a b =>
    ⟨fun h => by rw [← h, G.mate_mate], fun h => by rw [h, G.mate_mate]⟩
  have h : ∀ y, G.crossTerm τ y (Finsupp.single x 1) z =
      (Finsupp.single x (G.weight x * (G.totalFlow x z - G.turnFlow τ x z)) +
        Finsupp.single (G.mate x) (-(G.weight (G.mate x) * G.turnFlow τ (G.mate x) z)) +
        Finsupp.single (G.mate (τ x))
          (-(G.weight (G.mate (τ x)) * G.totalFlow (G.mate (τ x)) z))) y := fun y => by
    have e₁ : x = G.mate y ↔ G.mate x = y := (hm x y).symm
    have e₂ : x = τ.symm (G.mate y) ↔ G.mate (τ x) = y := by
      rw [Equiv.eq_symm_apply, hm]
    have hs : ∀ a (f : Q → ℚ), Finsupp.single a (f a) y = (if a = y then 1 else 0) * f y :=
      fun a f => by by_cases ha : a = y <;> simp [ha]
    simp only [Finsupp.add_apply, hs x fun q => G.weight q * (G.totalFlow q z - G.turnFlow τ q z),
      hs (G.mate x) fun q => -(G.weight q * G.turnFlow τ q z),
      hs (G.mate (τ x)) fun q => -(G.weight q * G.totalFlow q z)]
    simp only [crossTerm, turnFlow_apply, totalFlow_apply, Finsupp.single_apply, e₁, e₂]
    ring
  rw [inter_apply, finsum_congr h,
    finsum_eq_sum_of_support_subset _ (s := {x, G.mate x, G.mate (τ x)})]
  · have hs : ∀ (a : Q) (v : ℚ), a ∈ ({x, G.mate x, G.mate (τ x)} : Finset Q) →
        ∑ y ∈ ({x, G.mate x, G.mate (τ x)} : Finset Q), Finsupp.single a v y = v := fun a v ha => by
      simp [Finsupp.single_apply, ha]
    simp only [Finsupp.add_apply, sum_add_distrib]
    rw [hs _ _ (by simp), hs _ _ (by simp), hs _ _ (by simp)]
    simp only [endTerm]
    ring
  · intro y hy
    by_contra hn
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hn
    exact hy (by simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2])

/-- Turning once changes the end term by twice the flow out of the two ends passed. -/
lemma endTerm_turn (s : Q × Bool) {z : Q →₀ ℚ} (hz : z ∈ G.cycles τ) :
    G.endTerm τ (G.turn s) z + 2 * outflow τ (G.turn s) z =
      G.endTerm τ s z - 2 * outflow τ s z := by
  obtain ⟨q, o⟩ := s
  by_cases h : G.mate q = q
  · have := G.apply_symm_of_mem_cycles τ hz h
    cases o <;> simp [turn, h, endTerm, turnFlow_apply, totalFlow_apply, this]
    all_goals ring
  · have hc : z q - z (τ.symm q) + z (G.mate q) - z (τ.symm (G.mate q)) = 0 := by
      rw [← G.netFlow_apply τ]; exact (G.mem_cycles τ).1 hz q
    have hw : G.weight q = if G.flips q then -1 else 1 := rfl
    cases o <;> cases hf : G.flips q <;>
      simp only [turn, h, hf, if_false, if_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, endTerm, turnFlow_apply, totalFlow_apply, G.mate_mate,
        G.weight_mate h, hw, outflow_true, outflow_false] <;> linarith

/-- The flow along the edge at an end, away from it. -/
def edgeChain (s : Q × Bool) : Q →₀ ℚ :=
  if s.2 then Finsupp.single s.1 1 else -Finsupp.single (τ.symm s.1) 1

lemma netFlow_edgeChain (y : Q) (s : Q × Bool) :
    G.netFlow τ y (edgeChain τ s) =
      G.incidence y s.1 - G.incidence y (edgeEnd τ s).1 := by
  obtain ⟨q, _ | _⟩ := s <;> simp [edgeChain, netFlow_single]

lemma inter_edgeChain (s : Q × Bool) (z : Q →₀ ℚ) :
    G.inter τ (edgeChain τ s) z = G.endTerm τ s z - G.endTerm τ (edgeEnd τ s) z := by
  obtain ⟨q, _ | _⟩ := s <;> simp [edgeChain, inter_single]

/-- When all intersection numbers of cycles vanish, every cycle is the difference across the edges
of a function of the faces. -/
theorem exists_facePotential (h : ∀ a ∈ G.cycles τ, ∀ b ∈ G.cycles τ, G.inter τ a b = 0)
    {z : Q →₀ ℚ} (hz : z ∈ G.cycles τ) :
    ∃ φ : Q × Bool → ℚ, (∀ s, φ (G.face τ s) = φ s) ∧
      ∀ s, φ (edgeEnd τ s) - φ s = outflow τ s z := by
  obtain ⟨H, hH, hL⟩ := G.exists_potential_of_vanishing τ ((G.inter τ).flip z)
    fun c hc => h c hc z hz
  have hΨ : ∀ s, G.endTerm τ (edgeEnd τ s) z - H (edgeEnd τ s).1 = G.endTerm τ s z - H s.1 := by
    have key : ∀ x, G.endTerm τ (τ x, false) z - H (τ x) = G.endTerm τ (x, true) z - H x :=
      fun x => by
        have := hL x
        rw [LinearMap.flip_apply, inter_single] at this
        linarith
    rintro ⟨q, _ | _⟩
    · simpa using (key (τ.symm q)).symm
    · exact key q
  refine ⟨fun s => -(G.endTerm τ s z - H s.1 + 2 * outflow τ s z) / 4, fun s => ?_, fun s => ?_⟩
  · have hp : H (G.turn (edgeEnd τ s)).1 = H (edgeEnd τ s).1 := by
      simp only [turn]; split <;> simp [hH]
    have := G.endTerm_turn τ (edgeEnd τ s) hz
    have := hΨ s
    simp only [face_apply, hp, outflow_edgeEnd] at *
    linarith
  · have := hΨ s
    simp only [outflow_edgeEnd]
    linarith

/-- Conversely, if every cycle is the difference of a function of the faces, all intersection
numbers of cycles vanish. -/
theorem inter_eq_zero_of_facePotential {z : Q →₀ ℚ} (hz : z ∈ G.cycles τ) {φ : Q × Bool → ℚ}
    (hf : ∀ s, φ (G.face τ s) = φ s) (he : ∀ s, φ (edgeEnd τ s) - φ s = outflow τ s z)
    {a : Q →₀ ℚ} (ha : a ∈ G.cycles τ) : G.inter τ a z = 0 := by
  set K : Q × Bool → ℚ := fun s => G.endTerm τ s z + 2 * outflow τ s z + 4 * φ s with hK'
  have hK : ∀ s, K (G.turn s) = K s := fun s => by
    have h₁ := G.endTerm_turn τ s hz
    have h₂ : φ (G.turn s) = φ (edgeEnd τ s) := by
      rw [← hf (edgeEnd τ s)]
      simp
    have h₃ := he s
    simp only [hK', h₂]
    linarith
  have hflip : ∀ q, K (q, false) = K (q, true) := fun q => by
    by_cases hq : G.mate q = q
    · simpa [turn, hq] using hK (q, true)
    · have := (hK (G.turn (q, true))).trans (hK (q, true))
      rwa [G.turn_turn, if_neg hq] at this
  refine G.vanishing_of_potential τ ((G.inter τ).flip z) (fun q => K (q, true)) (fun q => ?_)
    (fun x => ?_) ha
  · by_cases hq : G.mate q = q
    · rw [hq]
    · have h₁ := hK (q, true)
      simp only [turn, hq, if_false] at h₁
      rw [← h₁]
      cases xor true (G.flips q)
      · exact (hflip _).symm
      · rfl
  · rw [LinearMap.flip_apply, inter_single, ← hflip (τ x)]
    have h₁ := he (x, true)
    simp only [hK', outflow_true, outflow_false, edgeEnd_true, Equiv.symm_apply_apply] at *
    linarith

end Canon.PairedPoints
