import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Cover
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Flows along faces and erased visits

The deficit of a point is what a flow sends out of it along its own strand. A cycle is a cycle of
a diagram with erased crossings exactly when it has no deficit at the erased visits. A function of
the ends that is kept along the faces gives a flow, which has value zero on a covering with flat
labels, and a face orbit of the diagram lifts to the covering.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

variable {Q : Type*} (G : PairedPoints Q) (τ : Equiv.Perm Q)

lemma turn_fst (s : Q × Bool) : (G.turn s).1 = G.mate s.1 := by
  by_cases h : G.mate s.1 = s.1 <;> simp [turn, h]

lemma turn_turn_of_ne {s : Q × Bool} (h : G.mate s.1 ≠ s.1) :
    G.turn (G.turn s) = (s.1, !s.2) := by
  rw [G.turn_turn, if_neg h]

lemma turn_four {s : Q × Bool} (h : G.mate s.1 ≠ s.1) :
    G.turn (G.turn (G.turn (G.turn s))) = s := by
  rw [G.turn_turn_of_ne h, G.turn_turn_of_ne (by simpa using h)]
  simp

/-- What a flow sends out of a point along the strand of the point. -/
def deficit (q : Q) : (Q →₀ ℚ) →ₗ[ℚ] ℚ := outflow τ (q, true) + outflow τ (q, false)

lemma deficit_apply (q : Q) (c : Q →₀ ℚ) : deficit τ q c = c q - c (τ.symm q) := by
  simp [deficit]; ring

lemma deficit_eq_outflow_add (s : Q × Bool) (c : Q →₀ ℚ) :
    deficit τ s.1 c = outflow τ s c + outflow τ (s.1, !s.2) c := by
  obtain ⟨q, _ | _⟩ := s <;> simp [deficit]
  all_goals ring

lemma netFlow_eq_deficit (q : Q) (c : Q →₀ ℚ) :
    G.netFlow τ q c = deficit τ q c + deficit τ (G.mate q) c := by
  simp [deficit, netFlow]; ring

section Keep

variable {p : Q → Prop} [DecidablePred p] {hp : ∀ q, p (G.mate q) ↔ p q}

/-- The cycles of a diagram with erased crossings are the cycles without deficit at the erased
visits. -/
lemma mem_cycles_keep {c : Q →₀ ℚ} :
    c ∈ (G.keep p hp).cycles τ ↔ c ∈ G.cycles τ ∧ ∀ q, ¬ p q → deficit τ q c = 0 := by
  refine ⟨fun hc => ⟨G.cycles_keep_le τ p hp hc, fun q hq => ?_⟩, fun ⟨hc, hd⟩ => ?_⟩
  · rw [deficit_apply, (G.keep p hp).apply_symm_of_mem_cycles τ hc (by simp [hq]), sub_self]
  · refine ((G.keep p hp).mem_cycles τ).2 fun q => ?_
    by_cases h : p q
    · rw [netFlow_eq_deficit, keep_mate, if_pos h, ← netFlow_eq_deficit, (G.mem_cycles τ).1 hc]
    · rw [netFlow_eq_deficit, keep_mate, if_neg h, hd q h, add_zero]

lemma keep_turn (s : Q × Bool) :
    (G.keep p hp).turn s = if p s.1 then G.turn s else (s.1, !s.2) := by
  by_cases h : p s.1 <;> by_cases hm : G.mate s.1 = s.1 <;> simp [turn, h, hm]

/-- A step along a face of the diagram with erased crossings passes straight through them. -/
lemma keep_face (hne : ∀ q, ¬ p q → G.mate q ≠ q) (s : Q × Bool) :
    (G.keep p hp).face τ s =
      if p (edgeEnd τ s).1 then G.face τ s else G.turn (G.face τ s) := by
  simp only [face_apply, keep_turn]
  split
  · rfl
  · rw [G.turn_turn_of_ne (hne _ (by assumption))]

/-- Erasing crossings and covering commute. -/
lemma cover_keep {Ω : Type*} :
    (G.keep p hp).cover Ω =
      (G.cover Ω).keep (fun x => p x.1) (fun x => hp x.1) := by
  ext x : 2
  · by_cases h : p x.1 <;> simp [h, cover, keep]
  · rfl
  · rfl

end Keep

/-- The flow of a function of the ends, at an end. -/
lemma outflow_linearCombination (v : Q × Bool →₀ ℚ) (s : Q × Bool) :
    outflow τ s (Finsupp.linearCombination ℚ (edgeChain τ) v) = v s - v (edgeEnd τ s) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw]; ring
  | single t r =>
    have h : ∀ a : Q × Bool, outflow τ s (edgeChain τ a) =
        (if a = s then 1 else 0) - if a = edgeEnd τ s then 1 else 0 := by
      rintro ⟨q, _ | _⟩ <;> obtain ⟨q', _ | _⟩ := s <;>
        simp [edgeChain, Finsupp.single_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply]
    simp only [Finsupp.linearCombination_single, map_smul, h, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> ring

variable {P : Type*} {G' : PairedPoints P} {σ : Equiv.Perm P} {Γ : Type*} [Group Γ] {ℓ : P → Γ}
  {Ω : Type*} [MulAction Γ Ω] {A : Type*} [AddCommGroup A] [Module ℚ A] {Φ : Γ → Ω → A}

/-- With flat labels, flows kept along the faces of the covering have value zero. -/
lemma coverValue_faceFlow (hflat : G'.IsFlat σ ℓ) (hΦ : IsActionCocycle Φ)
    {v : (P × Ω) × Bool →₀ ℚ}
    (hv : ∀ s, v ((G'.cover Ω).face (coverNext σ ℓ Ω) s) = v s) :
    coverValue ℓ Φ (Finsupp.linearCombination ℚ (edgeChain (coverNext σ ℓ Ω)) v) = 0 := by
  obtain ⟨h, hh⟩ := hflat
  set T := coverNext σ ℓ Ω
  let η : (P × Ω) × Bool → A := fun s =>
    Φ (h (s.1.1, s.2)) ((h (s.1.1, s.2))⁻¹ • s.1.2)
  have hη : ∀ s, coverValue ℓ Φ (edgeChain T s) = η ((G'.cover Ω).face T s) - η s := by
    rintro ⟨⟨q, ω⟩, o⟩
    set L := endLabel σ ℓ (q, o)
    have e : (h (G'.face σ (q, o)))⁻¹ • L • ω = (h (q, o))⁻¹ • ω := by
      rw [hh, mul_inv_rev, smul_smul, inv_mul_cancel_right]
    have hf : (G'.cover Ω).face T ((q, ω), o) =
        (((G'.face σ (q, o)).1, L • ω), (G'.face σ (q, o)).2) := G'.cover_face σ ℓ (q, o) ω
    rw [hf, coverValue_edgeChain σ ℓ hΦ (q, o) ω]
    simp only [η, Prod.mk.eta, e]
    rw [hh (q, o), hΦ L (h (q, o)), smul_inv_smul]
    abel
  have hlc : coverValue ℓ Φ (Finsupp.linearCombination ℚ (edgeChain T) v) =
      ∑ s ∈ v.support, v s • (η ((G'.cover Ω).face T s) - η s) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hη]
  rw [hlc]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij' (fun s _ => (G'.cover Ω).face T s)
    (fun s _ => ((G'.cover Ω).face T).symm s) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rwa [Finsupp.mem_support_iff, hv, ← Finsupp.mem_support_iff]
  · intro s hs
    rw [Finsupp.mem_support_iff] at hs ⊢
    rwa [← hv, Equiv.apply_symm_apply]
  · intros; exact Equiv.symm_apply_apply _ _
  · intros; exact Equiv.apply_symm_apply _ _
  · intros; rw [hv]

/-- A face orbit of a diagram with flat labels lifts to the covering through any point over one
of its ends; over an end outside the orbit the lift is zero. -/
lemma exists_faceFlow_lift [Finite P] (hflat : G'.IsFlat σ ℓ) {s₀ s₁ : P × Bool}
    (hne : ¬ (G'.face σ).SameCycle s₀ s₁) (ω : Ω) [DecidableEq Ω] :
    ∃ v : (P × Ω) × Bool →₀ ℚ, (∀ s, v ((G'.cover Ω).face (coverNext σ ℓ Ω) s) = v s) ∧
      (∀ ω', v ((s₀.1, ω'), s₀.2) = if ω' = ω then 1 else 0) ∧
      ∀ ω', v ((s₁.1, ω'), s₁.2) = 0 := by
  classical
  obtain ⟨h, hh⟩ := hflat
  have := Fintype.ofFinite P
  let F : Finset (P × Bool) := Finset.univ.filter ((G'.face σ).SameCycle s₀)
  let lift : P × Bool → (P × Ω) × Bool := fun s => ((s.1, (h s * (h s₀)⁻¹) • ω), s.2)
  have hlift : Function.Injective lift := fun a b e => by
    simp only [lift, Prod.mk.injEq] at e
    exact Prod.ext e.1.1 e.2
  have hface : ∀ s, (G'.cover Ω).face (coverNext σ ℓ Ω) (lift s) = lift (G'.face σ s) := fun s => by
    show (G'.cover Ω).face (coverNext σ ℓ Ω) ((s.1, _), s.2) = _
    rw [G'.cover_face σ ℓ s, smul_smul, ← mul_assoc, ← hh s]
  have hmem : ∀ x, (G'.cover Ω).face (coverNext σ ℓ Ω) x ∈ F.image lift ↔ x ∈ F.image lift := by
    intro x
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, e⟩
      refine ⟨(G'.face σ).symm s, ?_, ?_⟩
      · exact Equiv.Perm.sameCycle_apply_right.1 (by rwa [Equiv.apply_symm_apply])
      · refine ((G'.cover Ω).face (coverNext σ ℓ Ω)).injective ?_
        rw [hface, Equiv.apply_symm_apply, e]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨G'.face σ s, Equiv.Perm.sameCycle_apply_right.2 hs, (hface s).symm⟩
  refine ⟨Finsupp.indicator (F.image lift) fun _ _ => 1, fun x => ?_, fun ω' => ?_, fun ω' => ?_⟩
  · simp only [Finsupp.indicator_apply, hmem]
  · rw [Finsupp.indicator_apply]
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases e : ω' = ω
    · subst e
      rw [dif_pos ⟨s₀, Equiv.Perm.SameCycle.refl _ _, by simp [lift]⟩, if_pos rfl]
    · rw [dif_neg, if_neg e]
      rintro ⟨s, -, he⟩
      simp only [lift, Prod.mk.injEq] at he
      obtain rfl : s = s₀ := Prod.ext he.1.1 he.2
      exact e (by simpa using he.1.2.symm)
  · rw [Finsupp.indicator_apply, dif_neg]
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨s, hs, he⟩
    simp only [lift, Prod.mk.injEq] at he
    obtain rfl : s = s₁ := Prod.ext he.1.1 he.2
    exact hne hs

end Canon.PairedPoints
