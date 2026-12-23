/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep
import Canon.Lemmas.StateCircles.SubDiagram

/-!
# Replacing the pairing of sides at two points

The flags at two points are sewn to one another by a new pairing that commutes with the old one
and with the change of the polygon.  This is done four flags at a time.  The points go down by two
and up by one for every side at them, and that is the largest number possible, so every step
after the first adds a point and keeps the defect down.

## Main results

* `NormalSurfaces.FlagMove.numCircles_replace`: the number of points afterwards.
* `NormalSurfaces.FlagMove.isSpherical_replace`: spheres stay spheres when the first exchange
  splits a polygon or joins two components.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces

variable {X : Type*}

/-- The classes of an equivalence split at a saturated set. -/
theorem card_quotient_eq_add_of_isSaturated [Finite X] (s : Setoid X) {K : Set X}
    (hK : s.IsSaturated K) :
    Nat.card (Quotient s) = Nat.card (Quotient (s.comap (Subtype.val : K → X))) +
      Nat.card (Quotient (s.comap (Subtype.val : (Kᶜ : Set X) → X))) := by
  classical
  rw [← Nat.card_sum]
  let f : Quotient (s.comap (Subtype.val : K → X)) ⊕
      Quotient (s.comap (Subtype.val : (Kᶜ : Set X) → X)) → Quotient s :=
    Sum.elim (Quotient.map Subtype.val fun _ _ h => h) (Quotient.map Subtype.val fun _ _ h => h)
  refine (Nat.card_eq_of_bijective f ⟨?_, fun q => ?_⟩).symm
  · rintro (p | p) (q | q) e <;> induction p using Quotient.inductionOn <;>
      induction q using Quotient.inductionOn <;> rename_i x y
    · exact congrArg Sum.inl (Quotient.sound (Quotient.exact e :))
    · exact absurd (hK _ _ (Quotient.exact e) x.2) y.2
    · exact absurd (hK _ _ (s.symm' (Quotient.exact e)) y.2) x.2
    · exact congrArg Sum.inr (Quotient.sound (Quotient.exact e :))
  · induction q using Quotient.inductionOn with
    | _ x =>
      by_cases hx : x ∈ K
      · exact ⟨.inl (Quotient.mk _ ⟨x, hx⟩), rfl⟩
      · exact ⟨.inr (Quotient.mk _ ⟨x, hx⟩), rfl⟩

/-- Classes of four members each. -/
theorem card_eq_four_mul_card_quotient [Finite X] (s : Setoid X)
    (h : ∀ x, Nat.card {y // s x y} = 4) : Nat.card X = 4 * Nat.card (Quotient s) := by
  classical
  cases nonempty_fintype X
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm, Nat.card_sigma,
    Finset.sum_congr rfl (g := fun _ => 4) fun q _ => ?_, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [← h x]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
      ⟨fun e => s.symm' (Quotient.exact e), fun e => Quotient.sound (s.symm' e)⟩)

end NormalSurfaces

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} [Finite Φ] {r₀ r₂ τ σ : Perm Φ}

/-- An exchange of `a` with `σ a` mends four of the places at which the pairing differs from
`σ`, and the rest still commute with `σ`. -/
theorem repair_towards (hτ : ∀ x, τ (τ x) = x) (hτ'0 : ∀ x, τ x ≠ x) (hσ : ∀ x, σ (σ x) = x)
    (hσ' : ∀ x, σ x ≠ x) [DecidableEq Φ] {a : Φ} (ha : τ a ≠ σ a)
    (hcomm : ∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x)) :
    (∀ x, repair τ a (σ a) x ≠ σ x → σ (repair τ a (σ a) x) = repair τ a (σ a) (σ x)) ∧
      {x | repair τ a (σ a) x ≠ σ x}.ncard + 4 = {x | τ x ≠ σ x}.ncard := by
  have hab : a ≠ σ a := (hσ' a).symm
  have hab' : τ a ≠ σ a := ha
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ'0 hab
  set τ' := repair τ a (σ a) with hτ'
  have hc : σ (τ a) = τ (σ a) := hcomm a ha
  set Q : Finset Φ := {a, τ a, σ a, τ (σ a)} with hQ
  have hQ4 : Q.card = 4 := by
    have n1 : a ≠ τ a := (hτ'0 a).symm
    have n2 : a ≠ τ (σ a) := fun e => hab' (by
      rw [← hτ (σ a), ← e])
    have n3 : τ a ≠ τ (σ a) := fun e => hab (τ.injective e)
    have n4 : σ a ≠ τ (σ a) := (hτ'0 _).symm
    simp [hQ, n1, n2, n3, n4, hab, hab']
  have hmem : ∀ x, x ∈ Q ↔ x = a ∨ x = τ a ∨ x = σ a ∨ x = τ (σ a) := by simp [hQ]
  have hQsub : (Q : Set Φ) ⊆ {x | τ x ≠ σ x} := by
    intro x hx
    rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
    · exact ha
    · show τ (τ a) ≠ σ (τ a)
      rw [hτ, hc]
      exact fun e => hab' (by rw [← hτ (σ a), ← e])
    · show τ (σ a) ≠ σ (σ a)
      rw [hσ]
      exact fun e => hab' (by rw [← hτ (σ a), e])
    · show τ (τ (σ a)) ≠ σ (τ (σ a))
      rw [hτ, ← hc, hσ]
      exact fun e => hab' e.symm
  have hdiff : {x | τ' x ≠ σ x} = {x | τ x ≠ σ x} \ (Q : Set Φ) := by
    ext x
    by_cases hx : x ∈ Q
    · simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_coe, hx, not_true_eq_false,
        and_false, iff_false, not_not]
      rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
      · exact v1
      · exact v3.trans hc.symm
      · exact v2.trans (hσ a).symm
      · rw [v4, ← hc, hσ]
    · have := (not_congr (hmem x)).1 hx
      simp only [not_or] at this
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_coe, hx, not_false_eq_true,
        and_true, hτ', repair_of_ne hτ this.1 this.2.1 this.2.2.1 this.2.2.2]
  have hn4 : {x | τ' x ≠ σ x}.ncard + 4 = {x | τ x ≠ σ x}.ncard := by
    rw [hdiff, Set.ncard_sdiff hQsub, Set.ncard_coe_finset, hQ4]
    have := Set.ncard_le_ncard hQsub
    rw [Set.ncard_coe_finset, hQ4] at this
    omega
  have hcomm' : ∀ x, τ' x ≠ σ x → σ (τ' x) = τ' (σ x) := by
    intro x hx
    have hx' : x ∈ {x | τ x ≠ σ x} \ (Q : Set Φ) := hdiff ▸ hx
    have hσx : σ x ∉ Q := fun e => hx'.2 <| Finset.mem_coe.2 <| (hmem x).2 <| by
      rcases (hmem _).1 e with e | e | e | e
      · exact Or.inr (Or.inr (Or.inl (by rw [← e, hσ])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hc, ← e, hσ])))
      · exact Or.inl (σ.injective e)
      · rw [← hc] at e; exact Or.inr (Or.inl (σ.injective e))
    have h1 := (not_congr (hmem x)).1 hx'.2
    have h2 := (not_congr (hmem (σ x))).1 hσx
    simp only [not_or] at h1 h2
    rw [hτ', repair_of_ne hτ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
      repair_of_ne hτ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
    exact hcomm x hx'.1
  exact ⟨hcomm', hn4⟩

/-- **Replacing four flags at a time**: the points grow at most by one each time, and the defect
does not rise if they grow by so much. -/
theorem numCircles_le_and_defect_le_of_commute (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x) :
    ∀ (n : ℕ) (τ : Perm Φ), {x | τ x ≠ σ x}.ncard = n → IsFlagSurface r₀ τ r₂ →
      (∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x)) →
      4 * numCircles r₂ σ ≤ 4 * numCircles r₂ τ + n ∧
        (4 * numCircles r₂ σ = 4 * numCircles r₂ τ + n →
          defect r₀ σ r₂ ≤ defect r₀ τ r₂) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ hn h hcomm
    rcases eq_or_ne n 0 with rfl | hn0
    · have hτσ : τ = σ := Equiv.ext fun x => by
        by_contra hx
        exact Set.eq_empty_iff_forall_notMem.1 ((Set.ncard_eq_zero).1 hn) x hx
      subst hτσ
      exact ⟨le_rfl, fun _ => le_rfl⟩
    obtain ⟨a, ha⟩ : {x | τ x ≠ σ x}.Nonempty := Set.nonempty_of_ncard_ne_zero (hn ▸ hn0)
    have hab : a ≠ σ a := (hσ' a).symm
    have hab' : τ a ≠ σ a := ha
    obtain ⟨hcomm', hn4⟩ := repair_towards h.invol₁ h.ne₁ hσ hσ' ha hcomm
    rw [hn] at hn4
    set τ' := repair τ a (σ a) with hτ'
    obtain ⟨hle, heq⟩ := ih _ (by omega) τ' rfl (isFlagSurface_repair h a (σ a)) hcomm'
    have hstep : numCircles r₂ τ' ≤ numCircles r₂ τ + 1 :=
      numCircles_repair_le h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab'
    refine ⟨by omega, fun e => (heq (by omega)).trans (defect_repair_le h hab hab' ?_)⟩
    rw [← hτ']
    omega

/-- **The points after the sides round two points are sewn anew**: the two are gone and there is
one for every four flags at them. -/
theorem numCircles_replace (h : IsFlagSurface r₀ τ r₂) {a b : Φ}
    (hPQ : ¬ circleSetoid r₂ τ a b)
    (hdiff : ∀ x, τ x ≠ σ x ↔ circleSetoid r₂ τ a x ∨ circleSetoid r₂ τ b x)
    (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x)
    (hmem : ∀ x, τ x ≠ σ x → τ (σ x) ≠ x)
    (hr₂ : ∀ x, τ x ≠ σ x → σ (r₂ x) = r₂ (σ x) ∧ σ x ≠ r₂ x) :
    4 * numCircles r₂ σ + 8 = 4 * numCircles r₂ τ + {x | τ x ≠ σ x}.ncard := by
  classical
  set R : Set Φ := {x | τ x ≠ σ x} with hR
  have hsat : (circleSetoid r₂ τ).IsSaturated R := fun x y e hx =>
    (hdiff y).2 (((hdiff x).1 hx).imp (fun h' => Setoid.trans' _ h' e)
      fun h' => Setoid.trans' _ h' e)
  have hR₂ : ∀ x, x ∈ R ↔ r₂ x ∈ R := fun x =>
    ⟨hsat x _ (circleSetoid_left _ _ x), hsat _ x (Setoid.symm' _ (circleSetoid_left _ _ x))⟩
  have hRσ : ∀ x, x ∈ R ↔ σ x ∈ R := fun x => by
    have : ∀ y, y ∈ R → σ y ∈ R := fun y hy => by
      show τ (σ y) ≠ σ (σ y)
      rw [hσ]
      exact hmem y hy
    exact ⟨this x, fun hx => hσ x ▸ this _ hx⟩
  have hsat' : (circleSetoid r₂ σ).IsSaturated R := by
    have hle : circleSetoid r₂ σ ≤ Setoid.ker (fun x => x ∈ R) :=
      circleSetoid_le (fun x => propext (hR₂ x)) fun x => propext (hRσ x)
    exact fun x y e hx => (iff_of_eq (hle e)).1 hx
  have hoff : Nat.card (Quotient ((circleSetoid r₂ σ).comap
        (Subtype.val : (Rᶜ : Set Φ) → Φ))) =
      Nat.card (Quotient ((circleSetoid r₂ τ).comap (Subtype.val : (Rᶜ : Set Φ) → Φ))) := by
    have hag : ∀ x ∈ Rᶜ, σ x = τ x := fun x hx => (not_not.1 hx).symm
    congr 2
    refine Setoid.ext fun x y => ⟨fun e => ?_, fun e => ?_⟩
    · exact circleSetoid_of_agree_on (K := Rᶜ)
        (fun u v e' hu hv => hu (hsat' v u (Setoid.symm' _ e') hv))
        hag x.2 e
    · exact circleSetoid_of_agree_on (K := Rᶜ)
        (fun u v e' hu hv => hu (hsat v u (Setoid.symm' _ e') hv))
        (fun u hu => (hag u hu).symm) x.2 e
  have hin : Nat.card (Quotient ((circleSetoid r₂ τ).comap (Subtype.val : R → Φ))) = 2 := by
    have haR : a ∈ R := (hdiff a).2 (Or.inl (Setoid.refl' _ a))
    have hbR : b ∈ R := (hdiff b).2 (Or.inr (Setoid.refl' _ b))
    refine Nat.card_eq_two_iff.2 ⟨Quotient.mk _ ⟨a, haR⟩, Quotient.mk _ ⟨b, hbR⟩,
      fun e => hPQ (Quotient.exact e :), Set.eq_univ_of_forall fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      rcases (hdiff x).1 x.2 with e | e
      · exact Or.inl (Quotient.sound (Setoid.symm' (circleSetoid r₂ τ) e :))
      · exact Or.inr (Quotient.sound (Setoid.symm' (circleSetoid r₂ τ) e :))
  have hfour : R.ncard =
      4 * Nat.card (Quotient ((circleSetoid r₂ σ).comap (Subtype.val : R → Φ))) := by
    rw [← Nat.card_coe_set_eq]
    refine NormalSurfaces.card_eq_four_mul_card_quotient _ fun x => ?_
    obtain ⟨hc, hne⟩ := hr₂ x x.2
    have key : ∀ y : Φ, circleSetoid r₂ σ x y ↔
        y ∈ ({(x : Φ), r₂ x, σ x, r₂ (σ x)} : Finset Φ) := by
      intro y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro e
        let T : Finset Φ := {(x : Φ), r₂ x, σ x, r₂ (σ x)}
        have hle : circleSetoid r₂ σ ≤ Setoid.ker (fun z => z ∈ T) := by
          have key₂ : ∀ z, z ∈ T → r₂ z ∈ T ∧ σ z ∈ T := by
            intro z hz
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
            · exact ⟨Or.inl (h.invol₂ _), Or.inr (Or.inr (Or.inr hc))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (hσ _)⟩
            · exact ⟨Or.inr (Or.inr (Or.inl (h.invol₂ _))),
                Or.inr (Or.inl ((congrArg σ hc).symm.trans (hσ _)))⟩
          refine circleSetoid_le (fun z => propext ⟨fun hz => (key₂ z hz).1, fun hz => ?_⟩)
            fun z => propext ⟨fun hz => (key₂ z hz).2, fun hz => ?_⟩
          · rw [← h.invol₂ z]; exact (key₂ _ hz).1
          · rw [← hσ z]; exact (key₂ _ hz).2
        simpa [T] using (iff_of_eq (hle e)).1 (by simp [T])
      · rintro (rfl | rfl | rfl | rfl)
        · exact Setoid.refl' _ _
        · exact circleSetoid_left _ _ _
        · exact circleSetoid_right _ _ _
        · exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)
    have hcard : ({(x : Φ), r₂ x, σ x, r₂ (σ x)} : Finset Φ).card = 4 := by
      have n1 : (x : Φ) ≠ r₂ x := (h.ne₂ _).symm
      have n2 : (x : Φ) ≠ σ x := (hσ' _).symm
      have n3 : r₂ (x : Φ) ≠ σ x := hne.symm
      have n4 : (x : Φ) ≠ r₂ (σ x) := fun e => hne (r₂.injective (by rw [← e, h.invol₂]))
      have n5 : r₂ (x : Φ) ≠ r₂ (σ x) := fun e => n2 (r₂.injective e)
      have n6 : σ (x : Φ) ≠ r₂ (σ x) := (h.ne₂ _).symm
      simp [n1, n2, n3, n4, n5, n6]
    rw [← hcard, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr ⟨fun y => ⟨y.1.1, (key _).1 y.2⟩, fun y =>
      ⟨⟨y.1, hsat' _ _ ((key _).2 y.2) x.2⟩, (key _).2 y.2⟩, fun y => rfl, fun y => rfl⟩
  have e1 := card_quotient_eq_add_of_isSaturated (circleSetoid r₂ τ) hsat
  have e2 := card_quotient_eq_add_of_isSaturated (circleSetoid r₂ σ) hsat'
  unfold numCircles
  omega

/-- **Spheres stay spheres** when the sides round the two points of `a` and `σ a` are sewn anew
and the first exchange splits a polygon, which a changing sign certifies, or joins two
components. -/
theorem isSpherical_replace (h : IsFlagSurface r₀ τ r₂) (hsph : IsSpherical r₀ τ r₂) {a : Φ}
    (hσ : ∀ x, σ (σ x) = x) (hσ' : ∀ x, σ x ≠ x)
    (hdiff : ∀ x, τ x ≠ σ x ↔ circleSetoid r₂ τ a x ∨ circleSetoid r₂ τ (σ a) x)
    (hPQ : ¬ circleSetoid r₂ τ a (σ a))
    (hcomm : ∀ x, τ x ≠ σ x → σ (τ x) = τ (σ x))
    (hr₂ : ∀ x, τ x ≠ σ x → σ (r₂ x) = r₂ (σ x) ∧ σ x ≠ r₂ x)
    (hgood : (circleSetoid r₀ τ a (σ a) ∧ ∃ ε : Φ → Bool, (∀ x, ε (r₀ x) = !ε x) ∧
        (∀ x, ε (τ x) = !ε x) ∧ ε a ≠ ε (σ a)) ∨
      ¬ flagSetoid r₀ τ r₂ a (σ a)) :
    IsFlagSurface r₀ σ r₂ ∧ IsSpherical r₀ σ r₂ := by
  classical
  have hfs : IsFlagSurface r₀ σ r₂ :=
    ⟨h.invol₀, hσ, h.invol₂, h.ne₀, hσ', h.ne₂, h.comm, h.ne₀₂⟩
  refine ⟨hfs, ?_⟩
  have ha : τ a ≠ σ a := (hdiff a).2 (Or.inl (Setoid.refl' _ a))
  have hab : a ≠ σ a := (hσ' a).symm
  have hmem : ∀ x, τ x ≠ σ x → τ (σ x) ≠ x := fun x hx e => hx (by
    conv_lhs => rw [← e]
    rw [h.invol₁])
  have hpts := numCircles_replace h hPQ hdiff hσ hσ' hmem hr₂
  set τ' := repair τ a (σ a) with hτ'
  obtain ⟨hV, hle⟩ : numCircles r₂ τ' + 1 = numCircles r₂ τ ∧
      defect r₀ τ' r₂ ≤ defect r₀ τ r₂ := by
    rcases hgood with ⟨hsame, ε, hε₀, hε₁, hne⟩ | hne
    · exact defect_repair_le_of_split h hab ha hPQ hsame hε₀ hε₁ hne
    · exact defect_repair_le_of_tube h hab ha hne
  obtain ⟨hcomm', hn⟩ := repair_towards h.invol₁ h.ne₁ hσ hσ' ha hcomm
  rw [← hτ'] at hn hcomm'
  obtain ⟨-, heq⟩ := numCircles_le_and_defect_le_of_commute (r₀ := r₀) (r₂ := r₂) hσ hσ' _ τ' rfl
    (isFlagSurface_repair h a (σ a)) hcomm'
  have := heq (by omega)
  have := defect_nonneg hfs
  unfold IsSpherical at *
  omega

end NormalSurfaces.FlagMove
