/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyShift

/-!
# Tangency events at distinct times

A family of germs of tangles whose tangencies with a wall are finitely many events is replaced by
a family with the same ends, moving where the given one does, whose events happen at pairwise
distinct times.  The proof is an induction on the number of events minus the number of their
times: while two events have the same time, the time of one of them is shifted to a time that no
event has.

## Main results

* `Skein.KRel.exists_family_distinct_tangencyEvents_of_shift`: the induction, from the statement
  that the time of one event can be shifted by every small amount.
* `Skein.KRel.exists_family_distinct_tangencyEvents`: the events of a family of germs of tangles
  are brought to pairwise distinct times.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **Distinct times, from the shift of one event.**  Suppose that for every family of germs of
tangles whose tangencies with the wall (chart `e`) are the finitely many events of a list `T`,
and every event `p₀` of `T`, the time of `p₀` can be shifted by every small `ε`: there is a
family with the same ends, moving where the given one does, whose tangencies are the events of
`T` other than `p₀`, unchanged, and one event at the time `p₀.1 + ε` at the place of `p₀`.  Then
every such family is replaced by one with the same ends, moving where the given one does, whose
tangencies are finitely many events at pairwise distinct times.

Induction on the number of events minus the number of their times.  If two events `p₀ ≠ p₁`
have the same time, the time of `p₀` is shifted to a time `p₀.1 + ε` that no event has: the
number of events is unchanged and the number of times grows by one, since the old time of `p₀`
is still the time of `p₁`. -/
theorem exists_family_distinct_tangencyEvents_of_shift
    (hshift : ∀ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X K L → ∀ T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ),
      (∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        IsTangentAt e K L u k s → ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) →
      ∀ p₀ ∈ T, ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
        ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
          IsTangleGermFamily I X K' L' ∧ K' 0 = K 0 ∧ L' 0 = L 0 ∧ K' 1 = K 1 ∧ L' 1 = L 1 ∧
          (∀ D : Set S, IsLocalTangleFamilyOn D K L → IsLocalTangleFamilyOn D K' L') ∧
          (∀ p ∈ T.erase p₀, IsTangencyEvent e K' L' p.1 p.2.1 p.2.2) ∧
          IsTangencyEvent e K' L' (p₀.1 + ε) p₀.2.1 p₀.2.2 ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
            IsTangentAt e K' L' u k s →
            (∃ p ∈ T.erase p₀, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) ∨
              (u = p₀.1 + ε ∧ SameParam p₀.2.1 k p₀.2.2 s))
    (hG : IsTangleGermFamily I X K L) {T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)}
    (hT : ∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1)
    (hcomplete : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) :
    ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ)
      (T' : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)),
      IsTangleGermFamily I X K' L' ∧ K' 0 = K 0 ∧ L' 0 = L 0 ∧ K' 1 = K 1 ∧ L' 1 = L 1 ∧
      (∀ D : Set S, IsLocalTangleFamilyOn D K L → IsLocalTangleFamilyOn D K' L') ∧
      (∀ p ∈ T', IsTangencyEvent e K' L' p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        IsTangentAt e K' L' u k s → ∃ p ∈ T', p.1 = u ∧ SameParam p.2.1 k p.2.2 s) ∧
      ∀ p ∈ T', ∀ p' ∈ T', p.1 = p'.1 → p = p' := by
  obtain ⟨N, hN⟩ : ∃ N, T.card - (T.image Prod.fst).card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing K L T with
  | _ N ih =>
  by_cases hinj : ∀ p ∈ T, ∀ p' ∈ T, p.1 = p'.1 → p = p'
  · exact ⟨K, L, T, hG, rfl, rfl, rfl, rfl, fun D h => h, hT, hcomplete, hinj⟩
  · push Not at hinj
    obtain ⟨p₀, hp₀, p₁, hp₁, htime, hne⟩ := hinj
    obtain ⟨ε₀, hε₀, hε⟩ := hshift K L hG T hT hcomplete p₀ hp₀
    -- a shift to a time that no event has
    obtain ⟨ε, hεmem, hεnot⟩ := (Set.Ioo_infinite hε₀).exists_notMem_finset
      ((T.image Prod.fst).image fun t => t - p₀.1)
    have hnew : p₀.1 + ε ∉ T.image Prod.fst := fun h =>
      hεnot (Finset.mem_image.mpr ⟨p₀.1 + ε, h, by ring⟩)
    obtain ⟨K', L', hG', hK0, hL0, hK1, hL1, hloc, hev, hev₀, hcomp⟩ :=
      hε ε (abs_lt.mpr ⟨by linarith [hεmem.1], hεmem.2⟩)
    -- the new list of events
    have hqT : (p₀.1 + ε, p₀.2) ∉ T.erase p₀ := fun h =>
      hnew (Finset.mem_image.mpr ⟨_, Finset.mem_of_mem_erase h, rfl⟩)
    have hT'ev : ∀ p ∈ insert (p₀.1 + ε, p₀.2) (T.erase p₀),
        IsTangencyEvent e K' L' p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hev₀, (hT p₀ hp₀).2⟩
      · exact ⟨hev p hp, (hT p (Finset.mem_of_mem_erase hp)).2⟩
    have hT'comp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        IsTangentAt e K' L' u k s →
        ∃ p ∈ insert (p₀.1 + ε, p₀.2) (T.erase p₀), p.1 = u ∧ SameParam p.2.1 k p.2.2 s := by
      intro u hu k s hs ht
      rcases hcomp u hu k s hs ht with ⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p, Finset.mem_insert_of_mem hp, h1, h2⟩
      · exact ⟨_, Finset.mem_insert_self _ _, h1.symm, h2⟩
    -- the number of events is unchanged, the number of times grows by one
    have hcard : (insert (p₀.1 + ε, p₀.2) (T.erase p₀)).card = T.card := by
      rw [Finset.card_insert_of_notMem hqT, Finset.card_erase_of_mem hp₀]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p₀, hp₀⟩)
    have himage : (T.erase p₀).image Prod.fst = T.image Prod.fst := by
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, Finset.mem_of_mem_erase hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        by_cases hpp : p = p₀
        · exact ⟨p₁, Finset.mem_erase.mpr ⟨fun h => hne h.symm, hp₁⟩, by rw [hpp, htime]⟩
        · exact ⟨p, Finset.mem_erase.mpr ⟨hpp, hp⟩, rfl⟩
    have hcard2 : ((insert (p₀.1 + ε, p₀.2) (T.erase p₀)).image Prod.fst).card
        = (T.image Prod.fst).card + 1 := by
      rw [Finset.image_insert, himage, Finset.card_insert_of_notMem hnew]
    have hlt : (T.image Prod.fst).card < T.card := by
      refine lt_of_le_of_ne Finset.card_image_le fun h => hne ?_
      exact Finset.card_image_iff.mp h hp₀ hp₁ htime
    obtain ⟨K'', L'', T'', hG'', h0, h1, h2, h3, hloc', hev', hcomp', hinj'⟩ :=
      ih _ (by omega) hG' hT'ev hT'comp rfl
    exact ⟨K'', L'', T'', hG'', h0.trans hK0, h1.trans hL0, h2.trans hK1, h3.trans hL1,
      fun D h => hloc' D (hloc D h), hev', hcomp', hinj'⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Distinct times.**  A family whose tangencies with the wall are finitely many events is
replaced by one with the same ends, moving where the given one does, whose events happen at
pairwise distinct times: while two events have the same time, the time of one of them is shifted
(`Skein.KRel.exists_family_shift_tangencyEvent`) to a time that no event has. -/
theorem exists_family_distinct_tangencyEvents [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L) {T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)}
    (hT : ∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1)
    (hcomplete : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) :
    ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ)
      (T' : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)),
      IsTangleGermFamily I X K' L' ∧ K' 0 = K 0 ∧ L' 0 = L 0 ∧ K' 1 = K 1 ∧ L' 1 = L 1 ∧
      (∀ D : Set S, IsLocalTangleFamilyOn D K L → IsLocalTangleFamilyOn D K' L') ∧
      (∀ p ∈ T', IsTangencyEvent e K' L' p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        IsTangentAt e K' L' u k s → ∃ p ∈ T', p.1 = u ∧ SameParam p.2.1 k p.2.2 s) ∧
      ∀ p ∈ T', ∀ p' ∈ T', p.1 = p'.1 → p = p' :=
  exists_family_distinct_tangencyEvents_of_shift
    (fun _ _ hG _ hT hc _ hp₀ => exists_family_shift_tangencyEvent hψ hG hT hc hp₀) hG hT
    hcomplete

end Skein.KRel
