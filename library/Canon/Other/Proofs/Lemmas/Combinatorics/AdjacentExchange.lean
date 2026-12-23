import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Reordering by exchanges of neighbours

Finitely many points are labelled by classes and have levels that differ within each class. Two
choices of levels are joined by exchanges of two neighbouring levels of one class, each of which
puts two points into the order of the target and never undoes the order of the start elsewhere.

## Main results

* `Canon.rel_of_forall_exchange`
-/

namespace Canon

open Set

variable {E K L : Type*} [Finite E] [LinearOrder L]

/-- A transitive relation between levels holds between any two choices, distinct within each
class, as soon as it holds between two choices of one order and across each exchange of
neighbours `p`, `q` that are in the opposite order at the target and in the same one at the
start. -/
theorem rel_of_forall_exchange [DecidableEq E] (c : E → K) {r : (E → L) → (E → L) → Prop}
    (htrans : ∀ {u v w}, r u v → r v w → r u w) {u₀ v : E → L}
    (hu₀ : Function.Injective fun p => (c p, u₀ p)) (hv : Function.Injective fun p => (c p, v p))
    (hsame : ∀ u, (Function.Injective fun p => (c p, u p)) →
      (∀ p q, c p = c q → (u p < u q ↔ v p < v q)) → r u v)
    (hswap : ∀ u, (Function.Injective fun p => (c p, u p)) → ∀ p q, c p = c q → u p < u q →
      (∀ e, c e = c p → ¬(u p < u e ∧ u e < u q)) → v q < v p → u₀ p < u₀ q →
        r u (u ∘ Equiv.swap p q)) :
    r u₀ v := by
  let inv : (E → L) → Set (E × E) := fun u =>
    {a | c a.1 = c a.2 ∧ u a.1 < u a.2 ∧ v a.2 < v a.1}
  suffices H : ∀ n u, (inv u).ncard = n → (Function.Injective fun p => (c p, u p)) →
      inv u ⊆ inv u₀ → r u v from H _ u₀ rfl hu₀ subset_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn hu hsub
  have hne : ∀ {w : E → L}, (Function.Injective fun p => (c p, w p)) → ∀ {a b}, c a = c b →
      a ≠ b → w a ≠ w b := fun hw a b hc hab h => hab (hw (Prod.ext hc h))
  rcases (inv u).eq_empty_or_nonempty with he | hinv
  · refine hsame u hu fun p q hc => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      have hpq : p ≠ q := fun e => (e ▸ h).false
      exact eq_empty_iff_forall_notMem.1 he (p, q)
        ⟨hc, h, lt_of_le_of_ne (not_lt.1 h') (hne hv hc hpq).symm⟩
    · by_contra h'
      have hpq : p ≠ q := fun e => (e ▸ h).false
      exact eq_empty_iff_forall_notMem.1 he (q, p)
        ⟨hc.symm, lt_of_le_of_ne (not_lt.1 h') (hne hu hc hpq).symm, h⟩
  -- an inversion with as few points as possible between its levels has none
  let gap : E × E → Set E := fun a => {e | c e = c a.1 ∧ u a.1 < u e ∧ u e < u a.2}
  obtain ⟨⟨p, q⟩, hpq, hmin⟩ :=
    Set.exists_min_image (inv u) (fun a => (gap a).ncard) (toFinite _) hinv
  obtain ⟨hc, hlt, hv'⟩ := hpq
  dsimp only at hc hlt hv'
  have hgap : ∀ e, c e = c p → ¬(u p < u e ∧ u e < u q) := by
    rintro e hce ⟨h1, h2⟩
    have hep : e ≠ p := fun e' => (e' ▸ h1).false
    rcases lt_or_gt_of_ne (hne hv hce hep) with h | h
    · refine absurd (hmin (p, e) ⟨hce.symm, h1, h⟩) (not_le.2 ?_)
      exact ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans h2⟩,
        fun hs => (hs (show e ∈ gap (p, q) from ⟨hce, h1, h2⟩)).2.2.false⟩ (toFinite _)
    · refine absurd (hmin (e, q) ⟨hce.trans hc, h2, hv'.trans h⟩) (not_le.2 ?_)
      exact ncard_lt_ncard ⟨fun z hz => ⟨hz.1.trans hce, h1.trans hz.2.1, hz.2.2⟩,
        fun hs => (hs (show e ∈ gap (p, q) from ⟨hce, h1, h2⟩)).2.1.false⟩ (toFinite _)
  have hσ : ∀ e, c (Equiv.swap p q e) = c e := fun e => by
    rcases eq_or_ne e p with rfl | h1
    · rw [Equiv.swap_apply_left, hc]
    rcases eq_or_ne e q with rfl | h2
    · rw [Equiv.swap_apply_right, hc]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hu' : Function.Injective fun e => (c e, (u ∘ Equiv.swap p q) e) := fun a b h =>
    (Equiv.swap p q).injective (hu (by simpa [hσ] using h))
  have hle : inv (u ∘ Equiv.swap p q) ⊆ inv u \ {(p, q)} := by
    rintro ⟨a, b⟩ ⟨hab, h, hg⟩
    simp only [Function.comp] at h
    dsimp only at hab hg
    -- a third point of the class lies above both or below both
    have hside : ∀ e, c e = c p → e ≠ p → e ≠ q →
        (u e < u q → u e < u p) ∧ (u p < u e → u q < u e) := fun e he h1 h2 =>
      ⟨fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap e he ⟨h', h⟩) (hne hu he h1),
        fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap e he ⟨h, h'⟩)
          (hne hu (he.trans hc) h2).symm⟩
    refine ⟨⟨hab, ?_, hg⟩, fun e => ?_⟩
    · show u a < u b
      rcases eq_or_ne p a with rfl | ha₁
      · rcases eq_or_ne q b with rfl | hb₂
        · exact hlt
        rcases eq_or_ne p b with rfl | hb₁
        · exact absurd hg (lt_irrefl _)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb₁.symm hb₂.symm] at h
        exact hlt.trans h
      rcases eq_or_ne q a with rfl | ha₂
      · rcases eq_or_ne p b with rfl | hb₁
        · exact absurd hg hv'.asymm
        rcases eq_or_ne q b with rfl | hb₂
        · exact absurd hg (lt_irrefl _)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb₁.symm hb₂.symm] at h
        exact (hside b (hab.symm.trans hc.symm) hb₁.symm hb₂.symm).2 h
      rw [Equiv.swap_apply_of_ne_of_ne ha₁.symm ha₂.symm] at h
      rcases eq_or_ne p b with rfl | hb₁
      · rw [Equiv.swap_apply_left] at h
        exact (hside a hab ha₁.symm ha₂.symm).1 h
      rcases eq_or_ne q b with rfl | hb₂
      · rw [Equiv.swap_apply_right] at h
        exact h.trans hlt
      rwa [Equiv.swap_apply_of_ne_of_ne hb₁.symm hb₂.symm] at h
    · obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := Prod.ext_iff.1 e
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
      exact h.asymm hlt
  have hlt' : (inv (u ∘ Equiv.swap p q)).ncard < n := by
    rw [← hn]
    exact (ncard_le_ncard hle (toFinite _)).trans_lt
      (ncard_sdiff_singleton_lt_of_mem ⟨hc, hlt, hv'⟩ (toFinite _))
  exact htrans (hswap u hu p q hc hlt hgap hv' (hsub (show (p, q) ∈ inv u from ⟨hc, hlt, hv'⟩)).2.1)
    (ih _ hlt' _ rfl hu' ((hle.trans sdiff_subset).trans hsub))

end Canon
