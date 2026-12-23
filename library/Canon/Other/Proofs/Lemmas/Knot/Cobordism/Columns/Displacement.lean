import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Motions of space-time fixing both ends of the slab

A continuous family of bijections of space-time, from the identity, that fixes both ends of the
slab pointwise keeps the slab. Displacements with small derivative vanishing at both ends give
such families.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

/-- A continuous family of bijections of space-time that starts at the identity and fixes both
ends of the slab pointwise keeps the slab. -/
theorem mem_slab_iff_of_ends_fixed {T : ℝ → SpaceTime → SpaceTime}
    (hT : Continuous fun q : ℝ × SpaceTime => T q.1 q.2) (hinj : ∀ s, Function.Injective (T s))
    (h₀ : ∀ p, T 0 p = p) (hends : ∀ s x, T s (x, 0) = (x, 0) ∧ T s (x, 1) = (x, 1))
    (s : ℝ) (p : SpaceTime) : (T s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := by
  have key : ∀ t : ℝ, (∀ s x, T s (x, t) = (x, t)) → ((T s p).2 < t ↔ p.2 < t) ∧
      (t < (T s p).2 ↔ t < p.2) := fun t ht => by
    set g : ℝ → ℝ := fun r => (T r p).2
    have hg : Continuous g := continuous_snd.comp (hT.comp (continuous_id.prodMk continuous_const))
    have hne : p.2 ≠ t → ∀ r, g r ≠ t := fun hp r hr => hp (by
      rw [hinj r (show T r p = T r ((T r p).1, t) by rw [ht r]; exact Prod.ext rfl hr)])
    rcases eq_or_ne p.2 t with hp | hp
    · have : T s p = p := by
        conv_lhs => rw [show p = (p.1, t) from Prod.ext rfl hp]
        exact (ht s p.1).trans (Prod.ext rfl hp.symm)
      simp [this]
    have hn : t ∉ range g := fun ⟨r, hr⟩ => hne hp r hr
    have hg0 : g 0 = p.2 := congrArg Prod.snd (h₀ p)
    have hrange := (isPreconnected_range hg).ordConnected
    have hs : g s ≠ t := hne hp s
    rcases hp.lt_or_gt with h | h
    · have : g s < t := hs.lt_or_gt.resolve_right fun h' =>
        hn (hrange.out (mem_range_self 0) (mem_range_self s) ⟨hg0 ▸ h.le, h'.le⟩)
      exact ⟨iff_of_true this h, iff_of_false (not_lt.2 this.le) (not_lt.2 h.le)⟩
    · have : t < g s := hs.symm.lt_or_gt.resolve_right fun h' =>
        hn (hrange.out (mem_range_self s) (mem_range_self 0) ⟨h'.le, hg0 ▸ h.le⟩)
      exact ⟨iff_of_false (not_lt.2 this.le) (not_lt.2 h.le), iff_of_true this h⟩
  simp only [mem_Icc, ← not_lt, (key 0 fun r x => (hends r x).1).1,
    (key 1 fun r x => (hends r x).2).2]

end Canon.LinkCobordism
