import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Manifold3.SeifertInvariants

/-!
# Uniqueness of normalised Seifert invariants

* `Manifold3.SeifertFibration.HasInvariants.unique`: a fibration has at most one normalised
  symbol.
* `NormalSurfaces.SeifertClass.genus_ne_zero_of_hasInvariants`: a non-orientable base has
  positive genus.
-/

open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- **Normalised Seifert invariants are well defined.** -/
theorem HasInvariants.unique [T2Space M] [CompactSpace M] {I I' : SeifertSymbol}
    (hI : I.IsNormalised) (h : S.HasInvariants o I) (hI' : I'.IsNormalised)
    (h' : S.HasInvariants o I') : I = I' := by
  obtain ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, hb, hpairs⟩ := h
  obtain ⟨hB', r', V', σ', β', hV', hpos', hσ', hβ', hb', hpairs'⟩ := h'
  obtain ⟨he, hg⟩ := Surface.closedType_unique hB hB'
  have hn : ∀ i : Fin r, 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ) := fun i =>
    have h := hI _ (hpairs ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    ⟨h.1, h.2.1⟩
  have hn' : ∀ i : Fin r', 0 < β' i.succ ∧ β' i.succ < ((V' i.succ).α : ℤ) := fun i =>
    have h := hI' _ (hpairs' ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    ⟨h.1, h.2.1⟩
  obtain ⟨h0, hp⟩ := hV.invariants_unique hpos hσ hβ hn hV' hpos' hσ' hβ' hn'
  exact SeifertSymbol.ext (by rw [hb, hb', h0]) he hg (by rw [hpairs, hpairs', hp])

end Manifold3.SeifertFibration

namespace NormalSurfaces.SeifertClass

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The genus of a non-orientable base is positive. -/
theorem genus_ne_zero_of_hasInvariants {o : Manifold.Orientation (𝓡 3) M}
    {S : SeifertFibration M} {I : SeifertSymbol} (h : S.HasInvariants o I)
    (hε : I.orientableBase = false) : I.genus ≠ 0 := by
  have h := h.1
  rw [hε, if_neg (by simp)] at h
  exact h.1.ne'

end NormalSurfaces.SeifertClass
