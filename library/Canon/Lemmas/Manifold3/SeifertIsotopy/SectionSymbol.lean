/-
The symbol of a fibration from one section with known indices.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique

/-!
# The symbol read from a section

When every exceptional fibre has multiplicity two and one section has index one at each of them for
the reversed orientation, the normalised symbol has a pair `(2, 1)` for each, and `b` is the sum of
the indices of that section at the regular fibres.

## Main results

* `Manifold3.SeifertFibration.HasInvariants.pairs_eq_replicate`
* `Manifold3.SeifertFibration.HasInvariants.eq_of_section`
-/

open Set
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol}

/-- **Pairs when all multiplicities are two.** A normalised symbol of a fibration whose
exceptional fibres all have multiplicity two has one pair `(2, 1)` for each. -/
theorem HasInvariants.pairs_eq_replicate (h : S.HasInvariants o I) (hI : I.IsNormalised)
    (hexc : ∀ b ∉ S.regularPart, ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
      S.IsTubeChart p 2 φ j ∧ j 0 = b) :
    I.pairs = Multiset.replicate S.regularPartᶜ.ncard (2, 1) := by
  obtain ⟨-, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := h
  have hpair : ∀ i : Fin r, ((V i.succ).α, β i.succ) = (2, 1) := fun i => by
    obtain ⟨p, φ, j, hj, hj0⟩ := hexc _ fun hr => hV.mem_regularPart_iff.1 hr i rfl
    obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
    have hα : (V i.succ).α = 2 := hk.multiplicity_eq hj (hk0.trans hj0.symm)
    obtain ⟨h1, h2, -⟩ : 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ) ∧ _ :=
      hI _ (hpairs ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    rw [hα] at h2
    exact Prod.ext hα (show β i.succ = 1 by omega)
  have hcompl : S.regularPartᶜ = range fun i : Fin r => S.fibreMk (V i.succ).centre := by
    ext b
    simp [hV.mem_regularPart_iff, eq_comm]
  have hinj : Function.Injective fun i : Fin r => S.fibreMk (V i.succ).centre :=
    hV.injective_centre.comp (Fin.succ_injective r)
  rw [hpairs, hcompl, ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin, Multiset.map_congr rfl fun i _ => hpair i, Multiset.map_const']
  simp

/-- **The symbol from a section.** With all multiplicities two and index one at every exceptional
fibre, for the reversed orientation, a section gives `b` and the pairs of the normalised symbol. -/
theorem HasInvariants.eq_of_section [T2Space M] [CompactSpace M]
    (h : S.HasInvariants o I) (hI : I.IsNormalised) {F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn univ F s)
    (hexc : ∀ b ∉ S.regularPart, S.HasIndex (-o) s b 1 ∧
      ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
        S.IsTubeChart p 2 φ j ∧ j 0 = b) :
    I.b = ∑ᶠ b ∈ S.regularPart, S.sectionIndex (-o) s b ∧
      I.pairs = Multiset.replicate S.regularPartᶜ.ncard (2, 1) := by
  have hrep := h.pairs_eq_replicate hI fun b hb => (hexc b hb).2
  obtain ⟨-, r, V, σ, β, hV, hpos, hσ, hβ, hb, hpairs⟩ := h
  obtain ⟨s₁, hs₁, hidx'⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  have hidx : ∀ i, S.HasIndex (-o) s₁ (S.fibreMk (V i).centre) (β i) := fun i =>
    neg_neg (β i) ▸ (hidx' i).neg
  refine ⟨?_, hrep⟩
  rw [hb, ← hV.finsum_sectionIndex hs₁ (hidx 0)]
  refine finsum_sectionIndex_eq hs₁ hs fun b hb' => ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, S.fibreMk (V i.succ).centre = b := by
    simpa [hV.mem_regularPart_iff, eq_comm] using hb'
  rw [(hidx i.succ).sectionIndex_eq, (hexc _ hb').1.sectionIndex_eq]
  exact congrArg Prod.snd (Multiset.eq_of_mem_replicate
    (hrep ▸ hpairs ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩ :
      ((V i.succ).α, β i.succ) ∈ Multiset.replicate S.regularPartᶜ.ncard ((2 : ℕ), (1 : ℤ))))

end Manifold3.SeifertFibration
