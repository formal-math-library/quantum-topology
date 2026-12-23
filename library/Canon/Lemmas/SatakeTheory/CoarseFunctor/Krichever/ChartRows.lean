import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.StableIdeal

/-!
# Resolutions of the identity on a chart of a curve

Let a bundle with connection be given on an affine chart of a curve and let products of dual
sections and sections on the chart without one point sum up to the identity.  A coordinate at the
point removes their poles, so products over the whole chart sum up to a power of the coordinate, and
then others to the identity.

## Main results

* `SatakeTheory.CoarseFunctor.one_mem_products_of_chart`: resolutions of the identity on a chart.
-/

open Matrix

namespace SatakeTheory.CoarseFunctor

variable {S B K n : Type*} [CommRing S] [Algebra ℚ S] [CommRing B] [CommRing K] [Algebra B K]
  [Algebra S K] [DecidableEq n]

/-- **Resolutions of the identity on a chart**: `V'` and `W'` are the sections and dual sections
over `B`, with products that sum up to the identity, and `V` and `W` those over `S`, kept by the
connection `D`.  A power of the coordinate `g` carries `V'` and `W'` to `V` and `W`. -/
theorem one_mem_products_of_chart {d : Derivation ℤ S S} {D : Derivation ℤ K K}
    (hD : ∀ s, D (algebraMap S K s) = algebraMap S K (d s)) {V' W' : Submodule B (n → K)}
    (h : (1 : Matrix n n K) ∈ products W' V') {V W : Submodule S (n → K)} (hV : ∀ v ∈ V, D ∘ v ∈ V)
    (hW : ∀ w ∈ W, D ∘ w ∈ W) {g : S} (hg : IsUnit (d g)) (hV' : ∀ v ∈ V', ∃ N : ℕ, g ^ N • v ∈ V)
    (hW' : ∀ w ∈ W', ∃ N : ℕ, g ^ N • w ∈ W) : (1 : Matrix n n K) ∈ products W V := by
  obtain ⟨m, w, v, hw, hv, hwv⟩ := exists_sum_vecMulVec_eq h
  choose M hM using fun a => hW' _ (hw a)
  choose N hN using fun a => hV' _ (hv a)
  have h' : g ^ (∑ a, (M a + N a)) • (1 : Matrix n n K) ∈ products W V := by
    rw [← hwv, Finset.smul_sum]
    refine sum_mem fun a ha => ?_
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := fun a => M a + N a)
      (fun _ _ => Nat.zero_le _) ha)
    rw [hl, pow_add, pow_add, mul_comm, mul_smul, mul_smul, ← vecMulVec_smul, ← smul_vecMulVec]
    exact (products W V).smul_mem _ (Submodule.subset_span ⟨_, hM a, _, hN a, rfl⟩)
  exact one_mem_span_of_derivation (d := d) (D := D) hD hV hW (s := fun _ : Unit => g ^ _)
    (fun _ => h') ⟨_, Ideal.subset_span ⟨(), rfl⟩⟩ hg

end SatakeTheory.CoarseFunctor
