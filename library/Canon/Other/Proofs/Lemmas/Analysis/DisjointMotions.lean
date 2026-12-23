import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Embedding families with disjoint supports put together

Finitely many embedding families, each fixed outside one of pairwise disjoint closed sets, add up
to one embedding family which acts on each of the sets as the family of that set.

## Main results

* `Canon.IsEmbeddingFamily.add_disjoint`
* `Canon.IsEmbeddingFamily.add_disjoint_apply`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.IsEmbeddingFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
  {g : ι → ℝ → V → V} {C : ι → Set V}

omit [NormedSpace ℝ V] in
/-- Away from the other sets the sum acts as one of its families. -/
lemma add_disjoint_apply (hfix : ∀ i s, ∀ z ∉ C i, g i s z = z) {i : ι} {z : V}
    (h : ∀ j, j ≠ i → z ∉ C j) (s : ℝ) : z + ∑ j, (g j s z - z) = g i s z := by
  classical
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hfix j s z (h j hj), sub_self]) (by simp),
    add_sub_cancel]

omit [NormedSpace ℝ V] in
/-- Away from all the sets the sum fixes every point. -/
lemma add_disjoint_fix (hfix : ∀ i s, ∀ z ∉ C i, g i s z = z) {z : V} (h : ∀ j, z ∉ C j)
    (s : ℝ) : z + ∑ j, (g j s z - z) = z := by
  rw [Finset.sum_eq_zero fun j _ => by rw [hfix j s z (h j), sub_self], add_zero]

/-- **Families with disjoint supports add up to an embedding family.** -/
theorem add_disjoint (hg : ∀ i, IsEmbeddingFamily (g i)) (hC : ∀ i, IsClosed (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hfix : ∀ i s, ∀ z ∉ C i, g i s z = z) :
    IsEmbeddingFamily fun s z => z + ∑ j, (g j s z - z) := by
  have hother : ∀ {i z}, z ∈ C i → ∀ j, j ≠ i → z ∉ C j := fun hz j hj h =>
    disjoint_left.1 (hd hj) h hz
  have hin : ∀ {i z} s, z ∈ C i →
      z + ∑ j, (g j s z - z) = g i s z ∧ g i s z ∈ C i := fun {i z} s hz =>
    ⟨add_disjoint_apply hfix (hother hz) s, (hg i).mem_of_mem (hfix i) hz⟩
  refine ⟨contDiff_snd.add (ContDiff.sum fun j _ => (hg j).smooth.sub contDiff_snd),
    fun s z w h => ?_, fun s z => ?_, funext fun z => ?_⟩
  · by_cases hz : ∃ i, z ∈ C i
    · obtain ⟨i, hz⟩ := hz
      rw [(hin s hz).1] at h
      have hw : w ∈ C i := by
        by_contra hw
        by_cases hw' : ∃ j, w ∈ C j
        · obtain ⟨j, hj⟩ := hw'
          rw [(hin s hj).1] at h
          exact hother (hin s hj).2 i (fun e => hw (e ▸ hj)) (h ▸ (hin s hz).2)
        · rw [add_disjoint_fix hfix (not_exists.1 hw') s] at h
          exact hw (h ▸ (hin s hz).2)
      rw [(hin s hw).1] at h
      exact (hg i).injective s h
    · rw [add_disjoint_fix hfix (not_exists.1 hz) s] at h
      by_cases hw : ∃ j, w ∈ C j
      · obtain ⟨j, hj⟩ := hw
        rw [(hin s hj).1] at h
        exact absurd ⟨j, h ▸ (hin s hj).2⟩ hz
      · rwa [add_disjoint_fix hfix (not_exists.1 hw) s] at h
  · by_cases hz : ∃ i, z ∈ C i
    · obtain ⟨i, hz⟩ := hz
      have e : (fun w => w + ∑ j, (g j s w - w)) =ᶠ[𝓝 z] g i s := by
        filter_upwards [eventually_all.2 fun j => eventually_all.2 fun (hj : j ≠ i) =>
          (hC j).isOpen_compl.mem_nhds (hother hz j hj)] with w hw
        exact add_disjoint_apply hfix (fun j hj => hw j hj) s
      rw [e.fderiv_eq]
      exact (hg i).injective_fderiv s z
    · have e : (fun w => w + ∑ j, (g j s w - w)) =ᶠ[𝓝 z] id := by
        filter_upwards [eventually_all.2 fun j =>
          (hC j).isOpen_compl.mem_nhds fun h => hz ⟨j, h⟩] with w hw
        exact add_disjoint_fix hfix hw s
      rw [e.fderiv_eq, fderiv_id]
      exact injective_id
  · simp [(hg _).zero]

end Canon.IsEmbeddingFamily
