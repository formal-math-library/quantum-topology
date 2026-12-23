/-
Germs put together, and transversality as a sum of two velocities.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Transparency.HitSet

/-!
# Auxiliary forms of the hypotheses of transparency

Threaded bands, spectator bands and a moving band with disjoint cores form one germ of bands.
Transversality of a moving curve and a fixed one can be read as: every tangent vector is a sum of
two velocities.

## Main results

* `Skein.IsBandGerm.append`: germs with disjoint cores form a germ.
* `Skein.Transparency.exists_add_eq_of_sup_range_eq_top`: transversality as a sum.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two germs of bands whose cores do not meet form together a germ of bands. -/
theorem IsBandGerm.append {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandGerm I b) (hb' : IsBandGerm I b')
    (hd : ∀ i j s s', b i (s, 0) ≠ b' j (s', 0)) : IsBandGerm I (Fin.append b b') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hb'
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h1 i
    | right j => rw [Fin.append_right]; exact h1' j
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h2 i
    | right j => rw [Fin.append_right]; exact h2' j
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h3 i
    | right j => rw [Fin.append_right]; exact h3' j
  · intro s s' he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at he
        obtain ⟨rfl, h⟩ := h4 i j s s' he
        exact ⟨rfl, h⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right] at he
        exact absurd he (hd i j s s')
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left] at he
        exact absurd he.symm (hd j i s' s)
      | right j =>
        rw [Fin.append_right, Fin.append_right] at he
        obtain ⟨rfl, h⟩ := h4' i j s s' he
        exact ⟨rfl, h⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h5 i
    | right j => rw [Fin.append_right]; exact h5' j

namespace Transparency

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] in
/-- If the images of two linear maps span a space, every vector is a sum of two of their
values. -/
theorem exists_add_eq_of_sup_range_eq_top (A : ℝ × ℝ →L[ℝ] E) (B : ℝ →L[ℝ] E)
    (h : LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap = ⊤) (v : E) :
    ∃ (a : ℝ × ℝ) (c : ℝ), A a + B c = v := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, hv⟩ :=
    Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : v ∈ _)
  exact ⟨a, c, hv⟩

end Transparency

end Skein
