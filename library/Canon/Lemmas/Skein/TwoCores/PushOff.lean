/-
Pushing curves off a tubed circle.
-/
import Canon.Lemmas.Skein.TwoCores.Isotopy

/-!
# Pushing curves off a tubed circle

A tubed circle `c` of a Hausdorff three-manifold `M` (`Skein.IsTubedCircle`) has tubes inside
every neighbourhood, and a tube carries pushes (`Skein.IsLatticeCover.exists_tubePush`):
diffeotopies supported in the tube whose end carries the parallel circle with normal
coordinates `w` onto `c`.  Countably many smooth curves miss the parallel circles of almost all
`w` (`Skein.exists_normal_forall_notMem`), so a small push, supported in a given neighbourhood of
`c`, carries them off `c`.

## Main results

* `Skein.IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem`: the push.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- **Pushing curves off a tubed circle.**  Let `c` be a tubed circle of a Hausdorff
three-manifold `M` and `V` an open set which contains `c`.  For countably many smooth curves of
`M` there is a diffeotopy of `M`, the identity outside `V`, whose end carries every point of the
curves off `c`. -/
theorem IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem (hE : Module.finrank ℝ E = 3)
    {c : Set M} (hc : IsTubedCircle I c) {V : Set M} (hV : IsOpen V) (hcV : c ⊆ V) {ι : Type*}
    [Countable ι] {γ : ι → ℝ → M} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧ (∀ u, ∀ x ∉ V, Φ u x = x) ∧
      ∀ i t, Φ 1 (γ i t) ∉ c := by
  obtain ⟨π, hπ, hπc, hπV⟩ := hc V hV hcV
  obtain ⟨ε, hε, Φ, hΦ⟩ := hπ.exists_tubePush hE one_pos
  obtain ⟨w, hw, hwγ⟩ := exists_normal_forall_notMem hπ.2.2.2 (hπ.isLocalDiffeomorphAt hE) hγ hε
  obtain ⟨h1, h2, h3, -⟩ := hΦ w hw
  refine ⟨Φ w, h1, fun u x hx => h2 u x fun hx' => hx (hπV (image_subset_range _ _ hx')),
    fun i t hit => hwγ i t ?_⟩
  rw [← hπc] at hit
  exact (h3 _).1 hit

end Skein
