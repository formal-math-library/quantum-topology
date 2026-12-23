/-
Pulling families of bands back through an embedding of a compact part of a manifold in a normed
space.
-/
import Canon.Lemmas.Skein.StripExtension
import Canon.Lemmas.Skein.BandPatching
import Canon.Lemmas.Skein.BandGerm

/-!
# Families of bands through an embedding in a normed space

Let `j : M → V` be a smooth map of a manifold to a normed space which, on an open set `U`, is
injective with injective differential, and which near every point of a compact set `K ⊆ U` of
interior points has a smooth left inverse.  A family of bands of `V` which lies in `j '' K` is
then the image of a family of bands of `M` (`Skein.exists_isBandFamily_comp_eq`).  The bands of
`V` are only controlled on the closed strip `ℝ × [-1, 1]`; beyond the strip the bands of `M`
come from `Skein.exists_contMDiff_periodic_eqOn_strip`.

This carries the constructions of families of bands in normed spaces over to manifolds.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bands pulled back through an embedding.**  Let `j : M → V` be smooth, injective on the
compact set `K` of interior points of `M`, with injective differential at the points of `K`, and
with a smooth left inverse near every point of `K`.  Then every family of bands of the normed
space `V` which lies in `j '' K` is the image under `j` of a family of bands of `M` lying in
`K`. -/
theorem exists_isBandFamily_comp_eq {j : M → V} (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) {K : Set M}
    (hK : IsCompact K) (hKint : ∀ x ∈ K, I.IsInteriorPoint x) (hinj : InjOn j K)
    (hπ : ∀ x ∈ K, ∃ (W : Set V) (π : V → M), IsOpen W ∧ j x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, V) I ∞ π W ∧ ∀ᶠ y in 𝓝 x, π (j y) = y)
    {n : ℕ} {B : Fin n → ℝ × ℝ → V} (hB : IsBandFamily 𝓘(ℝ, V) B) (hBK : bandSet B ⊆ j '' K) :
    ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧
      (∀ i s t, |t| ≤ 1 → j (b i (s, t)) = B i (s, t)) ∧ ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ K := by
  obtain ⟨hBsm, hBper, hBder, hBinj⟩ := isBandFamily_iff_fderiv.1 hB
  -- the points of `K` over the strip
  have hex : ∀ (i : Fin n) (q : ℝ × ℝ), ∃ y : M, |q.2| ≤ 1 → y ∈ K ∧ j y = B i q := by
    intro i q
    by_cases hq : |q.2| ≤ 1
    · obtain ⟨y, hy, hyq⟩ := hBK ⟨i, q.1, q.2, hq, rfl⟩
      exact ⟨y, fun _ => ⟨hy, hyq⟩⟩
    · obtain ⟨y, -, -⟩ := hBK ⟨i, q.1, 0, by simp, rfl⟩
      exact ⟨y, fun h => absurd h hq⟩
  choose F hF using hex
  have hFK : ∀ i s t, |t| ≤ 1 → F i (s, t) ∈ K := fun i s t ht => (hF i (s, t) ht).1
  have hFj : ∀ i s t, |t| ≤ 1 → j (F i (s, t)) = B i (s, t) := fun i s t ht => (hF i (s, t) ht).2
  -- the extension of each band
  have hext : ∀ i, ∃ β : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧
      (∀ s t, β (s + 1, t) = β (s, t)) ∧ ∀ s t, |t| ≤ 1 → β (s, t) = F i (s, t) := by
    intro i
    refine exists_contMDiff_periodic_eqOn_strip (F i) (fun s t ht => ?_)
      (fun s t ht => hKint _ (hFK i s t ht)) (fun s t ht => ?_)
    · refine hinj (hFK i _ _ ht) (hFK i _ _ ht) ?_
      rw [hFj i _ _ ht, hFj i _ _ ht, hBper i s t]
    · obtain ⟨W, π, hW, hjW, hπW, hleft⟩ := hπ _ (hFK i s t ht)
      obtain ⟨N, hN, hNopen, hyN⟩ := eventually_nhds_iff.1 hleft
      -- a neighbourhood in `V` whose points of `j '' K` come from `N`
      have hcomp : IsCompact (j '' (K \ N)) :=
        (hK.diff hNopen).image hj.continuous
      have hnot : j (F i (s, t)) ∉ j '' (K \ N) := by
        rintro ⟨y, ⟨hyK, hyN'⟩, hy⟩
        exact hyN' (hinj hyK (hFK i s t ht) hy ▸ hyN)
      have hBcont : Continuous (B i) := (hBsm i).continuous
      have hO₁ : B i ⁻¹' W ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
        hBcont.continuousAt.preimage_mem_nhds (hW.mem_nhds (by rwa [← hFj i s t ht]))
      have hO₂ : B i ⁻¹' (j '' (K \ N))ᶜ ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
        hBcont.continuousAt.preimage_mem_nhds
          (hcomp.isClosed.isOpen_compl.mem_nhds (by rwa [← hFj i s t ht]))
      refine ⟨B i ⁻¹' W ∩ B i ⁻¹' (j '' (K \ N))ᶜ, inter_mem hO₁ hO₂, fun q => π (B i q),
        ?_, fun q hq hq1 => ?_⟩
      · exact hπW.comp ((hBsm i).contMDiff.contMDiffOn.mono inter_subset_left)
          fun q hq => hq.1
      · have hqK : F i q ∈ K := hFK i q.1 q.2 hq1
        have hqj : j (F i q) = B i q := hFj i q.1 q.2 hq1
        have hqN : F i q ∈ N := by
          by_contra hcon
          exact hq.2 ⟨F i q, ⟨hqK, hcon⟩, hqj⟩
        show F i q = π (B i q)
        rw [← hqj, hN _ hqN]
  choose β hβsm hβper hβF using hext
  have hβK : ∀ i s t, |t| ≤ 1 → β i (s, t) ∈ K := fun i s t ht => by
    rw [hβF i s t ht]
    exact hFK i s t ht
  have hβj : ∀ i s t, |t| ≤ 1 → j (β i (s, t)) = B i (s, t) := fun i s t ht => by
    rw [hβF i s t ht]
    exact hFj i s t ht
  refine ⟨β, ⟨hβsm, hβper, fun i s t ht => ?_, fun i i' s t s' t' ht ht' h => ?_,
    fun i s t ht => hKint _ (hβK i s t ht)⟩, hβj, hβK⟩
  · -- the differential of `j ∘ β i` on the strip is that of `B i`
    have hcomp : ContDiff ℝ ∞ fun q => j (β i q) := (hj.comp (hβsm i)).contDiff
    have hfd : fderiv ℝ (fun q => j (β i q)) (s, t) = fderiv ℝ (B i) (s, t) :=
      fderiv_eq_of_eqOn_strip univ_mem ht
        ((hcomp.differentiable (by simp)).differentiableAt)
        (((hBsm i).differentiable (by simp)).differentiableAt)
        fun s' _ t' ht' => hβj i s' t' ht'
    have h1 : MDifferentiableAt I 𝓘(ℝ, V) j (β i (s, t)) := hj.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t) :=
      (hβsm i).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (fun q => j (β i q)) (s, t) =
        (mfderiv I 𝓘(ℝ, V) j (β i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t)) :=
      mfderiv_comp (s, t) h1 h2
    have h4 : Function.Injective
        ((mfderiv I 𝓘(ℝ, V) j (β i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t))) := by
      rw [← h3, mfderiv_eq_fderiv, hfd]
      exact hBder i s t ht
    exact Function.Injective.of_comp h4
  · refine hBinj i i' s t s' t' ht ht' ?_
    rw [← hβj i s t ht, ← hβj i' s' t' ht', h]

end Skein
