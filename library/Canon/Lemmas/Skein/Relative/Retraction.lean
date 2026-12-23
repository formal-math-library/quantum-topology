/-
Relative framed links of a region of a normed space read in a manifold over the region.
-/
import Canon.Lemmas.Skein.BandPullback
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport

/-!
# Relative framed links read through a retraction

Let `N` be a region of a normed space and `r` a map of the space to a manifold `M`, smooth
on `N`, with a left inverse `j` on `N` that is differentiable at the values of `r` and with
exactly the frontier of `N` going to the boundary of `M`.  Then `r` carries the relative framed
links of `N` to relative framed links of `M`.

## Main results

* `Skein.IsRelLinkParam.exists_image_retraction`, `Skein.Directed.IsRelLink.image_retraction`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {N : Set V} {r : V → M} {j : M → V} {k : ℕ} {ξ : Fin k → ℝ → V} {L : Set V}

/-- **The bands of a relative framed link of a region, read in a manifold over the region**: the
rectangles composed with the retraction and, on their strips, the annuli too. -/
theorem IsRelLinkParam.exists_image_retraction {n m : ℕ} {b : Fin n → ℝ × ℝ → V}
    {a : Fin m → ℝ × ℝ → V} (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r N)
    (hjr : ∀ v ∈ N, j (r v) = v) (hj : ∀ v ∈ N, MDifferentiableAt I 𝓘(ℝ, V) j (r v))
    (hbd : ∀ v ∈ N, r v ∈ I.boundary M ↔ v ∈ frontier N)
    (h : IsRelLinkParam 𝓘(ℝ, V) N ξ b a) :
    ∃ β : Fin n → ℝ × ℝ → M, IsRelLinkParam I univ (fun i t => r (ξ i t)) β (fun l q => r (a l q)) ∧
      ∀ i s t, |t| ≤ 1 → β i (s, t) = r (b i (s, t)) := by
  obtain ⟨hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩ := h
  have hinj : InjOn r N := fun v hv w hw e => by rw [← hjr v hv, ← hjr w hw, e]
  have hbN' : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ N := fun i s t ht => interior_subset (hbN i s t ht)
  have hrint : ∀ i s t, |t| ≤ 1 → I.IsInteriorPoint (r (b i (s, t))) := fun i s t ht => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hc
    exact ((hbd _ (hbN' i s t ht)).1 hc).2 (hbN i s t ht)
  have hext : ∀ i, ∃ β : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧
      (∀ s t, β (s + 1, t) = β (s, t)) ∧ ∀ s t, |t| ≤ 1 → β (s, t) = r (b i (s, t)) := fun i =>
    exists_contMDiff_periodic_eqOn_strip (fun q => r (b i q))
      (fun s t _ => congrArg r (hb.2.1 i s t)) (hrint i) fun s t ht =>
      ⟨b i ⁻¹' interior N,
        (hb.1 i).continuous.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (hbN i s t ht)),
        fun q => r (b i q),
        hr.comp (hb.1 i).contMDiffOn fun _ hq => interior_subset (s := N) hq,
        fun _ _ _ => rfl⟩
  choose β hβ hβper hβr using hext
  have hβj : ∀ i s t, |t| ≤ 1 → j (β i (s, t)) = b i (s, t) := fun i s t ht => by
    rw [hβr i s t ht, hjr _ (hbN' i s t ht)]
  refine ⟨β, ⟨⟨hβ, hβper, fun i s t ht => ?_,
    fun i i' s t s' t' ht ht' he => hb.2.2.2.1 i i' s t s' t' ht ht'
      ((hβj i s t ht).symm.trans ((congrArg j he).trans (hβj i' s' t' ht'))),
    fun i s t ht => hβr i s t ht ▸ hrint i s t ht⟩,
    fun i s t _ => by simp, fun l => hr.comp (hsm l) fun q hq => (haN l q hq).1,
    fun l q hq => ?_, fun l l' q hq q' hq' he => hemb l l' q hq q' hq'
      (hinj (haN l q hq).1 (haN l' q' hq').1 he),
    fun i l s t ht q hq he => hba i l s t ht q hq
      (hinj (hbN' i s t ht) (haN l q hq).1 ((hβr i s t ht).symm.trans he)),
    fun l q hq => ⟨mem_univ _, ?_⟩, fun l => ?_, fun i => ?_⟩, hβr⟩
  · -- the differential of `j ∘ β i` on the strip is that of `b i`
    have h1 : MDifferentiableAt I 𝓘(ℝ, V) j (β i (s, t)) := by
      rw [hβr i s t ht]
      exact hj _ (hbN' i s t ht)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t) := (hβ i).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun q => j (β i q)) (s, t) :=
      mdifferentiableAt_iff_differentiableAt.1 (h1.comp _ h2)
    have hb2 : DifferentiableAt ℝ (b i) (s, t) :=
      mdifferentiableAt_iff_differentiableAt.1 ((hb.1 i).mdifferentiableAt (by simp))
    have hfd : fderiv ℝ (fun q => j (β i q)) (s, t) = fderiv ℝ (b i) (s, t) :=
      fderiv_eq_of_eqOn_strip Filter.univ_mem ht hd hb2 fun s' _ t' ht' => hβj i s' t' ht'
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (fun q => j (β i q)) (s, t) =
        (mfderiv I 𝓘(ℝ, V) j (β i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t)) :=
      mfderiv_comp (s, t) h1 h2
    have h4 : Function.Injective
        ((mfderiv I 𝓘(ℝ, V) j (β i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (β i) (s, t))) := by
      rw [← h3, mfderiv_eq_fderiv, hfd, ← mfderiv_eq_fderiv]
      exact hb.2.2.1 i s t ht
    exact Function.Injective.of_comp h4
  · set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) K q := UniqueDiffWithinAt.uniqueMDiffWithinAt
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq)
    have hc := mfderiv_comp_mfderivWithin q (g := j) (hj _ (haN l q hq).1)
      (((hr.comp (hsm l) fun q hq => (haN l q hq).1) q hq).mdifferentiableWithinAt (by simp)) hu
    rw [mfderivWithin_congr (f := a l) (f₁ := j ∘ r ∘ a l)
      (fun q' hq' => hjr _ (haN l q' hq').1) (hjr _ (haN l q hq).1)] at hc
    intro v w hvw
    refine hder l q hq ?_
    rw [hc]
    exact congrArg (fun u => mfderiv I 𝓘(ℝ, V) j (r (a l q)) u) hvw
  · show r (a l q) ∈ regionBoundary I univ ↔ q.1 = 0 ∨ q.1 = 1
    rw [regionBoundary_univ_eq_boundary, hbd _ (haN l q hq).1, ← regionBoundary_eq_frontier]
    exact (haN l q hq).2
  · obtain ⟨i, i', hi⟩ := hend l
    exact ⟨i, i', fun t ht => ⟨congrArg r (hi t ht).1, congrArg r (hi t ht).2⟩⟩
  · obtain ⟨l, hl⟩ := hall i
    exact ⟨l, hl.imp (congrArg r) (congrArg r)⟩

/-- **A relative framed link of a region, read in a manifold over the region.** -/
theorem Directed.IsRelLink.image_retraction (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r N)
    (hjr : ∀ v ∈ N, j (r v) = v) (hj : ∀ v ∈ N, MDifferentiableAt I 𝓘(ℝ, V) j (r v))
    (hbd : ∀ v ∈ N, r v ∈ I.boundary M ↔ v ∈ frontier N)
    (h : Directed.IsRelLink 𝓘(ℝ, V) N ξ L) :
    Directed.IsRelLink I univ (fun i t => r (ξ i t)) (r '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  obtain ⟨β, hβ, hβr⟩ := hp.exists_image_retraction hr hjr hj hbd
  refine ⟨n, m, β, fun l q => r (a l q), hβ, ?_⟩
  rw [image_union, arcSet_map]
  refine congrArg (· ∪ _) ?_
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, hβr i s t ht⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, (hβr i s t ht).symm⟩

end Skein

end
