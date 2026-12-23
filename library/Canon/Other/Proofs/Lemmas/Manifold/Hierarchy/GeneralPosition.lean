import Canon.Other.Proofs.Lemmas.Analysis.ComplexTransversality
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.SpanningFamily

/-!
# General position of functions with a mesh in a manifold

Finitely many functions with regular zeros on a manifold are moved by a small diffeomorphism,
supported in a given open set around the image of a finite complex under a smooth map, so that
their zeros on the complex cross all its faces transversally. A small enough one does not add zeros
on the edges where these crossings already are transverse, and keeps a given compact set inside a
given neighbourhood.

## Main results

* `Canon.exists_diffeomorph_transverse`
-/

noncomputable section

open Set Filter Topology Geometry Function Metric
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold 𝓘(ℝ, H) ∞ N]

/-- Finitely many functions with regular zeros become transverse to all faces of a finite complex
mapped smoothly into an open set after a diffeomorphism supported there, which keeps a compact set
inside a neighbourhood and adds no zeros on edges crossed transversally. -/
theorem exists_diffeomorph_transverse {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {φ : E → N}
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ φ U)
    {O : Set N} (hO : IsOpen O) (hKO : φ '' K.space ⊆ O) {ι : Type*} [Finite ι] {h : ι → N → ℝ}
    (hh : ∀ i, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (h i))
    (hreg : ∀ i y, h i y = 0 → mfderiv 𝓘(ℝ, H) 𝓘(ℝ, ℝ) (h i) y ≠ 0)
    {C W : Set N} (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ Φ : N ≃ₘ^∞⟮𝓘(ℝ, H), 𝓘(ℝ, H)⟯ N, (∀ y ∉ O, Φ y = y) ∧ (∀ y, Φ y ∈ C → y ∈ W) ∧
      ∀ i, (∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h i (Φ (φ x)) = 0 →
          ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h i ∘ Φ ∘ φ) x w ≠ 0) ∧
        ((∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E), h i (φ x) = 0 →
            ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h i ∘ φ) x w ≠ 0) →
          {x | h i (Φ (φ x)) = 0 ∧
              ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard ≤
            {x | h i (φ x) = 0 ∧
              ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard) := by
  have hKc : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have himg : IsCompact (φ '' K.space) := hKc.image_of_continuousOn (hφ.continuousOn.mono hKU)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨O', hO', hsub, hclO, hclc⟩ :=
    exists_open_between_and_isCompact_closure himg hO hKO
  obtain ⟨k, Φ, hΦ, hΦ0, hΦout, hΦs⟩ := exists_spanning_family (E := H) himg hO' hsub
  obtain ⟨χ, hχ, hχ1, -, hχU⟩ := exists_contDiff_bump hKc hU hKU
  let F : ι → (Fin k → H) → E → ℝ := fun i v x => χ x * h i (Φ v (φ x))
  have hF : ∀ i, ContDiff ℝ ∞ (uncurry (F i)) := fun i => contDiff_iff_contDiffAt.2 fun ⟨v, x⟩ => by
    by_cases hx : x ∈ tsupport χ
    · refine (hχ.contDiffAt.comp (v, x) contDiffAt_snd).mul (ContMDiffAt.contDiffAt ?_)
      exact ((hh i) _).comp (v, x) ((hΦ _).comp (v, x)
        (contDiffAt_fst.contMDiffAt.prodMk ((hφ.contMDiffAt (hU.mem_nhds (hχU hx))).comp (v, x)
          contDiffAt_snd.contMDiffAt)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := (v, x))).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hx)] with q hq
      simp [F, uncurry, hq]
  have hF1 : ∀ i v, ∀ x ∈ K.space, F i v x = h i (Φ v (φ x)) := fun i v x hx => by
    simp [F, hχ1.self_of_nhdsSet x hx]
  have hFd : ∀ i v, ∀ x ∈ K.space, fderiv ℝ (F i v) x = fderiv ℝ (h i ∘ Φ v ∘ φ) x :=
    fun i v x hx => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [F, hy]
  have hFreg : ∀ i, ∀ x ∈ K.space, F i 0 x = 0 → fderiv ℝ (fun u => F i u x) 0 ≠ 0 := by
    intro i x hx h0 hd
    rw [hF1 i 0 x hx, hΦ0] at h0
    refine hreg i _ h0 (ContinuousLinearMap.ext fun w => ?_)
    have hv : ContMDiff 𝓘(ℝ, Fin k → H) 𝓘(ℝ, H) ∞ fun u => Φ u (φ x) :=
      hΦ.comp (contMDiff_id.prodMk contMDiff_const)
    rw [show (fun u => F i u x) = h i ∘ fun u => Φ u (φ x) from funext fun u => hF1 i u x hx,
      ← mfderiv_eq_fderiv, mfderiv_comp 0 ((hh i).mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp)), hΦ0] at hd
    obtain ⟨u, rfl⟩ := hΦs _ (mem_image_of_mem φ hx) w
    exact DFunLike.congr_fun hd u
  have h2 := fun i => exists_dense_transverse (hF i) hK (hFreg i)
  choose hopen r hr hdense using h2
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > (0 : ℝ), ∀ i, ρ ≤ r i := by
    cases nonempty_fintype ι
    obtain ⟨ρ, hρr, hρ⟩ := ((eventually_all.2 fun i => eventually_le_nhds (hr i)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ρ, hρ, hρr⟩
  -- small parameters keep the compact set inside and add no crossings
  have hkeep : ∀ᶠ v in 𝓝 (0 : Fin k → H), ∀ y ∈ closure O' \ W, Φ v y ∉ C := by
    refine (hclc.diff hW).eventually_forall_of_forall_eventually fun y hy => ?_
    exact (hΦ.continuous.continuousAt (x := ((0 : Fin k → H), y))).eventually
      (hC.isClosed.isOpen_compl.mem_nhds (by simpa [hΦ0] using fun h' => hy.2 (hCW h')))
  have hcount : ∀ᶠ v in 𝓝 (0 : Fin k → H), ∀ i,
      (∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E), h i (φ x) = 0 →
        ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h i ∘ φ) x w ≠ 0) →
      {x | F i v x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard ≤
        {x | F i 0 x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧ x ∈ convexHull ℝ (s : Set E)}.ncard := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : ∀ s ∈ K.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set E), h i (φ x) = 0 →
        ∃ w ∈ vectorSpan ℝ (s : Set E), fderiv ℝ (h i ∘ φ) x w ≠ 0
    · refine (eventually_ncard_zeros_edges_le (hF i) hK fun s hs hs2 x hx h0 => ?_).mono
        fun v hv _ => hv
      have hxK := K.convexHull_subset_space hs hx
      rw [hF1 i 0 x hxK, hΦ0] at h0
      rw [hFd i 0 x hxK, show (Φ 0 : N → N) = id from funext hΦ0]
      exact hi s hs hs2 x hx h0
    · exact .of_forall fun v h' => absurd h' hi
  obtain ⟨v, hvg, ⟨hvk, hvc⟩, hvr⟩ := ((dense_iInter_of_isOpen
    (fun i => (hopen i).union isClosed_closedBall.isOpen_compl) hdense).inter_nhds_nonempty
      ((hkeep.and hcount).and (closedBall_mem_nhds (0 : Fin k → H) hρ)))
  refine ⟨Φ v, fun y hy => hΦout v y fun h' => hy (hclO (subset_closure h')), fun y hy => ?_,
    fun i => ⟨fun s hs x hx h0 => ?_, fun hi => ?_⟩⟩
  · by_contra hyW
    by_cases hyO : y ∈ O'
    · exact hvk y ⟨subset_closure hyO, hyW⟩ hy
    · exact hyW (hCW (hΦout v y hyO ▸ hy))
  · have hg := (mem_iInter.1 hvg i).resolve_right
      (notMem_compl_iff.2 (closedBall_subset_closedBall (hρr i) hvr))
    have hxK := K.convexHull_subset_space hs hx
    rw [← hFd i v x hxK]
    exact hg s hs x hx ((hF1 i v x hxK).trans h0)
  · have he : ∀ u, {x | F i u x = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧
        x ∈ convexHull ℝ (s : Set E)} = {x | h i (Φ u (φ x)) = 0 ∧ ∃ s ∈ K.faces, s.card = 2 ∧
          x ∈ convexHull ℝ (s : Set E)} := fun u => Set.ext fun x =>
      and_congr_left fun ⟨s, hs, _, hx⟩ => by rw [hF1 i u x (K.convexHull_subset_space hs hx)]
    have := hvc i hi
    simpa [he, hΦ0] using this

end Canon

end
