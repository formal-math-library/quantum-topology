/-
The gradient-like field that carries an isotopy of the surface of a diagram.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.SlabPush
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow

/-!
# Gradient-like fields and isotopies of the middle level

For a gradient-like field of a sutured manifold without tori and an isotopy of compact support of
the level zero there is a gradient-like field, equal to the given one below the level, whose
traces of descending discs are the moved ones and whose traces of ascending discs are the old
ones.

## Main results

* `Sutured.IsGradientLike.congr_off_compact`: a change on a compact set of the interior without
  zeros that keeps the height increasing keeps a field gradient-like.
* `Sutured.IsGradientLike.exists_push_track`: the field of an isotopy and the track of its
  trajectories, for a given height flow.
* `Sutured.IsGradientLike.exists_push_off`: the field of an isotopy, unchanged near the boundary
  and on invariant sets that miss its support.
* `Sutured.IsGradientLike.exists_push`: the same without these two properties.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A standard zero stays one when the field is changed away from it. -/
theorem HasStandardZero.congr_on_open {w w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {p : M} {k : ℕ}
    (hz : HasStandardZero w p k) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hww : ∀ q ∈ U, w' q = w q) : HasStandardZero w' p k := by
  obtain ⟨hp, e, he, hpe, hread⟩ := hz
  refine ⟨hp, e.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 3)) he hU,
    by simp [hpe, hpU, hU.interior_eq], fun q hq => ?_⟩
  rw [e.restr_source, hU.interior_eq] at hq
  rw [hww q hq.2]
  exact hread q hq.1

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}

/-- A smooth change of field and height on a compact set of the interior that keeps the height
increasing there, leaves the field near its zeros and keeps their sides keeps a pair
gradient-like. -/
theorem IsGradientLike.congr_on_compact (hgl : IsGradientLike γ w f a b)
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f' : M → ℝ} {C : Set M} (hC : IsCompact C)
    (hCi : C ⊆ (𝓡∂ 3).interior M)
    (hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M))
    (hf' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f') (hoff : ∀ q ∉ C, w' q = w q ∧ f' q = f q)
    (hlev' : ∀ q ∈ C, f' q ∈ Icc (-1 : ℝ) 1)
    (hz : ∀ q, w q = 0 →
      (∀ᶠ y in 𝓝 q, w' y = w y) ∧ (f q < 0 → f' q < 0) ∧ (0 < f q → 0 < f' q))
    (hpos : ∀ q ∈ C, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (w' q))) :
    IsGradientLike γ w' f' a b := by
  obtain ⟨-, -, hinj, hzero, hlz, huz, ⟨hlev, hm, hp, hsut⟩, hinc, hbd⟩ := hgl
  have hzero' : ∀ q, w' q = 0 ↔ w q = 0 := fun q => by
    refine ⟨fun h0 => by_contra fun hne => ?_, fun h0 => by rw [(hz q h0).1.self_of_nhds, h0]⟩
    by_cases hq : q ∈ C
    · refine (hpos q hq hne).ne' ?_
      rw [h0]
      exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q).map_zero
    · exact hne ((hoff q hq).1 ▸ h0)
  have hout : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ C := fun q hq hqC =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hCi hqC) hq
  have hR : ∀ q ∈ γ.rPlus ∪ γ.rMinus, q ∈ (𝓡∂ 3).boundary M := fun q hq => by
    rw [γ.boundary_eq]; exact Or.inl (Or.inl hq)
  refine ⟨hw', hf', hinj, fun q => (hzero' q).trans (hzero q), fun i => ?_, fun j => ?_,
    ⟨fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q hq hq0 => ?_, fun q => ?_⟩
  · obtain ⟨he, hneg, -⟩ := hz _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))
    obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 he
    exact ⟨(hlz i).1.congr_on_open hUo haU hU, hneg (hlz i).2⟩
  · obtain ⟨he, -, hge⟩ := hz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
    obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 he
    exact ⟨(huz j).1.congr_on_open hUo haU hU, hge (huz j).2⟩
  · by_cases hq : q ∈ C
    exacts [hlev' q hq, (hoff q hq).2 ▸ hlev q]
  · rw [(hoff q (hout q (hR q (Or.inr hq)))).2, hm q hq]
  · rw [(hoff q (hout q (hR q (Or.inl hq)))).2, hp q hq]
  · have he := (hoff (γ.suture i z) (hout _ (γ.collar_subset i ⟨(z, 0), rfl⟩))).2
    rw [he, hsut i z]
  · by_cases hqC : q ∈ C
    · exact hpos q hqC fun h => hq0 ((hzero' q).2 h)
    · have he : f' =ᶠ[𝓝 q] f := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hqC] with y hy using (hoff y hy).2
      rw [he.mfderiv_eq, (hoff q hqC).1]
      exact hinc q hq fun h => hq0 ((hzero' q).2 h)
  · by_cases hqC : q ∈ C
    · exact ⟨fun h => (hout q (hR q (Or.inl h.1)) hqC).elim,
        fun h => (hout q (hR q (Or.inr h.1)) hqC).elim,
        fun i z t _ he => (hout q (he ▸ γ.collar_subset i ⟨_, rfl⟩) hqC).elim⟩
    · rw [(hoff q hqC).1]
      exact hbd q

/-- A smooth change on a compact set of the interior without zeros that keeps the height
increasing keeps a field gradient-like. -/
theorem IsGradientLike.congr_off_compact (hgl : IsGradientLike γ w f a b)
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {C : Set M} (hC : IsCompact C)
    (hCi : C ⊆ (𝓡∂ 3).interior M) (hC0 : ∀ q ∈ C, w q ≠ 0)
    (hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M))
    (hoff : ∀ q ∉ C, w' q = w q)
    (hpos : ∀ q ∈ C, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w' q))) :
    IsGradientLike γ w' f a b :=
  hgl.congr_on_compact hC hCi hw' hgl.2.1 (fun q hq => ⟨hoff q hq, rfl⟩)
    (fun q _ => hgl.2.2.2.2.2.2.1.1 q)
    (fun q h0 => ⟨eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds fun hq => hC0 q hq h0)
      hoff, id, id⟩) fun q hq _ => hpos q hq

/-- **A gradient-like field follows an isotopy of the middle level, with the track.**  As
`IsGradientLike.exists_push_off`, with a given height flow: a trajectory of the new field that
leaves the level for a zero of index two consists of the slab track of an old starting point. -/
theorem IsGradientLike.exists_push_track (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    (hlt : ∀ q, w q = 0 → |f q| < 1) {s ε : ℝ} (hε : 0 < ε) (hεs : ε < s) (hs1 : s < 1)
    (hεz : ∀ q, w q = 0 → ε < |f q|) (hsz : ∀ q, w q = 0 → |f q| ≤ s)
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} (h : IsHeightFlow v f Θ)
    (hvw : ∀ q, |f q| ≤ s → v q = w q)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ w' : ∀ q : M, TangentSpace (𝓡∂ 3) q, IsGradientLike γ w' f a b ∧
      (∀ q, f q ≤ 0 → w' q = w q) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, ∀ᶠ r in 𝓝 q, w' r = w r) ∧
      (∀ K : Set M, (∀ (c : ℝ → M) (J : Set ℝ), IsOpen J → IsPreconnected J →
        IsMIntegralCurveOn c w J → ∀ t ∈ J, c t ∈ K → ∀ s ∈ J, c s ∈ K) →
        Disjoint (ι '' L) K → ∀ q ∈ K, w' q = w q) ∧
      (∀ i, ascendingTrace w' f (a i) = ascendingTrace w f (a i)) ∧
      (∀ j, ascendingTrace (fun q => -w' q) (fun q => -f q) (b j) =
        ι '' (Φ.map 1 '' (ι ⁻¹' ascendingTrace (fun q => -w q) (fun q => -f q) (b j)))) ∧
      ∀ j (c : ℝ → M), IsMIntegralCurve c w' → c 0 ∈ range ι → Tendsto c atTop (𝓝 (b j)) →
        ∃ x, c 0 = ι (Φ.map 1 x) ∧ Tendsto (fun t => Θ t (ι x)) atTop (𝓝 (b j)) ∧
          ∀ t, 0 ≤ t → c t = slabTrack f Θ ι (fun σ => Φ.map σ) ε (f (c t)) x := by
  obtain ⟨hw, -, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  have hs0 : 0 ≤ s := (hε.trans hεs).le
  have hne : ∀ q, f q ∈ Icc (-ε) ε → v q ≠ 0 := fun q hq h0 => by
    rw [hvw q ((abs_le.2 hq).trans hεs.le)] at h0
    linarith [abs_le.2 hq, hεz q h0]
  obtain ⟨C, u, hCc, hCsub, hCL, hus, huw, hrate, hfwd⟩ :=
    h.exists_pushedField_track hw hε hεs.le hvw hne hι hιe hιr hπ hL Φ
  have hC0 : ∀ q ∈ C, w q ≠ 0 := fun q hq h0 => by
    have hfq := (hCsub hq).2
    have h2 := hεz q h0
    rw [abs_of_nonneg (by linarith [hfq.1])] at h2
    linarith [hfq.2]
  have hgl' : IsGradientLike γ u f a b :=
    hgl.congr_off_compact hCc (fun q hq => (hCsub hq).1) hC0 hus huw fun q hq => by
      rw [hrate q hq]
      refine hgl.mfderiv_pos (hC0 q hq) (ne_of_lt ?_)
      have hfq := (hCsub hq).2
      rw [abs_of_nonneg (by linarith [hfq.1])]
      linarith [hfq.2]
  have hbelow : ∀ q, f q ≤ 0 → u q = w q := fun q hq =>
    huw q fun hqC => by linarith [(hCsub hqC).2.1]
  obtain ⟨v', Ξ, h', hvu, -⟩ := hgl'.exists_heightFlow hT hs0 hs1
    fun q hq => hlt q ((hzero q).2 ((hgl'.2.2.2.1 q).1 hq))
  have habs : ∀ q, w q = 0 → |f q| ≤ s := fun q hq => hsz q hq
  have habsA : ∀ i, |f (a i)| ≤ s := fun i => habs _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))
  have habsB : ∀ j, |f (b j)| ≤ s := fun j => habs _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
  refine ⟨u, hgl', hbelow, fun q hq => ?_, fun K hKinv hKL q hq => ?_, fun i => ?_, fun j => ?_,
    fun j c hc hc0 hcl => ?_⟩
  · refine eventually_of_mem (hCc.isClosed.isOpen_compl.mem_nhds fun hqC => ?_) huw
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hCsub hqC).1 hq
  · -- the changed set meets no orbit in `K`
    refine huw q fun hqC => ?_
    obtain ⟨t, x, hx, hxt⟩ := hCL q hqC
    have hgq := (hCsub hqC).2
    have hgc : Continuous fun r => f (Θ r q) :=
      h.contMDiff_height.continuous.comp (h.continuous_orbit q)
    have hJc : IsPreconnected ((fun r => f (Θ r q)) ⁻¹' Ioo (-s) s) :=
      ((convex_Ioo (-s) s).ordConnected.preimage_mono (h.monotone_height q)).isPreconnected
    exact disjoint_left.1 hKL ⟨x, hx, hxt⟩ (hKinv (fun r => Θ r q) _
      (isOpen_Ioo.preimage hgc) hJc (fun r hr => by
        rw [← hvw _ (abs_lt.2 hr).le]
        exact (h.isMIntegralCurve q r).hasMFDerivWithinAt) 0
      (by simp only [mem_preimage, h.map_zero]; exact ⟨by linarith [hgq.1], by linarith [hgq.2]⟩)
      (by simpa [h.map_zero] using hq) t
      (by
        have h0 : f (Θ t q) = 0 := by rw [← hxt]; exact (hιr.subset (mem_range_self x)).2
        simp only [mem_preimage, h0]
        exact ⟨by linarith, by linarith⟩))
  · -- below the level nothing changes
    rw [h.ascendingTrace_eq hs0 hvw (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) (habsA i),
      h'.ascendingTrace_eq hs0 hvu (fun c t hc => hgl'.mfderiv_nonneg_of_curve hc) (habsA i)]
    ext q
    refine and_congr_right fun _ => and_congr_right fun hq0 => ?_
    have hkey := h.neg.tendsto_congr_above h'.neg (q := q) (p := a i) fun x h1 h2 => by
      have h1' : f x ≤ 0 := by linarith
      have hxs : |f x| ≤ s := abs_le.2 ⟨by linarith [(abs_le.1 (habsA i)).1], h1'.trans hs0⟩
      rw [hvu x hxs, hvw x hxs, hbelow x h1']
    have hrev : ∀ A : ℝ → M → M, Tendsto (fun t => A t q) atBot (𝓝 (a i)) ↔
        Tendsto (fun t => A (-t) q) atTop (𝓝 (a i)) := fun A =>
      ⟨fun ht => ht.comp tendsto_neg_atTop_atBot, fun ht => by
        simpa [comp_def] using ht.comp (tendsto_neg_atBot_atTop (G := ℝ))⟩
    rw [hrev, hrev]
    exact hkey
  · -- above it the traces move
    have hfj : ε ≤ f (b j) := by
      have := hεz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
      rw [abs_of_pos (huz j).2] at this
      exact this.le
    have hdesc : ∀ {w₀ v₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {A : ℝ → M → M},
        IsGradientLike γ w₀ f a b → IsHeightFlow v₀ f A → (∀ q, |f q| ≤ s → v₀ q = w₀ q) →
        ascendingTrace (fun q => -w₀ q) (fun q => -f q) (b j) =
          {q | q ∈ range ι ∧ Tendsto (fun t => A t q) atTop (𝓝 (b j))} := by
      intro w₀ v₀ A h₀ hA hvw₀
      rw [hA.neg.ascendingTrace_eq (w := fun q => -w₀ q) hs0
        (fun q hq => congrArg Neg.neg (hvw₀ q (by simpa using hq)))
        (fun c t hc => h₀.mfderiv_nonneg_of_curve_neg hc)
        (by simpa using habsB j), hιr]
      ext q
      refine ⟨fun ⟨hq, hq0, ht⟩ => ⟨⟨hq, neg_eq_zero.1 hq0⟩, ?_⟩,
        fun ⟨⟨hq, hq0⟩, ht⟩ => ⟨hq, neg_eq_zero.2 hq0, ht.comp tendsto_neg_atBot_atTop⟩⟩
      simpa [comp_def] using ht.comp (tendsto_neg_atTop_atBot (G := ℝ))
    rw [hdesc hgl h hvw, hdesc hgl' h' hvu]
    have hiff := fun x => (hfwd v' Ξ h' hvu (b j) hfj
      ((le_abs_self _).trans (habsB j)) x).1
    ext q
    constructor
    · rintro ⟨⟨y, rfl⟩, ht⟩
      obtain ⟨x, rfl⟩ := (Φ.map 1).surjective y
      exact ⟨_, ⟨x, ⟨mem_range_self x, (hiff x).1 ht⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, ⟨-, ht⟩, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, (hiff x).2 ht⟩
  · -- the track
    obtain ⟨y, hy⟩ := hc0
    obtain ⟨x, rfl⟩ := (Φ.map 1).surjective y
    have hmono : Monotone fun t => f (c t) := by
      have hd : ∀ t, HasDerivAt (fun t => f (c t))
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (u (c t))) t := fun t =>
        Manifold.hasDerivAt_comp_of_hasMFDerivAt
          ((hgl'.2.1 (c t)).mdifferentiableAt (by simp)) (hc t)
      exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
        rw [(hd t).deriv]
        exact hgl'.mfderiv_nonneg_of_curve (hc.isMIntegralCurveAt t)
    have hcΞ : ∀ t, 0 ≤ t → c t = Ξ t (ι (Φ.map 1 x)) := fun t ht => by
      have hcurve : IsMIntegralCurveOn c v' (Icc 0 t) := fun r hr => by
        have h0 : f (c 0) = 0 := by rw [← hy]; exact (hιr.subset (mem_range_self _)).2
        have h1 : 0 ≤ f (c r) := h0 ▸ hmono hr.1
        have h2 : f (c r) ≤ f (b j) :=
          hmono.ge_of_tendsto ((hgl.2.1.continuous.tendsto _).comp hcl) r
        rw [hvu _ (abs_le.2 ⟨by linarith, h2.trans ((le_abs_self _).trans (habsB j))⟩)]
        exact (hc r).hasMFDerivWithinAt
      rw [h'.eq_flow_of_Icc hcurve (right_mem_Icc.2 ht), sub_zero]
      exact congrArg (Ξ t) hy.symm
    have hfj : ε ≤ f (b j) := by
      have := hεz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
      rw [abs_of_pos (huz j).2] at this
      exact this.le
    obtain ⟨hiff, htrack⟩ := hfwd v' Ξ h' hvu (b j) hfj ((le_abs_self _).trans (habsB j)) x
    have hlim := hiff.1 (hcl.congr' (eventually_ge_atTop (0 : ℝ) |>.mono hcΞ))
    refine ⟨x, hy.symm, hlim, fun t ht => ?_⟩
    rw [hcΞ t ht]
    exact htrack hlim t ht

/-- **A gradient-like field follows an isotopy of the middle level, off an invariant set.**  For
an isotopy `Φ` of compact support of the level zero there is a gradient-like field with the same
height and zeros that equals the given one below the level, near the boundary and on every union
of trajectories that misses the support, has its ascending traces and has as descending traces
the images of the old ones. -/
theorem IsGradientLike.exists_push_off (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    (hlt : ∀ q, w q = 0 → |f q| < 1)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ w' : ∀ q : M, TangentSpace (𝓡∂ 3) q, IsGradientLike γ w' f a b ∧
      (∀ q, f q ≤ 0 → w' q = w q) ∧
      (∀ q ∈ (𝓡∂ 3).boundary M, ∀ᶠ r in 𝓝 q, w' r = w r) ∧
      (∀ K : Set M, (∀ (c : ℝ → M) (J : Set ℝ), IsOpen J → IsPreconnected J →
        IsMIntegralCurveOn c w J → ∀ t ∈ J, c t ∈ K → ∀ s ∈ J, c s ∈ K) →
        Disjoint (ι '' L) K → ∀ q ∈ K, w' q = w q) ∧
      (∀ i, ascendingTrace w' f (a i) = ascendingTrace w f (a i)) ∧
      ∀ j, ascendingTrace (fun q => -w' q) (fun q => -f q) (b j) =
        ι '' (Φ.map 1 '' (ι ⁻¹' ascendingTrace (fun q => -w q) (fun q => -f q) (b j))) := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  -- a slab without zeros
  have hZ : {q | w q = 0}.Finite :=
    ((finite_range a).union (finite_range b)).subset fun q hq => (hzero q).1 hq
  have hne0 : ∀ q, w q = 0 → 0 < |f q| := fun q h0 => by
    rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact abs_pos.2 (hlz i).2.ne
    · exact abs_pos.2 (huz j).2.ne'
  have hzε : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 ∧ ∀ q, w q = 0 → x < |f q| :=
    ((eventually_lt_nhds one_pos).and
      (hZ.eventually_all.2 fun q hq => eventually_lt_nhds (hne0 q hq))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε1, hεz⟩, hε⟩ := (hzε.and self_mem_nhdsWithin).exists
  have hzs : ∀ᶠ x in 𝓝[<] (1 : ℝ), ε < x ∧ ∀ q, w q = 0 → |f q| < x :=
    ((eventually_gt_nhds hε1).and
      (hZ.eventually_all.2 fun q hq => eventually_gt_nhds (hlt q hq))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, ⟨hεs, hsz⟩, hs1⟩ := (hzs.and self_mem_nhdsWithin).exists
  have hs0 : 0 ≤ s := ((show (0 : ℝ) < ε from hε).le).trans hεs.le
  obtain ⟨v, Θ, h, hvw, -⟩ := hgl.exists_heightFlow hT hs0 hs1 hlt
  obtain ⟨w', hgl', hbelow, hbd, hK, hA, hB, -⟩ := hgl.exists_push_track hT hlt hε hεs hs1 hεz
    (fun q hq => (hsz q hq).le) h hvw hι hιe hιr hπ hL Φ
  exact ⟨w', hgl', hbelow, hbd, hK, hA, hB⟩

/-- **A gradient-like field follows an isotopy of the middle level.**  For an isotopy `Φ` of
compact support of the level zero there is a gradient-like field with the same height and zeros
that equals the given one below the level, has its ascending traces and has as descending traces
the images of the old ones. -/
theorem IsGradientLike.exists_push (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    (hlt : ∀ q, w q = 0 → |f q| < 1)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ w' : ∀ q : M, TangentSpace (𝓡∂ 3) q, IsGradientLike γ w' f a b ∧
      (∀ q, f q ≤ 0 → w' q = w q) ∧
      (∀ i, ascendingTrace w' f (a i) = ascendingTrace w f (a i)) ∧
      ∀ j, ascendingTrace (fun q => -w' q) (fun q => -f q) (b j) =
        ι '' (Φ.map 1 '' (ι ⁻¹' ascendingTrace (fun q => -w q) (fun q => -f q) (b j))) :=
  let ⟨w', h₁, h₂, _, _, h₃, h₄⟩ := hgl.exists_push_off hT hlt hι hιe hιr hπ hL Φ
  ⟨w', h₁, h₂, h₃, h₄⟩

end Sutured
