/-
Smooth functions and vector fields which read off embedded arcs.
-/
import Canon.Lemmas.Manifold.SlideAlongArc

/-!
# Coordinates along embedded arcs

Finitely many disjoint embedded arcs in a closed manifold have smooth functions on the manifold
which give their parameters back, and smooth vector fields which are their velocities on one arc
and vanish on the others.

## Main results

* `StatementNotions.exists_arc_parameter`: the functions.
* `StatementNotions.exists_arc_velocityField`: the fields.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Near a parameter an embedded arc has, in the chart at its point there, a smooth extension to
the line with a derivative which is not zero and is the velocity read in the chart. -/
theorem exists_chart_extension {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (-1 : ℝ) 1) :
    ∃ δ > 0, ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ deriv g r₀ ≠ 0 ∧
      ∀ r ∈ Icc (-1 : ℝ) 1, |r - r₀| < δ → γ r ∈ (chartAt H (γ r₀)).source ∧
        g r = extChartAt I (γ r₀) (γ r) ∧
        deriv g r = tangentCoordChange I (γ r) (γ r₀) (γ r)
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r (1 : ℝ)) := by
  set x₀ := γ r₀ with hx₀
  set e := extChartAt I x₀ with hedef
  obtain ⟨δ, hδ, hsrc⟩ : ∃ δ > 0, ∀ r ∈ Icc (-1 : ℝ) 1, |r - r₀| ≤ δ →
      γ r ∈ (chartAt H x₀).source := by
    have h := (hγ.continuousOn r₀ hr₀).preimage_mem_nhdsWithin
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨δ / 2, by positivity, fun r hr hrr =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith, hr⟩⟩
  set a := max (-1) (r₀ - δ) with hadef
  set b := min 1 (r₀ + δ) with hbdef
  have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [hr₀.1]))
    (lt_min (by linarith [hr₀.2]) (by linarith))
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnear : ∀ r ∈ Icc (-1 : ℝ) 1, |r - r₀| ≤ δ → r ∈ Icc a b := fun r hr hrr =>
    ⟨max_le hr.1 (by linarith [(abs_le.1 hrr).1]), le_min hr.2 (by linarith [(abs_le.1 hrr).2])⟩
  have hchart : ∀ r ∈ Icc a b, γ r ∈ (chartAt H x₀).source := fun r hr =>
    hsrc r (hsub hr) (abs_le.2 ⟨by linarith [(le_max_right (-1 : ℝ) (r₀ - δ)).trans hr.1],
      by linarith [hr.2.trans (min_le_right (1 : ℝ) (r₀ + δ))]⟩)
  have heγ : ContDiffOn ℝ ∞ (e ∘ γ) (Icc a b) :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hγ.mono hsub) fun r hr => hchart r hr).contDiffOn
  obtain ⟨g₂, hg₂, hg₂e⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := E) (V := E) convex_univ (by rw [interior_univ]; exact ⟨0, trivial⟩) isClosed_univ hab
    (f := fun q => e (γ q.2)) (heγ.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  set g : ℝ → E := fun r => g₂ ((0 : E), r) with hgdef
  rw [univ_prod_univ, contDiffOn_univ] at hg₂
  have hg : ContDiff ℝ ∞ g := hg₂.comp (contDiff_const.prodMk contDiff_id)
  have hge : EqOn g (e ∘ γ) (Icc a b) := fun r hr => hg₂e 0 trivial r hr
  have hder : ∀ r ∈ Icc a b,
      deriv g r = mfderiv I 𝓘(ℝ, E) e (γ r)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r (1 : ℝ)) := fun r hr => by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) r :=
      (uniqueDiffOn_Icc hab r hr).uniqueMDiffWithinAt
    have he : MDifferentiableAt I 𝓘(ℝ, E) e (γ r) := mdifferentiableAt_extChartAt (hchart r hr)
    have hγ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) r :=
      (hγ r (hsub hr)).mdifferentiableWithinAt (by simp)
    have hcomp := mfderiv_comp_mfderivWithin r he (hγ'.mono hsub) hu
    rw [mfderivWithin_congr (fun x hx => (hge hx).symm) (hge hr).symm,
      mfderivWithin_eq_fderivWithin,
      (hg.differentiable (by simp) r).fderivWithin (uniqueDiffOn_Icc hab r hr),
      mfderivWithin_subset hsub hu hγ'] at hcomp
    exact fderiv_apply_one_eq_deriv.symm.trans (DFunLike.congr_fun hcomp (1 : ℝ))
  refine ⟨δ, hδ, g, hg, fun h0 => hd r₀ hr₀ (ContinuousLinearMap.ext_ring ?_),
    fun r hr hrr => ?_⟩
  · have hinj := (isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := γ r₀)
      (by rw [extChartAt_source]; exact mem_chart_source H x₀)).injective
    exact hinj (((hder r₀ (hnear r₀ hr₀ (by simpa using hδ.le))).symm.trans h0).trans
      (map_zero _).symm)
  · have hrab := hnear r hr hrr.le
    exact ⟨hchart r hrab, hge hrab,
      (hder r hrab).trans (Manifold.SlideAlongArc.mfderiv_extChartAt_apply (hchart r hrab) _)⟩

omit [I.Boundaryless] in
/-- An embedded arc of a closed manifold has a smooth function on the manifold which gives its
parameters back. -/
theorem exists_arc_parameter [CompactSpace M] {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    (hi : InjOn γ (Icc (-1) 1)) :
    ∃ r : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ r ∧ ∀ v ∈ Icc (-1 : ℝ) 1, r (γ v) = v := by
  have himg : IsClosed (γ '' Icc (-1) 1) := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed
  let t : M → Set ℝ := fun x => {y | ∀ v ∈ Icc (-1 : ℝ) 1, γ v = x → y = v}
  have ht : ∀ x, Convex ℝ (t x) := fun x y hy y' hy' α β _ _ hαβ v hv h => by
    rw [hy v hv h, hy' v hv h, ← add_smul, hαβ, one_smul]
  obtain ⟨r, hr⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (I := I) ht fun x => by
    by_cases hx : x ∈ γ '' Icc (-1) 1
    · obtain ⟨r₀, hr₀, rfl⟩ := hx
      obtain ⟨δ, hδ, g, hg, hg', hgr⟩ := exists_chart_extension hγ hd hr₀
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg'
      set F : ℝ → ℝ := fun r => ℓ (g r) with hF
      have hFd : ContDiff ℝ ∞ F := ℓ.contDiff.comp hg
      have hFder : ∀ r, HasDerivAt F (ℓ (deriv g r)) r := fun r =>
        ℓ.hasFDerivAt.comp_hasDerivAt r (hg.differentiable (by simp) r).hasDerivAt
      have hF' : HasFDerivAt F _ r₀ := (hFder r₀).hasFDerivAt_equiv hℓ
      let Φ := ContDiffAt.toOpenPartialHomeomorph F hFd.contDiffAt hF' (by simp)
      have hΦ : (Φ : ℝ → ℝ) = F := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
      have hmem : r₀ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
      set T := Φ.target ∩ Φ.symm ⁻¹' {r | ℓ (deriv g r) ≠ 0} with hT
      have hTopen : IsOpen T := Φ.isOpen_inter_preimage_symm <|
        isOpen_ne_fun (ℓ.continuous.comp (hg.continuous_deriv (by simp))) continuous_const
      have hsymm : ContDiffOn ℝ ∞ Φ.symm T := fun z hz => by
        refine (Φ.contDiffAt_symm hz.1 (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 _ hz.2)) ?_ ?_).contDiffWithinAt
        · rw [hΦ]; exact (hFder _).hasFDerivAt_equiv hz.2
        · rw [hΦ]; exact hFd.contDiffAt
      -- the parameters far from `r₀` are kept away
      set W := Φ.source ∩ {r | |r - r₀| < δ} with hW
      have hWo : IsOpen W := Φ.open_source.inter
        (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
      have hr₀W : r₀ ∈ W := ⟨hmem, by simpa using hδ⟩
      have hfar : IsClosed (γ '' (Icc (-1) 1 \ W)) :=
        ((isCompact_Icc.diff hWo).image_of_continuousOn (hγ.continuousOn.mono sdiff_subset)).isClosed
      set U := (chartAt H (γ r₀)).source ∩ (fun y => ℓ (extChartAt I (γ r₀) y)) ⁻¹' T with hU
      have hc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ℓ (extChartAt I (γ r₀) y))
          (chartAt H (γ r₀)).source :=
        ℓ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (n := ∞))
      have hUo : IsOpen U :=
        hc.continuousOn.isOpen_inter_preimage (chartAt H (γ r₀)).open_source hTopen
      have hx₀ : γ r₀ ∈ U := by
        refine ⟨mem_chart_source H _, ?_⟩
        obtain ⟨-, h, -⟩ := hgr r₀ hr₀ (by simpa using hδ)
        show ℓ (extChartAt I (γ r₀) (γ r₀)) ∈ T
        rw [← h, show ℓ (g r₀) = Φ r₀ by rw [hΦ]]
        refine ⟨Φ.map_source hmem, ?_⟩
        show ℓ (deriv g (Φ.symm (Φ r₀))) ≠ 0
        rwa [Φ.left_inv hmem]
      refine ⟨U ∩ (γ '' (Icc (-1) 1 \ W))ᶜ, inter_mem (hUo.mem_nhds hx₀)
        (hfar.isOpen_compl.mem_nhds ?_), fun y => Φ.symm (ℓ (extChartAt I (γ r₀) y)),
        (hsymm.contMDiffOn.comp (hc.mono (inter_subset_left.trans inter_subset_left))
          (inter_subset_left.trans inter_subset_right)), ?_⟩
      · rintro ⟨v, hv, h⟩
        exact hv.2 (hi hv.1 hr₀ h ▸ hr₀W)
      · rintro y ⟨-, hy⟩ v hv rfl
        have hvW : v ∈ W := by
          by_contra h
          exact hy ⟨v, ⟨hv, h⟩, rfl⟩
        obtain ⟨-, h, -⟩ := hgr v hv hvW.2
        show Φ.symm (ℓ (extChartAt I (γ r₀) (γ v))) = v
        rw [← h, show ℓ (g v) = Φ v by rw [hΦ], Φ.left_inv hvW.1]
    · exact ⟨(γ '' Icc (-1) 1)ᶜ, himg.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy v hv h => (hy ⟨v, hv, h⟩).elim⟩
  exact ⟨r, r.contMDiff, fun v hv => hr (γ v) v hv rfl⟩

omit [I.Boundaryless] in
/-- Disjoint embedded arcs of a closed manifold have a smooth vector field which is the velocity
on a given one of them and vanishes on the others. -/
theorem exists_arc_velocityField [CompactSpace M] {ι : Type*} [Finite ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    (i : ι) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ v ∈ Icc (-1 : ℝ) 1, V (γ i v) = mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) v (1 : ℝ)) ∧
      ∀ j, j ≠ i → ∀ v ∈ Icc (-1 : ℝ) 1, V (γ j v) = 0 := by
  have hinji : InjOn (γ i) (Icc (-1) 1) := fun t ht s hs h => (hinj i i t ht s hs h).2
  obtain ⟨r, hr, hrγ⟩ := exists_arc_parameter (hγ i) (hd i) hinji
  have himg : ∀ j, IsClosed (γ j '' Icc (-1) 1) := fun j =>
    (isCompact_Icc.image_of_continuousOn (hγ j).continuousOn).isClosed
  let O : Set M := ⋃ j ∈ {j | j ≠ i}, γ j '' Icc (-1) 1
  have hO : IsClosed O := (Set.toFinite _).isClosed_biUnion fun j _ => himg j
  let t : (x : M) → Set (TangentSpace I x) := fun x =>
    {w | (∀ v ∈ Icc (-1 : ℝ) 1, γ i v = x →
      w = (mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) v (1 : ℝ) : E)) ∧ (x ∈ O → w = 0)}
  have ht : ∀ x, Convex ℝ (t x) := fun x y hy y' hy' α β _ _ hαβ =>
    ⟨fun v hv h => by
      rw [hy.1 v hv h, hy'.1 v hv h]
      exact (add_smul α β _).symm.trans ((congrArg (· • _) hαβ).trans (one_smul ℝ _)),
    fun h => by rw [hy.2 h, hy'.2 h, smul_zero, smul_zero, add_zero]⟩
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht fun x => by
    by_cases hx : x ∈ γ i '' Icc (-1) 1
    · obtain ⟨r₀, hr₀, rfl⟩ := hx
      obtain ⟨δ, hδ, g, hg, -, hgr⟩ := exists_chart_extension (hγ i) (hd i) hr₀
      set W : Set ℝ := {v | |v - r₀| < δ} with hW
      have hWo : IsOpen W := isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      have hfar : IsClosed (γ i '' (Icc (-1) 1 \ W)) := ((isCompact_Icc.diff hWo).image_of_continuousOn
        ((hγ i).continuousOn.mono sdiff_subset)).isClosed
      set U := (chartAt H (γ i r₀)).source ∩ (γ i '' (Icc (-1) 1 \ W))ᶜ ∩ Oᶜ with hU
      have hUn : U ∈ 𝓝 (γ i r₀) := by
        refine inter_mem (inter_mem ((chartAt H _).open_source.mem_nhds (mem_chart_source H _))
          (hfar.isOpen_compl.mem_nhds ?_)) (hO.isOpen_compl.mem_nhds ?_)
        · rintro ⟨v, hv, h⟩
          exact hv.2 (hinji hv.1 hr₀ h ▸ (by simpa [W] using hδ))
        · intro h
          obtain ⟨j, hj, v, hv, h⟩ := mem_iUnion₂.1 h
          exact hj (hinj j i v hv r₀ hr₀ h).1
      have hFrame : ∀ q, q ∈ (chartAt H (γ i r₀)).source → ∀ v : E,
          tangentCoordChange I q (γ i r₀) q (tangentCoordChange I (γ i r₀) q q v) = v := by
        intro q hq v
        have h : q ∈ (extChartAt I (γ i r₀)).source ∩ (extChartAt I q).source ∩
            (extChartAt I (γ i r₀)).source := by
          simp only [extChartAt_source]
          exact ⟨⟨hq, mem_chart_source H _⟩, hq⟩
        exact (tangentCoordChange_comp (I := I) (v := v) h).trans
          (tangentCoordChange_self (by rwa [extChartAt_source]))
      have hw : ContMDiff I 𝓘(ℝ, E) ∞ fun q => deriv g (r q) :=
        ((contDiff_infty_iff_deriv.1 hg).2).contMDiff.comp hr
      refine ⟨U, hUn, fun q => (tangentCoordChange I (γ i r₀) q q (deriv g (r q)) : E), ?_, ?_⟩
      · refine ((trivializationAt E (TangentSpace I) (γ i r₀)).contMDiffOn_iff fun q hq => ?_).2
          ⟨contMDiffOn_id, hw.contMDiffOn.congr fun q hq => hFrame q hq.1.1 _⟩
        rw [Bundle.Trivialization.mem_source]
        exact hq.1.1
      · rintro q ⟨⟨hq, hfar⟩, hqO⟩
        refine ⟨?_, fun h => absurd h hqO⟩
        rintro v hv rfl
        have hvW : v ∈ W := by
          by_contra h
          exact hfar ⟨v, ⟨hv, h⟩, rfl⟩
        obtain ⟨hsrc, -, hdv⟩ := hgr v hv hvW
        show tangentCoordChange I (γ i r₀) (γ i v) (γ i v) (deriv g (r (γ i v))) = _
        rw [hrγ v hv, hdv]
        have h : γ i v ∈ (extChartAt I (γ i v)).source ∩ (extChartAt I (γ i r₀)).source ∩
            (extChartAt I (γ i v)).source := by
          simp only [extChartAt_source]
          exact ⟨⟨mem_chart_source H _, hsrc⟩, mem_chart_source H _⟩
        exact (tangentCoordChange_comp (I := I) h).trans
          (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H _))
    · exact ⟨(γ i '' Icc (-1) 1)ᶜ, (himg i).isOpen_compl.mem_nhds hx, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun y hy => ⟨fun v hv h => (hy ⟨v, hv, h⟩).elim, fun _ => rfl⟩⟩
  exact ⟨fun x => V x, V.contMDiff, fun v hv => (hV _).1 v hv rfl,
    fun j hj v hv => (hV _).2 (mem_iUnion₂.2 ⟨j, hj, v, hv, rfl⟩)⟩

end StatementNotions
