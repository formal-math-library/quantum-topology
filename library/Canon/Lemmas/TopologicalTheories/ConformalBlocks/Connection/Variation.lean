/-
The variation of the forms of the second kind along a motion.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Curvature
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.ParameterSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.VariationCoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# The variation of the second-kind forms

Along a motion with expansions `ℓ` the expansion `C` of a family of forms holomorphic off a moving
point changes so that `∂ C + d (ℓ C)` is that of the variation.  For normalised forms of the
second kind the variation is the combination of these forms with its polar parts, so their
expansions change by `Connection.secondKindVariation`, and the series of the projective
connection by the diagonal of this.

## Main results

* `FarTopology.ConformalBlocks.exists_isFormExpansion_variation`: the expansion of the variation.
* `FarTopology.ConformalBlocks.hasDerivAt_secondKind_coeff`: the change of the forms.
* `FarTopology.ConformalBlocks.hasDerivAt_connection_coeff`: the change of the connection.
-/

open Set Filter Metric StableMappingClass.Moduli BordismB LaurentSeries
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {T : MarkedSurface} {m : ℕ}

/-- The coefficient of a family of forms in the moving coordinate at a point. -/
def coordReading (c : ℝ → PointedCurve T m) (i : PointIndex T m)
    (Ω : ℝ → CovectorField T.surface.carrier) (q : ℝ × ℂ) : ℂ :=
  Ω q.1 ((c q.1).coordInv i q.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c q.1).coordInv i) q.2 (1 : ℂ))

variable {c : ℝ → PointedCurve T m} {Ω : ℝ → CovectorField T.surface.carrier}

/-- The coordinate at a point is a real coordinate with bijective differentials. -/
theorem bijective_coordinateDifferential_coord (c : PointedCurve T m) (i : PointIndex T m) :
    ∀ y ∈ c.coordDomain i, Function.Bijective (coordinateDifferential (c.coord i) y) := fun _ hy =>
  bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord hy)

/-- A form holomorphic near a point of the domain of a coordinate is the multiple of its
differential by the reading, which is holomorphic there. -/
theorem apply_eq_coordReading {i : PointIndex T m} {τ : ℝ} {U : Set T.surface.carrier}
    (hU : IsOpen U) (h : letI := (c τ).complexStructure.chartedSpace; IsHolomorphicFormOn (Ω τ) U)
    {s : ℂ} (hs : s ∈ ((c τ).insertion.coord i).target) (hsU : (c τ).coordInv i s ∈ U) :
    DifferentiableAt ℂ (fun x => coordReading c i Ω (τ, x)) s ∧
      ∀ u, Ω τ ((c τ).coordInv i s) u = coordReading c i Ω (τ, s) *
        coordinateDifferential ((c τ).coord i) ((c τ).coordInv i s) u := by
  let := (c τ).complexStructure.chartedSpace
  let e : OpenPartialHomeomorph T.surface.carrier ℂ := (c τ).insertion.coord i
  obtain ⟨g, hg, hgu⟩ := h e ((c τ).insertion.2 i).1
  have hval : ∀ x ∈ e.target, e.symm x ∈ U → coordReading c i Ω (τ, x) = g x := fun x hx hxU => by
    show Ω τ (e.symm x) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm x (1 : ℂ)) = g x
    rw [hgu _ ⟨e.map_target hx, hxU⟩]
    show g (e (e.symm x)) * coordinateDifferential e (e.symm x)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm x (1 : ℂ)) = g x
    rw [e.right_inv hx, (mfderiv_symm_coordinateDifferential ((c τ).contMDiffOn_coord i)
      (bijective_coordinateDifferential_coord (c τ) i) hx).1 (1 : ℂ), mul_one]
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  refine ⟨(hg.differentiableAt ?_).congr_of_eventuallyEq
    (eventually_of_mem (hW.mem_nhds ⟨hs, hsU⟩) fun x hx => hval x hx.1 hx.2), fun u => ?_⟩
  · refine mem_of_superset (hW.mem_nhds ⟨hs, hsU⟩) fun x hx => ?_
    exact ⟨e.symm x, ⟨e.map_target hx.1, hx.2⟩, e.right_inv hx.1⟩
  · refine (hgu _ ⟨e.map_target hs, hsU⟩ u).trans ?_
    show g (e (e.symm s)) * _ = _
    rw [hval s hs hsU, e.right_inv hs]
    rfl

/-- The reading of a smooth family is smooth. -/
theorem eventually_contDiffAt_coordReading {i : PointIndex T m} {t : ℝ} {s : ℂ}
    (hs : s ∈ ((c t).insertion.coord i).target)
    (hsm : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, s),
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞ (fun b : ℝ × ℂ => (c b.1).coordInv i b.2) q)
    (hΩ : IsSmoothFormFamilyNear Ω t ((c t).coordInv i s)) :
    ∀ᶠ q in 𝓝 (t, s), ContDiffAt ℝ 1 (coordReading c i Ω) q := by
  set e : OpenPartialHomeomorph T.surface.carrier ℂ := (c t).insertion.coord i
  have hes := (c t).contMDiffOn_coord i
  have hb := bijective_coordinateDifferential_coord (c t) i
  obtain ⟨O, hO, hOm, hOt, hA⟩ := hΩ.contDiffOn_coordinate hes hb hs
  obtain ⟨Q, hQ, hQo, hQs⟩ := _root_.eventually_nhds_iff.1 hsm
  set Φ : ℝ × ℂ → T.surface.carrier := fun b => (c b.1).coordInv i b.2
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞ Φ Q := fun q hq => (hQ q hq).contMDiffWithinAt
  set g : ℝ × ℂ → ℂ := e ∘ Φ
  set Q₁ := Q ∩ Φ ⁻¹' e.source
  have hQ₁ : IsOpen Q₁ := hΦ.continuousOn.isOpen_inter_preimage hQo e.open_source
  have hg : ContDiffOn ℝ ∞ g Q₁ :=
    contMDiffOn_iff_contDiffOn.1 (hes.comp (hΦ.mono inter_subset_left) fun q hq => hq.2)
  set Q₂ := Q₁ ∩ (fun q => (q.1, g q)) ⁻¹' O
  have hQ₂ : IsOpen Q₂ :=
    (continuousOn_fst.prodMk hg.continuousOn).isOpen_inter_preimage hQ₁ hO
  have hmem : (t, s) ∈ Q₂ :=
    ⟨⟨hQs, e.map_target hs⟩, show (t, e (e.symm s)) ∈ O by rwa [e.right_inv hs]⟩
  have hJ : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => ((Ω q.1 (e.symm (g q))).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm (g q))) (fderiv ℝ g q (0, 1))) Q₂ :=
    (hA.comp (contDiffOn_fst.prodMk (hg.mono inter_subset_left)) fun q hq => hq.2).clm_apply
      (((hg.fderiv_of_isOpen hQ₁ (by simp)).mono inter_subset_left).clm_apply contDiffOn_const)
  refine eventually_of_mem (hQ₂.mem_nhds hmem) fun p hp =>
    ((hJ.contDiffAt (hQ₂.mem_nhds hp)).of_le (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hQ₂.mem_nhds hp] with q hq
  have hqs : Φ q ∈ e.source := hq.1.2
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) ((c q.1).coordInv i) q.2 :=
    ((hQ q hq.1.1).comp q.2 (f := fun x : ℂ => (q.1, x))
      (contMDiffAt_const.prodMk_space contMDiffAt_id)).mdifferentiableAt (by simp)
  have hslice : HasFDerivAt (fun x => g (q.1, x))
      ((fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) q.2 :=
    ((hg.contDiffAt (hQ₁.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt.comp q.2
      (f := fun x : ℂ => (q.1, x)) (hasFDerivAt_prodMk_right q.1 q.2)
  have h1 : coordinateDifferential e (Φ q)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c q.1).coordInv i) q.2 (1 : ℂ)) = fderiv ℝ g q (0, 1) := by
    have h := mfderiv_comp_apply (x := q.2) (g := e) (f := (c q.1).coordInv i)
      ((hes.contMDiffAt (e.open_source.mem_nhds hqs)).mdifferentiableAt (by simp)) hd (1 : ℂ)
    rw [mfderiv_eq_fderiv] at h
    exact h.symm.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hslice.fderiv)
  have h2 := (mfderiv_symm_coordinateDifferential hes hb (e.map_source hqs)).2
  rw [e.left_inv hqs] at h2
  show Ω q.1 (Φ q) _ = Ω q.1 (e.symm (e (Φ q)))
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm (e (Φ q)) (fderiv ℝ g q (0, 1)))
  rw [← h1, e.left_inv hqs, h2]

variable {t : ℝ} {V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y}
  {ℓ : PointIndex T m → LaurentSeries ℂ}

/-- Forms holomorphic off a moving point form a holomorphic family off the points. -/
theorem isHolomorphicFamilyNear_of_point (hc : PointedCurve.IsSmoothPath c) (l : PointIndex T m)
    (hhol : ∀ᶠ τ in 𝓝 t, letI := (c τ).complexStructure.chartedSpace
      IsHolomorphicFormOn (Ω τ) {(c τ).point l}ᶜ)
    {y : T.surface.carrier} (hy : y ∉ range fun i => (c t).point i)
    (hsm : IsSmoothFormFamilyNear Ω t y) : IsHolomorphicFamilyNear c Ω t y := by
  obtain ⟨A, B, hA, hB, hyA, hlB, hAB⟩ :=
    t2_separation (show y ≠ (c t).point l from fun h => hy ⟨l, h.symm⟩)
  refine ⟨hsm, A, hA, hyA, ?_⟩
  filter_upwards [hhol,
    ((hc.contMDiff_point l).continuous.tendsto t).eventually (hB.mem_nhds hlB)] with τ hτ hl
  intro e he
  obtain ⟨g, hg, hgu⟩ := hτ e he
  exact ⟨g, hg.mono (image_mono fun x hx => ⟨hx.1, fun h : x = (c τ).point l =>
      disjoint_left.1 hAB hx.2 (h ▸ hl)⟩),
    fun x hx => hgu x ⟨hx.1, fun h : x = (c τ).point l => disjoint_left.1 hAB hx.2 (h ▸ hl)⟩⟩

/-- **The expansion of the variation at a point.** -/
theorem exists_isFormExpansion_variation (hc : PointedCurve.IsSmoothPath c)
    (hV : PointedCurve.IsMotion c t V ℓ) (i l : PointIndex T m)
    (hhol : ∀ᶠ τ in 𝓝 t, letI := (c τ).complexStructure.chartedSpace
      IsHolomorphicFormOn (Ω τ) {(c τ).point l}ᶜ)
    (hsm : ∀ y ∉ range fun i => (c t).point i, IsSmoothFormFamilyNear Ω t y)
    {C : ℝ → LaurentSeries ℂ}
    (hC : ∀ᶠ τ in 𝓝 t, IsFormExpansion (Ω τ) ((c τ).insertion.coord i) (C τ)) {N : ℤ}
    (hN : ∀ᶠ τ in 𝓝 t, ∀ k < N, (C τ).coeff k = 0) :
    ∃ C' E : LaurentSeries ℂ, (∀ k, HasDerivAt (fun τ => (C τ).coeff k) (C'.coeff k) t) ∧
      IsFormExpansion (formVariation Ω t V) ((c t).insertion.coord i) E ∧
      ∀ k, E.coeff k = C'.coeff k + ((k + 1 : ℤ) : ℂ) * (C t * ℓ i).coeff (k + 1) := by
  set e : OpenPartialHomeomorph T.surface.carrier ℂ := (c t).insertion.coord i
  set Φ : ℝ × ℂ → T.surface.carrier := fun b => (c b.1).coordInv i b.2
  have h0t : (0 : ℂ) ∈ e.target := zero_mem_coord_target (c t).insertion i
  have hsymm0 : e.symm 0 = (c t).point i := coord_symm_zero_eq_point (c t).insertion i
  have hP := PointedCurve.IsSmoothPath.eventually_coordInv hc t i
  -- next to the point the moving coordinate stays off the moving point
  have hoff : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), q.2 ∈ ((c q.1).insertion.coord i).target ∧
      (q.2 ≠ 0 → Φ q ≠ (c q.1).point l) := by
    rcases eq_or_ne l i with hli | hli
    · filter_upwards [hP] with q hq
      refine ⟨hq.1, fun h0 h => h0 ?_⟩
      rw [hli] at h
      exact ((c q.1).insertion.coord i).symm.injOn hq.1 (zero_mem_coord_target (c q.1).insertion i)
        (h.trans (coord_symm_zero_eq_point (c q.1).insertion i).symm)
    · have hne : Φ (t, 0) ≠ (c t).point l := fun h =>
        hli ((c t).insertion.point_injective (h.symm.trans hsymm0))
      obtain ⟨A, B, hA, hB, hiA, hlB, hAB⟩ := t2_separation hne
      filter_upwards [hP, hP.self_of_nhds.2.continuousAt.eventually (hA.mem_nhds hiA),
        (((hc.contMDiff_point l).continuous.comp continuous_fst).tendsto (t, (0 : ℂ))).eventually
          (hB.mem_nhds hlB)] with q hq hqA hqB
      refine ⟨hq.1, fun _ h => disjoint_left.1 hAB hqA ?_⟩
      show Φ q ∈ B
      rw [h]
      exact hqB
  obtain ⟨Q, hQ, hQo, hQ0⟩ := _root_.eventually_nhds_iff.1 (hP.and hoff)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hQo _ hQ0
  have htend : ∀ τ : ℝ, Tendsto ((c τ).coordInv i) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (c τ).point i) :=
    fun τ => by
      have h := tendsto_symm_nhdsNE ((c τ).insertion.coord i)
        (zero_mem_coord_target (c τ).insertion i)
      rw [coord_symm_zero_eq_point (c τ).insertion i] at h
      exact h
  obtain ⟨ε, hε, hεoff⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((htend t).eventually (eventually_notMem_of_finite
      (finite_range fun j => (c t).point j) ((c t).point i))))
  set r := min δ ε
  have hQmem : ∀ τ : ℝ, dist τ t < r → ∀ s : ℂ, ‖s‖ < r → (τ, s) ∈ Q := fun τ hτ s hs =>
    hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt (hτ.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _)))
  have hr : 0 < r := lt_min hδ hε
  set F := coordReading c i Ω
  set O : Set (ℝ × ℂ) := {q | ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ 1 F q'}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hF : ContDiffOn ℝ 1 F O := fun q hq => hq.self_of_nhds.contDiffWithinAt
  have hoffpts : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (c t).coordInv i s ∉ range fun j => (c t).point j :=
    fun s hs0 hs => hεoff (by rw [dist_zero_right]; exact hs.trans_le (min_le_right _ _)) hs0
  have hmem : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (t, s) ∈ O := fun s hs0 hs => by
    have hq := hQmem t (by rwa [dist_self]) s hs
    exact eventually_contDiffAt_coordReading (hQ _ hq).1.1
      (eventually_of_mem (hQo.mem_nhds hq) fun q hq' => (hQ q hq').1.2)
      (hsm _ (hoffpts s hs0 hs))
  have hslice : ∀ᶠ τ in 𝓝 t, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r →
      DifferentiableAt ℂ (fun x => F (τ, x)) s := by
    filter_upwards [hhol, Metric.ball_mem_nhds t hr] with τ hτ hτr s hs0 hs
    have hq := hQ _ (hQmem τ hτr s hs)
    exact (apply_eq_coordReading isOpen_compl_singleton hτ hq.1.1 (hq.2.2 hs0)).1
  have hexp : ∀ᶠ τ in 𝓝 t, (C τ).IsExpansionAtZero fun x => F (τ, x) := by
    filter_upwards [hC] with τ hτ
    let eτ : OpenPartialHomeomorph T.surface.carrier ℂ := (c τ).insertion.coord i
    obtain ⟨f, hf, hη⟩ := (hτ : IsFormExpansion (Ω τ) eτ (C τ))
    have h0 : (0 : ℂ) ∈ eτ.target := zero_mem_coord_target (c τ).insertion i
    refine hf.of_eventuallyEq ?_
    filter_upwards [(tendsto_symm_nhdsNE eτ h0).eventually hη,
      mem_nhdsWithin_of_mem_nhds (eτ.open_target.mem_nhds h0)] with s hs hst
    refine Eq.trans ?_ (hs _).symm
    show f s = f (eτ (eτ.symm s)) * coordinateDifferential eτ (eτ.symm s)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) eτ.symm s (1 : ℂ))
    rw [eτ.right_inv hst, (mfderiv_symm_coordinateDifferential (e := eτ)
      ((c τ).contMDiffOn_coord i) (bijective_coordinateDifferential_coord (c τ) i) hst).1 (1 : ℂ),
      mul_one]
  obtain ⟨C', hC', -, hC'F⟩ := exists_isExpansionAtZero_deriv hr hO hF hmem hslice hexp hN
  set v : ℂ → ℂ :=
    fun s => PointedCurve.flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s)
  have hv : (ℓ i).IsExpansionAtZero v := hV.2 i
  obtain ⟨D, hD, hDc⟩ := (hexp.self_of_nhds.mul_series hv).deriv_series
  refine ⟨C', C' + D, hC', ?_, fun k => by rw [HahnSeries.coeff_add, hDc]⟩
  refine ⟨_, hC'F.add_series hD, ?_⟩
  let := (c t).complexStructure.chartedSpace
  obtain ⟨G, -, hG⟩ := isHolomorphicFormOn_formVariation
    (fun y hy => isHolomorphicFamilyNear_of_point hc l hhol hy (hsm y hy)) hV
    e ((c t).insertion.2 i).1
  obtain ⟨U, hU, hdom, hUsm⟩ := hc.2 t i
  have hUx : ∀ᶠ y in 𝓝[≠] (c t).point i, U ∈ 𝓝 (t, y) :=
    ((Continuous.prodMk_right t).tendsto ((c t).point i)).eventually
      (eventually_mem_nhds_iff.2 hU) |>.filter_mono nhdsWithin_le_nhds
  have hcoord : Tendsto e (𝓝[≠] (c t).point i) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (e.continuousAt ((c t).insertion.2 i).2.1).tendsto
      rw [show e ((c t).insertion.point i) = 0 from ((c t).insertion.2 i).2.2] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds ((c t).insertion.2 i).2.1),
        self_mem_nhdsWithin] with y hy (hyx : y ≠ (c t).point i) h
      exact hyx (e.injOn hy ((c t).insertion.2 i).2.1
        (h.trans ((c t).insertion.2 i).2.2.symm))
  rw [hsymm0]
  filter_upwards [hUx, nhdsWithin_le_nhds (e.open_source.mem_nhds ((c t).insertion.2 i).2.1),
    eventually_notMem_of_finite (finite_range fun j => (c t).point j) ((c t).point i),
    hcoord.eventually self_mem_nhdsWithin,
    hcoord.eventually (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)),
    hcoord.eventually hv.meromorphicAt.eventually_analyticAt]
    with y hUy hy hyoff (hy0 : e y ≠ 0) hyr hyv u
  have hyr' : ‖e y‖ < r := mem_ball_zero_iff.1 hyr
  have hyo : (c t).coordInv i (e y) = y := e.left_inv hy
  have hΩy : ∀ᶠ q : ℝ × T.surface.carrier in 𝓝 (t, y), ∀ u, Ω q.1 q.2 u =
      F (q.1, (c q.1).coord i q.2) * coordinateDifferential ((c q.1).coord i) q.2 u := by
    obtain ⟨A, B, hA, hB, hyA, hlB, hAB⟩ :=
      t2_separation (show y ≠ (c t).point l from fun h => hyoff ⟨l, h.symm⟩)
    filter_upwards [continuousAt_fst.eventually hhol,
      continuousAt_fst.eventually
        (((hc.contMDiff_point l).continuous.tendsto t).eventually (hB.mem_nhds hlB)),
      continuousAt_snd.eventually (hA.mem_nhds hyA), eventually_mem_nhds_iff.2 hUy]
      with q hq hqB hqA hqU u
    have hqs : q.2 ∈ ((c q.1).insertion.coord i).source := hdom q (mem_of_mem_nhds hqU)
    have hl : (c q.1).coordInv i ((c q.1).coord i q.2) = q.2 :=
      ((c q.1).insertion.coord i).left_inv hqs
    have h := (apply_eq_coordReading (c := c) (Ω := Ω) (i := i) isOpen_compl_singleton hq
      (((c q.1).insertion.coord i).map_source hqs) (by
        show (c q.1).coordInv i ((c q.1).coord i q.2) ∈ ({(c q.1).point l}ᶜ : Set _)
        rw [hl]
        exact fun h => disjoint_left.1 hAB hqA (h ▸ hqB))).2
    have key : ∀ y, y = q.2 → (∀ u, Ω q.1 y u = F (q.1, (c q.1).coord i q.2) *
        coordinateDifferential ((c q.1).coord i) y u) → ∀ u, Ω q.1 q.2 u =
          F (q.1, (c q.1).coord i q.2) * coordinateDifferential ((c q.1).coord i) q.2 u :=
      fun y hy h => hy ▸ h
    exact key _ hl h u
  have h1 := formVariation_apply_eq (V := V) (Ω := Ω) (z := fun τ => (c τ).coord i) (e := e)
    ((c t).contMDiffOn_coord i) (bijective_coordinateDifferential_coord (c t) i)
    (t := t) (w := e y) (e.map_source hy) (by rw [e.left_inv hy]; exact hUsm.contMDiffAt hUy)
    (Eventually.of_forall fun _ => rfl) (F := F)
    ((hmem _ hy0 hyr').self_of_nhds.differentiableAt one_ne_zero)
    (hslice.self_of_nhds _ hy0 hyr') (by rw [e.left_inv hy]; exact hΩy) hyv.differentiableAt
    EventuallyEq.rfl
  rw [hG _ ⟨e.map_target (e.map_source hy), by rw [e.left_inv hy]; exact hyoff⟩] at h1
  rw [(mfderiv_symm_coordinateDifferential ((c t).contMDiffOn_coord i)
    (bijective_coordinateDifferential_coord (c t) i) (e.map_source hy)).1 (1 : ℂ), mul_one,
    e.right_inv (e.map_source hy)] at h1
  rw [hG y ⟨hy, hyoff⟩ u, h1]
  rfl

/-- **The second-kind forms along a motion**: their expansions change by
`Connection.secondKindVariation`. -/
theorem hasDerivAt_secondKind_coeff (hc : PointedCurve.IsSmoothPath c)
    (hV : PointedCurve.IsMotion c t V ℓ) {M : ℕ}
    (hM : ∀ j, ∀ k : ℤ, k < -(M : ℤ) → (ℓ j).coeff k = 0)
    {η : PointIndex T m → ℕ → ℝ → CovectorField T.surface.carrier}
    {C : PointIndex T m → ℕ → ℝ → PointIndex T m → LaurentSeries ℂ}
    (hη : ∀ i n τ, letI := (c τ).complexStructure.chartedSpace
      IsHolomorphicFormOn (η i n τ) {(c τ).point i}ᶜ ∧
        HasZeroPeriods T.surface (η i n τ) {(c τ).point i}ᶜ T.lagrangian)
    [DecidableEq (PointIndex T m)]
    (hexp : ∀ i n τ j, IsFormExpansion (η i n τ) ((c τ).insertion.coord j) (C i n τ j))
    (hpol : ∀ i n τ j, ∀ k : ℤ, k < 0 →
      (C i n τ j).coeff k = if j = i ∧ k = -((n : ℤ) + 2) then 1 else 0)
    (hsm : ∀ i n, ∀ y ∉ range fun j => (c t).point j, IsSmoothFormFamilyNear (η i n) t y)
    (i : PointIndex T m) (n : ℕ) (j : PointIndex T m) (k : ℤ) :
    HasDerivAt (fun τ => (C i n τ j).coeff k)
      ((Connection.secondKindVariation ℓ M (fun a b => C a b t) i n j).coeff k) t := by
  let := (c t).complexStructure.chartedSpace
  have : RiemannSurface T.surface.carrier := (c t).complexStructure.isRiemannSurface
  set P : CFT.InsertionData T.surface.carrier (PointIndex T m) := (c t).insertion
  have hC := (c t).complexStructure.hasRegularCharts
  have hs := (c t).complexStructure.contMDiffOn_chart
  choose C' E hC' hE hEc using fun j => exists_isFormExpansion_variation hc hV j i
    (Eventually.of_forall fun τ => (hη i n τ).1) (hsm i n)
    (Eventually.of_forall fun τ => hexp i n τ j) (N := -((n : ℤ) + 2))
    (Eventually.of_forall fun τ k hk => by
      rw [hpol i n τ j k (by omega), if_neg fun h => hk.ne h.2])
  have hC'0 : ∀ j, ∀ k < 0, (C' j).coeff k = 0 := fun j k hk =>
    (hC' j k).unique ((hasDerivAt_const t (if j = i ∧ k = -((n : ℤ) + 2) then (1 : ℂ) else 0)
      ).congr_of_eventuallyEq (.of_forall fun τ => hpol i n τ j k hk))
  have hsub : ∀ p, (range P.point)ᶜ ⊆ ({(c t).point p}ᶜ : Set T.surface.carrier) :=
    fun p x hx h => hx ⟨p, h.symm⟩
  have hη' : ∀ p r, IsHolomorphicFormOn (η p r t) (range P.point)ᶜ ∧
      HasZeroPeriods T.surface (η p r t) (range P.point)ᶜ T.lagrangian := fun p r => by
    refine ⟨fun e he => ?_, fun a ha γ hγ hr => (hη p r t).2 a ha γ hγ (hr.trans (hsub p))⟩
    obtain ⟨g, hg, hgu⟩ := (hη p r t).1 e he
    exact ⟨g, hg.mono (image_mono (inter_subset_inter_right _ (hsub p))),
      fun x hx => hgu x ⟨hx.1, hsub p hx.2⟩⟩
  have hper : HasZeroPeriods T.surface (formVariation (η i n) t V) (range P.point)ᶜ
      T.lagrangian := fun a ha γ hγ hr => by
    refine (hasDerivAt_pathIntegral_family
      (fun y hy => isHolomorphicFamilyNear_of_point hc i
        (Eventually.of_forall fun τ => (hη i n τ).1) hy (hsm i n y hy)) hV hγ.1 hγ.2.1
      hr).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hK : IsClosed (range γ) :=
      (hγ.2.1.compact_of_continuous one_ne_zero hγ.1.continuous).isClosed
    filter_upwards [((hc.contMDiff_point i).continuous.tendsto t).eventually
      (hK.isOpen_compl.mem_nhds fun h => hr h ⟨i, rfl⟩)] with τ hτ
    exact (hη i n τ).2 a ha γ hγ fun x hx h => hτ ((mem_singleton_iff.1 h) ▸ hx)
  have hE0 := expansion_eq_sum_of_form P hC hs
    (fun θ hθ h0 => eq_zero_of_hasZeroPeriods_compl (c t).complexStructure T.isIntegralLagrangian
      (finite_range _) hθ h0)
    hη' (fun p r q => hexp p r t q) (fun p r q k hk => hpol p r t q k hk)
    (isHolomorphicFormOn_formVariation (fun y hy => isHolomorphicFamilyNear_of_point hc i
      (Eventually.of_forall fun τ => (hη i n τ).1) hy (hsm i n y hy)) hV) hper
    (E := E) hE (fun q => by rw [hEc, hC'0 q _ (by norm_num)]; norm_num)
    (fun _ => M + n + 2) fun q k hk => by
      rw [hEc, hC'0 q k (by omega), zero_add, coeff_mul_eq_zero_of_lt
        (a := -((n : ℤ) + 2)) (b := -(M : ℤ))
        (fun b hb => by rw [hpol i n t q b (by omega), if_neg fun h => hb.ne h.2]) (hM q)
        (by omega), mul_zero]
  have hval : C' j = Connection.secondKindVariation ℓ M (fun a b => C a b t) i n j := by
    refine HahnSeries.ext (funext fun q => ?_)
    have h := congrArg (fun f => (f j).coeff q) hE0
    simp only [hEc, Finset.sum_apply, HahnSeries.coeff_sum, Pi.smul_apply, HahnSeries.coeff_smul,
      smul_eq_mul] at h
    simp only [Connection.secondKindVariation, Pi.sub_apply, Pi.neg_apply, HahnSeries.coeff_sub,
      HahnSeries.coeff_neg, Connection.coeff_differential, Finset.sum_apply,
      HahnSeries.coeff_sum, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, Pi.mul_apply]
    rw [mul_comm (ℓ j) (C i n t j)]
    have hsum : ∀ x, ∑ r ∈ Finset.range (M + n + 2),
        ((C' x).coeff (-((r : ℤ) + 2)) + ((-((r : ℤ) + 2) + 1 : ℤ) : ℂ) *
          (C i n t x * ℓ x).coeff (-((r : ℤ) + 2) + 1)) * (C x r t j).coeff q =
        -∑ r ∈ Finset.range (M + n + 2),
          (r + 1 : ℂ) * (ℓ x * C i n t x).coeff (-(r + 1 : ℤ)) * (C x r t j).coeff q := fun x => by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hC'0 x _ (by omega), show -((r : ℤ) + 2) + 1 = -(r + 1 : ℤ) by ring, mul_comm (ℓ x)]
      push_cast
      ring
    simp only [hsum, Finset.sum_neg_distrib] at h
    linear_combination h
  rw [← hval]
  exact hC' j k

/-- **The connection along a motion**: its series change by the diagonal of the change of the
forms. -/
theorem hasDerivAt_connection_coeff (hc : PointedCurve.IsSmoothPath c)
    (hV : PointedCurve.IsMotion c t V ℓ) {M : ℕ}
    (hM : ∀ j, ∀ k : ℤ, k < -(M : ℤ) → (ℓ j).coeff k = 0)
    {η : PointIndex T m → ℕ → ℝ → CovectorField T.surface.carrier}
    {C : PointIndex T m → ℕ → ℝ → PointIndex T m → LaurentSeries ℂ}
    (hη : ∀ i n τ, letI := (c τ).complexStructure.chartedSpace
      IsHolomorphicFormOn (η i n τ) {(c τ).point i}ᶜ ∧
        HasZeroPeriods T.surface (η i n τ) {(c τ).point i}ᶜ T.lagrangian)
    [DecidableEq (PointIndex T m)]
    (hexp : ∀ i n τ j, IsFormExpansion (η i n τ) ((c τ).insertion.coord j) (C i n τ j))
    (hpol : ∀ i n τ j, ∀ k : ℤ, k < 0 →
      (C i n τ j).coeff k = if j = i ∧ k = -((n : ℤ) + 2) then 1 else 0)
    (hsm : ∀ i n, ∀ y ∉ range fun j => (c t).point j, IsSmoothFormFamilyNear (η i n) t y)
    {σ : ℝ → PointIndex T m → LaurentSeries ℂ}
    (hσ : ∀ᶠ τ in 𝓝 t, ∀ i, ∀ k : ℕ, (σ τ i).coeff (k : ℤ) =
      6 * ∑ n ∈ Finset.range (k + 1), (n + 1 : ℂ) * (C i n τ i).coeff ((k : ℤ) - n))
    (i : PointIndex T m) (k : ℕ) :
    HasDerivAt (fun τ => (σ τ i).coeff (k : ℤ))
      (6 * ∑ n ∈ Finset.range (k + 1), (n + 1 : ℂ) *
        (Connection.secondKindVariation ℓ M (fun a b => C a b t) i n i).coeff ((k : ℤ) - n)) t :=
  ((HasDerivAt.fun_sum fun n _ => (hasDerivAt_secondKind_coeff hc hV hM hη hexp hpol hsm i n i
    ((k : ℤ) - n)).const_mul (n + 1 : ℂ)).const_mul (6 : ℂ)).congr_of_eventuallyEq
      (hσ.mono fun _ hτ => hτ i k)

/-- The forms behind the normalised connection, with their expansions at all the points. -/
theorem exists_secondKindData {c : PointedCurve T m} {σ : PointIndex T m → LaurentSeries ℂ}
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    (hσ : IsNormalisedConnectionAt c σ L) [DecidableEq (PointIndex T m)] :
    ∃ (η : PointIndex T m → ℕ → CovectorField T.surface.carrier)
      (C : PointIndex T m → ℕ → PointIndex T m → LaurentSeries ℂ),
      letI := c.complexStructure.chartedSpace
      (∀ i n, IsNormalisedSecondKind T.surface L (c.point i) (c.insertion.coord i) n
        (η i n) (C i n i)) ∧
      (∀ i n, IsHolomorphicFormOn (η i n) {c.point i}ᶜ ∧
        HasZeroPeriods T.surface (η i n) {c.point i}ᶜ L) ∧
      (∀ i n j, IsFormExpansion (η i n) (c.insertion.coord j) (C i n j)) ∧
      (∀ i n j, ∀ k : ℤ, k < 0 →
        (C i n j).coeff k = if j = i ∧ k = -((n : ℤ) + 2) then 1 else 0) ∧
      ∀ i, ∀ k : ℕ, (σ i).coeff (k : ℤ) =
        6 * ∑ n ∈ Finset.range (k + 1), (n + 1 : ℂ) * (C i n i).coeff ((k : ℤ) - n) := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface T.surface.carrier := c.complexStructure.isRiemannSurface
  choose hpt η co hη hneg hco using hσ
  let P : CFT.InsertionData T.surface.carrier (PointIndex T m) := c.insertion
  have hC : ∀ i n j, ∃ d : LaurentSeries ℂ, IsFormExpansion (η i n) (P.coord j) d ∧
      (j = i → d = co i n) ∧
      ∀ k : ℤ, k < 0 → d.coeff k = if j = i ∧ k = -((n : ℤ) + 2) then 1 else 0 := by
    intro i n j
    obtain ⟨hhol, -, hpolar, f, hf, hfη⟩ := hη i n
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨co j n, ⟨f, hf, ?_⟩, fun _ => rfl, fun k hk => by simpa using hpolar k hk⟩
      rw [coord_symm_zero_eq_point P j]
      filter_upwards [nhdsWithin_le_nhds ((P.coord j).open_source.mem_nhds (P.2 j).2.1),
        self_mem_nhdsWithin] with y hy (hyx : y ≠ P.point j) using hfη y ⟨hy, hyx⟩
    · obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P hhol
        isOpen_compl_singleton (i := j) (fun h => hji (P.point_injective h))
      exact ⟨d, hd, fun h => absurd h hji, fun k hk => by rw [hd0 k hk, if_neg fun h => hji h.1]⟩
  choose C hC hCi hCp using hC
  exact ⟨η, C, fun i n => by rw [hCi i n i rfl]; exact hη i n,
    fun i n => ⟨(hη i n).1, (hη i n).2.1⟩, hC, hCp, fun i k => by
      rw [hco i k]
      exact congrArg _ (Finset.sum_congr rfl fun n _ => by rw [hCi i n i rfl])⟩

end FarTopology.ConformalBlocks

end
