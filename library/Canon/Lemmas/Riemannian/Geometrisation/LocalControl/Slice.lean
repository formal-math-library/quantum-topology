/-
The slice at the last surgery that touched a set, and bounds read in slices.
-/
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# The last surgery that touched a set

Either every point of a set of the last stage of a history is unscathed back to a time, or there is
a last surgery after that time that made a point of the set; then all points of the set lie in the
slice at that surgery. On an open set the scalar curvature and the metric of a slice are read in
the family of the history.

* `Riemannian.Coord.scal_eq_of_eventuallyEq`, `derivSq_eq_of_eventuallyEq`: they are local.
* `Riemannian.Surgery.History.IsBubblingOff.forall_isUnscathed_or_exists_surgery`: the dichotomy.
* `Riemannian.Surgery.History.IsSlice.scal_le`: a bound along the trajectories holds in a slice.
* `Riemannian.Surgery.History.IsSlice.comapForm_le`: the metric of the slice against the present.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {g g' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U U' : Set (Space n)}
  {y : Space n}

theorem pullsBackNear_id_of_eventuallyEq (h : g =ᶠ[𝓝 y] g') : PullsBackNear g g' id y := by
  filter_upwards [h] with z hz u v
  rw [hz, fderiv_id]
  rfl

/-- The scalar curvature depends only on the metric near the point. -/
theorem scal_eq_of_eventuallyEq (hg : IsMetricOn g U) (hy : y ∈ U) (hg' : IsMetricOn g' U')
    (hy' : y ∈ U') (h : g =ᶠ[𝓝 y] g') : scal g y = scal g' y :=
  scal_pullback (τ := id) hg hg' hy (U' := U') hy' contDiffAt_id
    (pullsBackNear_id_of_eventuallyEq h)

/-- The derivatives of the curvature depend only on the metric near the point. -/
theorem derivSq_eq_of_eventuallyEq (hg : IsMetricOn g U) (hy : y ∈ U) (hg' : IsMetricOn g' U')
    (hy' : y ∈ U') (h : g =ᶠ[𝓝 y] g') (k : ℕ) : derivSq g k y = derivSq g' k y :=
  derivSq_pullback (τ := id) hg hg' hy (U' := U') hy' contDiffAt_id
    (pullsBackNear_id_of_eventuallyEq h) k

end Coord

namespace Surgery

open Coord (Space)

/-- The derivatives of the curvature of a pullback by an immersion. -/
theorem derivSq_pullback_of_contMDiffOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {U : Set (Space n)} (hU : IsOpen U) {φ : Space n → M}
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) {y : Space n} (hy : y ∈ U)
    (k : ℕ) : Coord.derivSq (pullback g φ) k y = Global.derivSq g k (φ y) := by
  have he := chart_mem_atlas (Space n) (φ y)
  have hs := mem_chart_source (Space n) (φ y)
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hy he hs
  rw [Global.derivSq_eq g he hs k]
  exact Coord.derivSq_pullback (τ := chartAt (Space n) (φ y) ∘ φ)
    (isMetricOn_pullback_of_injective_mfderiv g hU hφ hinj) (isMetricOn_chartMetric g he) hy
    ((chartAt (Space n) (φ y)).map_source hs) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp k

namespace History

universe u

variable {P : SurgeryParams}

/-- A slice of the history before a surgery, at a time up to it, is one after it. -/
theorem IsSlice.comp_surgery {A₀ B : Stage.{u}} {H : History A₀}
    {old : OpenPartialHomeomorph B.space.carrier A₀.space.carrier} (hs : IsSurgery P A₀ B old)
    {U : Set B.space.carrier} (hU : U ⊆ old.source) {s t : ℝ} (ht : t ≤ B.start) {A : Stage.{u}}
    {Φ : OpenPartialHomeomorph A₀.space.carrier A.space.carrier}
    (hA : H.IsSlice (old '' U) s t A Φ) :
    (History.surgery H B old).IsSlice U s t A (old.trans Φ) where
  subset_source x hx := ⟨hU hx, hA.subset_source ⟨x, hx, rfl⟩⟩
  contMDiffOn := hA.contMDiffOn.comp (hs.contMDiffOn_old.mono inter_subset_left) fun _ hz => hz.2
  contMDiffOn_symm := hs.contMDiffOn_old_symm.comp (hA.contMDiffOn_symm.mono inter_subset_left)
    fun _ hz => hz.2
  mem := hA.mem
  start_lt := hA.start_lt
  family_eq φ y hφ hy := by
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) old (φ y) :=
      (hs.contMDiffOn_old.contMDiffAt (old.open_source.mem_nhds (hU hy))).mdifferentiableAt
        (by simp)
    have hrec := hA.family_eq (old ∘ φ) y (hd.comp y hφ) ⟨φ y, hy, rfl⟩
    rcases ht.lt_or_eq with hlt | rfl
    · rw [show (History.surgery H B old).family φ t = H.family (old ∘ φ) t from if_neg hlt.not_ge,
        hrec]
      rfl
    · rw [show (History.surgery H B old).family φ B.start = pullback (B.metric B.start) φ from
        if_pos le_rfl]
      rw [show H.family (old ∘ φ) B.start = pullback (A₀.metric B.start) (old ∘ φ) from
        H.family_eq_of_start_le (hs.time_eq ▸ A₀.start_lt_finish.le) _] at hrec
      refine Eq.trans (pullback_comp_eq hd hφ fun v w => ?_).symm hrec
      have hiso := hs.isometry (φ y) (hU hy) v w
      rw [← hs.time_eq] at hiso
      exact hiso
  exists_history := by
    obtain ⟨H', h1, h2, h3, h4, h5⟩ := hA.exists_history
    exact ⟨H', fun P hb => h1 P hb.1, fun p hp => h2 p hp.1,
      fun q x hx r hr hq => h3 q (old x) ⟨x, hx, rfl⟩ r hr (hq.2 (hr.trans_le ht) (hU hx)),
      fun C x hx r hr hC => h4 C (old x) ⟨x, hx, rfl⟩ r hr
        (hC.2.resolve_left (hr.trans_le ht).not_ge).2,
      fun x hx r hr => ⟨fun hn => Or.inr ⟨hr.trans_le ht, hU hx,
          (h5 (old x) ⟨x, hx, rfl⟩ r hr).1 hn⟩,
        fun C hC hC' => History.scalLEBack_surgery_of_old hs ht (hU hx) hC fun h =>
          (h5 (old x) ⟨x, hx, rfl⟩ r hr).2 C h hC'⟩⟩

/-- **The last surgery that made a point of a set.** Either the points of a set are unscathed back
to `s`, or after `s` there is a surgery, the last one to make one of them, back to which all are
unscathed and at which they lie in the slice. -/
theorem IsBubblingOff.forall_isUnscathed_or_exists_surgery {S : Stage.{u}} {H : History S}
    (h : H.IsBubblingOff P) (U : Set S.space.carrier) {s : ℝ} (hs0 : 0 ≤ s) :
    (∀ x ∈ U, H.IsUnscathed s x) ∨
      ∃ (A' A : Stage.{u}) (old : OpenPartialHomeomorph A.space.carrier A'.space.carrier)
        (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier),
        IsSurgery P A' A old ∧ A.IsValid P ∧ s < A.start ∧ A.start < S.finish ∧
        (∀ x ∈ U, H.IsUnscathed A.start x) ∧ H.IsSlice U A.start A.start A Φ ∧
        ∃ x ∈ U, Φ x ∉ old.source := by
  induction H with
  | start S => exact Or.inl fun x _ => h.1.trans_le hs0
  | @surgery A₀ H B old ih =>
    obtain ⟨hH, hsurg, hB⟩ := h
    rcases le_or_gt B.start s with hBs | hBs
    · exact Or.inl fun _ _ => Or.inl hBs
    by_cases hU : U ⊆ old.source
    · rcases ih hH (old '' U) with h1 | ⟨A', A, o, Φ, h1, h2, h3, h4, h5, h6, z, hz, hzo⟩
      · exact Or.inl fun x hx => Or.inr ⟨hU hx, h1 _ ⟨x, hx, rfl⟩⟩
      · have ht : A.start < B.start := h4.trans_eq hsurg.time_eq.symm
        obtain ⟨x, hx, rfl⟩ := hz
        exact Or.inr ⟨A', A, o, old.trans Φ, h1, h2, h3, ht.trans B.start_lt_finish,
          fun w hw => Or.inr ⟨hU hw, h5 _ ⟨w, hw, rfl⟩⟩, h6.comp_surgery hsurg hU ht.le, x, hx,
          hzo⟩
    · obtain ⟨x, hx, hxo⟩ := not_subset.1 hU
      exact Or.inr ⟨A₀, B, old, OpenPartialHomeomorph.refl _, hsurg, hB, hBs, B.start_lt_finish,
        fun _ _ => Or.inl le_rfl,
        isSlice_refl U (left_mem_Icc.2 B.start_lt_finish.le) fun h => absurd h (lt_irrefl _),
        x, hx, hxo⟩

variable {S A : Stage.{u}} {H : History S} {U : Set S.space.carrier} {s t : ℝ}
  {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} {φ : Space 3 → S.space.carrier}
  {V : Set (Space 3)}

/-- Through an immersion into the points of a slice the composite is an immersion. -/
theorem IsSlice.contMDiffOn_comp (hA : H.IsSlice U s t A Φ) (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) (hmaps : MapsTo φ V U) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ ∘ φ) V ∧
      (∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ ∘ φ) z)) ∧
      ∀ z ∈ V, H.family φ t z = pullback (A.metric t) (Φ ∘ φ) z := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hA.contMDiffOn.comp hφ fun z hz => hA.subset_source (hmaps hz), fun z hz => ?_,
    fun z hz => hA.family_eq φ z ((hφ.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt hne)
      (hmaps hz)⟩
  have hm : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hA.contMDiffOn.mdifferentiableOn hne, hA.contMDiffOn_symm.mdifferentiableOn hne⟩
  have hz' := hA.subset_source (hmaps hz)
  rw [mfderiv_comp z (hm.mdifferentiableAt hz')
    ((hφ.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt hne)]
  exact (hm.mfderiv_injective hz').comp (hinj z hz)

/-- **Scalar curvature and curvature of the family are those of a slice.** -/
theorem IsSlice.scal_family (hA : H.IsSlice U s t A Φ) (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) (hmaps : MapsTo φ V U)
    (hG : IsMetricOn (H.family φ t) V) {z : Space 3} (hz : z ∈ V) :
    Coord.scal (H.family φ t) z = Global.scal (A.metric t) (Φ (φ z)) ∧
      ∀ k, Coord.derivSq (H.family φ t) k z = Global.derivSq (A.metric t) k (Φ (φ z)) := by
  obtain ⟨hc, hi, hf⟩ := hA.contMDiffOn_comp hV hφ hinj hmaps
  have hp := isMetricOn_pullback_of_injective_mfderiv (A.metric t) hV hc hi
  have he : H.family φ t =ᶠ[𝓝 z] pullback (A.metric t) (Φ ∘ φ) :=
    eventually_of_mem (hV.mem_nhds hz) hf
  exact ⟨(Coord.scal_eq_of_eventuallyEq hG hz hp hz he).trans
      (scal_pullback_of_contMDiffOn _ hV hc hi hz),
    fun k => (Coord.derivSq_eq_of_eventuallyEq hG hz hp hz he k).trans
      (derivSq_pullback_of_contMDiffOn _ hV hc hi hz k)⟩

/-- **The curvature of the family.** Where `R ≤ 2 Q` along the trajectories back to `s ≥ 0` and
`Q (1 + s) ≥ 1`, pinching gives `|Rm| ≤ (36 + 6 e⁴) Q` for the family. -/
theorem IsBubblingOff.derivSq_family_le (h : H.IsBubblingOff P) {Q : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ S.finish) (hQ : 1 ≤ Q * (1 + s))
    (hB : ∀ x ∈ U, H.ScalLEBack s (fun _ => 2 * Q) x) (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) (hmaps : MapsTo φ V U)
    {u : ℝ} (hu : u ∈ Icc s S.finish) {z : Space 3} (hz : z ∈ V) :
    Coord.derivSq (H.family φ u) 0 z ≤ ((36 + 6 * Real.exp 4) * Q) ^ 2 := by
  have hG := h.isFlowOn_family hV hφ hinj fun w hw => (hB _ (hmaps hw)).isUnscathed
  obtain ⟨σ, hσ, -, hscal⟩ := h.exists_isSlice hs0 hs fun x hx => (hB x hx).isUnscathed
  have hGu : IsMetricOn (H.family φ u) V := by simpa [max_eq_right hu.1] using hG.isMetricOn u
  rw [((hσ u hu).scal_family hV hφ hinj hmaps hGu hz).2 0]
  obtain ⟨H', hH', -⟩ := (hσ u hu).exists_history
  have hQ0 : 0 ≤ Q := (pos_of_mul_pos_left (one_pos.trans_le hQ) (by linarith)).le
  exact ((hH' P h).isValid.pinched u (hσ u hu).mem).derivSq_zero_le_of_scal_le
    (hs0.trans hu.1) (hQ.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hQ0))
    ((hscal _ (hmaps hz) _).1 (hB _ (hmaps hz)) u hu)

/-- The parametrisation of the part of an open set in the domain of a chart. -/
theorem exists_chart_immersion (hU : IsOpen U) {x : S.space.carrier} (hx : x ∈ U) :
    ∃ V : Set (Space 3), IsOpen V ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chartAt (Space 3) x).symm V ∧
      (∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (chartAt (Space 3) x).symm z)) ∧
      MapsTo (chartAt (Space 3) x).symm V U ∧ chartAt (Space 3) x x ∈ V ∧
      V ⊆ (chartAt (Space 3) x).target := by
  set e := chartAt (Space 3) x
  have he : e ∈ atlas (Space 3) S.space.carrier := chart_mem_atlas _ _
  refine ⟨e.target ∩ e.symm ⁻¹' U, e.isOpen_inter_preimage_symm hU,
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).mono
      inter_subset_left,
    fun z hz => (mdifferentiable_of_mem_atlas (I := 𝓡 3) he).symm.mfderiv_injective hz.1,
    fun z hz => hz.2, ⟨e.map_source (mem_chart_source _ x), ?_⟩, inter_subset_left⟩
  show e.symm (e x) ∈ U
  rwa [e.left_inv (mem_chart_source _ x)]

/-- **A bound along the trajectories holds in a slice**, on an open set. -/
theorem IsSlice.scal_le (hA : H.IsSlice U s t A Φ) (h : H.IsBubblingOff P) (hU : IsOpen U)
    {B : ℝ → ℝ} (hs0 : 0 ≤ s) (ht : t ∈ Icc s S.finish) (hB : ∀ x ∈ U, H.ScalLEBack s B x)
    {x : S.space.carrier} (hx : x ∈ U) : Global.scal (A.metric t) (Φ x) ≤ B t := by
  obtain ⟨σ, hσ, -, hscal⟩ :=
    h.exists_isSlice hs0 (ht.1.trans ht.2) fun x hx => (hB x hx).isUnscathed
  obtain ⟨V, hV, hφ, hinj, hmaps, hxV, -⟩ := exists_chart_immersion hU hx
  have hG : IsMetricOn (H.family (chartAt (Space 3) x).symm t) V := by
    simpa [max_eq_right ht.1] using
      (h.isFlowOn_family hV hφ hinj fun w hw => (hB _ (hmaps hw)).isUnscathed).isMetricOn t
  have h1 := (hA.scal_family hV hφ hinj hmaps hG hxV).1
  have h2 := ((hσ t ht).scal_family hV hφ hinj hmaps hG hxV).1
  rw [(chartAt (Space 3) x).left_inv (mem_chart_source _ x)] at h1 h2
  rw [← h1, h2]
  exact (hscal x hx B).1 (hB x hx) t ht

/-- **A slice against the present.** On an open set where `R ≤ 2 Q` along the trajectories back to
`s ≥ 0`, with `Q (1 + s) ≥ 1`, the metric of a slice at `s` and the present metric differ at most
by the factor `exp (6 (36 + 6 e⁴) Q (t - s))`. -/
theorem IsSlice.comapForm_le (hA : H.IsSlice U s s A Φ) (h : H.IsBubblingOff P) (hU : IsOpen U)
    {Q : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ S.finish) (hQ : 1 ≤ Q * (1 + s))
    (hB : ∀ x ∈ U, H.ScalLEBack s (fun _ => 2 * Q) x) {x : S.space.carrier} (hx : x ∈ U)
    (v : TangentSpace (𝓡 3) x) :
    Global.comapForm (A.metric s) Φ x v v ≤
        Real.exp (6 * ((36 + 6 * Real.exp 4) * Q) * (S.finish - s)) *
          (S.metric S.finish).inner x v v ∧
      (S.metric S.finish).inner x v v ≤
        Real.exp (6 * ((36 + 6 * Real.exp 4) * Q) * (S.finish - s)) *
          Global.comapForm (A.metric s) Φ x v v := by
  obtain ⟨V, hV, hφ, hinj, hmaps, hxV, hVt⟩ := exists_chart_immersion hU hx
  set e := chartAt (Space 3) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  set L := (36 + 6 * Real.exp 4) * Q with hL
  have hflow := h.isFlowOn_family hV hφ hinj fun w hw => (hB _ (hmaps hw)).isUnscathed
  have hC : ∀ u ∈ Icc s S.finish, Coord.compSq (H.family e.symm (max s u))
      (Coord.ricComp (H.family e.symm (max s u))) (e x) ≤ 3 ^ 2 * L ^ 2 := fun u hu => by
    refine (Coord.compSq_covIter_ricComp_le (hflow.isMetricOn u) hxV 0).trans ?_
    rw [max_eq_right hu.1]
    exact mul_le_mul_of_nonneg_left (h.derivSq_family_le hs0 hs hQ hB hV hφ hinj hmaps hu hxV)
      (sq_nonneg _)
  have hQ0 : 0 ≤ Q := (pos_of_mul_pos_left (one_pos.trans_le hQ) (by linarith)).le
  have hsqrt : 2 * √((3 : ℝ) ^ 2 * L ^ 2) = 6 * L := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq three_pos.le,
      Real.sqrt_sq (by rw [hL]; positivity)]
    ring
  have hm := mdifferentiable_of_mem_atlas (I := 𝓡 3) (chart_mem_atlas (Space 3) x)
  obtain ⟨w, rfl⟩ : ∃ w : Space 3, mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w = v := by
    refine (hm.symm.mfderiv_bijective (x := e x) (e.map_source hxe)).surjective v |>.imp ?_
    exact fun _ h => h
  have h1 : H.family e.symm (max s s) (e x) w w = Global.comapForm (A.metric s) Φ x
      (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w) (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w) := by
    rw [max_self, (hA.contMDiffOn_comp hV hφ hinj hmaps).2.2 (e x) hxV]
    show (A.metric s).inner ((Φ ∘ e.symm) (e x)) _ _ = _
    rw [Function.comp_apply, mfderiv_comp (e x) ((hA.contMDiffOn.contMDiffAt
      (Φ.open_source.mem_nhds (hA.subset_source (hmaps hxV)))).mdifferentiableAt (by simp))
      (hm.symm.mdifferentiableAt (e.map_source hxe)), e.left_inv hxe, Global.comapForm_apply]
    rfl
  have h2 : H.family e.symm (max s S.finish) (e x) w w = (S.metric S.finish).inner x
      (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w) (mfderiv (𝓡 3) (𝓡 3) e.symm (e x) w) := by
    rw [max_eq_right hs, History.family_eq_of_start_le S.start_lt_finish.le]
    show (S.metric S.finish).inner (e.symm (e x)) _ _ = _
    rw [e.left_inv hxe]
    rfl
  have k1 := hflow.apply_le_exp_mul subset_rfl hxV hC (right_mem_Icc.2 hs) (left_mem_Icc.2 hs) w
  have k2 := hflow.apply_le_exp_mul subset_rfl hxV hC (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) w
  simp only [hsqrt, h1, h2] at k1 k2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs)] at k1
  rw [abs_of_nonneg (sub_nonneg.2 hs)] at k2
  exact ⟨k1, k2⟩

end History

end Surgery

end Riemannian
