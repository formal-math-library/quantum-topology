/-
The positions of the zeros of trajectories near a rigid current.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisDisc
import Canon.Lemmas.SeibergWitten.VortexPosition.CloseZeros
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentChart
import Canon.Lemmas.SeibergWitten.VortexPosition.LimitMoves
import Canon.Lemmas.SeibergWitten.VortexPosition.Shift
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeZeros
import Canon.Lemmas.Topology.MetricSpace.NearlyFarthest

/-!
# The positions of the zeros

Let the zeros of trajectories for the parameters `r n` converge to a rigid current. We move the
trajectories in time so that they have a zero on a line across the current. Then their zeros are
within `o(1 / √(r n))` of the current, at all times.

## Main result

* `SeibergWitten.VortexPosition.exists_forall_dist_le`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Metric Set
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul)

section Frame

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}

/-- Zeros are small. -/
private theorem mem_smallSet_of_eq_zero {p : ℝ × Y} (h : alphaPath he u v z p.1 p.2 = 0) :
    p ∈ smallSet he u v z := by
  change ‖_‖ ^ 2 < (3 / 4 : ℝ)
  rw [h, norm_zero]
  norm_num

/-- Larger constants. -/
private theorem IsThickPath.mono [MeasurableSpace Y] [BorelSpace Y] {E E' r : ℝ} (hE : E ≤ E')
    (hr : 0 ≤ r) (h : IsThickPath he u v b E r z) : IsThickPath he u v b E' r z where
  toIsPath := h.toIsPath
  exists_le := h.exists_le
  energy_le s := (h.energy_le s).trans (mul_le_mul_of_nonneg_right hE hr)
  mass_le s := (h.mass_le s).trans hE

end Frame

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hn hP hL hJ

/-- **A line across a rigid current**: near some point the direction of time is neither tangent to
the current nor to a line across it. -/
theorem exists_isAxisChart_line : ∃ K Ψ J, ∃ x₁ : ℂ,
    IsAxisChart (P.isLocalFrameOn 0) v K (simplePart (R.current k).toCurrent) Ψ J ∧
      ∀ (s t : ℝ) (c : ℂ), boxQuaternion (P.isLocalFrameOn 0) Ψ 0 (c, t * x₁) = s →
        s = 0 ∧ t = 0 := by
  obtain ⟨z, hz, h1⟩ := exists_forall_curveDeriv_ne hα hn hP hL hJ R k
  let C := R.current k
  have hu := C.isTamedCurve
  have hZ {w : C.graphCurve.Domain} (hw : w ∈ C.graphCurve.interior) :
      C.graphCurve.map w ∈ simplePart C.toCurrent := C.currentWeight_eq_one (mem_image_of_mem _ hw)
  obtain ⟨K, Ψ, J', h0, h⟩ := exists_isAxisChart_simplePart hP R k (hZ hz)
  have hb : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨A, hA⟩ := h.isBox.exists_equiv hb
  obtain ⟨y, hy⟩ : ∃ y, boxDeriv Ψ 0 y = (1, 0) := ⟨A.symm (1, 0), by
    rw [← hA]
    exact A.apply_symm_apply _⟩
  have hy2 : y.2 ≠ 0 := fun h2 => by
    have := hu.2.1
    obtain ⟨a, ha⟩ := h.exists_curveDeriv_eq (hu.2.2.2.2.1.contMDiffAt
      (hu.isOpen_interior.mem_nhds hz)) (C.injective_curveDeriv z hz) h0
        ((hu.isOpen_interior.eventually_mem hz).mono fun w hw => hZ hw) y.1
    exact h1 a (ha.trans (hy ▸ congrArg _ (Prod.ext rfl h2.symm)))
  refine ⟨K, Ψ, J', I * y.2, h, fun s t c hs => ?_⟩
  have h2 := h.norm_le 0 hb ((c, t * (I * y.2)) - s • y)
  rw [map_sub, map_smul, hs, boxQuaternion_eq_ofReal hy, Quaternion.smul_coe, mul_one, sub_self,
    norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h2
  have h3 : (t * I) * y.2 = s * y.2 := by
    rw [mul_assoc]
    exact congrArg Prod.snd h2
  have h4 := mul_right_cancel₀ hy2 h3
  simpa using And.intro (congrArg re h4).symm (congrArg im h4)

variable [ConnectedSpace Y] [Fintype ι] [MeasurableSpace Y] [BorelSpace Y] {E₀ : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (h : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E₀ r a z (R.upper k).1.1
    (R.lower k).1.1 (R.current k).toCurrent) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}

include h

/-- **All zeros are near the current**, at all times. -/
theorem eventually_forall_exists_dist_le (hκ : Continuous κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : ℝ × Y,
      alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (p.1 + a n) p.2 = 0 →
        ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
          dist (p.1, κ p.2) (q.1, κ q.2) ≤ ε := by
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h1
  choose p hp hp' using h1
  obtain ⟨ψ, hψ, y, hy, h2⟩ := h.exists_tendsto hP.isReebFrame.isContactForm hφ (q := p)
    fun n => mem_smallSet_of_eq_zero (hp n)
  have h3 := (hκ.tendsto y).comp hy
  have key {σ : ℤˣ} (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * (p (ψ n)).1) atTop atTop)
      (h0 : cylinderWeight (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (0, y) ≠ 0) :
      False := by
    obtain ⟨D, hD, hyD⟩ := cylinderWeight_ne_zero_iff.1 h0
    obtain ⟨i, rfl⟩ : ∃ i, (T i).orbit = D := by
      split_ifs at hD
      exacts [hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL) hD,
        hP.exists_orbit_eq_of_mem hα (R.lower k).1.2.1.1 ((R.lower k).2.trans hL) hD]
    have hU : {q : ℝ × Y | dist (0, κ y) (q.1, κ q.2) < ε / 2} ∈ 𝓝 (0, y) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
    obtain ⟨n, ⟨q, hq, hq0⟩, h4⟩ := ((eventually_exists_currentWeight_raise_ne_zero hα hn hP hL hJ R
      k (Finsupp.mem_support_iff.1 hD) ht hyD hU).and
        (h3.eventually (ball_mem_nhds _ (half_pos hε)))).exists
    have h5 : max (dist 0 q.1) (dist (κ y) (κ q.2)) < ε / 2 := hq
    obtain ⟨h5, h6⟩ := max_lt_iff.1 h5
    refine (hp' (ψ n) _ hq0).not_ge (max_le ?_ ?_)
    · have h7 : dist (p (ψ n)).1 (q.1 + (p (ψ n)).1) = dist 0 q.1 := by simp [dist_eq_norm]
      exact h7.trans_le (by linarith)
    · exact ((dist_triangle _ (κ y) _).trans (add_le_add h4.le h6.le)).trans_eq (add_halves ε)
  rcases h2 with ⟨t, ht, h0⟩ | ⟨ht, h0⟩ | ⟨ht, h0⟩
  · have h4 := (ht.prodMk_nhds h3).eventually (ball_mem_nhds _ hε)
    obtain ⟨n, hn⟩ := h4.exists
    exact (hp' (ψ n) _ h0).not_gt hn
  · exact key (σ := 1) (by simpa using ht) h0
  · exact key (σ := -1) (by simpa using ht) (by rwa [if_neg (by decide)])

variable {E : ℝ} {δ : ℕ → ℝ}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  (hz : ∀ n, IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 E (r n) (z n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδr : ∀ n, 1 ≤ E * δ n * √(r n))
  (hS : ∀ n (p : ℝ × Y),
    alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (p.1 + a n) p.2 = 0 →
      ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧ dist (p.1, κ p.2) (q.1, κ q.2) ≤ δ n)

include hκ hz hδ hδ0 hδr hS

/-- If the zeros are within `o(δ n)` of the simple part on compact sets, they are near the current
everywhere. -/
private theorem exists_dist_lt_of_simplePart
    (hQ : ∀ Q, IsCompact Q → (∀ w ∈ Q, currentWeight (R.current k).toCurrent w ≤ 1) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ w ∈ Q,
        alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (w.1 + a n) w.2 = 0 →
          ∃ q ∈ simplePart (R.current k).toCurrent, dist (w.1, κ w.2) (q.1, κ q.2) ≤ ε * δ n)
    {p : ℕ → ℝ × Y} (hp : ∀ n,
      alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) ((p n).1 + a n) (p n).2 = 0) :
    ∃ n q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
      dist ((p n).1, κ (p n).2) (q.1, κ q.2) ≤ 1 / 4 * δ n := by
  have hR := hP.isReebFrame
  have hα' := hR.isContactForm
  have hX := isTamedStructure_leftMul hR
  let C := R.current k
  have hT := HasTamedIndex.isTamedCurrent C.hasTamedIndex
  have hO {m : GeneratorBelow α Γ L} {D : Set Y} (hD : D ∈ m.1.1.support) : ∃ i, (T i).orbit = D :=
    hP.exists_orbit_eq_of_mem hα m.1.2.1.1 (m.2.trans hL) hD
  obtain ⟨ψ, hψ, y, hy, h1⟩ := h.exists_tendsto hα' strictMono_id (q := p)
    fun n => mem_smallSet_of_eq_zero (hp n)
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  rcases h1 with ⟨t, ht, h0⟩ | h1
  · by_cases h2 : currentWeight C.toCurrent (t, y) ≤ 1
    · have hΩ : IsOpen {p | currentWeight C.toCurrent p ≤ 1} := isOpen_iff_eventually.2 fun p hp =>
        (hT.eventually_currentWeight_le hα' p).mono fun q hq => hq.trans hp
      obtain ⟨Q, hQc, hyQ, hQ1⟩ := exists_compact_subset hΩ h2
      obtain ⟨n, h3, h5⟩ := ((hψ.tendsto_atTop.eventually (hQ Q hQc hQ1 _ h4)).and
        ((ht.prodMk_nhds hy).eventually (mem_interior_iff_mem_nhds.1 hyQ))).exists
      obtain ⟨q, hq, hqp⟩ := h3 _ h5 (hp _)
      exact ⟨_, q, hq.trans_ne one_ne_zero, hqp⟩
    · obtain ⟨D, hD, hyD, hD1⟩ := C.exists_mem_of_one_lt hα' (not_le.1 h2)
      have hD' := (C.rest_le hα' hX D).1
      obtain ⟨i, rfl⟩ := hO (m := R.upper k)
        (Finsupp.mem_support_iff.2 (one_pos.trans (hD1.trans_le hD')).ne')
      obtain ⟨S, U, hU, h3⟩ := exists_forall_dist_le_of_tube hα hn hP hL hJ R k h hκ (i := i)
        (.inl (hD1.trans_le hD')) hδ hδ0 hδr hQ
      obtain ⟨n, h3, h5⟩ := ((hψ.tendsto_atTop.eventually (h3 _ h4)).and
        (hy.eventually (nhds_le_nhdsSet hyD hU))).exists
      exact ⟨_, h3 _ h5 (.inr (Finsupp.mem_support_iff.1 hD)) (hp _)⟩
  have key {σ : ℤˣ} (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * (p (ψ n)).1) atTop atTop)
      (h0 : cylinderWeight (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (0, y) ≠ 0) :
      ∃ n q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
        dist ((p n).1, κ (p n).2) (q.1, κ q.2) ≤ 1 / 4 * δ n := by
    obtain ⟨D, hD, hyD⟩ := cylinderWeight_ne_zero_iff.1 h0
    obtain ⟨i, rfl⟩ : ∃ i, (T i).orbit = D := by
      split_ifs at hD
      exacts [hO hD, hO hD]
    by_cases h2 : (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit = 1
    · have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
        (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
      have hnd (y : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
        ((P.datum 0).field_ne_zero y)
      have hi0 : (T i).orbit ∈ Manifold3.reebOrbits α' := by
        split_ifs at hD
        exacts [hT.isOrbitSet.1 _ hD, hT.isOrbitSet.2 _ hD]
      have hdisj {j : ι} (hj : (T j).orbit ≠ (T i).orbit) :
          Disjoint ((T i).image (T i).radius) (T j).orbit :=
        (hP.isFlatBelow.disjoint (i := i) (j := j) fun h => hj (h ▸ rfl)).mono_right
          (image_mono fun x hx => by simpa [show x.2 = 0 from hx] using (T j).radius_pos)
      have hOU : (T i).orbit ⊆ (T i).image (T i).radius :=
        image_mono fun x hx => by simpa [show x.2 = 0 from hx] using (T i).radius_pos
      have hi : (T i).IsNondegenerate := fun w hw hp =>
        hP.isFlatBelow.isNondegenerate i 1 one_pos w hw (by simpa using hp)
      obtain ⟨φ, hφ, h3⟩ := exists_subseq_end (C := (T i).orbit) (U := (T i).image (T i).radius)
        hdir hnd contMDiff_const hR hκ (h.comp_add hR hψ tendsto_const_nhds) (fun n => hz (ψ n))
        (hδ.comp hψ.tendsto_atTop) (fun n => hδr (ψ n)) (fun n p hp => hS (ψ n) p (by
          simpa using hp)) rfl hi0 h2 ((T i).isOpen_image (P.isLocalFrameOn 0) le_rfl) hOU
        (fun D hD hne => by
          obtain ⟨j, rfl⟩ : ∃ j, (T j).orbit = D := by
            split_ifs at hD
            exacts [hO hD, hO hD]
          exact hdisj hne)
        (fun x hx => by
          by_contra! h3
          obtain ⟨D, hD, hxD, hD1⟩ := C.exists_mem_of_one_lt hα' h3
          obtain ⟨hD2, hD3⟩ := C.rest_le hα' hX D
          obtain ⟨j, rfl⟩ := hO (m := R.upper k)
            (Finsupp.mem_support_iff.2 (one_pos.trans (hD1.trans_le hD2)).ne')
          refine disjoint_left.1 (hdisj fun hj => ?_) hx hxD
          rw [hj] at hD1 hD2 hD3
          split_ifs at h2 <;> omega)
        ht (fun x hx => exists_tendstoAxisChart_simplePart hα hP hL R k h2 ht hx)
        fun V hV hb K Ψ J' hΨ => exists_eq_of_isNormalSolution_cylinder hR.dotProduct_self
          (hP.isAdapted i) hi subset_rfl hV hb hΨ
            ((hΨ.mem_iff 0 (mem_ball_self two_pos)).2 rfl).2
      have h5 : Tendsto (fun n => (n, ((0 : ℝ), (p (ψ (φ n))).2))) atTop (atTop ×ˢ 𝓝 (0, y)) :=
        tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds (hy.comp hφ.tendsto_atTop))
      obtain ⟨n, hn⟩ := (h5.eventually (h3 y hyD _ h4)).exists
      obtain ⟨q, hq, hqp⟩ := hn (by simpa using hp (ψ (φ n)))
      exact ⟨ψ (φ n), q, hq.trans_ne one_ne_zero, by simpa using hqp⟩
    · have h3 : 1 < (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit := by
        have := Finsupp.mem_support_iff.1 hD
        omega
      obtain ⟨S, U, hU, h5⟩ := exists_forall_dist_le_of_tube hα hn hP hL hJ R k h hκ (i := i) (by
        split_ifs at h3
        exacts [.inl h3, .inr h3]) hδ hδ0 hδr hQ
      obtain ⟨n, h5, h6, h7⟩ := ((hψ.tendsto_atTop.eventually (h5 _ h4)).and
        ((hy.eventually (nhds_le_nhdsSet hyD hU)).and (ht.eventually_gt_atTop S))).exists
      refine ⟨_, h5 _ h6 (.inl (h7.trans_le ((le_abs_self _).trans_eq ?_))) (hp _)⟩
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rcases h1 with ⟨ht, h0⟩ | ⟨ht, h0⟩
  · exact key (σ := 1) (by simpa using ht) h0
  · exact key (σ := -1) (by simpa using ht) (by rwa [if_neg (by decide)])

omit hz hδ hδ0 hδr hS in
/-- **The positions of the zeros**: after small moves they are within `o(1 / √r)` of the current. -/
theorem exists_forall_dist_le : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ η > 0, ∀ᶠ n in atTop,
    ∀ p : ℝ × Y,
      alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (p.1 + (a n + s n)) p.2 = 0 →
        ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
          dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n) := by
  have hR := hP.isReebFrame
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hnd (y : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero y)
  obtain ⟨K, Ψ, J', x₁, hΨ, hx₁⟩ := exists_isAxisChart_line hα hn hP hL hJ R k
  obtain ⟨s, t, hs, ht, h0⟩ := h.exists_eq_zero hdir hnd hR hΨ hx₁
  refine ⟨s, hs, fun η hη => ?_⟩
  by_contra hcon
  have h1 {ε : ℝ} (hε : 0 < ε) := eventually_forall_exists_dist_le hα hn hP hL hJ R k
    (h.comp_add hR strictMono_id hs) hκ.1.continuous hε
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    ((h1 one_pos).and (h.eventually_isThickPath.and (h.tendsto_atTop.eventually_gt_atTop 0))))
  -- zeros that are nearly farthest from the current
  let F (p : ℝ × Y) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, κ p.2)
  let A : Set (ℝ × Y) := {q | currentWeight (R.current k).toCurrent q ≠ 0}
  let B (n : ℕ) : Set (ℝ × Y) := {p | alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z (φ n))
    (p.1 + (a (φ n) + s (φ n))) p.2 = 0}
  have h3 (n : ℕ) : ∃ δ, η / √(r (φ n)) ≤ δ ∧ (∃ p ∈ B n, ∀ q ∈ A, δ / 2 ≤ dist (F p) (F q)) ∧
      ∀ p ∈ B n, ∃ q ∈ A, dist (F p) (F q) ≤ δ := by
    obtain ⟨h3, h4, -, h5⟩ := h2 n
    push Not at h3
    exact exists_half_le_dist (div_pos hη (Real.sqrt_pos.2 h5)) h4 h3
  choose δ hδη hp hS using h3
  choose p hp hp' using hp
  have hδ0 (n : ℕ) : 0 < δ n := (div_pos hη (Real.sqrt_pos.2 (h2 n).2.2.2)).trans_le (hδη n)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_order.2 ⟨fun c hc => .of_forall fun n =>
    hc.trans (hδ0 n), fun c hc => by
      filter_upwards [hφ.tendsto_atTop.eventually (h1 (ε := c / 3) (by positivity))] with n hn
      obtain ⟨q, hq, hqp⟩ := hn (p n) (hp n)
      linarith [hp' n q hq, show dist (F (p n)) (F q) ≤ c / 3 from hqp]⟩
  have hz (n : ℕ) : IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 (max E₀ (1 / η))
      (r (φ n)) (z (φ n)) := (h2 n).2.2.1.mono (le_max_left _ _) (h2 n).2.2.2.le
  have hδr (n : ℕ) : 1 ≤ max E₀ (1 / η) * δ n * √(r (φ n)) := by
    have h4 := (div_le_iff₀ (Real.sqrt_pos.2 (h2 n).2.2.2)).1 (hδη n)
    rw [mul_assoc]
    exact (one_div_mul_cancel hη.ne').symm.trans_le
      (mul_le_mul (le_max_right _ _) h4 hη.le (le_max_of_le_right (by positivity)))
  have h4 := h.comp_add hR hφ (hs.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hQ⟩ := exists_subseq_simplePart hdir hnd contMDiff_const hR hκ h4 hz hδ hδ0 hδr hS
    (fun p hp => exists_isAxisChart_simplePart hP R k hp)
    (fun V hV hb => exists_eq_sub_of_isNormalSolution hα hn hP hL hJ R k hV hb) hΨ hx₁
    (ht.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually h0)
  obtain ⟨n, q, hq, hqp⟩ := exists_dist_lt_of_simplePart hα hn hP hL hJ R k
    (h4.comp_add hR hψ tendsto_const_nhds) hκ (fun n => hz (ψ n)) (hδ.comp hψ.tendsto_atTop)
    (fun n => hδ0 (ψ n)) (fun n => hδr (ψ n)) (fun n p hp => hS (ψ n) p (by simpa [B] using hp))
    (fun Q hQc hQ1 ε hε => by simpa using hQ Q hQc hQ1 ε hε) (p := p ∘ ψ)
    fun n => by simpa [B] using hp (ψ n)
  have h5 : dist (F (p (ψ n))) (F q) ≤ 1 / 4 * δ (ψ n) := hqp
  linarith [hp' (ψ n) q hq, hδ0 (ψ n)]

end SeibergWitten.VortexPosition
