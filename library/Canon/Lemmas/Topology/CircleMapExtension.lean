import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Circle valued maps of the plane with finitely many singular points

A circle valued map on an open set of the plane, continuous off a finite set, can be changed
outside a given compact subset to one that is continuous on any given compact set off a finite
set.  On a disc the degree on the boundary circle is the sum of the degrees around the singular
points.

* `Circle.exists_extension_finite`: the extension.
* `Circle.winding`: the degree of a map on a circle of the plane.
* `Circle.winding_eq_sum`: the sum formula.
-/

open Set Metric Filter MeasureTheory Topology
open Jordan (dir)

namespace Circle

/-- A point of the circle is its own direction. -/
theorem dir_coe (u : Circle) : dir (u : ℂ) = u := by
  simpa using Jordan.dir_ofReal_mul one_pos u

/-- Every continuous map of the plane to itself is within any given distance of a continuously
differentiable one that has finitely many zeros in any given compact set. -/
theorem exists_approx_finite_zeros {T : ℂ → ℂ} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ P : ℂ → ℂ, Continuous P ∧ (∀ z, ‖P z - T z‖ < ε) ∧ (K ∩ P ⁻¹' {0}).Finite := by
  obtain ⟨Q, hQ, hQT, -⟩ := hT.exists_contDiff_approx 1 (ε := fun _ => ε / 2) continuous_const
    fun _ => half_pos hε
  have hnull : volume (Q '' {z | (fderiv ℝ Q z).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z _ => ((hQ.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz
  obtain ⟨c, hc, hreg⟩ : ∃ c ∈ ball (0 : ℂ) (ε / 2), c ∉ Q '' {z | (fderiv ℝ Q z).det = 0} := by
    by_contra! h
    exact (measure_ball_pos volume (0 : ℂ) (half_pos hε)).ne' (measure_mono_null h hnull)
  refine ⟨fun z => Q z - c, hQ.continuous.sub continuous_const, fun z => ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hc
    have h := hQT z
    rw [dist_eq_norm] at h
    calc ‖Q z - c - T z‖ = ‖(Q z - T z) - c‖ := by rw [sub_right_comm]
      _ ≤ ‖Q z - T z‖ + ‖c‖ := norm_sub_le _ _
      _ < ε := by linarith
  refine (hK.inter_right (isClosed_singleton.preimage (hQ.continuous.sub continuous_const))).finite
    (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  rw [← disjoint_iff, disjoint_principal_right]
  have hzc : Q z = c := sub_eq_zero.1 (mem_singleton_iff.1 hz.2)
  have hdet : (fderiv ℝ Q z).det ≠ 0 := fun h => hreg ⟨z, h, hzc⟩
  have hne : ∀ᶠ w in 𝓝[≠] z, Q w ≠ c :=
    ((hQ.differentiable one_ne_zero z).hasFDerivAt).eventually_ne ⟨_, fun v w => by
      simpa only [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply] using
        ((fderiv ℝ Q z).toContinuousLinearEquivOfDetNeZero hdet).antilipschitz v w⟩
  filter_upwards [hne] with w hw hmem
  exact hw (sub_eq_zero.1 (mem_singleton_iff.1 hmem.2))

/-- A circle valued map on an open set `W` of the plane, continuous off a finite set `F`, agrees
on a compact subset `A` of `W` with a map continuous on a given compact set off a finite set,
whose singular points in `A` lie in `F`. -/
theorem exists_extension_finite {W F A K : Set ℂ} {g : ℂ → Circle} (hW : IsOpen W)
    (hF : F.Finite) (hg : ContinuousOn g (W \ F)) (hA : IsCompact A) (hAW : A ⊆ W)
    (hK : IsCompact K) :
    ∃ (F' : Set ℂ) (G : ℂ → Circle), F'.Finite ∧ ContinuousOn G (K \ F') ∧ EqOn G g (A \ F) ∧
      F' ∩ A ⊆ F := by
  classical
  have hFW : (F ∩ W).Finite := hF.subset inter_subset_left
  have hrad : ∀ p ∈ F ∩ W, ∃ r, 0 < r ∧ closedBall p r ⊆ W := fun p hp =>
    nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hp.2)
  choose! r hr hrW using hrad
  -- the part of `W` on which the map is kept
  set A₁ : Set ℂ := A ∪ ⋃ p ∈ F ∩ W, closedBall p (r p)
  have hA₁ : IsCompact A₁ := hA.union (hFW.isCompact_biUnion fun p _ => isCompact_closedBall p _)
  have hA₁W : A₁ ⊆ W := union_subset hAW (iUnion₂_subset hrW)
  obtain ⟨k, hk, hA₁k, hkW⟩ := exists_compact_between hA₁ hW hA₁W
  obtain ⟨l, hl1, hl0, hlc, hlI⟩ := exists_continuous_one_zero_of_isCompact hA₁
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hA₁k)
  have hsupp : ∀ x, l x ≠ 0 → x ∈ k := fun x hx =>
    interior_subset (not_not.1 fun h => hx (hl0 h))
  -- the target of the approximation
  set L : Set ℂ := k \ ⋃ p ∈ F ∩ W, ball p (r p)
  have hL : IsCompact L := hk.diff (isOpen_biUnion fun p _ => isOpen_ball)
  have hLF : L ⊆ W \ F := fun x hx => ⟨hkW hx.1, fun hxF =>
    hx.2 (mem_iUnion₂.2 ⟨x, ⟨hxF, hkW hx.1⟩, mem_ball_self (hr x ⟨hxF, hkW hx.1⟩)⟩)⟩
  obtain ⟨T, hT⟩ := ContinuousMap.exists_restrict_eq hL.isClosed
    (⟨fun x => (g x : ℂ), continuous_subtype_val.comp
      ((hg.mono hLF).domRestrict)⟩ : C(L, ℂ))
  obtain ⟨P, hP, hPT, hP0⟩ := exists_approx_finite_zeros T.continuous
    (show (0 : ℝ) < 1 / 2 by norm_num) hK
  set h : ℂ → ℂ := fun x => (l x : ℂ) * (g x : ℂ) + (1 - l x : ℝ) * P x with hdef
  set F' : Set ℂ := (F ∩ W) ∪ (K ∩ P ⁻¹' {0} ∩ {x | l x = 0})
  have hne : ∀ x ∈ K \ F', h x ≠ 0 := by
    intro x hx h0
    rcases eq_or_ne (l x) 0 with hl | hl
    · refine hx.2 (Or.inr ⟨⟨hx.1, ?_⟩, hl⟩)
      simpa [hdef, hl] using h0
    rcases eq_or_ne (l x) 1 with hl' | hl'
    · simp [hdef, hl'] at h0
    have hxL : x ∈ L := ⟨hsupp x hl, fun hmem => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hmem
      exact hl' (hl1 (Or.inr (mem_iUnion₂.2 ⟨p, hp, ball_subset_closedBall hxp⟩)))⟩
    have hTx : T x = g x := congrArg (fun f : C(L, ℂ) => f ⟨x, hxL⟩) hT
    have he : (1 - l x : ℝ) * (P x - g x) = -(g x : ℂ) := by
      simp only [hdef] at h0
      push_cast at h0 ⊢
      linear_combination h0
    have h1 := congrArg norm he
    rw [norm_mul, Complex.norm_real, norm_neg, Circle.norm_coe, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hlI x).2)] at h1
    have h2 := hPT x
    rw [hTx] at h2
    nlinarith [(hlI x).1, norm_nonneg (P x - g x)]
  have hcont : ContinuousOn h (K \ F') := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxk : x ∈ k
    · have hxF : x ∈ W \ F := ⟨hkW hxk, fun hxF => hx.2 (Or.inl ⟨hxF, hkW hxk⟩)⟩
      have hga : ContinuousAt g x := hg.continuousAt ((hW.sdiff hF.isClosed).mem_nhds hxF)
      exact ((Complex.continuous_ofReal.comp l.continuous).continuousAt.mul
        (continuous_subtype_val.continuousAt.comp hga)).add
        ((Complex.continuous_ofReal.comp (continuous_const.sub l.continuous)).continuousAt.mul
          hP.continuousAt)
    · refine hP.continuousAt.congr ?_
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hxk] with y hy
      have : l y = 0 := not_not.1 fun h => hy (hsupp y h)
      simp [hdef, this]
  refine ⟨F', fun x => dir (h x), hFW.union (hP0.subset inter_subset_left), ?_, ?_, ?_⟩
  · exact Jordan.continuousOn_dir.comp hcont fun x hx => hne x hx
  · intro x hx
    have hlx : l x = 1 := hl1 (Or.inl hx.1)
    simp [hdef, hlx, dir_coe]
  · rintro x ⟨hx | hx, hxA⟩
    · exact hx.1
    · exact absurd (hx.2.symm.trans (hl1 (Or.inl hxA))) zero_ne_one

open scoped Classical in
/-- The degree of a circle valued map of the plane on the circle of centre `p` and radius `r`,
`0` if it is not continuous there. -/
noncomputable def winding (g : ℂ → Circle) (p : ℂ) (r : ℝ) : ℤ :=
  if h : Continuous fun u : Circle => g (p + r * u) then degree ⟨_, h⟩ else 0

variable {g g' : ℂ → Circle} {p q : ℂ} {r R : ℝ}

/-- The points of a circle. -/
theorem add_mul_mem_sphere (hr : 0 ≤ r) (u : Circle) : p + r * u ∈ sphere p r := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- A map continuous on a circle gives a continuous loop. -/
theorem continuous_loop (hr : 0 ≤ r) (hg : ContinuousOn g (sphere p r)) :
    Continuous fun u : Circle => g (p + r * u) :=
  hg.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val))
    fun u => add_mul_mem_sphere hr u

/-- The winding as a degree. -/
theorem winding_eq_degree (hr : 0 ≤ r) (hg : ContinuousOn g (sphere p r)) :
    winding g p r = degree ⟨_, continuous_loop hr hg⟩ :=
  dif_pos _

/-- The winding depends only on the values on the circle. -/
theorem winding_congr (hr : 0 ≤ r) (h : EqOn g g' (sphere p r)) :
    winding g p r = winding g' p r := by
  have e : (fun u : Circle => g (p + r * u)) = fun u : Circle => g' (p + r * u) :=
    funext fun u => h (add_mul_mem_sphere hr u)
  rw [winding, winding]
  by_cases hc : Continuous fun u : Circle => g (p + r * u)
  · rw [dif_pos hc, dif_pos (e ▸ hc)]
    simp only [e]
  · rw [dif_neg hc, dif_neg (e ▸ hc)]

/-- Concentric circles with a continuous map in between have one winding. -/
theorem winding_eq_of_continuousOn_annulus (hr : 0 ≤ r) (hrR : r ≤ R)
    (hg : ContinuousOn g (closedBall p R \ ball p r)) : winding g p r = winding g p R := by
  have hsub : ∀ s, r ≤ s → s ≤ R → sphere p s ⊆ closedBall p R \ ball p r := fun s h1 h2 x hx => by
    rw [mem_sphere] at hx
    simp [hx, h1, h2]
  rw [winding_eq_degree hr (hg.mono (hsub r le_rfl hrR)),
    winding_eq_degree (hr.trans hrR) (hg.mono (hsub R hrR le_rfl))]
  refine degree_eq_of_homotopic ⟨{
    toFun := fun x => g (p + (((1 - (x.1 : ℝ)) * r + x.1 * R : ℝ) : ℂ) * x.2)
    continuous_toFun := hg.comp_continuous (by fun_prop) fun x => ?_
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simp }⟩
  have h0 := x.1.2.1
  have h1 := x.1.2.2
  exact hsub _ (by nlinarith) (by nlinarith)
    (add_mul_mem_sphere (by nlinarith) x.2)

/-- A map continuous on a closed disc does not wind around it. -/
theorem winding_eq_zero (hr : 0 ≤ r) (hg : ContinuousOn g (closedBall p r)) :
    winding g p r = 0 := by
  rw [← winding_eq_of_continuousOn_annulus le_rfl hr (hg.mono sdiff_subset),
    winding_eq_degree le_rfl (hg.mono fun x hx => by
      rw [mem_sphere] at hx
      simp [hx, hr])]
  have e : (⟨fun u : Circle => g (p + (0 : ℝ) * u), continuous_loop le_rfl (hg.mono fun x hx => by
      rw [mem_sphere] at hx
      simp [hx, hr])⟩ : C(Circle, Circle)) = ContinuousMap.const Circle (g p) := by
    ext u
    simp
  rw [e, degree_const]

/-- Windings add under pointwise products. -/
theorem winding_mul_zpow (hr : 0 ≤ r) (hg : ContinuousOn g (sphere p r))
    (hg' : ContinuousOn g' (sphere p r)) (k : ℤ) :
    winding (fun z => g z * g' z ^ k) p r = winding g p r + k * winding g' p r := by
  rw [winding_eq_degree hr hg, winding_eq_degree hr hg',
    winding_eq_degree hr (g := fun z => g z * g' z ^ k)
      (hg.mul ((continuous_zpow k).comp_continuousOn hg'))]
  have h := degree_zpow_mul_zpow ⟨_, continuous_loop hr hg⟩ ⟨_, continuous_loop hr hg'⟩ 1 k
  simp only [zpow_one, one_mul] at h
  exact h

/-- The direction from a point is continuous away from it. -/
theorem continuousOn_dir_sub (q : ℂ) : ContinuousOn (fun z => dir (z - q)) {q}ᶜ :=
  Jordan.continuousOn_dir.comp (continuousOn_id.sub continuousOn_const) fun _ hz =>
    sub_ne_zero.2 hz

/-- The direction from a point inside a circle winds once around it. -/
theorem winding_dir_sub_of_mem_ball (hq : q ∈ ball p r) :
    winding (fun z => dir (z - q)) p r = 1 := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hq)
  have hne : ∀ (t : unitInterval) (u : Circle), p + r * u ≠ p + (t : ℝ) * (q - p) := by
    intro t u h
    have h1 := congrArg norm (add_left_cancel h)
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg t.2.1, ← dist_eq_norm] at h1
    nlinarith [t.2.2, dist_nonneg (x := q) (y := p), mem_ball.1 hq]
  rw [winding_eq_degree hr.le ((continuousOn_dir_sub q).mono fun z hz hzq => by
    rw [mem_singleton_iff.1 hzq, mem_sphere] at hz
    exact (mem_ball.1 hq).ne hz)]
  rw [← degree_id]
  refine degree_eq_of_homotopic ⟨{
    toFun := fun x => dir (p + r * x.2 - (p + ((1 - x.1 : ℝ) : ℂ) * (q - p)))
    continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x =>
      sub_ne_zero.2 (by simpa using hne (unitInterval.symm x.1) x.2)
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simp [Jordan.dir_ofReal_mul hr] }⟩

/-- The direction from a point outside a circle does not wind around it. -/
theorem winding_dir_sub_of_notMem (hr : 0 ≤ r) (hq : q ∉ closedBall p r) :
    winding (fun z => dir (z - q)) p r = 0 :=
  winding_eq_zero hr ((continuousOn_dir_sub q).mono fun _ hz hzq => hq (hzq ▸ hz))

/-- A map that does not wind around a circle extends continuously inside it. -/
theorem exists_extension_disc (hr : 0 < r) (hg : ContinuousOn g (sphere p r))
    (h0 : winding g p r = 0) :
    ∃ G : ℂ → Circle, ContinuousOn G (closedBall p r) ∧ EqOn G g (ball p r)ᶜ := by
  classical
  rw [winding_eq_degree hr.le hg] at h0
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero h0
  set G₀ : ℂ → Circle := fun z => Circle.exp (‖z - p‖ / r * φ (dir (z - p)))
  have heq : EqOn G₀ g (sphere p r) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hz0 : z - p ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact hr.ne')
    have := hφ (dir (z - p))
    simp only [ContinuousMap.coe_mk] at this
    simp only [G₀, hz, div_self hr.ne', one_mul, ← this]
    congr 1
    rw [← hz, Jordan.norm_mul_dir hz0, add_sub_cancel]
  have hG₀ : Continuous G₀ := by
    refine Circle.exp.continuous.comp (continuous_iff_continuousAt.2 fun z => ?_)
    rcases eq_or_ne z p with rfl | hz
    · obtain ⟨C, hC⟩ := (isCompact_range φ.continuous).isBounded.exists_norm_le
      rw [ContinuousAt, show ‖z - z‖ / r * φ (dir (z - z)) = 0 by simp]
      refine squeeze_zero_norm (a := fun w => ‖w - z‖ / r * C) (fun w => ?_) ?_
      · rw [norm_mul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le)]
        exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (by positivity)
      · have : Continuous fun w : ℂ => ‖w - z‖ / r * C := by fun_prop
        simpa using this.tendsto z
    · exact ((continuous_id.sub continuous_const).norm.div_const r).continuousAt.mul
        (φ.continuous.continuousAt.comp
          ((continuousOn_dir_sub p).continuousAt (isOpen_compl_singleton.mem_nhds hz)))
  refine ⟨fun z => if z ∈ ball p r then G₀ z else g z, ?_, fun z hz => if_neg hz⟩
  refine hG₀.continuousOn.congr fun z hz => ?_
  by_cases h : z ∈ ball p r
  · exact if_pos h
  · rw [if_neg h, heq (mem_sphere.2 (le_antisymm (mem_closedBall.1 hz) (not_lt.1 h)))]

/-- The winding on the boundary of a disc is the sum of the windings around the singular
points. -/
theorem winding_eq_sum (F : Finset ℂ) {ρ : ℂ → ℝ} {g : ℂ → Circle} (hR : 0 ≤ R)
    (hg : ContinuousOn g (closedBall q R \ F)) (hρ : ∀ p ∈ F, 0 < ρ p)
    (hball : ∀ p ∈ F, closedBall p (ρ p) ⊆ ball q R)
    (hF : ∀ p ∈ F, ∀ p' ∈ F, p' ∈ closedBall p (ρ p) → p' = p) :
    winding g q R = ∑ p ∈ F, winding g p (ρ p) := by
  classical
  induction F using Finset.induction_on generalizing g with
  | empty => simpa using winding_eq_zero hR (by simpa using hg)
  | @insert a F ha ih =>
    have hρa : 0 < ρ a := hρ a (Finset.mem_insert_self a F)
    have haq : a ∈ ball q R := hball a (Finset.mem_insert_self a F) (mem_closedBall_self hρa.le)
    -- a smaller disc about `a` that misses the others
    obtain ⟨s, hs, hsρ, hsF⟩ : ∃ s, 0 < s ∧ s ≤ ρ a ∧
        ∀ p ∈ F, Disjoint (closedBall a s) (closedBall p (ρ p)) := by
      have hopen : IsOpen (⋃ p ∈ F, closedBall p (ρ p))ᶜ :=
        (F.finite_toSet.isClosed_biUnion fun p _ => isClosed_closedBall).isOpen_compl
      have hmem : a ∈ (⋃ p ∈ F, closedBall p (ρ p))ᶜ := fun h => by
        obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 h
        exact ha (hF p (Finset.mem_insert_of_mem hp) a (Finset.mem_insert_self a F) hap ▸ hp)
      obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
      exact ⟨min s (ρ a), lt_min hs hρa, min_le_right _ _, fun p hp =>
        disjoint_left.2 fun x hx hx' => hsub (closedBall_subset_closedBall (min_le_left _ _) hx)
          (mem_iUnion₂.2 ⟨p, hp, hx'⟩)⟩
    set k := winding g a s
    have hsub : closedBall a s ⊆ ball q R :=
      (closedBall_subset_closedBall hsρ).trans (hball a (Finset.mem_insert_self a F))
    have hsp : ∀ p ∈ F, ∀ x ∈ closedBall a s, x ≠ p := fun p hp x hx hxp =>
      disjoint_left.1 (hsF p hp) (hxp ▸ hx)
        (mem_closedBall_self (hρ p (Finset.mem_insert_of_mem hp)).le)
    have hgs : ContinuousOn g (sphere a s) := hg.mono fun x hx =>
      ⟨ball_subset_closedBall (hsub (sphere_subset_closedBall hx)), by
        simpa [ne_of_mem_sphere hx hs.ne'] using fun h =>
          hsp x h x (sphere_subset_closedBall hx) rfl⟩
    have hfull : winding g a (ρ a) = k := by
      refine (winding_eq_of_continuousOn_annulus hs.le hsρ (hg.mono fun x hx => ?_)).symm
      refine ⟨ball_subset_closedBall (hball a (Finset.mem_insert_self a F) hx.1), fun hxF => ?_⟩
      have := hF a (Finset.mem_insert_self a F) x hxF hx.1
      exact hx.2 (this ▸ mem_ball_self hs)
    have hd : ∀ {S : Set ℂ}, a ∉ S → ContinuousOn (fun z => dir (z - a)) S := fun hS =>
      (continuousOn_dir_sub a).mono fun z hz hza => hS (hza ▸ hz)
    set h : ℂ → Circle := fun z => g z * dir (z - a) ^ (-k)
    have hh0 : winding h a s = 0 := by
      rw [winding_mul_zpow hs.le hgs (hd fun h => by simp [hs.ne] at h) (-k),
        winding_dir_sub_of_mem_ball (mem_ball_self hs)]
      ring
    obtain ⟨G, hG, hGh⟩ := exists_extension_disc hs (g := h) (hgs.mul
      ((continuous_zpow (-k)).comp_continuousOn (hd fun h => by simp [hs.ne] at h))) hh0
    have hhc : ContinuousOn h ((closedBall q R \ F) \ ball a s) := by
      refine (hg.mono fun x hx => ⟨hx.1.1, ?_⟩).mul
        ((continuous_zpow (-k)).comp_continuousOn (hd fun h => h.2 (mem_ball_self hs)))
      simp only [Finset.coe_insert, mem_insert_iff, not_or]
      exact ⟨fun he => hx.2 (he ▸ mem_ball_self hs), hx.1.2⟩
    have hGc : ContinuousOn G (closedBall q R \ F) := by
      intro x hx
      by_cases hxb : x ∈ closedBall a s
      · rcases (mem_closedBall.1 hxb).lt_or_eq with hlt | heq
        · exact (hG.continuousAt (closedBall_mem_nhds_of_mem (mem_ball.2 hlt))).continuousWithinAt
        · have hxs : x ∉ ball a s := fun h => (mem_ball.1 h).ne heq
          refine ((hG x hxb).union ((hhc x ⟨hx, hxs⟩).congr (fun y hy => hGh hy.2)
            (hGh hxs))).mono fun y hy => ?_
          by_cases hy' : y ∈ ball a s
          · exact Or.inl (ball_subset_closedBall hy')
          · exact Or.inr ⟨hy, hy'⟩
      · refine ((hhc x ⟨hx, fun h => hxb (ball_subset_closedBall h)⟩).congr
          (fun y hy => hGh hy.2)
          (hGh fun h => hxb (ball_subset_closedBall h))).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨(closedBall a s)ᶜ, isClosed_closedBall.isOpen_compl, hxb,
          fun y hy => ⟨hy.2, fun h => hy.1 (ball_subset_closedBall h)⟩⟩
    have hsum := ih hGc (fun p hp => hρ p (Finset.mem_insert_of_mem hp))
      (fun p hp => hball p (Finset.mem_insert_of_mem hp))
      fun p hp p' hp' => hF p (Finset.mem_insert_of_mem hp) p' (Finset.mem_insert_of_mem hp')
    have hout : ∀ x ∈ sphere q R, x ∉ ball a s := fun x hx h =>
      (mem_ball.1 (hsub (ball_subset_closedBall h))).ne (mem_sphere.1 hx)
    have hgR : ContinuousOn g (sphere q R) := hg.mono fun x hx => ⟨sphere_subset_closedBall hx,
      fun hxF => (mem_ball.1 (hball x hxF (mem_closedBall_self (hρ x hxF).le))).ne
        (mem_sphere.1 hx)⟩
    rw [winding_congr hR fun x hx => hGh (hout x hx), winding_mul_zpow hR hgR
      (hd fun h => hout a h (mem_ball_self hs)) (-k), winding_dir_sub_of_mem_ball haq] at hsum
    rw [Finset.sum_insert ha, hfull,
      show winding g q R = k + ∑ p ∈ F, winding G p (ρ p) by linear_combination hsum]
    refine congrArg (k + ·) (Finset.sum_congr rfl fun p hp => ?_)
    have hρp := hρ p (Finset.mem_insert_of_mem hp)
    have hap : a ∉ closedBall p (ρ p) := disjoint_left.1 (hsF p hp) (mem_closedBall_self hs.le)
    have hgp : ContinuousOn g (sphere p (ρ p)) := hg.mono fun x hx =>
      ⟨ball_subset_closedBall (hball p (Finset.mem_insert_of_mem hp) (sphere_subset_closedBall hx)),
        fun hxF => ne_of_mem_sphere hx hρp.ne'
          (hF p (Finset.mem_insert_of_mem hp) x hxF (sphere_subset_closedBall hx))⟩
    rw [winding_congr hρp.le fun x hx => hGh fun h =>
        disjoint_left.1 (hsF p hp) (ball_subset_closedBall h) (sphere_subset_closedBall hx),
      winding_mul_zpow hρp.le hgp (hd fun h => hap (sphere_subset_closedBall h)) (-k),
      winding_dir_sub_of_notMem hρp.le hap, mul_zero, add_zero]

end Circle
