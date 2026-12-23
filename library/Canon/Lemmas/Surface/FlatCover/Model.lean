/-
The flat structure of a transverse pair of measured foliations near its special points.
-/
import Canon.Surface.MeasuredFoliationPair
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stars and squares of a pair of measured foliations

At a special point (a singular point or a puncture) with `p` prongs the coordinate `h` of the
foliations has `h ^ p` equal to the square of every natural coordinate up to a constant, so the
maps `z ↦ h⁻¹ (‖z‖ ^ (2 / p) exp (2 i (arg z + θ) / p))` are natural after a turn by `θ`.  For
`θ = k π / 2` these are the quarters of the star of the point.

* `Surface.flatStarMap`: the map `z ↦ ‖z‖ ^ (2 / p) exp (2 i (arg z + θ) / p)`.
* `Surface.FlatStars`: a choice of disjoint stars of the special points.
* `Surface.FlatStars.exists_flatStars`: stars exist.
* `Surface.FlatStars.exists_compact`, `Surface.FlatStars.exists_square`: the surface is compact
  away from the stars of its punctures, and has squares away from all stars.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Surface

/-- The map `z ↦ ‖z‖ ^ (2 / p) exp (2 i (arg z + θ) / p)`. -/
noncomputable def flatStarMap (p : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (2 / p : ℝ) : ℝ) : ℂ) * exp (((2 * (z.arg + θ) / p : ℝ) : ℂ) * I)

variable {p : ℕ}

/-- The star map multiplies norms by the exponent `2 / p`. -/
theorem norm_starMap (θ : ℝ) (z : ℂ) : ‖flatStarMap p θ z‖ = ‖z‖ ^ (2 / p : ℝ) := by
  rw [flatStarMap, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The `p`-th power of the map is the square of the turned argument. -/
theorem starMap_pow (hp : p ≠ 0) (θ : ℝ) (z : ℂ) :
    flatStarMap p θ z ^ p = (exp (θ * I) * z) ^ 2 := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h1 : (‖z‖ ^ (2 / p : ℝ)) ^ p = ‖z‖ ^ 2 := by
    rw [← Real.rpow_natCast (‖z‖ ^ (2 / p : ℝ)), ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hp), Real.rpow_two]
  have h2 : (p : ℂ) * (((2 * (z.arg + θ) / p : ℝ) : ℂ) * I) =
      2 * ((z.arg : ℂ) * I) + 2 * ((θ : ℂ) * I) := by
    push_cast
    field_simp
  rw [flatStarMap, mul_pow, ← exp_nat_mul, h2, ← ofReal_pow, h1, exp_add]
  have h3 : ∀ w : ℂ, exp (2 * w) = exp w ^ 2 := fun w => by rw [← exp_nat_mul]; norm_num
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [h3, h3, ofReal_pow]
  ring

/-- The star map has no other zero than the origin. -/
theorem starMap_ne_zero (θ : ℝ) {z : ℂ} (hz : z ≠ 0) : flatStarMap p θ z ≠ 0 :=
  norm_ne_zero_iff.1 (by
    rw [norm_starMap]; exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _).ne')

/-- The star map is continuous on the slit plane. -/
theorem continuousAt_starMap (θ : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (flatStarMap p θ) z := by
  have h1 : ContinuousAt (fun w : ℂ => ‖w‖ ^ (2 / p : ℝ)) z :=
    continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 (slitPlane_ne_zero hz)))
  have h2 : ContinuousAt (fun w : ℂ => 2 * (w.arg + θ) / (p : ℝ)) z :=
    (((continuousAt_arg hz).add continuousAt_const).const_mul 2).div_const _
  exact (continuous_ofReal.continuousAt.comp h1).mul
    ((continuous_ofReal.continuousAt.comp h2).mul continuousAt_const).cexp

/-- The closed quarter disc lies in the slit plane. -/
theorem quarterDisc_subset_slitPlane (r : ℝ) : quarterDisc r ⊆ slitPlane := by
  rintro z ⟨h1, h2, h0, -⟩
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr fun h' => h0 (Complex.ext h.symm h')

/-- A rotation by quarter turns is a power of `i`. -/
theorem exp_int_mul_pi_div_two (k : ℤ) : exp (((k * (π / 2) : ℝ) : ℂ) * I) = I ^ k := by
  rw [show ((k * (π / 2) : ℝ) : ℂ) * I = (k : ℂ) * ((π : ℂ) / 2 * I) by push_cast; ring,
    exp_int_mul, exp_pi_div_two_mul_I]

/-- Every nonzero value is taken on some quarter. -/
theorem exists_starMap_eq (hp : p ≠ 0) {u : ℂ} (hu : u ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : ‖u‖ < s ^ (2 / p : ℝ)) :
    ∃ k : ℤ, ∃ z ∈ quarterDisc s, flatStarMap p (k * (π / 2)) z = u := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  let φ : ℝ := p * u.arg / 2
  let k : ℤ := ⌊φ / (π / 2)⌋
  let α : ℝ := φ - k * (π / 2)
  have hα : 0 ≤ α ∧ α < π / 2 := by
    have h1 := Int.floor_le (φ / (π / 2))
    have h2 := Int.lt_floor_add_one (φ / (π / 2))
    have hπ : (0 : ℝ) < π / 2 := by positivity
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    refine ⟨sub_nonneg.2 h1, ?_⟩
    simp only [α, k]
    linarith
  let ρ : ℝ := ‖u‖ ^ (p / 2 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _
  let z : ℂ := ρ * exp (α * I)
  have hzn : ‖z‖ = ρ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hρ.le, mul_one]
  have hza : z.arg = α := by
    rw [arg_real_mul _ hρ, arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos, hα.1, hα.2]
  refine ⟨k, z, ⟨?_, ?_, fun h0 => hρ.ne' (by rw [← hzn, h0, norm_zero]), ?_⟩, ?_⟩
  · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_nonneg hρ.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα.2.le⟩)
  · rw [im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg hρ.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [Real.pi_pos]))
  · rw [hzn]
    calc ρ < (s ^ (2 / p : ℝ)) ^ (p / 2 : ℝ) :=
          Real.rpow_lt_rpow (norm_nonneg _) h (by positivity)
      _ = s := by rw [← Real.rpow_mul hs]; field_simp; exact Real.rpow_one s
  · rw [flatStarMap, hzn, hza, ← Real.rpow_mul (norm_nonneg _)]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I u]
    congr 1
    · field_simp
      rw [Real.rpow_one]
    · congr 2
      simp only [α, φ]
      push_cast
      field_simp
      ring

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The special points of a pair of foliations in the closed surface: singular points and
punctures. -/
def flatSpecial (F : TransverseMeasuredFoliations ι) : Set Sbar :=
  ι '' F.singular ∪ (range ι)ᶜ

/-- Disjoint stars of the special points of a pair of foliations, each read in the coordinate
of the special point. -/
structure FlatStars (F : TransverseMeasuredFoliations ι) where
  /-- The number of prongs. -/
  prong : flatSpecial F → ℕ
  /-- The coordinate of the special point. -/
  star : flatSpecial F → OpenPartialHomeomorph Sbar ℂ
  /-- The radius of the stars, in the natural parameter. -/
  radius : ℝ
  /-- The natural map near a special point, for every turn. -/
  branch : flatSpecial F → ℝ → ℂ → S
  one_le_prong : ∀ q, 1 ≤ prong q
  three_le_prong : ∀ q : flatSpecial F, (q : Sbar) ∈ ι '' F.singular → 3 ≤ prong q
  radius_pos : 0 < radius
  mem_source : ∀ q : flatSpecial F, (q : Sbar) ∈ (star q).source
  apply_self : ∀ q : flatSpecial F, star q q = 0
  ball_subset : ∀ q, closedBall 0 (radius ^ (2 / prong q : ℝ)) ⊆ (star q).target
  disjoint : Pairwise fun q q' => Disjoint (star q).source (star q').source
  sq_eq : ∀ q, ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ (star q).source →
    ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = star q (ι w) ^ prong q
  ι_branch : ∀ q θ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < radius →
    ι (branch q θ z) = (star q).symm (flatStarMap (prong q) θ z)

namespace FlatStars

variable {F : TransverseMeasuredFoliations ι}

/-- Stars exist on a punctured surface. -/
theorem exists_flatStars [T2Space Sbar] (hι : (range ι)ᶜ.Finite) : Nonempty (FlatStars F) := by
  classical
  have hfin : (flatSpecial F).Finite := (F.finite_singular.image ι).union hι
  have : Finite (flatSpecial F) := hfin.to_subtype
  choose p h hp1 hp3 hsrc hzero hsq using fun q : flatSpecial F => F.prongs q q.2
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  let e : flatSpecial F → OpenPartialHomeomorph Sbar ℂ := fun q =>
    (h q).restrOpen (U q) (hU q).2
  have hemem : ∀ q : flatSpecial F, (q : Sbar) ∈ (e q).source := fun q => ⟨hsrc q, (hU q).1⟩
  have he0 : ∀ q : flatSpecial F, e q q = 0 := fun q => hzero q
  have htgt : ∀ q : flatSpecial F, ∃ R > 0, closedBall (0 : ℂ) R ⊆ (e q).target := fun q =>
    nhds_basis_closedBall.mem_iff.1 ((e q).open_target.mem_nhds
      (he0 q ▸ (e q).map_source (hemem q)))
  choose R hR hRsub using htgt
  obtain ⟨r, hr, hrR⟩ : ∃ r > 0, ∀ q, r ^ (2 / p q : ℝ) ≤ R q := by
    rcases isEmpty_or_nonempty (flatSpecial F) with hE | hE
    · exact ⟨1, one_pos, isEmptyElim⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q => R q ^ (p q / 2 : ℝ)
    refine ⟨R q₀ ^ (p q₀ / 2 : ℝ), Real.rpow_pos_of_pos (hR q₀) _, fun q => ?_⟩
    have hp : (p q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by linarith [hp1 q])
    calc (R q₀ ^ (p q₀ / 2 : ℝ)) ^ (2 / p q : ℝ) ≤ (R q ^ (p q / 2 : ℝ)) ^ (2 / p q : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hR q₀).le _) (hq₀ q) (by positivity)
      _ = R q := by rw [← Real.rpow_mul (hR q).le]; field_simp; exact Real.rpow_one _
  have hd : Pairwise fun q q' => Disjoint (e q).source (e q').source := fun q q' hqq =>
    (hUd q.2 q'.2 (fun he => hqq (Subtype.ext he))).mono inter_subset_right inter_subset_right
  -- the image of a punctured disc is in the surface
  have hrange : ∀ (q : flatSpecial F) u, u ≠ 0 → u ∈ (e q).target →
      (e q).symm u ∈ range ι := by
    intro q u hu hut
    by_contra hx
    have hxq : (⟨_, Or.inr hx⟩ : flatSpecial F) = q := by
      by_contra hne
      exact disjoint_left.1 (hd hne) (hemem _) ((e q).map_target hut)
    refine hu ?_
    rw [← (e q).right_inv hut, ← he0 q]
    exact congrArg (e q) (congrArg Subtype.val hxq)
  have hnonempty : flatSpecial F → Nonempty S := fun q => by
    obtain ⟨x, -⟩ := hrange q (R q : ℂ) (ofReal_ne_zero.2 (hR q).ne')
      (hRsub q (by simp [abs_of_pos (hR q)]))
    exact ⟨x⟩
  refine ⟨{
    prong := p
    star := e
    radius := r
    branch := fun q θ z => haveI := hnonempty q; Function.invFun ι ((e q).symm (flatStarMap (p q) θ z))
    one_le_prong := hp1
    three_le_prong := hp3
    radius_pos := hr
    mem_source := hemem
    apply_self := he0
    ball_subset := fun q => (closedBall_subset_closedBall (hrR q)).trans (hRsub q)
    disjoint := hd
    sq_eq := fun q c hc x hx hxq => hsq q c hc x hx hxq.1
    ι_branch := ?_ }⟩
  intro q θ z hz hzr
  have := hnonempty q
  refine Function.invFun_eq (hrange q _ (starMap_ne_zero θ hz) (hRsub q ?_))
  rw [mem_closedBall_zero_iff, norm_starMap]
  exact (Real.rpow_le_rpow (norm_nonneg _) hzr.le (by positivity)).trans (hrR q)

variable (M : FlatStars F)

/-- The quarters of the stars. -/
noncomputable def quarter (q : flatSpecial F) (k : ℤ) : ℂ → S := M.branch q (k * (π / 2))

/-- A special point has a prong. -/
theorem prong_ne_zero (q : flatSpecial F) : M.prong q ≠ 0 :=
  Nat.one_le_iff_ne_zero.1 (M.one_le_prong q)

/-- The star map sends the disc of the radius into the coordinate disc. -/
theorem starMap_mem_target {q : flatSpecial F} (θ : ℝ) {z : ℂ} (hz : ‖z‖ < M.radius) :
    flatStarMap (M.prong q) θ z ∈ (M.star q).target := by
  refine M.ball_subset q (mem_closedBall_zero_iff.2 ?_)
  rw [norm_starMap]
  exact Real.rpow_le_rpow (norm_nonneg _) hz.le (by positivity)

/-- A branch takes its values in the coordinate domain of its special point. -/
theorem ι_branch_mem_source {q : flatSpecial F} (θ : ℝ) {z : ℂ} (h0 : z ≠ 0)
    (hz : ‖z‖ < M.radius) : ι (M.branch q θ z) ∈ (M.star q).source := by
  rw [M.ι_branch q θ z h0 hz]
  exact (M.star q).map_target (M.starMap_mem_target θ hz)

/-- In the coordinate of its special point a branch is the star map. -/
theorem star_ι_branch {q : flatSpecial F} (θ : ℝ) {z : ℂ} (h0 : z ≠ 0)
    (hz : ‖z‖ < M.radius) : M.star q (ι (M.branch q θ z)) = flatStarMap (M.prong q) θ z := by
  rw [M.ι_branch q θ z h0 hz]
  exact (M.star q).right_inv (M.starMap_mem_target θ hz)

/-- A point lies in the coordinate domain of one special point at most. -/
theorem eq_of_mem_source {q q' : flatSpecial F} {x : Sbar} (h : x ∈ (M.star q).source)
    (h' : x ∈ (M.star q').source) : q = q' := by
  by_contra hne
  exact disjoint_left.1 (M.disjoint hne) h h'

/-- A point of a star other than the centre is regular. -/
theorem notMem_singular {q : flatSpecial F} {x : S} (hx : ι x ∈ (M.star q).source)
    (h : M.star q (ι x) ≠ 0) : x ∉ F.singular := by
  intro hs
  obtain rfl := M.eq_of_mem_source hx (M.mem_source ⟨ι x, Or.inl ⟨x, hs, rfl⟩⟩)
  exact h (M.apply_self _)

/-- The values of a branch are regular. -/
theorem branch_notMem_singular {q : flatSpecial F} (θ : ℝ) {z : ℂ} (h0 : z ≠ 0)
    (hz : ‖z‖ < M.radius) : M.branch q θ z ∉ F.singular :=
  M.notMem_singular (M.ι_branch_mem_source θ h0 hz)
    (by rw [M.star_ι_branch θ h0 hz]; exact starMap_ne_zero θ h0)

/-- A branch is continuous on the slit disc. -/
theorem continuousAt_branch (hι : IsEmbedding ι) {q : flatSpecial F} (θ : ℝ) {z : ℂ}
    (hz : z ∈ slitPlane) (hr : ‖z‖ < M.radius) : ContinuousAt (M.branch q θ) z := by
  rw [hι.continuousAt_iff]
  refine (((M.star q).symm.continuousAt (M.starMap_mem_target θ hr)).comp
    (continuousAt_starMap θ hz)).congr ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hz,
    continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hr)] with w hw hw'
  exact (M.ι_branch q θ w (slitPlane_ne_zero hw) hw').symm

/-- Turned by `θ` and translated, the branch is natural. -/
theorem isNatural_branch (hι : IsEmbedding ι) (q : flatSpecial F) (θ : ℝ) (a : ℂ) {U : Set ℂ}
    (hU : ∀ ζ ∈ U, ζ / exp (θ * I) + a ∈ slitPlane ∧ ‖ζ / exp (θ * I) + a‖ < M.radius) :
    IsNatural F.charts (fun ζ => M.branch q θ (ζ / exp (θ * I) + a)) U := by
  intro ζ hζ
  obtain ⟨hs, hr⟩ := hU ζ hζ
  set f := fun ζ => M.branch q θ (ζ / exp (θ * I) + a) with hfdef
  have hf : ContinuousAt f ζ := ContinuousAt.comp (g := M.branch q θ)
    (f := fun ζ => ζ / exp (θ * I) + a) (M.continuousAt_branch hι θ hs hr) (by fun_prop)
  obtain ⟨e, he, hxe⟩ := F.exists_chart _ (M.branch_notMem_singular θ (slitPlane_ne_zero hs) hr)
  obtain ⟨b, hb⟩ := M.sq_eq q e he _ hxe (M.ι_branch_mem_source θ (slitPlane_ne_zero hs) hr)
  -- the coordinate is plus or minus the parameter
  let v : ℂ → ℂ := fun w => w + exp (θ * I) * a
  have hev : ∀ᶠ w in 𝓝[U] ζ, f w ∈ e.source ∧ (e (f w) - b) ^ 2 = v w ^ 2 := by
    filter_upwards [(hf.eventually hb).filter_mono nhdsWithin_le_nhds,
      (hf.eventually (e.open_source.mem_nhds hxe)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hw' hwU
    refine ⟨hw', ?_⟩
    rw [hw, M.star_ι_branch θ (slitPlane_ne_zero (hU w hwU).1) (hU w hwU).2,
      starMap_pow (M.prong_ne_zero q)]
    simp only [v]
    rw [mul_add, mul_div_cancel₀ _ (exp_ne_zero _)]
  have hv0 : v ζ ≠ 0 := by
    have := mul_ne_zero (exp_ne_zero (θ * I)) (slitPlane_ne_zero hs)
    rwa [mul_add, mul_div_cancel₀ _ (exp_ne_zero _)] at this
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, e (f ζ) - b = ((σ : ℤ) : ℂ) * v ζ := by
    have h := (hev.self_of_nhdsWithin hζ).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  refine ⟨e, he, σ, ((σ : ℤ) : ℂ) * (exp (θ * I) * a) + b, hxe, ?_⟩
  have hne : e (f ζ) - b + ((σ : ℤ) : ℂ) * v ζ ≠ 0 := by
    rw [hσ, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) hv0)
  have hcont : ContinuousAt (fun w => e (f w) - b + ((σ : ℤ) : ℂ) * v w) ζ :=
    ((ContinuousAt.comp (g := e) (f := f) (x := ζ) (e.continuousAt hxe) hf).sub
      continuousAt_const).add
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
  filter_upwards [hev, (hcont.eventually_ne hne).filter_mono nhdsWithin_le_nhds]
    with w ⟨hw, hw2⟩ hw3
  refine ⟨hw, ?_⟩
  have hσ2 : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have : (e (f w) - b - ((σ : ℤ) : ℂ) * v w) * (e (f w) - b + ((σ : ℤ) : ℂ) * v w) = 0 := by
    linear_combination hw2 - v w ^ 2 * hσ2
  linear_combination (mul_eq_zero.1 this).resolve_right hw3

/-- The quarters are natural, turned by their index. -/
theorem quarter_natural (hι : IsEmbedding ι) (q : flatSpecial F) (k : ℤ) :
    IsNatural F.charts (fun w => M.quarter q k (w / I ^ k))
      ((fun z => I ^ k * z) '' quarterDisc M.radius) := by
  have h := M.isNatural_branch hι q (k * (π / 2)) 0
    (U := (fun z => I ^ k * z) '' quarterDisc M.radius) ?_
  · simpa only [exp_int_mul_pi_div_two, add_zero, quarter] using h
  rintro _ ⟨z, hz, rfl⟩
  rw [exp_int_mul_pi_div_two, mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero), add_zero]
  exact ⟨quarterDisc_subset_slitPlane _ hz, hz.2.2.2⟩

/-- A regular point in the coordinate disc of a special point lies on one of its quarters. -/
theorem exists_quarter_eq (hι : Function.Injective ι) {q : flatSpecial F} {x : S} {s : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ M.radius) (hx : ι x ∈ (M.star q).source)
    (h0 : M.star q (ι x) ≠ 0) (h : ‖M.star q (ι x)‖ < s ^ (2 / M.prong q : ℝ)) :
    ∃ k : ℤ, ∃ z ∈ quarterDisc s, M.quarter q k z = x := by
  obtain ⟨k, z, hz, he⟩ := exists_starMap_eq (M.prong_ne_zero q) h0 hs h
  refine ⟨k, z, hz, hι ?_⟩
  rw [quarter, M.ι_branch _ _ _ hz.2.2.1 (hz.2.2.2.trans_le hsr), he]
  exact (M.star q).left_inv hx

/-- Off the discs of radius `s` around the special points of `Z`, which contains the punctures,
the surface is compact. -/
theorem exists_compact_of_subset [CompactSpace Sbar] (hι : IsOpenEmbedding ι)
    (Z : Set (flatSpecial F)) (hZ : ∀ q : flatSpecial F, (q : Sbar) ∉ range ι → q ∈ Z) {s : ℝ}
    (hs : 0 < s) (hsr : s ≤ M.radius) :
    ∃ K : Set S, IsCompact K ∧ (∀ x ∈ K, ∀ q ∈ Z, (q : Sbar) ≠ ι x) ∧ ∀ x : S, x ∈ K ∨
      ∃ q ∈ Z, (q : Sbar) = ι x ∨ ∃ k : ℤ, ∃ z ∈ quarterDisc s, M.quarter q k z = x := by
  let O : Set Sbar := ⋃ q ∈ Z, (M.star q).source ∩
    M.star q ⁻¹' ball 0 (s ^ (2 / M.prong q : ℝ))
  have hO : IsOpen O := isOpen_biUnion fun q _ => (M.star q).isOpen_inter_preimage isOpen_ball
  have hqO : ∀ q ∈ Z, (q : Sbar) ∈ O := fun q hq => mem_biUnion hq
    ⟨M.mem_source q, by simp [M.apply_self, Real.rpow_pos_of_pos hs]⟩
  refine ⟨ι ⁻¹' Oᶜ, ?_, fun x hx q hq he => hx (he ▸ hqO q hq), fun x => ?_⟩
  · refine hι.isInducing.isCompact_preimage' hO.isClosed_compl.isCompact fun y hy => ?_
    by_contra hyr
    exact hy (hqO ⟨y, Or.inr hyr⟩ (hZ ⟨y, Or.inr hyr⟩ hyr))
  · by_cases hx : ι x ∈ O
    · obtain ⟨q, hq, hxs, hxb⟩ := mem_iUnion₂.1 hx
      refine Or.inr ⟨q, hq, ?_⟩
      by_cases h0 : M.star q (ι x) = 0
      · exact Or.inl ((M.star q).injOn (M.mem_source q) hxs (by rw [M.apply_self, h0]))
      · exact Or.inr (M.exists_quarter_eq hι.injective hs.le hsr hxs h0
          (by simpa using hxb))
    · exact Or.inl hx

/-- The surface is compact away from the stars of its punctures. -/
theorem exists_compact [CompactSpace Sbar] (hι : IsOpenEmbedding ι) {s : ℝ} (hs : 0 < s) :
    ∃ K : Set S, IsCompact K ∧ ∀ x : S, x ∈ K ∨ ∃ (q : flatSpecial F) (k : ℤ) (z : ℂ),
      (q : Sbar) ∉ range ι ∧ z ∈ quarterDisc s ∧ M.quarter q k z = x := by
  obtain ⟨K, hK, -, h⟩ := M.exists_compact_of_subset hι {q | (q : Sbar) ∉ range ι}
    (fun q hq => hq) (lt_min hs M.radius_pos) (min_le_right _ _)
  refine ⟨K, hK, fun x => (h x).imp_right ?_⟩
  rintro ⟨q, hq, hqx | ⟨k, z, hz, he⟩⟩
  · exact absurd ⟨x, hqx.symm⟩ hq
  · exact ⟨q, k, z, hq, ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le (min_le_left _ _)⟩, he⟩

/-- A point of the closed right half plane moved by less than its norm stays off the negative
real axis and the origin. -/
theorem add_mem_slitPlane {z w : ℂ} (hre : 0 ≤ z.re) (hw : ‖w‖ < ‖z‖) : z + w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have : ‖z‖ ≤ ‖w‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [normSq_apply, normSq_apply]
    simp only [add_re, add_im] at h1 h2
    rw [show w.im = -z.im by linarith]
    nlinarith
  exact absurd hw (not_lt.2 this)

/-- There are embedded natural squares of every small size away from the stars. -/
theorem exists_square [CompactSpace Sbar] (hι : IsOpenEmbedding ι) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ x ∉ F.singular,
      (∀ (q : flatSpecial F) (k : ℤ), ∀ z ∈ quarterDisc (2 * ρ), M.quarter q k z ≠ x) →
        ∃ f : ℂ → S, f 0 = x ∧ IsNatural F.charts f {z | |z.re| < ρ ∧ |z.im| < ρ} ∧
          InjOn f {z | |z.re| < ρ ∧ |z.im| < ρ} := by
  have hR := M.radius_pos
  obtain ⟨K, hK, hKZ, hcov⟩ := M.exists_compact_of_subset hι univ (fun q _ => mem_univ q)
    (half_pos hR) (half_le_self hR.le)
  have hloc : ∀ y ∈ K, ∃ e ∈ F.charts, ∃ δ > 0, y ∈ e.source ∧
      ball (e y) (3 * δ) ⊆ e.target := by
    intro y hy
    obtain ⟨e, he, hye⟩ := F.exists_chart y fun hs =>
      hKZ y hy ⟨ι y, Or.inl ⟨y, hs, rfl⟩⟩ (mem_univ _) rfl
    obtain ⟨d, hd, hdsub⟩ := nhds_basis_ball.mem_iff.1 (e.open_target.mem_nhds (e.map_source hye))
    exact ⟨e, he, d / 3, by positivity, hye, by rwa [mul_div_cancel₀ _ three_ne_zero]⟩
  choose e he δ hδ hye hsub using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => (e y hy).source ∩
    e y hy ⁻¹' ball (e y hy y) (δ y hy)) fun y hy => ((e y hy).isOpen_inter_preimage
      isOpen_ball).mem_nhds ⟨hye y hy, mem_ball_self (hδ y hy)⟩
  obtain ⟨ρ₀, hρ₀, hρR, hρδ⟩ : ∃ ρ₀ > 0, ρ₀ ≤ M.radius / 4 ∧ ∀ y ∈ t, ρ₀ ≤ δ y.1 y.2 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨M.radius / 4, by positivity, le_rfl, by simp⟩
    · exact ⟨min (M.radius / 4) (t.inf' hne fun y => δ y.1 y.2),
        lt_min (by positivity) ((Finset.lt_inf'_iff hne).2 fun y _ => hδ _ _), min_le_left _ _,
        fun y hy => (min_le_right _ _).trans (Finset.inf'_le _ hy)⟩
  refine ⟨ρ₀, hρ₀, fun ρ hρ x hx hstar => ?_⟩
  have hnorm : ∀ w : ℂ, |w.re| < ρ → |w.im| < ρ → ‖w‖ < 2 * ρ := fun w h1 h2 =>
    (norm_le_abs_re_add_abs_im w).trans_lt (by linarith)
  rcases hcov x with hxK | ⟨q, -, hqx⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hxK)
    set c := e y.1 y.2
    have hmem : ∀ w : ℂ, |w.re| < ρ → |w.im| < ρ → w + c x ∈ c.target := fun w h1 h2 => by
      refine hsub y.1 y.2 (mem_ball_iff_norm.2 ?_)
      have h4 : ‖c x - c y.1‖ < δ y.1 y.2 := mem_ball_iff_norm.1 hxy.2
      calc ‖w + c x - c y.1‖ ≤ ‖w‖ + ‖c x - c y.1‖ := by
            rw [add_sub_assoc]; exact norm_add_le _ _
        _ < 3 * δ y.1 y.2 := by linarith [hnorm w h1 h2, hρ.2, hρδ y hy]
    refine ⟨fun w => c.symm (w + c x), by simp [c.left_inv hxy.1], fun w hw => ?_,
      fun w hw w' hw' h => ?_⟩
    · refine ⟨c, he _ _, 1, c x, c.map_target (hmem w hw.1 hw.2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w' hw'
      exact ⟨c.map_target (hmem w' hw'.1 hw'.2), by simp [c.right_inv (hmem w' hw'.1 hw'.2)]⟩
    · exact add_right_cancel (c.symm.injOn (hmem w hw.1 hw.2) (hmem w' hw'.1 hw'.2) h)
  · obtain ⟨k, z, hz, rfl⟩ := hqx.resolve_left fun h => hx <| by
      rcases q.2 with ⟨y, hy, hyq⟩ | hq
      · rwa [hι.injective (hyq.trans h)] at hy
      · exact absurd ⟨x, h.symm⟩ hq
    have hz2 : 2 * ρ ≤ ‖z‖ := not_lt.1 fun hlt => hstar q k z ⟨hz.1, hz.2.1, hz.2.2.1, hlt⟩ rfl
    let u : ℂ := exp (((k * (π / 2) : ℝ) : ℂ) * I)
    have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
    have hin : ∀ w : ℂ, |w.re| < ρ → |w.im| < ρ →
        w / u + z ∈ slitPlane ∧ ‖w / u + z‖ < M.radius := fun w h1 h2 => by
      have hwu : ‖w / u‖ < 2 * ρ := by rw [norm_div, hu, div_one]; exact hnorm w h1 h2
      refine ⟨by rw [add_comm]; exact add_mem_slitPlane hz.1 (hwu.trans_le hz2), ?_⟩
      calc ‖w / u + z‖ ≤ ‖w / u‖ + ‖z‖ := norm_add_le _ _
        _ < M.radius := by linarith [hz.2.2.2, hρ.2]
    refine ⟨fun w => M.branch q (k * (π / 2)) (w / u + z), by simp [quarter],
      M.isNatural_branch hι.isEmbedding q _ z fun w hw => hin w hw.1 hw.2,
      fun w hw w' hw' h => ?_⟩
    obtain ⟨hs, hr⟩ := hin w hw.1 hw.2
    obtain ⟨hs', hr'⟩ := hin w' hw'.1 hw'.2
    have e1 := congrArg (fun y => M.star q (ι y) ^ M.prong q) h
    simp only [M.star_ι_branch _ (slitPlane_ne_zero hs) hr,
      M.star_ι_branch _ (slitPlane_ne_zero hs') hr', starMap_pow (M.prong_ne_zero q), mul_pow]
      at e1
    have e2 := mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero _)) e1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e3 | e3
    · exact (div_left_inj' (exp_ne_zero _)).1 (add_right_cancel e3)
    · exfalso
      have h5 : (w + w') / u = -(2 * z) := by rw [add_div]; linear_combination e3
      have h6 := congrArg (fun v : ℂ => ‖v‖) h5
      simp only [norm_div, hu, div_one, norm_neg, norm_mul, Complex.norm_two] at h6
      linarith [norm_add_le w w', hnorm w hw.1 hw.2, hnorm w' hw'.1 hw'.2]

/-- The stars of a singular point are neighbourhoods. -/
theorem mem_nhds_point (hι : IsOpenEmbedding ι) {q : flatSpecial F} {x : S} (hx : ι x = q)
    {s : ℝ} (hs : s ∈ Ioo 0 M.radius) :
    insert x (⋃ k : ℤ, M.quarter q k '' quarterDisc s) ∈ 𝓝 x := by
  have hO : ι ⁻¹' ((M.star q).source ∩ M.star q ⁻¹' ball 0 (s ^ (2 / M.prong q : ℝ))) ∈ 𝓝 x :=
    ((((M.star q).isOpen_inter_preimage isOpen_ball).preimage hι.continuous).mem_nhds
      ⟨hx ▸ M.mem_source q, by simp [hx, M.apply_self, Real.rpow_pos_of_pos hs.1]⟩)
  refine mem_of_superset hO fun y ⟨hy, hyb⟩ => ?_
  by_cases h0 : M.star q (ι y) = 0
  · exact Or.inl (hι.injective ((M.star q).injOn hy (hx ▸ M.mem_source q)
      (by rw [h0, hx, M.apply_self])))
  · obtain ⟨k, z, hz, he⟩ := M.exists_quarter_eq hι.injective hs.1.le hs.2.le hy h0
      (by simpa using hyb)
    exact Or.inr (mem_iUnion.2 ⟨k, z, hz, he⟩)

end FlatStars

end Surface
