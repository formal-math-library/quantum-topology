/-
Dehn filling of the annulus with two holes times the circle along its two boundary tori, with the
slope zero.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.TopManifold.PlanarDomain
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The annulus with two holes: the slope zero on both circles

Let `P` be the annulus `1/4 ≤ |z| ≤ 2` of the complex plane with the open discs of radius `1/8`
about the points `s` and `-s` removed, where `s² = 33/64`. Filling the tori of `P × S¹` over the
circles `|z| = 2` and `|z| = 1/4` with the slope `0`, the curves `t ↦ (2 t, 1)` and
`t ↦ (t / 4, 1)`, gives the product of an annulus and the circle.

The filling is a product: the two circles are closed by discs, which gives the sphere with two
holes. The Möbius map `z ↦ (z - a) / (z + a)` with `a² = 1/2` carries the two holes to the discs
`|w| < 8 (s - a)` and `|w| > 1 / (8 (s - a))`, so the sphere with the two holes onto a round
annulus.

* `Manifold3.isDehnFillingGluing_prodMap`: filling with the slope `0` is a product.
* `Manifold3.TwoHoleFilling.annulusHomeomorph`: round annuli are homeomorphic.
* `Manifold3.TwoHoleFilling.mob_mem_roundAnn_iff`: the Möbius map and the two holes.
* `Manifold3.TwoHoleFilling.isDehnFilling_twoHoles_iff`: the fillings of `P × S¹` with the slope
  `0` on both circles are the spaces homeomorphic to the annulus times the circle.
-/

namespace Manifold3

open Set Metric Topology

section Product

variable {ι : Type*} [Finite ι] {B Z : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace Z] [T2Space Z]

/-- Filling with the slope `0` is a product. If the surface `Z` is obtained from the surface `B`
by attaching discs `γ i` along the subsets `C i` of `B`, and the closed curve `c i` on `C i` is
the boundary circle of the `i`-th disc, then `Z × S¹` is obtained from `B × S¹` by attaching
solid tori along the tori over the `C i`, with the slopes `u ↦ (c i u, 1)`. -/
theorem isDehnFillingGluing_prodMap {φ : B → Z} {γ : ι → closedBall (0 : ℂ) 1 → Z}
    {C : ι → Set B} {c : ι → Circle → B} (hφ : Continuous φ) (hφi : Function.Injective φ)
    (hγ : ∀ i, Continuous (γ i)) (hγi : ∀ i, Function.Injective (γ i))
    (hdis : ∀ i k, i ≠ k → Disjoint (range (γ i)) (range (γ k)))
    (hcov : range φ ∪ ⋃ i, range (γ i) = univ)
    (hint : ∀ i, range φ ∩ range (γ i) = φ '' C i)
    (hbd : ∀ i, γ i '' {w | ‖(w : ℂ)‖ = 1} = φ '' C i)
    (hmer : ∀ i (u : Circle),
      γ i ⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩ = φ (c i u)) :
    IsDehnFillingGluing (Prod.map φ (id : Circle → Circle))
      (fun i => Prod.map (γ i) (id : Circle → Circle)) (fun i => {x | x.1 ∈ C i})
      (fun i u => (c i u, 1)) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨(hφ.prodMap continuous_id).isClosedEmbedding
      (hφi.prodMap Function.injective_id),
    fun i => ((hγ i).prodMap continuous_id).isClosedEmbedding
      ((hγi i).prodMap Function.injective_id), fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_,
    fun i u => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.1 (hdis i k hik) (mem_range_self x.1)
      ⟨y.1, (congrArg Prod.fst hy)⟩
  · refine eq_univ_of_forall fun y => ?_
    have h := hcov.ge (mem_univ y.1)
    rcases h with ⟨x, hx⟩ | h
    · exact Or.inl ⟨(x, y.2), Prod.ext hx rfl⟩
    · obtain ⟨i, x, hx⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (x, y.2), Prod.ext hx rfl⟩)
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨x', hx'⟩⟩
      have h : φ x.1 ∈ range φ ∩ range (γ i) :=
        ⟨mem_range_self _, x'.1, congrArg Prod.fst hx'⟩
      rw [hint i] at h
      obtain ⟨b, hb, hbx⟩ := h
      exact ⟨(b, x.2), hb, Prod.ext hbx rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h : φ x.1 ∈ range φ ∩ range (γ i) := by
        rw [hint i]
        exact mem_image_of_mem _ hx
      obtain ⟨-, w, hw⟩ := h
      exact ⟨mem_range_self _, (w, x.2), Prod.ext hw rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h : γ i x.1 ∈ φ '' C i := by
        rw [← hbd i]
        exact mem_image_of_mem _ hx
      obtain ⟨b, hb, hbx⟩ := h
      exact ⟨(b, x.2), hb, Prod.ext hbx rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h : φ x.1 ∈ γ i '' {w | ‖(w : ℂ)‖ = 1} := by
        rw [hbd i]
        exact mem_image_of_mem _ hx
      obtain ⟨w, hw, hwx⟩ := h
      exact ⟨(w, x.2), hw, Prod.ext hwx rfl⟩
  · exact Prod.ext (hmer i u) rfl

end Product

namespace TwoHoleFilling

open ComplexConjugate

/-! ### Round annuli are homeomorphic -/

section Radial

variable {r R r' R' : ℝ}

/-- The affine map of the line that carries `r` to `r'` and `R` to `R'`. -/
noncomputable def stretch (r R r' R' t : ℝ) : ℝ := r' + (t - r) * ((R' - r') / (R - r))

/-- For `r < R` and `r' < R'` the affine map that carries `r'`, `R'` to `r`, `R` undoes the affine
map that carries `r`, `R` to `r'`, `R'`. -/
theorem stretch_stretch (hrR : r < R) (hrR' : r' < R') (t : ℝ) :
    stretch r' R' r R (stretch r R r' R' t) = t := by
  have h1 : R - r ≠ 0 := (sub_pos.2 hrR).ne'
  have h2 : R' - r' ≠ 0 := (sub_pos.2 hrR').ne'
  unfold stretch
  field_simp
  ring

/-- For `r < R` and `r' < R'` the affine map `stretch r R r' R'` carries every `t ≥ r` to a number
at least `r'`. -/
theorem le_stretch (hrR : r < R) (hrR' : r' < R') {t : ℝ} (ht : r ≤ t) :
    r' ≤ stretch r R r' R' t := by
  have h1 : 0 ≤ (t - r) * ((R' - r') / (R - r)) :=
    mul_nonneg (sub_nonneg.2 ht) (div_nonneg (sub_pos.2 hrR').le (sub_pos.2 hrR).le)
  unfold stretch
  linarith

/-- For `r < R` and `r' < R'` the affine map `stretch r R r' R'` carries every `t ≤ R` to a number
at most `R'`. -/
theorem stretch_le (hrR : r < R) (hrR' : r' < R') {t : ℝ} (ht : t ≤ R) :
    stretch r R r' R' t ≤ R' := by
  have h0 : 0 < R - r := sub_pos.2 hrR
  have h1 : (t - r) * ((R' - r') / (R - r)) ≤ (R - r) * ((R' - r') / (R - r)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sub_pos.2 hrR').le h0.le)
  have h2 : (R - r) * ((R' - r') / (R - r)) = R' - r' := by
    field_simp
  unfold stretch
  linarith

/-- The radial map `z ↦ (f |z| / |z|) z` of the plane, where `f` is the affine map that carries
`r` to `r'` and `R` to `R'`. -/
noncomputable def radial (r R r' R' : ℝ) (z : ℂ) : ℂ :=
  ((stretch r R r' R' ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- At a point `z` with `r ≤ |z|` the radial map has the norm `stretch r R r' R' |z|`. -/
theorem norm_radial (hr : 0 < r) (hrR : r < R) (hr' : 0 < r') (hrR' : r' < R') {z : ℂ}
    (hz : r ≤ ‖z‖) : ‖radial r R r' R' z‖ = stretch r R r' R' ‖z‖ := by
  have h1 : 0 < stretch r R r' R' ‖z‖ := lt_of_lt_of_le hr' (le_stretch hrR hrR' hz)
  have h2 : 0 < ‖z‖ := lt_of_lt_of_le hr hz
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h1.le h2.le)]
  field_simp

/-- On the points `z` with `r ≤ |z|` the radial map for `r'`, `R'`, `r`, `R` undoes the radial map
for `r`, `R`, `r'`, `R'`. -/
theorem radial_radial (hr : 0 < r) (hrR : r < R) (hr' : 0 < r') (hrR' : r' < R') {z : ℂ}
    (hz : r ≤ ‖z‖) : radial r' R' r R (radial r R r' R' z) = z := by
  have h1 : 0 < stretch r R r' R' ‖z‖ := lt_of_lt_of_le hr' (le_stretch hrR hrR' hz)
  have h2 : 0 < ‖z‖ := lt_of_lt_of_le hr hz
  rw [radial, norm_radial hr hrR hr' hrR' hz, stretch_stretch hrR hrR', radial, ← mul_assoc,
    ← Complex.ofReal_mul]
  have h3 : ‖z‖ / stretch r R r' R' ‖z‖ * (stretch r R r' R' ‖z‖ / ‖z‖) = 1 := by
    field_simp
  rw [h3, Complex.ofReal_one, one_mul]

/-- For `0 < r` the radial map is continuous on the set of the points `z` with `r ≤ |z|`. -/
theorem continuousOn_radial (hr : 0 < r) : ContinuousOn (radial r R r' R') {z | r ≤ ‖z‖} := by
  unfold radial stretch
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
    (ContinuousOn.div (by fun_prop) continuous_norm.continuousOn fun z hz => ?_)) continuousOn_id
  exact (lt_of_lt_of_le hr hz).ne'

/-- Two round annuli of the plane are homeomorphic, by a radial map. -/
noncomputable def annulusHomeomorph (hr : 0 < r) (hrR : r < R) (hr' : 0 < r') (hrR' : r' < R') :
    ↥(closedBall (0 : ℂ) R \ ball (0 : ℂ) r) ≃ₜ ↥(closedBall (0 : ℂ) R' \ ball (0 : ℂ) r') where
  toFun z := ⟨radial r R r' R' z, by
    have hz1 : ‖(z : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 z.2.1
    have hz2 : r ≤ ‖(z : ℂ)‖ := by
      have := z.2.2
      rwa [mem_ball_zero_iff, not_lt] at this
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      norm_radial hr hrR hr' hrR' hz2]
    exact ⟨stretch_le hrR hrR' hz1, le_stretch hrR hrR' hz2⟩⟩
  invFun z := ⟨radial r' R' r R z, by
    have hz1 : ‖(z : ℂ)‖ ≤ R' := mem_closedBall_zero_iff.1 z.2.1
    have hz2 : r' ≤ ‖(z : ℂ)‖ := by
      have := z.2.2
      rwa [mem_ball_zero_iff, not_lt] at this
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      norm_radial hr' hrR' hr hrR hz2]
    exact ⟨stretch_le hrR' hrR hz1, le_stretch hrR' hrR hz2⟩⟩
  left_inv z := Subtype.ext (radial_radial hr hrR hr' hrR' (by
    have := z.2.2
    rwa [mem_ball_zero_iff, not_lt] at this))
  right_inv z := Subtype.ext (radial_radial hr' hrR' hr hrR (by
    have := z.2.2
    rwa [mem_ball_zero_iff, not_lt] at this))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuousOn_iff_continuous_domRestrict.1 ((continuousOn_radial hr).mono fun z hz => ?_)
    have := hz.2
    rwa [mem_ball_zero_iff, not_lt] at this
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuousOn_iff_continuous_domRestrict.1 ((continuousOn_radial hr').mono fun z hz => ?_)
    have := hz.2
    rwa [mem_ball_zero_iff, not_lt] at this

end Radial

/-! ### The Möbius map -/

section Mob

variable {a s : ℝ}

/-- The annulus `1/4 ≤ |z| ≤ 2` with the open discs of radius `1/8` about `s` and `-s`
removed. -/
def TwoHoles (s : ℝ) : Set ℂ :=
  (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) \ (ball (s : ℂ) (1 / 8) ∪ ball (-(s : ℂ)) (1 / 8))

/-- A point `z` lies in `TwoHoles s` exactly when `1/4 ≤ |z| ≤ 2` and `z` is at distance at least
`1/8` from `s` and from `-s`. -/
theorem mem_twoHoles {z : ℂ} :
    z ∈ TwoHoles s ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 8 ≤ ‖z - s‖ ∧ 1 / 8 ≤ ‖z + s‖ := by
  simp only [TwoHoles, mem_sdiff, mem_union, mem_closedBall, mem_ball, dist_eq_norm, sub_zero,
    not_or, not_lt, sub_neg_eq_add]
  tauto

/-- The round annulus `r ≤ |w| ≤ 1/r`. -/
def RoundAnn (r : ℝ) : Set ℂ := closedBall (0 : ℂ) (1 / r) \ ball (0 : ℂ) r

/-- For `0 < r` a point `w` lies in the round annulus `RoundAnn r` exactly when `r ≤ |w|` and `r |w|
≤ 1`. -/
theorem mem_roundAnn {r : ℝ} (hr : 0 < r) {w : ℂ} :
    w ∈ RoundAnn r ↔ r ≤ ‖w‖ ∧ r * ‖w‖ ≤ 1 := by
  rw [RoundAnn, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, le_div_iff₀' hr]
  tauto

/-- The Möbius map `z ↦ (z - a) / (z + a)`. -/
noncomputable def mob (a : ℝ) (z : ℂ) : ℂ := (z - a) / (z + a)

/-- The disc that closes the outer circle: `w ↦ (2 - a w̄) / (2 + a w̄)`, which is the Möbius map
at the point `2 / w̄`, and at the point at infinity for `w = 0`. -/
noncomputable def cap (a : ℝ) (w : ℂ) : ℂ := (2 - a * conj w) / (2 + a * conj w)

/-- A positive number `a` with `a² = 1/2` lies strictly between `7/10` and `71/100`. -/
theorem lt_and_lt_of_sq_eq (ha : 0 < a) (ha2 : a ^ 2 = 1 / 2) : 7 / 10 < a ∧ a < 71 / 100 := by
  constructor <;> nlinarith

/-- A positive number `s` with `s² = 33/64` lies strictly between `71/100` and `72/100`. -/
theorem lt_and_lt_of_sq_eq' (hs : 0 < s) (hs2 : s ^ 2 = 33 / 64) : 71 / 100 < s ∧ s < 72 / 100 := by
  constructor <;> nlinarith

/-- For `0 < a`, a complex number `z` whose norm is not `a` satisfies `z + a ≠ 0`. -/
theorem add_ne_zero_of_norm_ne {z : ℂ} (h : ‖z‖ ≠ a) (ha : 0 < a) : z + a ≠ 0 := by
  intro h0
  apply h
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le]

/-- For `0 < a` the Möbius map `mob a` is injective on the points `z` with `z + a ≠ 0`. -/
theorem mob_injOn (ha : 0 < a) {z z' : ℂ} (hz : z + a ≠ 0) (hz' : z' + a ≠ 0)
    (h : mob a z = mob a z') : z = z' := by
  rw [mob, mob, div_eq_div_iff hz hz'] at h
  have h1 : (2 * (a : ℂ)) * (z - z') = 0 := by linear_combination h
  have h2 : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)

/-- The Möbius map at the point `a (1 + w) / (1 - w)` is `w`. -/
theorem mob_inv (ha : 0 < a) {w : ℂ} (hw : w ≠ 1) :
    (a : ℂ) * (1 + w) / (1 - w) + a ≠ 0 ∧ mob a ((a : ℂ) * (1 + w) / (1 - w)) = w := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h2 : (a : ℂ) * (1 + w) / (1 - w) + a = 2 * a / (1 - w) := by
    field_simp
    ring
  have h3 : (a : ℂ) * (1 + w) / (1 - w) - a = 2 * a * w / (1 - w) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [h2]
    exact div_ne_zero (mul_ne_zero two_ne_zero ha') h1
  · rw [mob, h2, h3]
    field_simp

/-- For `a² = 1/2` and `|w| ≤ 1` the denominator `2 + a w̄` of `cap a w` is not zero. -/
theorem cap_den_ne_zero (ha : 0 < a) (ha2 : a ^ 2 = 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (2 : ℂ) + a * conj w ≠ 0 := by
  intro h
  have h1 : ‖(a : ℂ) * conj w‖ = 2 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_conj] at h1
  nlinarith [(lt_and_lt_of_sq_eq ha ha2).2, norm_nonneg w]

/-- If the Möbius map at `z` is a point of the outer disc, then `z w̄ = 2`. -/
theorem mul_conj_eq_two_of_mob_eq_cap (ha : 0 < a) (ha2 : a ^ 2 = 1 / 2) {z w : ℂ}
    (hz : z + a ≠ 0) (hw : ‖w‖ ≤ 1) (h : mob a z = cap a w) : z * conj w = 2 := by
  rw [mob, cap, div_eq_div_iff hz (cap_den_ne_zero ha ha2 hw)] at h
  have h1 : (2 * (a : ℂ)) * (z * conj w - 2) = 0 := by linear_combination h
  have h2 : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)

/-- The outer disc at the point `2 / z̄` is the Möbius map at `z`. -/
theorem cap_two_div_conj {z : ℂ} (hz : z ≠ 0) (hza : z + a ≠ 0) :
    cap a (2 / conj z) = mob a z := by
  have h1 : conj (2 / conj z) = 2 / z := by
    rw [map_div₀, Complex.conj_conj, map_ofNat]
  have h2 : (2 : ℂ) + a * (2 / z) ≠ 0 := by
    have : (2 : ℂ) + a * (2 / z) = 2 * (z + a) / z := by
      field_simp
    rw [this]
    exact div_ne_zero (mul_ne_zero two_ne_zero hza) hz
  rw [cap, mob, h1, div_eq_div_iff h2 hza]
  field_simp

/-- For `a² = 1/2` the map `cap a` is injective on the closed unit disc. -/
theorem cap_injOn (ha : 0 < a) (ha2 : a ^ 2 = 1 / 2) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : cap a w = cap a w') : w = w' := by
  rw [cap, cap, div_eq_div_iff (cap_den_ne_zero ha ha2 hw) (cap_den_ne_zero ha ha2 hw')] at h
  have h1 : (4 * (a : ℂ)) * (conj w' - conj w) = 0 := by linear_combination h
  have h2 : (4 * (a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 ha.ne')
  have h3 : conj w' = conj w := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
  exact ((starRingEnd ℂ).injective h3).symm

/-- The real identity behind the Möbius map: the Apollonius circles of the points `a` and `-a`
with ratio `8 (s - a)` are the circles of radius `1/8` about `s`. -/
theorem apollonius (ha2 : a ^ 2 = 1 / 2) (hs2 : s ^ 2 = 33 / 64) (x y : ℝ) :
    ((x - a) ^ 2 + y ^ 2) - (8 * (s - a)) ^ 2 * ((x + a) ^ 2 + y ^ 2) =
      128 * a * (s - a) * ((x - s) ^ 2 + y ^ 2 - 1 / 64) := by
  have h1 : 1 - 64 * (s - a) ^ 2 = 128 * a * (s - a) := by
    linear_combination (-64) * hs2 + 64 * ha2
  have h2 : 1 + 64 * (s - a) ^ 2 = 128 * s * (s - a) := by
    linear_combination (-64) * hs2 + 64 * ha2
  linear_combination (x ^ 2 + y ^ 2 + a ^ 2) * h1 - 2 * a * x * h2 +
    128 * a * (s - a) * (ha2 - hs2)

/-- For a complex number `z` and a real number `t`, the square of `|z - t|` is `(Re z - t)² + (Im
z)²`. -/
theorem sq_norm_sub_real (z : ℂ) (t : ℝ) : ‖z - t‖ ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- For a complex number `z` and a real number `t`, the square of `|z + t|` is `(Re z + t)² + (Im
z)²`. -/
theorem sq_norm_add_real (z : ℂ) (t : ℝ) : ‖z + t‖ ^ 2 = (z.re + t) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The Möbius map carries the complement of the two holes onto the round annulus. -/
theorem mob_mem_roundAnn_iff (ha : 0 < a) (ha2 : a ^ 2 = 1 / 2) (hs : 0 < s)
    (hs2 : s ^ 2 = 33 / 64) {z : ℂ} (hz : z + a ≠ 0) :
    mob a z ∈ RoundAnn (8 * (s - a)) ↔ 1 / 8 ≤ ‖z - s‖ ∧ 1 / 8 ≤ ‖z + s‖ := by
  obtain ⟨ha1, ha3⟩ := lt_and_lt_of_sq_eq ha ha2
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  have hr : 0 < 8 * (s - a) := by linarith
  have hpos : 0 < ‖z + a‖ := norm_pos_iff.2 hz
  have hc : 0 < 128 * a * (s - a) := by nlinarith
  have e1 := apollonius ha2 hs2 z.re z.im
  have e2 := apollonius ha2 hs2 (-z.re) z.im
  rw [mem_roundAnn hr, mob, norm_div, le_div_iff₀ hpos, ← mul_div_assoc, div_le_one hpos]
  have k1 : 8 * (s - a) * ‖z + a‖ ≤ ‖z - a‖ ↔ 1 / 8 ≤ ‖z - s‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero,
      ← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (norm_nonneg _) two_ne_zero,
      mul_pow, sq_norm_add_real, sq_norm_sub_real, sq_norm_sub_real, ← sub_nonneg, e1,
      mul_nonneg_iff_of_pos_left hc, sub_nonneg]
    norm_num
  have k2 : 8 * (s - a) * ‖z - a‖ ≤ ‖z + a‖ ↔ 1 / 8 ≤ ‖z + s‖ := by
    have e3 : (-z.re - a) ^ 2 = (z.re + a) ^ 2 := by ring
    have e4 : (-z.re + a) ^ 2 = (z.re - a) ^ 2 := by ring
    have e5 : (-z.re - s) ^ 2 = (z.re + s) ^ 2 := by ring
    rw [e3, e4, e5] at e2
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero,
      ← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (norm_nonneg _) two_ne_zero,
      mul_pow, sq_norm_add_real, sq_norm_sub_real, sq_norm_add_real, ← sub_nonneg, e2,
      mul_nonneg_iff_of_pos_left hc, sub_nonneg]
    norm_num
  rw [k1, k2]

end Mob

/-! ### The filling -/

section Filling

variable {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 33 / 64)

/-- The number `a = 1/√2`: the Möbius map is `z ↦ (z - a) / (z + a)`. -/
noncomputable def focus : ℝ := √(1 / 2)

/-- The number `focus` is positive. -/
theorem focus_pos : 0 < focus := Real.sqrt_pos.2 (by norm_num)

/-- The square of the number `focus` is `1/2`. -/
theorem focus_sq : focus ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

/-- The annulus with two holes `TwoHoles s` is compact. -/
instance compactSpace_twoHoles : CompactSpace (TwoHoles s) :=
  isCompact_iff_compactSpace.mp
    (((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff (isOpen_ball.union isOpen_ball))

/-- For a complex number `z` and a real number `t ≥ 0`, each of `|z - t|` and `|z + t|` is at least
`t - |z|` and at least `|z| - t`. -/
theorem norm_real_sub_le {z : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    (t - ‖z‖ ≤ ‖z - t‖ ∧ t - ‖z‖ ≤ ‖z + t‖) ∧ ‖z‖ - t ≤ ‖z - t‖ ∧ ‖z‖ - t ≤ ‖z + t‖ := by
  have h : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht]
  have h1 := norm_sub_norm_le (t : ℂ) z
  have h2 := norm_sub_norm_le (t : ℂ) (-z)
  have h3 := norm_sub_norm_le z (t : ℂ)
  have h4 := norm_sub_norm_le z (-(t : ℂ))
  rw [norm_sub_rev, h] at h1
  rw [sub_neg_eq_add, norm_neg, h, add_comm] at h2
  rw [h] at h3
  rw [sub_neg_eq_add, norm_neg, h] at h4
  exact ⟨⟨h1, h2⟩, h3, h4⟩

include hs hs2 in
/-- For `s² = 33/64` the inner radius `8 (s - focus)` of the round annulus lies strictly between `0`
and `16/100`. -/
theorem radius_pos_lt : 0 < 8 * (s - focus) ∧ 8 * (s - focus) < 16 / 100 := by
  obtain ⟨ha1, ha3⟩ := lt_and_lt_of_sq_eq focus_pos focus_sq
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  constructor <;> linarith

include hs hs2 in
/-- The points of norm at most `1/4` and of norm at least `2` are outside the two holes: the
Möbius map carries them into the round annulus. -/
theorem mob_mem_of_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 4 ∨ 2 ≤ ‖z‖) :
    z + focus ≠ 0 ∧ mob focus z ∈ RoundAnn (8 * (s - focus)) := by
  obtain ⟨ha1, ha3⟩ := lt_and_lt_of_sq_eq focus_pos focus_sq
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := norm_real_sub_le (z := z) hs.le
  have hza : z + focus ≠ 0 := add_ne_zero_of_norm_ne (by
    rcases hz with hz | hz
    · exact ne_of_lt (by linarith)
    · exact ne_of_gt (by linarith)) focus_pos
  refine ⟨hza, (mob_mem_roundAnn_iff focus_pos focus_sq hs hs2 hza).2 ?_⟩
  rcases hz with hz | hz
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

include hs hs2 in
/-- A point `z` of the annulus with two holes satisfies `z + focus ≠ 0`. -/
theorem add_focus_ne_zero {z : ℂ} (hz : z ∈ TwoHoles s) : z + focus ≠ 0 := by
  obtain ⟨ha1, ha3⟩ := lt_and_lt_of_sq_eq focus_pos focus_sq
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  intro h
  have hz' := (mem_twoHoles.1 hz).2.2.2
  rw [eq_neg_of_add_eq_zero_left h, neg_add_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at hz'
  linarith

include hs hs2 in
/-- The map `cap focus` carries the closed unit disc into the round annulus `RoundAnn (8 * (s -
focus))`. -/
theorem cap_mem {w : ℂ} (hw : ‖w‖ ≤ 1) : cap focus w ∈ RoundAnn (8 * (s - focus)) := by
  obtain ⟨ha1, ha3⟩ := lt_and_lt_of_sq_eq focus_pos focus_sq
  obtain ⟨hr1, hr2⟩ := radius_pos_lt hs hs2
  have hv : ‖(focus : ℂ) * (starRingEnd ℂ) w‖ ≤ 71 / 100 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg focus_pos.le, Complex.norm_conj]
    nlinarith [norm_nonneg w]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h1 := norm_sub_norm_le (2 : ℂ) ((focus : ℂ) * (starRingEnd ℂ) w)
  have h3 := norm_sub_norm_le (2 : ℂ) (-((focus : ℂ) * (starRingEnd ℂ) w))
  have h4 := norm_sub_le (2 : ℂ) ((focus : ℂ) * (starRingEnd ℂ) w)
  have h5 := norm_add_le (2 : ℂ) ((focus : ℂ) * (starRingEnd ℂ) w)
  rw [sub_neg_eq_add, norm_neg] at h3
  rw [h2] at h1 h3 h4 h5
  have hpos : 0 < ‖(2 : ℂ) + (focus : ℂ) * (starRingEnd ℂ) w‖ := by linarith
  rw [mem_roundAnn hr1, cap, norm_div, le_div_iff₀ hpos, ← mul_div_assoc, div_le_one hpos]
  constructor
  · nlinarith
  · nlinarith

/-- The Möbius map on the annulus with two holes, into the round annulus. -/
noncomputable def base (z : TwoHoles s) : RoundAnn (8 * (s - focus)) :=
  ⟨mob focus z, (mob_mem_roundAnn_iff focus_pos focus_sq hs hs2 (add_focus_ne_zero hs hs2 z.2)).2
    ⟨(mem_twoHoles.1 z.2).2.2.1, (mem_twoHoles.1 z.2).2.2.2⟩⟩

/-- The disc that closes the outer circle, in the round annulus. -/
noncomputable def outer (w : closedBall (0 : ℂ) 1) : RoundAnn (8 * (s - focus)) :=
  ⟨cap focus w, cap_mem hs hs2 (mem_closedBall_zero_iff.1 w.2)⟩

/-- A point `w` of the closed unit disc satisfies `|w / 4| ≤ 1/4`. -/
theorem norm_div_four_le (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ) / 4‖ ≤ 1 / 4 := by
  have h := mem_closedBall_zero_iff.1 w.2
  rw [norm_div]
  norm_num
  linarith

/-- The disc that closes the inner circle, in the round annulus. -/
noncomputable def inner (w : closedBall (0 : ℂ) 1) : RoundAnn (8 * (s - focus)) :=
  ⟨mob focus ((w : ℂ) / 4), (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w))).2⟩

/-- The Möbius map `base` on the annulus with two holes is continuous. -/
theorem continuous_base : Continuous (base hs hs2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.sub continuous_const).div
    (continuous_subtype_val.add continuous_const) fun z => add_focus_ne_zero hs hs2 z.2

/-- The disc `outer` that closes the outer circle is continuous. -/
theorem continuous_outer : Continuous (outer hs hs2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.sub (continuous_const.mul
    (Complex.continuous_conj.comp continuous_subtype_val))).div
    (continuous_const.add (continuous_const.mul
      (Complex.continuous_conj.comp continuous_subtype_val)))
    fun w => cap_den_ne_zero focus_pos focus_sq (mem_closedBall_zero_iff.1 w.2)

/-- The disc `inner` that closes the inner circle is continuous. -/
theorem continuous_inner : Continuous (inner hs hs2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_subtype_val.div_const _).sub continuous_const).div
    ((continuous_subtype_val.div_const _).add continuous_const)
    fun w => (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w))).1

/-- The Möbius map `base` on the annulus with two holes is injective. -/
theorem base_injective : Function.Injective (base hs hs2) := fun z z' h =>
  Subtype.ext (mob_injOn focus_pos (add_focus_ne_zero hs hs2 z.2) (add_focus_ne_zero hs hs2 z'.2)
    (congrArg Subtype.val h))

/-- The disc `outer` that closes the outer circle is injective. -/
theorem outer_injective : Function.Injective (outer hs hs2) := fun w w' h =>
  Subtype.ext (cap_injOn focus_pos focus_sq (mem_closedBall_zero_iff.1 w.2)
    (mem_closedBall_zero_iff.1 w'.2) (congrArg Subtype.val h))

/-- The disc `inner` that closes the inner circle is injective. -/
theorem inner_injective : Function.Injective (inner hs hs2) := fun w w' h => by
  have h1 := mob_injOn focus_pos (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w))).1
    (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w'))).1 (congrArg Subtype.val h)
  exact Subtype.ext (by linear_combination 4 * h1)

/-- The two discs are disjoint. -/
theorem outer_ne_inner (w w' : closedBall (0 : ℂ) 1) : outer hs hs2 w ≠ inner hs hs2 w' := by
  intro h
  have h1 := mul_conj_eq_two_of_mob_eq_cap focus_pos focus_sq
    (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w'))).1 (mem_closedBall_zero_iff.1 w.2)
    (congrArg Subtype.val h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3] at h2
  nlinarith [norm_div_four_le w', mem_closedBall_zero_iff.1 w.2, norm_nonneg (w : ℂ),
    norm_nonneg ((w' : ℂ) / 4)]

/-- A point of the annulus with two holes that the Möbius map carries into the outer disc lies on
the outer circle. -/
theorem norm_eq_two_of_base_eq_outer {z : TwoHoles s} {w : closedBall (0 : ℂ) 1}
    (h : base hs hs2 z = outer hs hs2 w) : ‖(z : ℂ)‖ = 2 ∧ ‖(w : ℂ)‖ = 1 := by
  have h1 := mul_conj_eq_two_of_mob_eq_cap focus_pos focus_sq (add_focus_ne_zero hs hs2 z.2)
    (mem_closedBall_zero_iff.1 w.2) (congrArg Subtype.val h)
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3] at h2
  have hz := (mem_twoHoles.1 z.2).1
  have hw := mem_closedBall_zero_iff.1 w.2
  constructor
  · nlinarith [norm_nonneg (w : ℂ), norm_nonneg (z : ℂ)]
  · nlinarith [norm_nonneg (w : ℂ), norm_nonneg (z : ℂ)]

/-- A point of the annulus with two holes that the Möbius map carries into the inner disc lies on
the inner circle. -/
theorem norm_eq_quarter_of_base_eq_inner {z : TwoHoles s} {w : closedBall (0 : ℂ) 1}
    (h : base hs hs2 z = inner hs hs2 w) : ‖(z : ℂ)‖ = 1 / 4 ∧ ‖(w : ℂ)‖ = 1 := by
  have h1 : (z : ℂ) = (w : ℂ) / 4 := mob_injOn focus_pos (add_focus_ne_zero hs hs2 z.2)
    (mob_mem_of_norm hs hs2 (Or.inl (norm_div_four_le w))).1 (congrArg Subtype.val h)
  have hz := (mem_twoHoles.1 z.2).2.1
  have hw := mem_closedBall_zero_iff.1 w.2
  have h2 : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ / 4 := by
    rw [h1, norm_div]
    norm_num
  constructor <;> linarith

include hs hs2 in
/-- The points of the outer circle belong to the annulus with two holes. -/
theorem mem_twoHoles_of_norm_eq_two {z : ℂ} (hz : ‖z‖ = 2) : z ∈ TwoHoles s := by
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  obtain ⟨-, h3, h4⟩ := norm_real_sub_le (z := z) hs.le
  exact mem_twoHoles.2 ⟨hz.le, by linarith, by linarith, by linarith⟩

include hs hs2 in
/-- The points of the inner circle belong to the annulus with two holes. -/
theorem mem_twoHoles_of_norm_eq_quarter {z : ℂ} (hz : ‖z‖ = 1 / 4) : z ∈ TwoHoles s := by
  obtain ⟨hs1, hs3⟩ := lt_and_lt_of_sq_eq' hs hs2
  obtain ⟨⟨h1, h2⟩, -⟩ := norm_real_sub_le (z := z) hs.le
  exact mem_twoHoles.2 ⟨by linarith, hz.ge, by linarith, by linarith⟩

/-- On the unit circle the outer disc is the Möbius map on the outer circle. -/
theorem outer_eq_base {w : closedBall (0 : ℂ) 1} {z : TwoHoles s} (hz : (z : ℂ) = 2 * (w : ℂ))
    (hw : ‖(w : ℂ)‖ = 1) : outer hs hs2 w = base hs hs2 z := by
  refine Subtype.ext ?_
  show cap focus w = mob focus z
  have hw0 : (w : ℂ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  have hz0 : (z : ℂ) ≠ 0 := by
    rw [hz]
    exact mul_ne_zero two_ne_zero hw0
  have h1 : (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have hc0 : (starRingEnd ℂ) (w : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one h1
  rw [← cap_two_div_conj hz0 (add_focus_ne_zero hs hs2 z.2), hz]
  congr 1
  rw [map_mul, map_ofNat]
  field_simp
  linear_combination h1

/-- On the unit circle the inner disc is the Möbius map on the inner circle. -/
theorem inner_eq_base {w : closedBall (0 : ℂ) 1} {z : TwoHoles s} (hz : (z : ℂ) = (w : ℂ) / 4) :
    inner hs hs2 w = base hs hs2 z := by
  refine Subtype.ext ?_
  show mob focus ((w : ℂ) / 4) = mob focus z
  rw [hz]

/-- The annulus with two holes and the two discs cover the round annulus. -/
theorem exists_eq_base_or_outer_or_inner (y : RoundAnn (8 * (s - focus))) :
    (∃ z, base hs hs2 z = y) ∨ (∃ w, outer hs hs2 w = y) ∨ ∃ w, inner hs hs2 w = y := by
  by_cases hy : (y : ℂ) = 1
  · refine Or.inr (Or.inl ⟨⟨0, by simp⟩, Subtype.ext ?_⟩)
    show cap focus 0 = y
    rw [hy, cap]
    simp
  obtain ⟨h1, h2⟩ := mob_inv focus_pos hy
  have h3 := (mob_mem_roundAnn_iff focus_pos focus_sq hs hs2 h1).1 (by rw [h2]; exact y.2)
  rcases lt_or_ge ‖(focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ))‖ (1 / 4) with h4 | h4
  · refine Or.inr (Or.inr ⟨⟨4 * ((focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ))), ?_⟩,
      Subtype.ext ?_⟩)
    · have h4' : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [mem_closedBall_zero_iff, norm_mul, h4']
      linarith
    · show mob focus (4 * ((focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ))) / 4) = y
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), h2]
  rcases le_or_gt ‖(focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ))‖ 2 with h5 | h5
  · exact Or.inl ⟨⟨_, mem_twoHoles.2 ⟨h5, h4, h3⟩⟩, Subtype.ext h2⟩
  · have h0 : (focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ)) ≠ 0 := by
      rw [← norm_pos_iff]
      linarith
    refine Or.inr (Or.inl ⟨⟨2 / (starRingEnd ℂ) ((focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ))),
      ?_⟩, Subtype.ext ?_⟩)
    · have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_conj, div_le_one (by linarith), h2']
      exact h5.le
    · show cap focus (2 / (starRingEnd ℂ) ((focus : ℂ) * (1 + (y : ℂ)) / (1 - (y : ℂ)))) = y
      rw [cap_two_div_conj h0 h1, h2]

/-- The images of the two discs `outer` and `inner` are disjoint. -/
theorem disjoint_range_outer_inner : Disjoint (range (outer hs hs2)) (range (inner hs hs2)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
  exact outer_ne_inner hs hs2 w w' hw'.symm

/-- A point of the outer circle is the point of the outer disc at its half. -/
theorem exists_outer_eq_base {z : TwoHoles s} (hz : ‖(z : ℂ)‖ = 2) :
    ∃ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 ∧ outer hs hs2 w = base hs hs2 z := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h : ‖(z : ℂ) / 2‖ = 1 := by
    rw [norm_div, hz, h2]
    norm_num
  exact ⟨⟨(z : ℂ) / 2, mem_closedBall_zero_iff.2 h.le⟩, h,
    outer_eq_base hs hs2 (by show (z : ℂ) = 2 * ((z : ℂ) / 2); ring) h⟩

/-- A point of the inner circle is the point of the inner disc at its fourfold. -/
theorem exists_inner_eq_base {z : TwoHoles s} (hz : ‖(z : ℂ)‖ = 1 / 4) :
    ∃ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 ∧ inner hs hs2 w = base hs hs2 z := by
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h : ‖4 * (z : ℂ)‖ = 1 := by
    rw [norm_mul, hz, h4]
    norm_num
  exact ⟨⟨4 * (z : ℂ), mem_closedBall_zero_iff.2 h.le⟩, h,
    inner_eq_base hs hs2 (by show (z : ℂ) = 4 * (z : ℂ) / 4; ring)⟩

/-- The image of `base` meets the image of the disc `outer` exactly in the image under `base` of the
circle `|z| = 2`. -/
theorem range_base_inter_range_outer :
    range (base hs hs2) ∩ range (outer hs hs2) = base hs hs2 '' {z | ‖(z : ℂ)‖ = 2} := by
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, w, hw⟩
    exact ⟨z, (norm_eq_two_of_base_eq_outer hs hs2 hw.symm).1, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := exists_outer_eq_base hs hs2 hz
    exact ⟨mem_range_self z, w, hw⟩

/-- The image of `base` meets the image of the disc `inner` exactly in the image under `base` of the
circle `|z| = 1/4`. -/
theorem range_base_inter_range_inner :
    range (base hs hs2) ∩ range (inner hs hs2) = base hs hs2 '' {z | ‖(z : ℂ)‖ = 1 / 4} := by
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, w, hw⟩
    exact ⟨z, (norm_eq_quarter_of_base_eq_inner hs hs2 hw.symm).1, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := exists_inner_eq_base hs hs2 hz
    exact ⟨mem_range_self z, w, hw⟩

/-- The disc `outer` carries the unit circle onto the image under `base` of the circle `|z| = 2`. -/
theorem image_outer_sphere :
    outer hs hs2 '' {w | ‖(w : ℂ)‖ = 1} = base hs hs2 '' {z | ‖(z : ℂ)‖ = 2} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h : ‖2 * (w : ℂ)‖ = 2 := by
      rw [norm_mul, hw', h2, mul_one]
    exact ⟨⟨2 * (w : ℂ), mem_twoHoles_of_norm_eq_two hs hs2 h⟩, h,
      (outer_eq_base hs hs2 rfl hw').symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw1, hw⟩ := exists_outer_eq_base hs hs2 hz
    exact ⟨w, hw1, hw⟩

/-- The disc `inner` carries the unit circle onto the image under `base` of the circle `|z| = 1/4`.
-/
theorem image_inner_sphere :
    inner hs hs2 '' {w | ‖(w : ℂ)‖ = 1} = base hs hs2 '' {z | ‖(z : ℂ)‖ = 1 / 4} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h : ‖(w : ℂ) / 4‖ = 1 / 4 := by
      rw [norm_div, hw', h4]
    exact ⟨⟨(w : ℂ) / 4, mem_twoHoles_of_norm_eq_quarter hs hs2 h⟩, h,
      (inner_eq_base hs hs2 rfl).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw1, hw⟩ := exists_inner_eq_base hs hs2 hz
    exact ⟨w, hw1, hw⟩

/-- The gluing maps: the product of the round annulus and the circle is obtained from the product
of the annulus with two holes and the circle by attaching solid tori along the tori over the two
boundary circles, with the slope `0`. -/
theorem isDehnFillingGluing_twoHoles {c : Fin 2 → Circle → TwoHoles s}
    (hc₀ : ∀ u, (c 0 u : ℂ) = 2 * (u : ℂ)) (hc₁ : ∀ u, (c 1 u : ℂ) = (u : ℂ) / 4) :
    IsDehnFillingGluing (Prod.map (base hs hs2) (id : Circle → Circle))
      (fun i => Prod.map
        ((![outer hs hs2, inner hs hs2] :
          Fin 2 → closedBall (0 : ℂ) 1 → RoundAnn (8 * (s - focus))) i) (id : Circle → Circle))
      (fun i => {x | x.1 ∈ (![{z | ‖(z : ℂ)‖ = 2}, {z | ‖(z : ℂ)‖ = 1 / 4}] :
        Fin 2 → Set (TwoHoles s)) i})
      (fun i u => (c i u, 1)) := by
  refine isDehnFillingGluing_prodMap (continuous_base hs hs2) (base_injective hs hs2)
    (Fin.forall_fin_two.2 ⟨continuous_outer hs hs2, continuous_inner hs hs2⟩)
    (Fin.forall_fin_two.2 ⟨outer_injective hs hs2, inner_injective hs hs2⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h,
        fun _ => disjoint_range_outer_inner hs hs2⟩,
      Fin.forall_fin_two.2 ⟨fun _ => (disjoint_range_outer_inner hs hs2).symm,
        fun h => absurd rfl h⟩⟩) ?_
    (Fin.forall_fin_two.2 ⟨range_base_inter_range_outer hs hs2,
      range_base_inter_range_inner hs hs2⟩)
    (Fin.forall_fin_two.2 ⟨image_outer_sphere hs hs2, image_inner_sphere hs hs2⟩)
    (Fin.forall_fin_two.2 ⟨fun u => outer_eq_base hs hs2 (hc₀ u) (Circle.norm_coe u),
      fun u => inner_eq_base hs hs2 (hc₁ u)⟩)
  refine eq_univ_of_forall fun y => ?_
  rcases exists_eq_base_or_outer_or_inner hs hs2 y with ⟨z, hz⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr (mem_iUnion.2 ⟨0, w, hw⟩)
  · exact Or.inr (mem_iUnion.2 ⟨1, w, hw⟩)

/-- A point lies in the annulus with two holes exactly when it lies in the closed disc of radius
`2` outside the three open discs of radii `1/4`, `1/8`, `1/8` about `0`, `s`, `-s`. -/
theorem mem_twoHoles_iff (z : ℂ) :
    z ∈ TwoHoles s ↔ ‖z - 0‖ ≤ 2 ∧
      ∀ j : Fin 3, (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) j ≤
        ‖z - (![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ) j‖ := by
  rw [mem_twoHoles, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

include hs hs2 in
/-- The closed discs of the three holes of the annulus with two holes lie in the open disc of
radius `2`. -/
theorem norm_hole_sub_add_lt_two (j : Fin 3) :
    ‖(![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ) j - 0‖ + (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) j < 2 := by
  obtain ⟨h1, h2⟩ := lt_and_lt_of_sq_eq' hs hs2
  fin_cases j
  · norm_num
  · simp [abs_of_pos hs]
    linarith
  · simp [abs_of_pos hs]
    linarith

include hs hs2 in
/-- The closed discs of the three holes of the annulus with two holes are pairwise disjoint. -/
theorem radius_add_radius_lt_norm_hole_sub (j k : Fin 3) (hjk : j ≠ k) :
    (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) j + (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) k <
      ‖(![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ) j - (![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ) k‖ := by
  obtain ⟨h1, h2⟩ := lt_and_lt_of_sq_eq' hs hs2
  have h2s : ‖(s : ℂ) + s‖ = 2 * s := by
    rw [← two_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    norm_num
  have h2s' : ‖-(s : ℂ) - s‖ = 2 * s := by rw [← neg_add', norm_neg, h2s]
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · simp [abs_of_pos hs]
    linarith
  · simp [abs_of_pos hs]
    linarith
  · simp [abs_of_pos hs]
    linarith
  · exact absurd rfl hjk
  · simp [h2s]
    linarith
  · simp [abs_of_pos hs]
    linarith
  · simp [h2s']
    linarith
  · exact absurd rfl hjk

include hs hs2 in
/-- The annulus with two holes times the circle is a three-manifold with boundary. -/
theorem isTopologicalManifold_twoHoles_prod_circle :
    TopManifold.IsTopologicalManifold 3 (TwoHoles s × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles
    (b := (![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ)) (r := (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ))
    two_pos (by intro j; fin_cases j <;> norm_num) mem_twoHoles_iff
    (norm_hole_sub_add_lt_two hs hs2) (radius_add_radius_lt_norm_hole_sub hs hs2)

include hs hs2 in
/-- The boundary of the annulus with two holes times the circle consists of the tori over the
outer circle `|x| = 2`, over the inner circle `|x| = 1/4` and over the circles of the two holes. -/
theorem boundary_twoHoles_prod_circle :
    TopManifold.boundary 3 (TwoHoles s × Circle) =
      {x | ‖(x.1 : ℂ)‖ = 2 ∨ ‖(x.1 : ℂ)‖ = 1 / 4 ∨ ‖(x.1 : ℂ) - s‖ = 1 / 8 ∨
        ‖(x.1 : ℂ) + s‖ = 1 / 8} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles
    (b := (![0, (s : ℂ), -(s : ℂ)] : Fin 3 → ℂ)) (r := (![1 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ))
    two_pos (by intro j; fin_cases j <;> norm_num) mem_twoHoles_iff
    (norm_hole_sub_add_lt_two hs hs2) (radius_add_radius_lt_norm_hole_sub hs hs2)]
  ext x
  simp [Fin.exists_fin_succ]

include hs hs2 in
/-- **The annulus with two holes.** The fillings of the product of the annulus with two holes
and the circle along the outer torus `|z| = 2` and the inner torus `|z| = 1/4`, both with the
slope `0`, curves with the coordinates `t ↦ (2 t, 1)` and `t ↦ (t / 4, 1)`, are the spaces
homeomorphic to the product of the annulus `1/4 ≤ |z| ≤ 2` and the circle. -/
theorem isDehnFilling_twoHoles_iff {T : Fin 2 → Set (TwoHoles s × Circle)}
    {γ : Fin 2 → Circle → TwoHoles s × Circle}
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * (t : ℂ) ∧ (γ 0 t).2 = 1)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = (t : ℂ) / 4 ∧ (γ 1 t).2 = 1)
    (X : Type*) [TopologicalSpace X] :
    IsDehnFilling (TwoHoles s × Circle) T γ X ↔
      Nonempty (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle ≃ₜ X) := by
  obtain ⟨hr1, hr2⟩ := radius_pos_lt hs hs2
  have hT : T = fun i => {x | x.1 ∈ (![{z | ‖(z : ℂ)‖ = 2}, {z | ‖(z : ℂ)‖ = 1 / 4}] :
      Fin 2 → Set (TwoHoles s)) i} := by
    funext i
    fin_cases i
    · exact hT₀
    · exact hT₁
  have hc : γ = fun i u => ((γ i u).1, 1) := by
    funext i u
    fin_cases i
    · exact Prod.ext rfl (hγ₀ u).2
    · exact Prod.ext rfl (hγ₁ u).2
  have hg := isDehnFillingGluing_twoHoles hs hs2 (c := fun i u => (γ i u).1)
    (fun u => (hγ₀ u).1) (fun u => (hγ₁ u).1)
  rw [← hT, ← hc] at hg
  have hfill : IsDehnFilling (TwoHoles s × Circle) T γ
      (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) :=
    IsDehnFilling.of_homeomorph_right
      ((annulusHomeomorph hr1 (by rw [lt_div_iff₀ hr1]; nlinarith) (by norm_num)
        (by norm_num)).prodCongr (Homeomorph.refl Circle))
      (hg.isDehnFilling_of_subset_boundary (isTopologicalManifold_twoHoles_prod_circle hs hs2)
        fun i x hx => by
          rw [boundary_twoHoles_prod_circle hs hs2]
          fin_cases i
          · exact Or.inl (hT₀ ▸ hx :)
          · exact Or.inr (Or.inl (hT₁ ▸ hx :)))
  exact ⟨fun hX => hfill.nonempty_homeomorph hX, fun ⟨e⟩ => hfill.of_homeomorph_right e⟩

end Filling


end TwoHoleFilling

end Manifold3
