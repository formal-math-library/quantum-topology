/-
The ideal point of a face with a nontrivial stabiliser.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Hyperbolic.Reflection.TileFilled
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser
import Canon.Lemmas.Manifold3.Pattern.Step.FaceCusps
import Canon.Lemmas.Manifold3.Pattern.SurfacePattern
import Mathlib.Analysis.Real.Cardinality

/-!
# The ideal point of a face with a nontrivial stabiliser

In a realisation let the stabiliser of a face be commutative, move every neighbour, and let the
neighbours be connected around the face by corners.  The fixed points of a nontrivial element of
the stabiliser are in the closed chamber on the plane of the face.  If there were two, every
neighbour would cross none of the geodesic between them and, linked by corners, all would lie on
one side of it: the arc on the other side would be an uncountable set of ideal points of the face.
So there is one point, fixed by the whole stabiliser, and its null vector is fixed as a vector.

## Main results

* `Manifold3.Pattern.Realisation.idealValue_nonneg_of_fixed`: fixed points are on the face.
* `Manifold3.Pattern.Realisation.eq_of_fixed`: there is one.
* `Manifold3.Pattern.Realisation.exists_face_point`: the point of the face.
-/

open Filter Topology Set Matrix Complex ComplexConjugate
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

/-- A plane whose function is bounded below along points leaving towards `∞` is nonnegative
there. -/
theorem Wall.a_nonneg_of_tendsto (u : Wall) {p : ℕ → UpperHalfSpace}
    (hp : Tendsto (fun k => normSq (p k).z + (p k).t ^ 2) atTop atTop) {c : ℝ}
    (hc : ∀ k, c ≤ u.value (p k)) : 0 ≤ u.a := by
  by_contra! ha
  set M := 2 * ‖u.b‖ + |u.d| + |c|
  obtain ⟨k, hk⟩ := (hp.eventually (eventually_gt_atTop (max 1 ((M / -u.a) ^ 2)))).exists
  rw [max_lt_iff] at hk
  set z := (p k).z
  set t := (p k).t
  have ht : 0 < t := (p k).t_pos
  set s := Real.sqrt (normSq z + t ^ 2)
  have hs2 : s ^ 2 = normSq z + t ^ 2 := Real.sq_sqrt (add_nonneg (normSq_nonneg z) (sq_nonneg t))
  have hs1 : 1 < s := Real.lt_sqrt zero_le_one |>.2 (by linarith [hk.1])
  have hM0 : 0 ≤ M / -u.a := div_nonneg (by positivity) (by linarith)
  have hsM : M < s * -u.a := by
    refine (div_lt_iff₀ (by linarith)).1 ?_
    exact Real.lt_sqrt hM0 |>.2 hk.2
  have hzs : ‖z‖ ≤ s := Real.le_sqrt_of_sq_le (by rw [← normSq_eq_norm_sq]; nlinarith)
  have hts : t ≤ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (normSq_nonneg z))
  have hb : (conj u.b * z).re ≤ ‖u.b‖ * s := (re_le_norm _).trans
    (by rw [norm_mul, norm_conj]; exact mul_le_mul_of_nonneg_left hzs (norm_nonneg _))
  have h := mul_le_mul_of_nonneg_left (hc k) ht.le
  rw [Wall.mul_value] at h
  simp only [Wall.boundaryValue] at h
  have h1 : -(s * |c|) ≤ t * c := by
    nlinarith [neg_abs_le c, abs_nonneg c]
  have h2 : u.d ≤ |u.d| * s := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1.le)
  nlinarith

/-- Two planes orthogonal to a vertical plane through `0` have the product given by their
coordinates along it. -/
theorem re_conj_mul_eq {b v w : ℂ} (hb : normSq b = 1) :
    (conj v * w).re =
      (conj b * v).re * (conj b * w).re + (conj b * v).im * (conj b * w).im := by
  simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im] at hb ⊢
  linear_combination -(v.re * w.re + v.im * w.im) * hb

/-- The null vector of `∞` is fixed by the maps fixing `∞` that keep the heights. -/
theorem lorentzMap_moebius_nullLift_infty {h : SL(2, ℂ)} (h10 : h 1 0 = 0)
    (h1 : normSq (h 0 0) = 1) : lorentzMap (moebius h) (nullLift ∞) = nullLift ∞ := by
  obtain ⟨c, -, hc⟩ := exists_nullLift_sphereMap (moebius h) (∞ : OnePoint ℂ)
  rw [sphereMap_moebius, (Kleinian.moebiusAtInfinity_infty_iff h).2 h10] at hc
  have key : ∀ p, lorentz (nullLift ∞) (toHyperboloid p) = -(1 / (2 * p.t)) := fun p => by
    have := p.t_pos.ne'
    simp only [lorentz_apply, nullLift_infty, toHyperboloid, cons_val_zero, cons_val_one,
      cons_val]
    field_simp
    ring
  have h2 := lorentz_lorentzMap (moebius h) (nullLift ∞) (toHyperboloid basePoint)
  rw [hc, lorentzMap_toHyperboloid, map_smul, LinearMap.smul_apply, key, key, basePoint_t,
    show (moebius h basePoint).t = 1 by
      show (h • basePoint).t = 1
      rw [smul_t_of_lower_left_eq_zero h h10, h1, basePoint_t, mul_one], smul_eq_mul] at h2
  rw [hc, show c = 1 by linarith, one_smul]

/-- A Möbius transformation fixes a point at infinity. -/
theorem exists_moebiusAtInfinity_eq_self (A : SL(2, ℂ)) : ∃ q, moebiusAtInfinity A q = q := by
  by_cases h : A = 1 ∨ A = -1
  · exact ⟨∞, by rw [← sphereMap_moebius, (moebius_eq_one_iff A).2 h, sphereMap_one]⟩
  push Not at h
  obtain ⟨P, hP⟩ := Jorgensen.exists_conj_normalForm h.1 h.2
  have h10 : (P * A * P⁻¹) 1 0 = 0 := by
    rcases hP with ⟨u, -, e⟩ | ⟨s, hs, e⟩
    · rw [e]; exact (Jorgensen.diagHom_apply u).2.2.1
    · rw [e]; exact (Jorgensen.jordanBlock_apply s hs).2.2.1
  refine ⟨moebiusAtInfinity P⁻¹ ∞, ?_⟩
  conv_rhs => rw [← (Kleinian.moebiusAtInfinity_infty_iff _).2 h10]
  rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
  congr 1
  group

end Hyperbolic

namespace Manifold3.Pattern.Realisation

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} (R : Realisation G D σ) {n : F}

include R in
/-- The group of a realisation is countable. -/
theorem countable : Countable G := by
  refine countable_univ_iff.1 ((countable_iUnion fun k : ℕ =>
    (R.finite_dist R.base k).countable).mono fun g _ =>
      mem_iUnion.2 ⟨⌈dist (R.φ g R.base) R.base⌉₊, show dist (R.φ g R.base) R.base ≤ _ from
        Nat.le_ceil _⟩)

/-- In coordinates with a fixed point of an element at `∞` the element is upper triangular. -/
theorem exists_upper {g : G} {G₀ : SL(2, ℂ)}
    (hfix : sphereMap (R.φ g) (moebiusAtInfinity G₀ ∞) = moebiusAtInfinity G₀ ∞) :
    ∃ h : SL(2, ℂ), h 1 0 = 0 ∧ R.φ g * moebius G₀ = moebius G₀ * moebius h := by
  obtain ⟨A, hA⟩ := R.orientation ⟨g, rfl⟩
  rw [← hA, sphereMap_moebius] at hfix
  refine ⟨G₀⁻¹ * A * G₀, Kleinian.apply_one_zero_eq_zero_of_fixed hfix, ?_⟩
  rw [← hA, ← map_mul, ← map_mul]
  congr 1
  group

variable (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
include htf

/-- The piece acts freely on hyperbolic space. -/
theorem apply_ne_self {g : G} (hg : g ≠ 1) (p : Hyperbolic.UpperHalfSpace) : R.φ g p ≠ p := by
  intro e
  have hinj : Function.Injective fun k : ℕ => g ^ k := by
    intro i j hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    simp only at hij
    by_contra hne
    refine hg (htf g (j - i) (by omega) ?_)
    rw [pow_sub g hle, ← hij, mul_inv_cancel]
  refine infinite_range_of_injective hinj ((R.finite_dist p 0).subset ?_)
  rintro _ ⟨k, rfl⟩
  show dist (R.φ (g ^ k) p) p ≤ 0
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, IsometryEquiv.mul_apply, e]
    exact ih

/-- Towards a fixed point at infinity the orbit of the base point leaves in one of the two
directions. -/
theorem exists_tendsto_orbit {g : G} (hg : g ≠ 1) {G₀ : SL(2, ℂ)}
    (hfix : sphereMap (R.φ g) (moebiusAtInfinity G₀ ∞) = moebiusAtInfinity G₀ ∞) :
    ∃ g', (g' = g ∨ g' = g⁻¹) ∧ Tendsto (fun k : ℕ => normSq (G₀⁻¹ • R.φ (g' ^ k) R.base).z +
      (G₀⁻¹ • R.φ (g' ^ k) R.base).t ^ 2) atTop atTop := by
  obtain ⟨h, h10, hh⟩ := R.exists_upper hfix
  have hconj : ∀ p, R.φ g (G₀ • p) = G₀ • h • p := fun p =>
    congrArg (fun e : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace => e p) hh
  -- a factor of the heights greater than one
  have hgrow : ∀ (g' : G) (h' : SL(2, ℂ)), h' 1 0 = 0 → (∀ p, R.φ g' (G₀ • p) = G₀ • h' • p) →
      1 < normSq (h' 0 0) → Tendsto (fun k : ℕ => normSq (G₀⁻¹ • R.φ (g' ^ k) R.base).z +
        (G₀⁻¹ • R.φ (g' ^ k) R.base).t ^ 2) atTop atTop := by
    intro g' h' h10' hc hρ
    have ht : ∀ k : ℕ, (G₀⁻¹ • R.φ (g' ^ k) R.base).t =
        normSq (h' 0 0) ^ k * (G₀⁻¹ • R.base).t := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, IsometryEquiv.mul_apply,
          ← smul_inv_smul G₀ (R.φ (g' ^ k) R.base), hc, inv_smul_smul,
          smul_t_of_lower_left_eq_zero h' h10', ih, pow_succ', mul_assoc]
    refine tendsto_atTop_mono (fun k => le_add_of_nonneg_left (normSq_nonneg _)) ?_
    simp only [ht]
    exact (tendsto_pow_atTop two_ne_zero).comp ((tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const
      (G₀⁻¹ • R.base).t_pos)
  rcases lt_trichotomy (normSq (h 0 0)) 1 with hρ | hρ | hρ
  swap
  · -- a translation
    have he : h 0 0 ^ 2 = 1 := by
      by_contra he
      set c := h 0 0 * h 0 1 / (1 - h 0 0 ^ 2)
      refine R.apply_ne_self htf hg (G₀ • Hyperbolic.UpperHalfSpace.mk c 1 one_pos) ?_
      rw [hconj]
      congr 1
      refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
      · rw [smul_z_of_lower_left_eq_zero h h10, mk_z]
        have : (1 : ℂ) - h 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm he)
        simp only [c]
        field_simp
        ring
      · rw [smul_t_of_lower_left_eq_zero h h10, hρ, one_mul]
    set w := h 0 0 * h 0 1
    have hw : w ≠ 0 := fun hw => R.apply_ne_self htf hg (G₀ • Hyperbolic.UpperHalfSpace.basePoint) (by
      rw [hconj]
      congr 1
      refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
      · rw [smul_z_of_lower_left_eq_zero h h10, he, show h 0 0 * h 0 1 = 0 from hw]
        simp
      · rw [smul_t_of_lower_left_eq_zero h h10, hρ, one_mul])
    have hz : ∀ k : ℕ, (G₀⁻¹ • R.φ (g ^ k) R.base).z = (G₀⁻¹ • R.base).z + k * w := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, IsometryEquiv.mul_apply,
          ← smul_inv_smul G₀ (R.φ (g ^ k) R.base), hconj, inv_smul_smul,
          smul_z_of_lower_left_eq_zero h h10, ih, he, one_mul]
        push_cast
        ring
    refine ⟨g, Or.inl rfl, tendsto_atTop_mono
      (fun k => le_add_of_nonneg_right (sq_nonneg _)) ?_⟩
    simp only [hz, normSq_eq_norm_sq]
    refine (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_mono (fun k => ?_)
      (tendsto_atTop_add_const_right atTop (-‖(G₀⁻¹ • R.base).z‖)
        (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hw))))
    have := norm_sub_le ((G₀⁻¹ • R.base).z + k * w) (G₀⁻¹ • R.base).z
    rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at this
    linarith
  · -- the inverse
    have hfix' : sphereMap (R.φ g⁻¹) (moebiusAtInfinity G₀ ∞) = moebiusAtInfinity G₀ ∞ := by
      conv_lhs => rw [← hfix]
      rw [map_inv, sphereMap_inv_apply]
    obtain ⟨h', h10', hh'⟩ := R.exists_upper hfix'
    have hconj' : ∀ p, R.φ g⁻¹ (G₀ • p) = G₀ • h' • p := fun p =>
      congrArg (fun e : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace => e p) hh'
    refine ⟨g⁻¹, Or.inr rfl, hgrow g⁻¹ h' h10' hconj' ?_⟩
    have e := hconj (h' • Hyperbolic.UpperHalfSpace.basePoint)
    rw [← hconj', ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      IsometryEquiv.coe_one, id] at e
    have et := congrArg Hyperbolic.UpperHalfSpace.t (MulAction.injective G₀ e)
    rw [smul_t_of_lower_left_eq_zero h h10, smul_t_of_lower_left_eq_zero h' h10',
      basePoint_t] at et
    have : 0 < normSq (h' 0 0) := normSq_pos.2 fun h0 => by simp [h0] at et
    nlinarith
  · exact ⟨g, Or.inl rfl, hgrow g h h10 hconj hρ⟩

/-- **A fixed point of an element fixing a face is in the closed chamber on the plane of the
face.** -/
theorem idealValue_nonneg_of_fixed {g : G} (hg : g ≠ 1) (hgn : g • n = n) {q : OnePoint ℂ}
    (hgq : sphereMap (R.φ g) q = q) :
    (∀ x, 0 ≤ (R.wall x).idealValue q) ∧ (R.wall n).idealValue q = 0 := by
  obtain ⟨G₀, hG⟩ := exists_moebiusAtInfinity_infty_eq q
  subst hG
  obtain ⟨g', hg', hlim⟩ := R.exists_tendsto_orbit htf hg hgq
  have hn' : g' • n = n := by
    rcases hg' with rfl | rfl
    · exact hgn
    · exact inv_smul_eq_iff.2 hgn.symm
  choose u hu using fun x => Wall.exists_value_apply_eq (moebius G₀⁻¹) (R.wall x)
  have hval : ∀ x k, (u x).value (G₀⁻¹ • R.φ (g' ^ k) R.base) =
      (R.wall ((g' ^ k)⁻¹ • x)).value R.base := fun x k => by
    rw [← R.value_smul (g' ^ k), smul_inv_smul]
    exact hu x _
  have hideal : ∀ x, 0 ≤ (u x).a ↔ 0 ≤ (R.wall x).idealValue (moebiusAtInfinity G₀ ∞) :=
    fun x => by
    have h := Wall.idealValue_sphereMap_nonneg_iff (hu x) (moebiusAtInfinity G₀ ∞)
    rwa [sphereMap_moebius, moebiusAtInfinity_inv_apply, Wall.idealValue_infty] at h
  have hnonneg : ∀ x, 0 ≤ (u x).a := fun x => (u x).a_nonneg_of_tendsto hlim (c := 0) fun k => by
    rw [hval]
    exact (R.value_base_pos _).le
  have hfixn : ∀ k : ℕ, (g' ^ k)⁻¹ • n = n := fun k => by
    rw [inv_smul_eq_iff]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hn']; exact ih
  have hneg : 0 ≤ (u n).neg.a := (u n).neg.a_nonneg_of_tendsto hlim
    (c := -(R.wall n).value R.base) fun k => by rw [Wall.value_neg, hval, hfixn]
  refine ⟨fun x => (hideal x).1 (hnonneg x), ?_⟩
  have h0 : (u n).idealValue (sphereMap (moebius G₀⁻¹) (moebiusAtInfinity G₀ ∞)) = 0 := by
    rw [sphereMap_moebius, moebiusAtInfinity_inv_apply, Wall.idealValue_infty]
    have : (u n).neg.a = -(u n).a := rfl
    linarith [hnonneg n]
  exact (Wall.idealValue_sphereMap_eq_zero_iff (hu n) _).1 h0

variable (hfree : ∀ a, D.Adj n a → ∀ g : G, g • n = n → g • a = a → g = 1)
  (hcomm : ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)
  (hfin : ∃ E : Finset (F × F), ∀ a b, D.Adj a b → ∃ g : G, (g • a, g • b) ∈ E)
  (hnb : ∃ a, D.Adj n a)
  (hlink : ∀ a b, D.Adj n a → D.Adj n b → Relation.ReflTransGen (IsCorner D n) a b)
include hfree hcomm hfin hnb hlink

/-- **One fixed point.** An element fixing a face whose neighbours are linked by corners has at
most one fixed point at infinity. -/
theorem eq_of_fixed {g : G} (hg : g ≠ 1) (hgn : g • n = n) {p q : OnePoint ℂ}
    (hp : sphereMap (R.φ g) p = p) (hq : sphereMap (R.φ g) q = q) : p = q := by
  by_contra hne
  obtain ⟨G₀, hGp, hGq⟩ := exists_moebiusAtInfinity_eq hne
  obtain ⟨hpx, hpn⟩ := R.idealValue_nonneg_of_fixed htf hg hgn hp
  obtain ⟨hqx, hqn⟩ := R.idealValue_nonneg_of_fixed htf hg hgn hq
  choose u hu using fun x => Wall.exists_value_apply_eq (moebius G₀⁻¹) (R.wall x)
  have hinner : ∀ x y, (u x).inner (u y) = (R.wall x).inner (R.wall y) := fun x y =>
    Wall.inner_eq_of_value_apply_eq (hu x) (hu y)
  have hmove : ∀ w, sphereMap (moebius G₀⁻¹) (moebiusAtInfinity G₀ w) = w := fun w => by
    rw [sphereMap_moebius, moebiusAtInfinity_inv_apply]
  have hz : ∀ x w, (u x).idealValue w = 0 ↔ (R.wall x).idealValue (moebiusAtInfinity G₀ w) = 0 :=
    fun x w => by rw [← Wall.idealValue_sphereMap_eq_zero_iff (hu x), hmove]
  have hnn : ∀ x w, 0 ≤ (u x).idealValue w ↔
      0 ≤ (R.wall x).idealValue (moebiusAtInfinity G₀ w) := fun x w => by
    rw [← Wall.idealValue_sphereMap_nonneg_iff (hu x), hmove]
  have hd : ∀ x, (u x).idealValue ((0 : ℂ) : OnePoint ℂ) = (u x).d := fun x => by
    simp [Wall.boundaryValue]
  -- the face is a vertical plane through the origin
  have han : (u n).a = 0 := (hz n ∞).2 (by rwa [hGp])
  have hdn : (u n).d = 0 := hd n ▸ (hz n _).2 (by rwa [hGq])
  set b := (u n).b
  have hb : normSq b = 1 := by
    have := (u n).normal
    rw [han] at this
    linarith
  -- the neighbours
  have hnbr : ∀ x, D.Adj n x → 0 < (u x).a ∧ 0 < (u x).d ∧ (conj b * (u x).b).re = 0 ∧
      1 < (conj b * (u x).b).im ^ 2 := fun x hx => by
    have hpos : ∀ {r w : OnePoint ℂ}, moebiusAtInfinity G₀ w = r → sphereMap (R.φ g) r = r →
        (R.wall n).idealValue r = 0 → 0 ≤ (R.wall x).idealValue r → 0 < (u x).idealValue w :=
      fun {r w} hw hr hrn hrx => ((hnn x w).2 (hw ▸ hrx)).lt_of_ne fun e =>
        hg (R.eq_one_of_sphereMap_eq htf hfree hrn (hw ▸ (hz x w).1 e.symm) hx hr)
    have ha : 0 < (u x).a := hpos hGp hp hpn (hpx x)
    have hd' : 0 < (u x).d := hd x ▸ hpos hGq hq hqn (hqx x)
    have hre : (conj b * (u x).b).re = 0 := by
      have h := hinner n x
      rw [R.inner_eq_zero n x hx] at h
      simp only [Wall.inner, han, hdn] at h
      linarith
    refine ⟨ha, hd', hre, ?_⟩
    have h1 := re_conj_mul_eq (v := (u x).b) (w := (u x).b) hb
    have h2 := (u x).normal
    have h3 : (conj (u x).b * (u x).b).re = normSq (u x).b := by
      simp [normSq_apply, mul_re]
    rw [h3, hre] at h1
    nlinarith [mul_pos ha hd']
  -- linked neighbours are on one side
  have hside : ∀ x y, D.Adj n x → D.Adj n y → IsCorner D n x y →
      0 < (conj b * (u x).b).im * (conj b * (u y).b).im := fun x y hx hy hxy => by
    by_contra! hle
    obtain ⟨hax, hdx, hrx, hsx⟩ := hnbr x hx
    obtain ⟨hay, hdy, hry, hsy⟩ := hnbr y hy
    have hlt : (u x).inner (u y) < -1 := by
      have h1 := re_conj_mul_eq (v := (u x).b) (w := (u y).b) hb
      rw [hrx, hry] at h1
      simp only [Wall.inner]
      nlinarith [mul_pos hax hdy, mul_pos hay hdx, mul_lt_mul'' hsx hsy zero_le_one zero_le_one]
    rw [hinner] at hlt
    rcases hxy.2.2 with h | ⟨c, hxn, hny, hyc, hcx, hxy', hnc, hnadj, hncadj⟩
    · rw [R.inner_eq_zero x y h] at hlt
      linarith
    · have := (Wall.exists_idealValue_eq_zero_of_square (R.inner_eq_zero _ _ hxn)
        (R.inner_eq_zero _ _ hny) (R.inner_eq_zero _ _ hyc) (R.inner_eq_zero _ _ hcx)
        (R.inner_le _ _ hxy' hnadj) (R.inner_le _ _ hnc hncadj) (R.value_base_pos x)
        (R.value_base_pos n) (R.value_base_pos y) (R.value_base_pos c)).1
      linarith
  obtain ⟨a₀, ha₀⟩ := hnb
  set s := (conj b * (u a₀).b).im
  have hs : s ≠ 0 := fun e => by
    have := (hnbr a₀ ha₀).2.2.2
    rw [show (conj b * (u a₀).b).im = 0 from e] at this
    norm_num at this
  have hall : ∀ x, D.Adj n x → 0 < s * (conj b * (u x).b).im := fun x hx => by
    have hgo : ∀ {y}, Relation.ReflTransGen (IsCorner D n) a₀ y →
        0 < s * (conj b * (u y).b).im := fun {y} h => by
      induction h with
      | refl => exact mul_self_pos.2 hs
      | @tail c d _ hcd ih =>
        have h2 := hside c d hcd.1 hcd.2.1 hcd
        have h3 := mul_pos ih h2
        have h4 : 0 < (conj b * (u c).b).im ^ 2 := by nlinarith [(hnbr c hcd.1).2.2.2]
        refine pos_of_mul_pos_left ?_ h4.le
        linarith [show s * (conj b * (u c).b).im * ((conj b * (u c).b).im *
          (conj b * (u d).b).im) = s * (conj b * (u d).b).im * (conj b * (u c).b).im ^ 2 by ring]
    exact hgo (hlink a₀ x ha₀ hx)
  -- the arc on the other side consists of ideal points of the face
  set f : ℝ → OnePoint ℂ := fun r => moebiusAtInfinity G₀ ((s * r : ℝ) * (I * b) : ℂ)
  have hf : Function.Injective f := fun r r' h => by
    have h1 := OnePoint.coe_injective (MulAction.injective (SpecialLinearGroup.toGL G₀) h)
    have hb0 : I * b ≠ 0 := mul_ne_zero I_ne_zero fun e => by simp [e] at hb
    exact mul_left_cancel₀ hs (ofReal_injective (mul_right_cancel₀ hb0 h1))
  have hface : ∀ r : ℝ, 0 ≤ r → (∀ x, 0 ≤ (R.wall x).idealValue (f r)) ∧
      (R.wall n).idealValue (f r) = 0 := fun r hr => by
    have hn0 : (R.wall n).idealValue (f r) = 0 := (hz n _).1 (by
      rw [Wall.idealValue_coe]
      simp only [Wall.boundaryValue, han, hdn, normSq_apply, mul_re, mul_im, conj_re, conj_im,
        ofReal_re, ofReal_im, I_re, I_im, b]
      ring)
    refine ⟨fun x => ?_, hn0⟩
    by_cases hxn : x = n
    · rw [hxn, hn0]
    by_cases hx : D.Adj n x
    · refine (hnn x _).1 ?_
      obtain ⟨hax, hdx, -, -⟩ := hnbr x hx
      rw [Wall.idealValue_coe, Wall.boundaryValue,
        show (conj (u x).b * ((s * r : ℝ) * (I * b))).re = r * (s * (conj b * (u x).b).im) by
          simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
          ring]
      nlinarith [mul_nonneg hr (hall x hx).le, normSq_nonneg ((s * r : ℝ) * (I * b) : ℂ)]
    · have := Wall.idealValue_add_nonneg (R.inner_le n x (Ne.symm hxn) hx) (o := R.base)
        (add_pos (R.value_base_pos n) (R.value_base_pos x)) (f r)
      linarith
  obtain ⟨Q, hQ, hQmem⟩ := R.exists_finite_ideal_face htf hfree hcomm hfin
  have := R.countable
  have hcount : (Ici (0 : ℝ)).Countable := by
    refine ((countable_iUnion fun h : G => (hQ.countable.preimage
      (f := sphereMap (R.φ h)) (Function.LeftInverse.injective
        (sphereMap_inv_apply (R.φ h))))).preimage hf).mono fun r hr => ?_
    obtain ⟨h, -, hh⟩ := hQmem _ (hface r hr).1 (hface r hr).2
    exact mem_iUnion.2 ⟨h, hh⟩
  have h1 := hcount.le_aleph0
  rw [Cardinal.mk_Ici_real] at h1
  exact not_le_of_gt Cardinal.aleph0_lt_continuum h1

/-- **The point of a face with a nontrivial stabiliser**: it is on the plane of the face and of
no neighbour, and its null vector is fixed by the stabiliser. -/
theorem exists_face_point (hstab : ∃ g : G, g ≠ 1 ∧ g • n = n) :
    ∃ q : OnePoint ℂ, (∀ x, 0 ≤ (R.wall x).idealValue q) ∧ (R.wall n).idealValue q = 0 ∧
      (∀ a, D.Adj n a → (R.wall a).idealValue q ≠ 0) ∧
      ∀ g : G, g • n = n → lorentzMap (R.φ g) (nullLift q) = nullLift q := by
  obtain ⟨g₀, hg₀, hg₀n⟩ := hstab
  obtain ⟨A, hA⟩ := R.orientation ⟨g₀, rfl⟩
  obtain ⟨q, hq⟩ := exists_moebiusAtInfinity_eq_self A
  rw [← sphereMap_moebius, hA] at hq
  obtain ⟨hqx, hqn⟩ := R.idealValue_nonneg_of_fixed htf hg₀ hg₀n hq
  refine ⟨q, hqx, hqn, fun a ha h0 =>
    hg₀ (R.eq_one_of_sphereMap_eq htf hfree hqn h0 ha hq), fun g hgn => ?_⟩
  rcases eq_or_ne g 1 with rfl | hg
  · rw [map_one, lorentzMap_one]
  have hgq : sphereMap (R.φ g) q = q := R.eq_of_fixed htf hfree hcomm hfin hnb hlink hg₀ hg₀n
    (by rw [← sphereMap_mul, ← map_mul, hcomm g₀ g hg₀n hgn, map_mul, sphereMap_mul, hq]) hq
  obtain ⟨G₀, hG⟩ := exists_moebiusAtInfinity_infty_eq q
  obtain ⟨h, h10, hh⟩ := R.exists_upper (g := g) (G₀ := G₀) (by rwa [hG])
  -- without a second fixed point it keeps the heights
  have he : h 0 0 ^ 2 = 1 := by
    by_contra he
    set c := h 0 0 * h 0 1 / (1 - h 0 0 ^ 2)
    have hc : moebiusAtInfinity h (c : OnePoint ℂ) = (c : OnePoint ℂ) := by
      rw [Kleinian.moebiusAtInfinity_coe_of_upper h10, OnePoint.coe_eq_coe]
      have : (1 : ℂ) - h 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm he)
      simp only [c]
      field_simp
      ring
    have hfix : sphereMap (R.φ g) (moebiusAtInfinity G₀ c) = moebiusAtInfinity G₀ c := by
      rw [← sphereMap_moebius, ← sphereMap_mul, hh, sphereMap_mul, sphereMap_moebius h, hc]
    have e := R.eq_of_fixed htf hfree hcomm hfin hnb hlink hg hgn hfix hgq
    rw [← hG] at e
    exact OnePoint.coe_ne_infty c (MulAction.injective (SpecialLinearGroup.toGL G₀) e)
  have hρ : normSq (h 0 0) = 1 := by
    have h1 := congrArg normSq he
    rw [map_pow, map_one] at h1
    exact (pow_eq_one_iff_of_nonneg (normSq_nonneg _) two_ne_zero).1 h1
  obtain ⟨c, hc, hX⟩ := exists_nullLift_sphereMap (moebius G₀) (∞ : OnePoint ℂ)
  rw [sphereMap_moebius, hG] at hX
  have h2 : lorentzMap (R.φ g) (c • nullLift q) = c • nullLift q := by
    rw [← hX, ← lorentzMap_mul, hh, lorentzMap_mul,
      lorentzMap_moebius_nullLift_infty h10 hρ]
  rw [map_smul] at h2
  exact smul_right_injective _ hc.ne' h2

end Manifold3.Pattern.Realisation
