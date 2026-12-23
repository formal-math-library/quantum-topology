import Canon.Models.EulerCharContractible
import Canon.Models.FirstHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open CategoryTheory CategoryTheory.Limits Set Topology FirstHomology

noncomputable section

namespace EulerCharModels

/-- The twice-punctured plane `ℂ ∖ {-1, 1}`. -/
abbrev TwicePunctured : Type := {z : ℂ // z ≠ -1 ∧ z ≠ 1}

/-- The twice-punctured plane is path-connected. -/
instance : PathConnectedSpace TwicePunctured := by
  have h : IsPathConnected ({-1, 1}ᶜ : Set ℂ) :=
    ((countable_singleton 1).insert (-1)).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have := isPathConnected_iff_pathConnectedSpace.1 h
  refine Function.Surjective.pathConnectedSpace
    (f := fun z : ({-1, 1}ᶜ : Set ℂ) => (⟨z.1, ?_⟩ : TwicePunctured)) ?_ ?_
  · exact not_or.1 z.2
  · exact fun z => ⟨⟨z.1, not_or.2 z.2⟩, rfl⟩
  · fun_prop

/-- The map `y ↦ f y / ‖f y‖` to the unit circle, for a continuous `f` without zeros. -/
def normCircle {Y : Type} [TopologicalSpace Y] (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) :
    C(Y, Circle) :=
  ⟨fun y => ⟨(‖f y‖⁻¹ : ℝ) • f y, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf y))⟩,
    (((continuous_norm.comp f.continuous).inv₀ fun y => norm_ne_zero_iff.2 (hf y)).smul
      f.continuous).subtype_mk _⟩

/-- The value of `normCircle f` is `f y / ‖f y‖`. -/
lemma coe_normCircle {Y : Type} [TopologicalSpace Y] (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) (y : Y) :
    ((normCircle f hf y : Circle) : ℂ) = (‖f y‖⁻¹ : ℝ) • f y := rfl

/-- `normCircle` fixes points of the circle scaled by `ρ > 0`: `ρζ / ‖ρζ‖ = ζ`. -/
lemma normalize_smul_circle {ρ : ℝ} (hρ : 0 < ρ) (ζ : Circle) :
    (‖ρ • (ζ : ℂ)‖⁻¹ : ℝ) • (ρ • (ζ : ℂ)) = ζ := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul]

/-- The inclusion `U → Y` of a subset, as a continuous map. -/
def incl {Y : Type} [TopologicalSpace Y] (U : Set Y) : C(U, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A puncture `c ∈ {-1, 1}` is avoided by every point of the twice-punctured plane. -/
lemma ne_puncture {c : ℂ} (hc : c = -1 ∨ c = 1) (x : TwicePunctured) : (x : ℂ) ≠ c := by
  rcases hc with rfl | rfl
  exacts [x.2.1, x.2.2]

/-- The winding map `x ↦ (x - c) / ‖x - c‖` about a puncture `c ∈ {-1, 1}`. -/
def wind {c : ℂ} (hc : c = -1 ∨ c = 1) : C(TwicePunctured, Circle) :=
  normCircle ⟨fun x => (x : ℂ) - c, by fun_prop⟩ fun x => sub_ne_zero.2 (ne_puncture hc x)

/-- The data of a piece of the cover: a convex set `W ⊆ ℂ` that contains the puncture `c`
together with the circle of radius `ρ > 0` about it, and no other puncture. -/
structure Side where
  /-- the convex set -/
  W : Set ℂ
  /-- the puncture inside `W` -/
  c : ℂ
  /-- the radius of the core circle -/
  ρ : ℝ
  /-- the puncture is `-1` or `1` -/
  hc : c = -1 ∨ c = 1
  /-- the radius is positive -/
  hρ : 0 < ρ
  /-- `W` is convex -/
  convex : Convex ℝ W
  /-- the circle of radius `ρ` about `c` lies in `W` -/
  sphere_mem : ∀ ζ : Circle, c + ρ • (ζ : ℂ) ∈ W
  /-- the only puncture in `W` is `c` -/
  avoid : ∀ w ∈ W, w ≠ c → w ≠ -1 ∧ w ≠ 1

namespace Side

variable (S : Side)

/-- The part `W ∖ {-1, 1}` of the twice-punctured plane cut out by a side. -/
def piece : Set TwicePunctured := {x | (x : ℂ) ∈ S.W}

/-- The points `c + ρζ` of the core circle are not the puncture `c`. -/
lemma core_ne (ζ : Circle) : S.c + S.ρ • (ζ : ℂ) ≠ S.c := by
  rw [Ne, add_eq_left, smul_eq_zero, not_or]
  exact ⟨S.hρ.ne', Circle.coe_ne_zero ζ⟩

/-- The core circle `ζ ↦ c + ρζ` of a piece. -/
def sec : C(Circle, S.piece) :=
  ⟨fun ζ => ⟨⟨S.c + S.ρ • (ζ : ℂ), S.avoid _ (S.sphere_mem ζ) (S.core_ne ζ)⟩, S.sphere_mem ζ⟩,
    (((by fun_prop : Continuous fun ζ : Circle => S.c + S.ρ • (ζ : ℂ)).subtype_mk _).subtype_mk
      _)⟩

/-- The radial retraction `x ↦ (x - c) / ‖x - c‖` of a piece onto the circle. -/
def ret : C(S.piece, Circle) := (wind S.hc).comp (incl S.piece)

/-- The retraction is a left inverse of the core circle. -/
lemma ret_sec : S.ret.comp S.sec = ContinuousMap.id Circle := by
  refine ContinuousMap.ext fun ζ => Circle.ext ?_
  change (‖S.c + S.ρ • (ζ : ℂ) - S.c‖⁻¹ : ℝ) • (S.c + S.ρ • (ζ : ℂ) - S.c) = ζ
  rw [add_sub_cancel_left, normalize_smul_circle S.hρ]

/-- The points of the segment from `c + ρ (x - c)/‖x - c‖` to `x ≠ c` are not `c`. -/
lemma segment_ne {x : ℂ} (hx : x ≠ S.c) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) • (S.c + S.ρ • ((‖x - S.c‖⁻¹ : ℝ) • (x - S.c))) + t • x ≠ S.c := by
  have hd : 0 < ‖x - S.c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hpos : 0 < (1 - t) * S.ρ * ‖x - S.c‖⁻¹ + t := by
    rcases t0.eq_or_lt with h0 | h0
    · rw [← h0]
      have := S.hρ
      positivity
    · have : 0 ≤ (1 - t) * S.ρ * ‖x - S.c‖⁻¹ :=
        mul_nonneg (mul_nonneg (by linarith) S.hρ.le) (inv_nonneg.2 hd.le)
      linarith
  have e : (1 - t) • (S.c + S.ρ • ((‖x - S.c‖⁻¹ : ℝ) • (x - S.c))) + t • x - S.c =
      ((1 - t) * S.ρ * ‖x - S.c‖⁻¹ + t) • (x - S.c) := by module
  intro h
  rw [h, sub_self, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · exact hpos.ne' e
  · exact hx (sub_eq_zero.1 e)

/-- The straight-line homotopy from `sec ∘ ret` to the identity of a piece. -/
def htpy : (S.sec.comp S.ret).Homotopy (ContinuousMap.id S.piece) where
  toFun p := ⟨⟨(1 - (p.1 : ℝ)) • ((S.sec (S.ret p.2)).1 : ℂ) + (p.1 : ℝ) • (p.2.1 : ℂ),
    S.avoid _ (S.convex (S.sec (S.ret p.2)).2 p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring))
      (S.segment_ne (ne_puncture S.hc p.2.1) p.1.2.1 p.1.2.2)⟩,
    S.convex (S.sec (S.ret p.2)).2 p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : Continuous fun p : unitInterval × S.piece => ((S.sec (S.ret p.2)).1 : ℂ) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp
        ((S.sec.comp S.ret).continuous.comp continuous_snd))
    have h2 : Continuous fun p : unitInterval × S.piece => ((p.2.1 : TwicePunctured) : ℂ) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  map_zero_left y := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, ContinuousMap.comp_apply]
  map_one_left y := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, ContinuousMap.id_apply]

/-- A piece is homotopy equivalent to the circle, by the radial retraction. -/
def homotopyEquiv : ContinuousMap.HomotopyEquiv S.piece Circle where
  toFun := S.ret
  invFun := S.sec
  left_inv := ⟨S.htpy⟩
  right_inv := by
    rw [ret_sec]

/-- `H₁` of a piece is free of rank one: `H₁(W ∖ {-1, 1}; R) ≃ R`. -/
def h1Equiv (R : Type) [CommRing R] : H1 R S.piece ≃ₗ[R] R :=
  (H1equivOfHomotopyEquiv R S.homotopyEquiv).trans (circleEquiv R)

/-- `H₁` of a piece has rank one over `ℚ`. -/
theorem finrank_H1 : Module.finrank ℚ (H1 ℚ S.piece) = 1 := by
  rw [LinearEquiv.finrank_eq (S.h1Equiv ℚ), Module.finrank_self]

/-- A piece is path-connected: each point is joined to the core circle by the homotopy. -/
theorem isPathConnected : IsPathConnected S.piece := by
  rw [isPathConnected_iff_pathConnectedSpace]
  have hj : ∀ y : S.piece, Joined y (S.sec 1) := by
    intro y
    have h1 : Joined (S.sec (S.ret y)) y :=
      ⟨{ toFun := fun t => S.htpy (t, y)
         continuous_toFun := by fun_prop
         source' := S.htpy.apply_zero y
         target' := S.htpy.apply_one y }⟩
    exact h1.symm.trans ((PathConnectedSpace.joined _ _).map S.sec.continuous)
  exact ⟨⟨S.sec 1⟩, fun x y => (hj x).trans (hj y).symm⟩

end Side

namespace Side

/-- The left side: the half-plane `re z < 1/2`, the puncture `-1`, radius `1/2`. -/
def left : Side where
  W := {z | z.re < 1 / 2}
  c := -1
  ρ := 1 / 2
  hc := Or.inl rfl
  hρ := by norm_num
  convex := convex_halfSpace_re_lt _
  sphere_mem ζ := by
    have := Complex.re_le_norm (ζ : ℂ)
    rw [Circle.norm_coe] at this
    simp only [mem_ofPred_eq, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.smul_re,
      smul_eq_mul]
    linarith
  avoid w hw hc := ⟨hc, fun h => by
    rw [h, mem_ofPred_eq, Complex.one_re] at hw
    norm_num at hw⟩

/-- The right side: the half-plane `re z > -1/2`, the puncture `1`, radius `1/2`. -/
def right : Side where
  W := {z | -1 / 2 < z.re}
  c := 1
  ρ := 1 / 2
  hc := Or.inr rfl
  hρ := by norm_num
  convex := convex_halfSpace_re_gt _
  sphere_mem ζ := by
    have := Complex.abs_re_le_norm (ζ : ℂ)
    rw [Circle.norm_coe, abs_le] at this
    simp only [mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.smul_re, smul_eq_mul]
    linarith
  avoid w hw hc := ⟨fun h => by
    rw [h, mem_ofPred_eq, Complex.neg_re, Complex.one_re] at hw
    norm_num at hw, hc⟩

variable (S : Side)

/-- The small loop `ζ ↦ c + ρζ` about the puncture of a side, as a free loop in the
twice-punctured plane. -/
def loop : C(Circle, TwicePunctured) := (incl S.piece).comp S.sec

/-- The winding map about `c` undoes the small loop about `c`. -/
lemma wind_loop : (wind S.hc).comp S.loop = ContinuousMap.id Circle := S.ret_sec

/-- The inclusion of the circle into the closed disc. -/
def discIncl : C(Circle, Disc) := ⟨fun ζ => ⟨ζ, circle_mem_disc ζ⟩, by fun_prop⟩

/-- If `ρ < ‖c - c'‖`, the points `c + ρz - c'` with `‖z‖ ≤ 1` are not `0`. -/
lemma disc_ne {c' : ℂ} (h : S.ρ < ‖S.c - c'‖) (z : Disc) : S.c + S.ρ • (z : ℂ) - c' ≠ 0 := by
  intro e
  have e' : S.c - c' = -(S.ρ • (z : ℂ)) := by linear_combination e
  have hz := mem_closedBall_zero_iff.1 z.2
  rw [e', norm_neg, norm_smul, Real.norm_of_nonneg S.hρ.le] at h
  nlinarith [S.hρ]

/-- The winding map about the other puncture `c'` kills the class of the small loop about `c`,
because on that loop it extends over the closed disc. -/
theorem H1map_wind_loop_other (R : Type) [CommRing R] {c' : ℂ} (hc' : c' = -1 ∨ c' = 1)
    (h : S.ρ < ‖S.c - c'‖) : H1map R (wind hc') (clsMap R S.loop) = 0 := by
  let k : C(Disc, Circle) :=
    normCircle ⟨fun z => S.c + S.ρ • (z : ℂ) - c', by fun_prop⟩ (S.disc_ne h)
  have e : (wind hc').comp S.loop = k.comp discIncl := rfl
  have := H1_disc R
  rw [H1map_clsMap, e, ← H1map_clsMap, Subsingleton.elim (clsMap R discIncl) 0, map_zero]

/-- The winding map about `c` sends the class of the small loop about `c` to the generator. -/
theorem circleEquiv_wind_loop (R : Type) [CommRing R] :
    circleEquiv R (H1map R (wind S.hc) (clsMap R S.loop)) = 1 := by
  rw [H1map_clsMap, wind_loop, clsMap, H1map_id, LinearMap.id_apply, circleEquiv_apply,
    circleDeg_circPath]

end Side

/-- The two winding numbers, about `-1` and about `1`: `H₁(ℂ ∖ {-1, 1}; R) → R × R`. -/
def windings (R : Type) [CommRing R] : H1 R TwicePunctured →ₗ[R] R × R :=
  ((circleEquiv R).toLinearMap ∘ₗ H1map R (wind Side.left.hc)).prod
    ((circleEquiv R).toLinearMap ∘ₗ H1map R (wind Side.right.hc))

/-- The small loop about `-1` has winding numbers `(1, 0)`. -/
theorem windings_left (R : Type) [CommRing R] : windings R (clsMap R Side.left.loop) = (1, 0) :=
  Prod.ext (Side.left.circleEquiv_wind_loop R) (by
    change circleEquiv R (H1map R (wind Side.right.hc) (clsMap R Side.left.loop)) = 0
    rw [Side.left.H1map_wind_loop_other R Side.right.hc (by
      change (1 / 2 : ℝ) < ‖(-1 : ℂ) - 1‖
      norm_num), map_zero])

/-- The small loop about `1` has winding numbers `(0, 1)`. -/
theorem windings_right (R : Type) [CommRing R] : windings R (clsMap R Side.right.loop) = (0, 1) :=
  Prod.ext (by
    change circleEquiv R (H1map R (wind Side.left.hc) (clsMap R Side.right.loop)) = 0
    rw [Side.right.H1map_wind_loop_other R Side.left.hc (by
      change (1 / 2 : ℝ) < ‖(1 : ℂ) - -1‖
      norm_num), map_zero]) (Side.right.circleEquiv_wind_loop R)

/-- The winding numbers `H₁(ℂ ∖ {-1, 1}; R) → R × R` are onto. -/
theorem windings_surjective (R : Type) [CommRing R] : Function.Surjective (windings R) :=
  fun v => ⟨v.1 • clsMap R Side.left.loop + v.2 • clsMap R Side.right.loop, by
    rw [map_add, map_smul, map_smul, windings_left, windings_right, Prod.smul_mk, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      mul_zero, mul_one, add_zero, zero_add]⟩

section Cover

open FirstHomology.Singular FirstHomology.Loops

variable (R : Type) [Ring R] {X : Type} [TopologicalSpace X] {b : X} (c : ∀ p : X, Path b p)

/-- The 1-chain `c_p + δ - c_q` of a path `δ : p → q`, closed up by paths `c` from `b`. -/
def closeCh {p q : X} (δ : Path p q) : Pth X →₀ R := ch R (c p) + ch R δ - ch R (c q)

/-- The closed-up chain `c_p + δ - c_q` is a cycle. -/
lemma closeCh_mem {p q : X} (δ : Path p q) : closeCh R c δ ∈ Zc R X := by
  simp only [closeCh, Zc, LinearMap.mem_ker, map_add, map_sub, bd_ch]
  abel

/-- The class in `H₁(X; R)` of a path `δ : p → q` closed up by the paths `c` from `b`. -/
def closeUp {p q : X} (δ : Path p q) : H1 R X := kap R X ⟨_, closeCh_mem R c δ⟩

/-- Closing up is additive under concatenation of paths. -/
lemma closeUp_trans {p q r : X} (δ₁ : Path p q) (δ₂ : Path q r) :
    closeUp R c (δ₁.trans δ₂) = closeUp R c δ₁ + closeUp R c δ₂ := by
  have hm : ch R (δ₁.trans δ₂) - ch R δ₁ - ch R δ₂ ∈ Zc R X := by
    simp only [Zc, LinearMap.mem_ker, map_sub, bd_ch]
    abel
  rw [← sub_eq_zero, closeUp, closeUp, closeUp, ← map_add, ← map_sub]
  convert kap_trans δ₁ δ₂ hm using 2
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_add, closeCh]
  abel

/-- Homotopic paths have the same closed-up class. -/
lemma closeUp_homotopic {p q : X} {δ δ' : Path p q} (h : δ.Homotopic δ') :
    closeUp R c δ = closeUp R c δ' := by
  have hm : ch R δ - ch R δ' ∈ Zc R X := by
    rw [Zc, LinearMap.mem_ker, map_sub, sub_eq_zero, bd_ch, bd_ch]
  rw [← sub_eq_zero, closeUp, closeUp, ← map_sub]
  convert kap_homotopic δ δ' hm h using 2
  apply Subtype.ext
  simp only [Submodule.coe_sub, closeCh]
  abel

/-- Two paths with the same values have the same closed-up class. -/
lemma closeUp_congr {p q p' q' : X} (δ : Path p q) (δ' : Path p' q') (h : ∀ t, δ t = δ' t) :
    closeUp R c δ = closeUp R c δ' := by
  obtain rfl : p = p' := by rw [← δ.source, h, δ'.source]
  obtain rfl : q = q' := by rw [← δ.target, h, δ'.target]
  obtain rfl : δ = δ' := Path.ext (funext h)
  rfl

/-- The closed-up class of a loop is its class. -/
lemma closeUp_loop {x : X} (γ : Path x x) : closeUp R c γ = cls R γ := by
  rw [closeUp, cls]
  congr 1
  apply Subtype.ext
  exact add_sub_cancel_left _ _

/-- A path of `X` that lies in `U ⊆ X`, as a path of `U`. -/
def liftPath {U : Set X} {p q : X} (δ : Path p q) (h : ∀ t, δ t ∈ U) :
    Path (⟨p, δ.source ▸ h 0⟩ : U) ⟨q, δ.target ▸ h 1⟩ where
  toFun t := ⟨δ t, h t⟩
  continuous_toFun := δ.continuous.subtype_mk _
  source' := Subtype.ext δ.source
  target' := Subtype.ext δ.target

/-- If a path and its two connecting paths lie in `U`, its closed-up class comes from
`H₁(U; R)`. -/
lemma closeUp_mem_range {U : Set X} {p q : X} (δ : Path p q) (h : ∀ t, δ t ∈ U)
    (hp : ∀ t, c p t ∈ U) (hq : ∀ t, c q t ∈ U) :
    closeUp R c δ ∈ LinearMap.range (H1map R (incl U)) := by
  set z := ch R (liftPath (c p) hp) + ch R (liftPath δ h) - ch R (liftPath (c q) hq)
  have hz : z ∈ Zc R U := by
    simp only [z, Zc, LinearMap.mem_ker, map_add, map_sub, bd_ch]
    abel
  have e : pmap R (incl U) z = closeCh R c δ := by
    simp only [z, map_add, map_sub, pmap_ch]
    rfl
  refine ⟨kap R U ⟨z, hz⟩, ?_⟩
  rw [kap_natural (incl U) ⟨z, hz⟩ (e ▸ closeCh_mem R c δ)]
  exact congrArg (kap R X) (Subtype.ext e)

/-- The affine path `t ↦ (1 - t) a + t b` in the unit interval. -/
def segI (a b : unitInterval) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * a + t * b, by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, t.2.1, t.2.2]⟩
  continuous_toFun := (by fun_prop : Continuous fun t : unitInterval =>
    (1 - (t : ℝ)) * a + t * b).subtype_mk _
  source' := Subtype.ext (by
    change (1 - (0 : ℝ)) * a + 0 * b = a
    ring)
  target' := Subtype.ext (by
    change (1 - (1 : ℝ)) * a + 1 * b = b
    ring)

/-- The affine path between two points of a ball of `[0, 1]` stays in the ball. -/
lemma segI_mem_ball {a u v : unitInterval} {ε : ℝ} (hu : dist u a < ε) (hv : dist v a < ε)
    (t : unitInterval) : dist (segI u v t) a < ε := by
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
  have := convex_ball (a : ℝ) ε hu hv h1 t.2.1 (sub_add_cancel 1 (t : ℝ))
  rw [smul_eq_mul, smul_eq_mul, Metric.mem_ball] at this
  exact this

/-- Every point of `[0, 1]` has a ball on which the affine pieces of `γ` close up to classes
in the span of `H₁(U)` and `H₁(V)`. -/
lemma exists_ball_closeUp_mem {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) (hcU : ∀ p ∈ U, ∀ t, c p t ∈ U)
    (hcV : ∀ p ∈ V, ∀ t, c p t ∈ V) {x y : X} (γ : Path x y) (a : unitInterval) :
    ∃ ε > 0, ∀ u v : unitInterval, dist u a < ε → dist v a < ε →
      closeUp R c ((segI u v).map γ.continuous) ∈
        LinearMap.range (H1map R (incl U)) ⊔ LinearMap.range (H1map R (incl V)) := by
  rcases hcov (γ a) with ha | ha
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU.preimage γ.continuous) a ha
    refine ⟨ε, hε, fun u v hu hv => Submodule.mem_sup_left ?_⟩
    exact closeUp_mem_range R c _ (fun t => hb (segI_mem_ball hu hv t))
      (hcU _ (hb hu)) (hcU _ (hb hv))
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hV.preimage γ.continuous) a ha
    refine ⟨ε, hε, fun u v hu hv => Submodule.mem_sup_right ?_⟩
    exact closeUp_mem_range R c _ (fun t => hb (segI_mem_ball hu hv t))
      (hcV _ (hb hu)) (hcV _ (hb hv))

/-- Let `X = U ∪ V` with `U`, `V` open, and let `c` be paths from `b` to every point that stay
in `U` (in `V`) when they end in `U` (in `V`). Then the class of every loop of `X` lies in
the span of the images of `H₁(U; R)` and `H₁(V; R)`. -/
theorem cls_mem_sup {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcov : ∀ x, x ∈ U ∨ x ∈ V)
    (hcU : ∀ p ∈ U, ∀ t, c p t ∈ U) (hcV : ∀ p ∈ V, ∀ t, c p t ∈ V) {x : X} (γ : Path x x) :
    cls R γ ∈ LinearMap.range (H1map R (incl U)) ⊔ LinearMap.range (H1map R (incl V)) := by
  set S := LinearMap.range (H1map R (incl U)) ⊔ LinearMap.range (H1map R (incl V))
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  let Ψ : unitInterval → unitInterval → H1 R X := fun u v =>
    closeUp R c ((segI u v).map γ.continuous)
  have hadd : ∀ u v w, Ψ u w = Ψ u v + Ψ v w := fun u v w => by
    change closeUp R c _ = closeUp R c _ + closeUp R c _
    rw [← closeUp_trans, ← Path.map_trans]
    exact closeUp_homotopic R c
      (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic _ _) γ.toContinuousMap)
  have hloc := exists_ball_closeUp_mem R c hU hV hcov hcU hcV γ
  have hopen : IsOpen {a | Ψ 0 a ∈ S} := Metric.isOpen_iff.2 fun a ha => by
    obtain ⟨ε, hε, h⟩ := hloc a
    refine ⟨ε, hε, fun u hu => ?_⟩
    change Ψ 0 u ∈ S
    rw [hadd 0 a u]
    exact S.add_mem ha (h a u (by rw [dist_self]; exact hε) hu)
  have hclosed : IsClosed {a | Ψ 0 a ∈ S} := isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun a ha => by
    obtain ⟨ε, hε, h⟩ := hloc a
    refine ⟨ε, hε, fun u hu hu' => ha ?_⟩
    change Ψ 0 a ∈ S
    rw [hadd 0 u a]
    exact S.add_mem hu' (h u a hu (by rw [dist_self]; exact hε)))
  have h0 : Ψ 0 0 ∈ S := by
    obtain ⟨ε, hε, h⟩ := hloc 0
    exact h 0 0 (by rw [dist_self]; exact hε) (by rw [dist_self]; exact hε)
  have h1 : (1 : unitInterval) ∈ {a | Ψ 0 a ∈ S} := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩]
    exact mem_univ _
  have e : Ψ 0 1 = cls R γ := by
    rw [← closeUp_loop R c γ]
    refine closeUp_congr R c _ _ fun t => congrArg γ (Subtype.ext ?_)
    change (1 - (t : ℝ)) * 0 + t * 1 = t
    ring
  rw [← e]
  exact h1

/-- If `U`, `V` and `U ∩ V ∋ b` are path-connected and `U ∪ V = X`, there are paths from `b`
to every point that stay in `U` (in `V`) when they end in `U` (in `V`). -/
theorem exists_connectors {U V : Set X} (hU : IsPathConnected U) (hV : IsPathConnected V)
    (hUV : IsPathConnected (U ∩ V)) (hb : b ∈ U ∩ V) (hcov : ∀ x, x ∈ U ∨ x ∈ V) :
    ∃ c : ∀ p : X, Path b p, (∀ p ∈ U, ∀ t, c p t ∈ U) ∧ (∀ p ∈ V, ∀ t, c p t ∈ V) := by
  have key : ∀ p : X, ∃ δ : Path b p, (p ∈ U → ∀ t, δ t ∈ U) ∧ (p ∈ V → ∀ t, δ t ∈ V) := by
    intro p
    by_cases h : p ∈ U ∩ V
    · have hj := hUV.joinedIn b hb p h
      exact ⟨hj.somePath, fun _ t => (hj.somePath_mem t).1, fun _ t => (hj.somePath_mem t).2⟩
    · rcases hcov p with hp | hp
      · have hj := hU.joinedIn b hb.1 p hp
        exact ⟨hj.somePath, fun _ t => hj.somePath_mem t, fun h' => absurd ⟨hp, h'⟩ h⟩
      · have hj := hV.joinedIn b hb.2 p hp
        exact ⟨hj.somePath, fun h' => absurd ⟨h', hp⟩ h, fun _ t => hj.somePath_mem t⟩
  choose c hc using key
  exact ⟨c, fun p hp => (hc p).1 hp, fun p hp => (hc p).2 hp⟩

/-- Mayer–Vietoris in degree one, the onto half: if `X = U ∪ V` with `U`, `V` open and `U`,
`V`, `U ∩ V` path-connected (and `U ∩ V` nonempty), then `H₁(U; R) ⊕ H₁(V; R) → H₁(X; R)` is
onto, i.e. the images of `H₁(U; R)` and `H₁(V; R)` span `H₁(X; R)`. -/
theorem range_sup_range_eq_top {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V)
    (hU : IsPathConnected U) (hV : IsPathConnected V) (hUV : IsPathConnected (U ∩ V))
    (hcov : ∀ x, x ∈ U ∨ x ∈ V) :
    LinearMap.range (H1map R (incl U)) ⊔ LinearMap.range (H1map R (incl V)) = ⊤ := by
  obtain ⟨b, hb⟩ := hUV.nonempty
  obtain ⟨c, hcU, hcV⟩ := exists_connectors hU hV hUV hb hcov
  refine eq_top_iff.2 ?_
  rw [← cls_span R]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨x, γ⟩, rfl⟩
  exact cls_mem_sup R c hUo hVo hcov hcU hcV γ

end Cover

section Assembly

/-- The pieces `re z < 1/2` and `re z > -1/2` are open in the twice-punctured plane. -/
lemma isOpen_left_right : IsOpen Side.left.piece ∧ IsOpen Side.right.piece :=
  ⟨isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const,
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)⟩

/-- The two pieces cover the twice-punctured plane. -/
lemma left_or_right (x : TwicePunctured) : x ∈ Side.left.piece ∨ x ∈ Side.right.piece := by
  by_cases h : (x : ℂ).re < 1 / 2
  · exact Or.inl h
  · exact Or.inr (show -1 / 2 < (x : ℂ).re by linarith)

/-- The overlap of the two pieces, the strip `-1/2 < re z < 1/2`, is path-connected. -/
theorem isPathConnected_left_inter_right :
    IsPathConnected (Side.left.piece ∩ Side.right.piece) := by
  let T : Set ℂ := {z | -1 / 2 < z.re} ∩ {z | z.re < 1 / 2}
  have hT : IsPathConnected T :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPathConnected
      ⟨0, by norm_num [T]⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hT
  have hne : ∀ z : T, (z : ℂ) ≠ -1 ∧ (z : ℂ) ≠ 1 := fun z =>
    Side.left.avoid _ z.2.2 (fun h => by
      have : -1 / 2 < (z : ℂ).re := z.2.1
      rw [show (z : ℂ) = -1 from h, Complex.neg_re, Complex.one_re] at this
      norm_num at this)
  let g : C(T, TwicePunctured) := ⟨fun z => ⟨z, hne z⟩, continuous_subtype_val.subtype_mk _⟩
  have e : range g = Side.left.piece ∩ Side.right.piece := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.2.2, z.2.1⟩
    · rintro ⟨hl, hr⟩
      exact ⟨⟨x, hr, hl⟩, rfl⟩
  rw [← e]
  exact isPathConnected_range g.continuous

/-- `H₁(ℂ ∖ {-1, 1}; R)` is spanned by the images of `H₁` of the two half-plane pieces. -/
theorem twicePunctured_range_sup (R : Type) [Ring R] :
    LinearMap.range (H1map R (incl Side.left.piece)) ⊔
      LinearMap.range (H1map R (incl Side.right.piece)) = ⊤ :=
  range_sup_range_eq_top R isOpen_left_right.1 isOpen_left_right.2 Side.left.isPathConnected
    Side.right.isPathConnected isPathConnected_left_inter_right left_or_right

/-- The map `H₁(U; ℚ) × H₁(V; ℚ) → H₁(ℂ ∖ {-1, 1}; ℚ)` induced by the two pieces is onto. -/
theorem coprod_surjective :
    Function.Surjective ((H1map ℚ (incl Side.left.piece)).coprod
      (H1map ℚ (incl Side.right.piece))) := by
  exact LinearMap.range_eq_top.1
    ((LinearMap.range_coprod _ _).trans (twicePunctured_range_sup ℚ))

/-- `H₁(ℂ ∖ {-1, 1}; ℚ)` is finite-dimensional. -/
instance : Module.Finite ℚ (H1 ℚ TwicePunctured) :=
  have := Module.Finite.equiv (Side.left.h1Equiv ℚ).symm
  have := Module.Finite.equiv (Side.right.h1Equiv ℚ).symm
  Module.Finite.of_surjective _ coprod_surjective

/-- `H₁(ℂ ∖ {-1, 1}; ℚ)` has dimension `2`. -/
theorem finrank_H1_twicePunctured : Module.finrank ℚ (H1 ℚ TwicePunctured) = 2 := by
  have := Module.Finite.equiv (Side.left.h1Equiv ℚ).symm
  have := Module.Finite.equiv (Side.right.h1Equiv ℚ).symm
  have hle := LinearMap.finrank_le_finrank_of_surjective coprod_surjective
  have hge := LinearMap.finrank_le_finrank_of_surjective (windings_surjective ℚ)
  rw [Module.finrank_prod, Side.finrank_H1, Side.finrank_H1] at hle
  rw [Module.finrank_prod, Module.finrank_self] at hge
  omega

/-- The winding numbers about `-1` and `1` identify `H₁(ℂ ∖ {-1, 1}; ℚ)` with `ℚ²`. -/
theorem windings_bijective : Function.Bijective (windings ℚ) := by
  refine ⟨?_, windings_surjective ℚ⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := LinearMap.finrank_range_add_finrank_ker (windings ℚ)
  rw [LinearMap.range_eq_top.2 (windings_surjective ℚ), finrank_top, Module.finrank_prod,
    Module.finrank_self, finrank_H1_twicePunctured] at h
  omega

/-- If `H_k(ℂ ∖ {-1, 1}; ℚ) = 0` for all `k ≥ 2`, then `χ(ℂ ∖ {-1, 1}) = 1 - 2 = -1`. -/
theorem eulerChar_twicePunctured_of_isZero (h : ∀ k ≥ 2, IsZero (HR k TwicePunctured)) :
    AlgebraicTopology.eulerChar TwicePunctured = -1 := by
  rw [eulerChar_eq_one_sub_finrank_H1 TwicePunctured h, finrank_H1_twicePunctured]
  norm_num

end Assembly

end EulerCharModels
