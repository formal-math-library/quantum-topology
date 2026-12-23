import Canon.Models.Trefoil.S3.Join
import Canon.Models.Trefoil.R3.Join
import Canon.Models.Trefoil.Chiral.CentralOrbit
import Canon.Models.WindingTorus

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TrefoilChiral

open TrefoilComplement unitInterval Real

/-- The trefoil `K ⊆ S³`: the image of the `(2, 3)`-curve of the Clifford torus. -/
abbrev K : Set 𝕊³ := Set.range TrefoilKnotTube.trefoil

/-- The complement `X = S³ ∖ K` of the trefoil. -/
abbrev X : Type := ↥Kᶜ

/-- The weighted circle action `θ · (a, b) = (θ² a, θ³ b)` on pairs of complex numbers. -/
def actPair (θ : Circle) (q : ℂ × ℂ) : ℂ × ℂ := ((θ : ℂ) ^ 2 * q.1, (θ : ℂ) ^ 3 * q.2)

/-- The polynomial `a³ − k b²` on pairs of complex numbers. -/
def Ppair (q : ℂ × ℂ) : ℂ := q.1 ^ 3 - (TrefoilKnotTube.k : ℂ) * q.2 ^ 2

/-- The polynomial is weighted homogeneous: `P (θ · q) = θ⁶ P q`. -/
theorem Ppair_actPair (θ : Circle) (q : ℂ × ℂ) :
    Ppair (actPair θ q) = (θ : ℂ) ^ 6 * Ppair q := by
  simp only [Ppair, actPair]; ring

/-- The action keeps the sum of the squared moduli. -/
theorem norm_actPair (θ : Circle) (q : ℂ × ℂ) :
    ‖(actPair θ q).1‖ ^ 2 + ‖(actPair θ q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  simp [actPair, norm_pow, Circle.norm_coe]

/-- A pair lies in `D` exactly when the polynomial does not vanish there. -/
theorem mem_D_iff (q : ℂ × ℂ) : q ∈ D ↔ Ppair q ≠ 0 :=
  sub_ne_zero.symm

/-- The action keeps `D`. -/
theorem actPair_mem_D (θ : Circle) {q : ℂ × ℂ} (h : q ∈ D) : actPair θ q ∈ D := by
  rw [mem_D_iff] at h ⊢
  rw [Ppair_actPair]
  exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero θ)) h

/-- The coordinates `(a, b)` of a point of `X` depend continuously on it. -/
theorem continuous_pair : Continuous fun x : X => (Loops.iota x).1 :=
  continuous_subtype_val.comp Loops.iota.continuous

/-- The circle action `θ · (a, b) = (θ² a, θ³ b)` on `X`, in the form the orbit loop wants. -/
def act : C(Circle × X, X) :=
  ⟨fun p => Loops.toCompl (actPair p.1 (Loops.iota p.2).1)
      (by rw [norm_actPair]; exact norm_coordA_sq_add p.2.1)
      (actPair_mem_D p.1 (Loops.iota p.2).2), by
    have hi : Continuous fun p : Circle × X => (Loops.iota p.2).1 :=
      continuous_pair.comp continuous_snd
    have hc : Continuous fun p : Circle × X => (p.1 : ℂ) := by fun_prop
    have hf : Continuous fun p : Circle × X => actPair p.1 (Loops.iota p.2).1 :=
      ((hc.pow 2).mul (continuous_fst.comp hi)).prodMk ((hc.pow 3).mul (continuous_snd.comp hi))
    exact ((TrefoilKnotTube.continuous_pt.comp hf).subtype_mk _).subtype_mk _⟩

/-- The coordinates of `θ · x` are `θ` acting on those of `x`. -/
theorem pair_act (θ : Circle) (x : X) :
    (Loops.iota (act (θ, x))).1 = actPair θ (Loops.iota x).1 :=
  Loops.iota_toCompl _ (by rw [norm_actPair]; exact norm_coordA_sq_add x.1)
    (actPair_mem_D θ (Loops.iota x).2)

/-- The unit of the circle acts trivially. -/
theorem act_one (x : X) : act (1, x) = x := by
  apply Subtype.ext; apply Subtype.ext
  show TrefoilKnotTube.pt _ _ = x.1.1
  simp only [actPair, Circle.coe_one, one_pow, one_mul]
  exact Loops.pt_coord x.1

/-- The function `P (a, b) = a³ − k b²` on `X`. -/
def P : C(X, ℂ) :=
  ⟨fun x => Ppair (Loops.iota x).1,
    ((continuous_fst.comp continuous_pair).pow 3).sub
      (continuous_const.mul ((continuous_snd.comp continuous_pair).pow 2))⟩

/-- `P` does not vanish on `X`. -/
theorem P_ne (x : X) : P x ≠ 0 :=
  (mem_D_iff _).1 (Loops.iota x).2

/-- Pinning row: `P (θ · x) = θ⁶ P x`. -/
theorem P_act (θ : Circle) (x : X) : P (act (θ, x)) = (θ : ℂ) ^ 6 * P x := by
  show Ppair (Loops.iota (act (θ, x))).1 = _
  rw [pair_act]
  exact Ppair_actPair _ _

/-- Pinning row: at the point `(1, 0)` the value of `P` is `1`. -/
theorem P_xk : P Loops.xk = 1 := by
  show Ppair (Loops.iota Loops.xk).1 = 1
  rw [Loops.iota_xk]
  simp [Ppair, x0]

/-- The circle action on `D`. -/
def actD (θ : Circle) (d : ↥D) : ↥D := ⟨actPair θ d.1, actPair_mem_D θ d.2⟩

/-- The cubic is weighted homogeneous: `θ³` times its value at `(a, b, t)`. -/
theorem cubic_act (θ : Circle) (q : ℂ × ℂ) (t : ℂ) :
    cubic (actPair θ q).1 (actPair θ q).2 ((θ : ℂ) * t) = (θ : ℂ) ^ 3 * cubic q.1 q.2 t := by
  simp only [cubic, actPair]; ring

/-- The circle action `θ · ((a, b), t) = (θ · (a, b), θ t)` on the roots of the cubic. -/
def actE : C(Circle × ↥E, ↥E) :=
  ⟨fun p => ⟨(actD p.1 p.2.1.1, (p.1 : ℂ) * p.2.1.2), by
      have h : cubic p.2.1.1.1.1 p.2.1.1.1.2 p.2.1.2 = 0 := p.2.2
      show cubic (actPair p.1 p.2.1.1.1).1 (actPair p.1 p.2.1.1.1).2 ((p.1 : ℂ) * p.2.1.2) = 0
      rw [cubic_act, h, mul_zero]⟩, by
    have h1 : Continuous fun p : Circle × ↥E => actPair p.1 p.2.1.1.1 := by
      unfold actPair; fun_prop
    have h2 : Continuous fun p : Circle × ↥E => (p.1 : ℂ) * p.2.1.2 := by fun_prop
    exact ((h1.subtype_mk _).prodMk h2).subtype_mk _⟩

/-- The action on the roots commutes with the projection onto `D`. -/
theorem rootCover_actE (θ : Circle) (e : ↥E) : rootCover (actE (θ, e)) = actD θ (rootCover e) :=
  rfl

/-- The projection of `X` into `D` commutes with the actions. -/
theorem iota_act (θ : Circle) (x : X) : Loops.iota (act (θ, x)) = actD θ (Loops.iota x) :=
  Subtype.ext (pair_act θ x)

/-- The function `F ((a, b), t) = t² − a` on the roots of the cubic. -/
def F : C(↥E, ℂ) := ⟨fun e => e.1.2 ^ 2 - e.1.1.1.1, by fun_prop⟩

/-- `F` does not vanish: a root with `t² = a` is a double root, impossible over `D`. -/
theorem F_ne (e : ↥E) : F e ≠ 0 := fun h =>
  e.1.1.2 (eq_of_double_root e.2 (sub_eq_zero.1 h))

/-- Pinning row: `F (θ · e) = θ² F e`. -/
theorem F_act (θ : Circle) (e : ↥E) : F (actE (θ, e)) = (θ : ℂ) ^ 2 * F e := by
  show ((θ : ℂ) * e.1.2) ^ 2 - (θ : ℂ) ^ 2 * e.1.1.1.1 = (θ : ℂ) ^ 2 * (e.1.2 ^ 2 - e.1.1.1.1)
  ring

/-- Pinning row: at the root `0` over `(1, 0)` the value of `F` is `−1`. -/
theorem F_e0 : F Loops.e0 = -1 := by
  show (0 : ℂ) ^ 2 - (Loops.iota Loops.xk).1.1 = -1
  rw [Loops.iota_xk]
  simp [x0]

/-- The orbit loop `c_x : t ↦ e^{2π i t} · x` at a point of `X`. -/
def c (x : X) : Path x x := CentralOrbit.orbitLoop act act_one x

/-- Pinning row: the orbit loop commutes with every loop at its point. -/
theorem c_commutes (x : X) (γ : Path x x) : ((c x).trans γ).Homotopic (γ.trans (c x)) :=
  CentralOrbit.orbitLoop_trans_homotopic act act_one x γ

/-- Pinning row: along the orbit loop, `P` turns as `e^{12π i t}`. -/
theorem P_c (x : X) (t : I) : P (c x t) = ((Circle.exp (2 * π * t) : ℂ)) ^ 6 * P x :=
  P_act _ x

/-- The angle change of a non-vanishing `g` along a map `p` of the interval: the increment
`Γ 1 − Γ 0` of a continuous lift `Γ` of the argument of `g ∘ p`. -/
def ang {Y : Type*} [TopologicalSpace Y] (g : C(Y, ℂ)) (hg : ∀ y, g y ≠ 0) (p : C(I, Y)) : ℝ :=
  Classical.choose (Winding.exists_lift ((Winding.normC g hg).comp p)) 1 -
    Classical.choose (Winding.exists_lift ((Winding.normC g hg).comp p)) 0

/-- The angle change is the increment of any continuous lift of the argument. -/
theorem ang_eq_of_lift {Y : Type*} [TopologicalSpace Y] (g : C(Y, ℂ)) (hg : ∀ y, g y ≠ 0)
    (p : C(I, Y)) (Γ : C(I, ℝ)) (hΓ : ∀ s, Circle.exp (Γ s) = Winding.normC g hg (p s)) :
    ang g hg p = Γ 1 - Γ 0 :=
  Winding.sub_eq_of_lifts (Classical.choose_spec (Winding.exists_lift _)) hΓ

/-- Pinning row (1c): along a loop the angle change is `2π` times the winding number. -/
theorem ang_loop {Y : Type*} [TopologicalSpace Y] (g : C(Y, ℂ)) (hg : ∀ y, g y ≠ 0) {y : Y}
    (γ : Path y y) : ang g hg γ.toContinuousMap = 2 * π * Winding.windC g hg γ :=
  Winding.sub_eq_of_lift (γ.map (Winding.normC g hg).continuous)
    (fun s => Classical.choose_spec (Winding.exists_lift _) s)

/-- The root cover as a covering map. -/
theorem isCovering : IsCoveringMap rootCover := Covering.isCoveringMap_rootCover

/-- The lift from `e`, through the root cover, of the image in `D` of a path of `X` that starts
under `e`. -/
def liftE {x y : X} (γ : Path x y) (e : ↥E) (he : rootCover e = Loops.iota x) : C(I, ↥E) :=
  isCovering.liftPath (γ.map Loops.iota.continuous).toContinuousMap e (by simp [he])

/-- Pinning row: the lift starts at `e`. -/
theorem liftE_zero {x y : X} (γ : Path x y) (e : ↥E) (he : rootCover e = Loops.iota x) :
    liftE γ e he 0 = e :=
  isCovering.liftPath_zero ..

/-- Pinning row: the lift lies over the path. -/
theorem liftE_lifts {x y : X} (γ : Path x y) (e : ↥E) (he : rootCover e = Loops.iota x)
    (s : I) : rootCover (liftE γ e he s) = Loops.iota (γ s) :=
  congr_fun (isCovering.liftPath_lifts _ e _) s

/-- The punctured closed unit disc `0 < |w| ≤ 1`. -/
def PDisc : Set ℂ := {w | 0 < ‖w‖ ∧ ‖w‖ ≤ 1}

/-- Tube coordinates off the core: a point `ζ` of the circle and a point `w` of the punctured
disc. -/
abbrev TubeCoord : Type := Circle × ↥PDisc

/-- A point of the punctured disc lies in the closed unit disc. -/
theorem mem_ball (w : ↥PDisc) : (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]; exact w.2.2

/-- The trefoil is the core `w = 0` of the tube. -/
theorem trefoil_eq_tubeFun (z : Circle) :
    TrefoilKnotTube.trefoil z = TrefoilKnotTube.tubeFun (z, ⟨0, by simp⟩) := by
  apply Subtype.ext
  simp [TrefoilKnotTube.trefoil, TrefoilKnotTube.tubeFun, TrefoilKnotTube.tubeFst,
    TrefoilKnotTube.tubeSnd, TrefoilKnotTube.angle, TrefoilKnotTube.phase,
    Real.cos_pi_div_four, Real.sin_pi_div_four, TrefoilKnotTube.k_eq]

/-- Off the core the tube misses the trefoil. -/
theorem tube_not_mem (p : TubeCoord) :
    TrefoilKnotTube.tubeFun (p.1, ⟨p.2.1, mem_ball p.2⟩) ∉ K := by
  rintro ⟨z, hz⟩
  rw [trefoil_eq_tubeFun] at hz
  have h := congrArg (fun q => (q.2 : ℂ)) (TrefoilKnotTube.tubeFun_injective hz)
  exact (norm_pos_iff.1 p.2.2.1) h.symm

/-- The tube off its core, as a map into `X`. -/
def tubeX : C(TubeCoord, X) :=
  ⟨fun p => ⟨TrefoilKnotTube.tubeFun (p.1, ⟨p.2.1, mem_ball p.2⟩), tube_not_mem p⟩,
    (TrefoilKnotTube.continuous_tubeFun.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _⟩

/-- The punctured tube `T* ⊆ X`. -/
def Tstar : Set X := Set.range tubeX

/-- The disc coordinate `w` as a map to `ℂ`. -/
def wcoord : C(↥PDisc, ℂ) := ⟨fun w => (w : ℂ), continuous_subtype_val⟩

/-- The disc coordinate does not vanish. -/
theorem wcoord_ne (w : ↥PDisc) : wcoord w ≠ 0 := norm_pos_iff.1 w.2.1

/-- The `ζ`-winding of a loop in tube coordinates. -/
def zwind {q : TubeCoord} (ℓ : Path q q) : ℤ := Winding.wind (ℓ.map continuous_fst)

/-- The `w`-winding of a loop in tube coordinates: the turns of `w` round `0`. -/
def wwind {q : TubeCoord} (ℓ : Path q q) : ℤ :=
  Winding.windC wcoord wcoord_ne (ℓ.map continuous_snd)

/-- The `ζ`-circle at a point of tube coordinates: `t ↦ (ζ e^{2π i t}, w)`. -/
def zetaLoop (q : TubeCoord) : Path q q := (Winding.expLoop 1 q.1).prod (Path.refl q.2)

/-- Pinning row: the `ζ`-circle has `ζ`-winding one. -/
theorem zwind_zetaLoop (q : TubeCoord) : zwind (zetaLoop q) = 1 := by
  have e : (zetaLoop q).map continuous_fst = Winding.expLoop 1 q.1 := by ext t; rfl
  rw [zwind, e, Winding.wind_expLoop]

/-- The loop `t ↦ w e^{−2π i t}` in the punctured disc. -/
def wLoop (w : ↥PDisc) : Path w w where
  toFun t := ⟨(w : ℂ) * (Winding.expLoop (-1) 1 t : ℂ), by
    refine ⟨?_, ?_⟩ <;> simp only [norm_mul, Circle.norm_coe, mul_one] <;>
      [exact w.2.1; exact w.2.2]⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

/-- The meridian at a point of tube coordinates: `t ↦ (ζ, w e^{−2π i t})`. -/
def mer (q : TubeCoord) : Path q q := (Path.refl q.1).prod (wLoop q.2)

/-- Pinning row: the meridian has `ζ`-winding zero. -/
theorem zwind_mer (q : TubeCoord) : zwind (mer q) = 0 := by
  have e : (mer q).map continuous_fst = Path.refl q.1 := by ext t; rfl
  rw [zwind, e, Winding.wind_refl]

/-- The meridian `μ_x` at the point `x = tube (ζ, w)` of `T*`, as a loop of `X`. -/
def mu (q : TubeCoord) : Path (tubeX q) (tubeX q) := (mer q).map tubeX.continuous

/-- The disc `Δ b = (√(1 − |b|²), b)` of `S³` over the closed unit disc. -/
def Delta (b : ℂ) : ℂ × ℂ := ((√(1 - ‖b‖ ^ 2) : ℝ), b)

/-- Pinning row: `Δ b` lies on `S³` for `|b| ≤ 1`. -/
theorem norm_Delta {b : ℂ} (hb : ‖b‖ ≤ 1) : ‖(Delta b).1‖ ^ 2 + ‖(Delta b).2‖ ^ 2 = 1 := by
  have h : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  simp only [Delta, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h]
  ring

/-- Pinning row: `Δ` at `b = 1/√2` lies on the trefoil: `a³ = k b²` there. -/
theorem Delta_on_K : Ppair (Delta ((TrefoilKnotTube.k : ℝ) : ℂ)) = 0 := by
  have hk := Loops.two_mul_k_sq
  have hk0 := k_pos
  have h1 : 1 - ‖((TrefoilKnotTube.k : ℝ) : ℂ)‖ ^ 2 = TrefoilKnotTube.k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith
  simp only [Ppair, Delta, h1, Real.sqrt_sq hk0.le]
  ring

/-- The loop `B t = (0, e^{2π i t})` at `(0, 1)` in coordinates. -/
def Bpair (t : I) : ℂ × ℂ := (0, (Circle.exp (2 * π * t) : ℂ))

/-- Pinning row: `B` lies in `D` all along. -/
theorem Bpair_mem (t : I) : Bpair t ∈ D := by
  rw [mem_D_iff]
  simp only [Ppair, Bpair]
  have hk : (TrefoilKnotTube.k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 k_pos.ne'
  simp [hk]

/-- The local function `G₀ (x, y, z) = ((x + i y)/r)³ − ((r − 2) + i z)²`, `r = √(x² + y²)`, of
`ℝ³` off the axis. -/
def G0 (v : ℝ³) : ℂ :=
  (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (√(v 0 ^ 2 + v 1 ^ 2) : ℝ)) ^ 3 -
    (((√(v 0 ^ 2 + v 1 ^ 2) - 2 : ℝ) : ℂ) + (v 2 : ℂ) * Complex.I) ^ 2

/-- Pinning row: `G₀` vanishes at the point `(3, 0, 0)` of the trefoil. -/
theorem G0_three : G0 !₂[3, 0, 0] = 0 := by
  have h : √((3 : ℝ) ^ 2 + 0 ^ 2) = 3 := by
    rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by ring]; exact Real.sqrt_sq (by norm_num)
  simp only [G0]
  simp [h]
  norm_num

/-- Pinning row: `G₀` is `1` at the point `(2, 0, 0)`, off the trefoil. -/
theorem G0_two : G0 !₂[2, 0, 0] = 1 := by
  have h : √((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring]; exact Real.sqrt_sq (by norm_num)
  simp only [G0]
  simp [h]

/-- The homeomorphism `Ξ` of `S³` carrying the image of the smooth trefoil onto `K`. -/
def Xi : 𝕊³ ≃ₜ 𝕊³ := Classical.choose TrefoilR3.Join.sig_trefoil

/-- The map `Θ = Ξ ∘ σ` from `ℝ³` to `S³`. -/
def Theta (v : ℝ³) : 𝕊³ := Xi (TrefoilR3.sig v)

/-- Pinning row: `Θ` carries the smooth trefoil into `K`. -/
theorem Theta_trefoil (z : Circle) : Theta (TrefoilR3.trefoilR3 z) ∈ K := by
  have h := Classical.choose_spec TrefoilR3.Join.sig_trefoil
  have hm : Theta (TrefoilR3.trefoilR3 z) ∈ Set.range TrefoilKnotTube.trefoil := by
    rw [← h]
    exact ⟨_, ⟨z, rfl⟩, rfl⟩
  exact hm

/-- The extension to `S³`, through `σ`, of a homeomorphism `ψ` of `ℝ³`. -/
def extS (ψ : ℝ³ ≃ₜ ℝ³) : 𝕊³ ≃ₜ 𝕊³ := Classical.choose (TrefoilR3.SphereExtend.extend_sphere ψ)

/-- Pinning row: the extension agrees with `ψ` through `σ`. -/
theorem extS_sig (ψ : ℝ³ ≃ₜ ℝ³) (v : ℝ³) : extS ψ (TrefoilR3.sig v) = TrefoilR3.sig (ψ v) :=
  Classical.choose_spec (TrefoilR3.SphereExtend.extend_sphere ψ) v

/-- The homeomorphism `Ξ ψ Ξ⁻¹` of `S³`, read through `Θ`. -/
def conjS (ψ : ℝ³ ≃ₜ ℝ³) : 𝕊³ ≃ₜ 𝕊³ := Xi.symm.trans ((extS ψ).trans Xi)

/-- Pinning row: `conjS ψ ∘ Θ = Θ ∘ ψ`. -/
theorem conjS_Theta (ψ : ℝ³ ≃ₜ ℝ³) (v : ℝ³) : conjS ψ (Theta v) = Theta (ψ v) := by
  simp [conjS, Theta, extS_sig]

/-- The side condition on `ψ` for the induced map of `X`: `conjS ψ` keeps `K`. -/
def owed_def_H (ψ : ℝ³ ≃ₜ ℝ³) : Prop := conjS ψ '' K = K

/-- The homeomorphism `H` of `X` induced by `Θ ψ Θ⁻¹`, given that it keeps `K`. -/
def H (ψ : ℝ³ ≃ₜ ℝ³) (hψ : owed_def_H ψ) : X ≃ₜ X :=
  ((conjS ψ).image Kᶜ).trans
    (Homeomorph.setCongr (by rw [Set.image_compl_eq (conjS ψ).bijective, hψ]))

/-- Pinning row: `H` on `Θ v` is `Θ (ψ v)`. -/
theorem H_Theta (ψ : ℝ³ ≃ₜ ℝ³) (hψ : owed_def_H ψ) (x : X) (v : ℝ³) (hv : x.1 = Theta v) :
    (H ψ hψ x).1 = Theta (ψ v) := by
  rw [← conjS_Theta, ← hv]
  rfl

end TrefoilChiral
