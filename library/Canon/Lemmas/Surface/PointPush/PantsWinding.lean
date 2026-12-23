import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Surface.PointPush.PantsGroup

/-!
# Windings around the two points of the pair of pants

The two windings of a class of the fundamental group of the plane without `0` and `1` around
these points are the degrees of the directions in which a loop is seen from them.  They determine
every homomorphism to a commutative group, and on a round circle they are `1` or `0` according
as the point is inside or outside.

## Main results

* `Surface.PointPush.winding`: the two homomorphisms.
* `Surface.PointPush.map_eq_zpow_winding_mul`: homomorphisms to commutative groups.
* `Surface.PointPush.winding_eq_of_representsLoop`: the windings of round circles.
* `Surface.PointPush.representsLoop_pantsClass`: the loops around the points and round circles.
-/

noncomputable section

open Real FundamentalGroup

namespace Surface.PointPush

/-- The two omitted points. -/
def puncture : Fin 2 → ℂ := ![0, 1]

/-- The omitted points are omitted. -/
theorem coe_ne_puncture (j : Fin 2) (z : twicePuncturedPlane) : (z : ℂ) ≠ puncture j := by
  fin_cases j
  exacts [coe_ne_zero z, coe_ne_one z]

/-- The direction seen from an omitted point. -/
def directionAt (j : Fin 2) : C(twicePuncturedPlane, Circle) :=
  Disc.directionFrom (puncture j) ⟨Subtype.val, continuous_subtype_val⟩ (coe_ne_puncture j)

/-- The winding around an omitted point. -/
def winding (j : Fin 2) :
    FundamentalGroup twicePuncturedPlane pantsBase →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv _).toMonoidHom.comp (FundamentalGroup.map (directionAt j) pantsBase)

/-- The loops around the omitted points. -/
def pantsClass : Fin 2 → FundamentalGroup twicePuncturedPlane pantsBase :=
  ![fromPath (Path.Homotopic.Quotient.mk pantsLoopZero),
    fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)]

/-- A round circle has degree one seen from inside and degree zero seen from outside. -/
theorem degree_directionFrom_circle {c p : ℂ} {ρ : ℂ} (g : C(Circle, ℂ))
    (hg : ∀ u, g u = c + ρ * u) (hne : ∀ u, g u ≠ p) :
    (‖p - c‖ < ‖ρ‖ → Circle.degree (Disc.directionFrom p g hne) = 1) ∧
      (‖ρ‖ < ‖p - c‖ → Circle.degree (Disc.directionFrom p g hne) = 0) := by
  constructor
  · intro h
    have hρ : ρ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
    have hseg : ∀ (s : unitInterval) (u : Circle), g u ≠ p + (s : ℝ) * (c - p) := fun s u e => by
      have e' : ρ * u = (1 - (s : ℝ) : ℂ) * (p - c) := by
        rw [hg] at e
        linear_combination e
      have h' := congrArg norm e'
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)] at h'
      nlinarith [norm_nonneg (p - c), s.2.1]
    rw [Circle.degree_eq_of_homotopic (Disc.homotopic_directionFrom g p c hseg)]
    refine Circle.degree_eq_of_lift (F := fun t => t + ρ.arg) (by fun_prop) (fun t => ?_) (d := 1)
      (t := 0) (by push_cast; ring)
    apply Circle.ext
    rw [Disc.coe_directionFrom, hg, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Circle.coe_exp, Circle.coe_exp]
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hρ))]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I ρ]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · intro h
    let f : C(Metric.closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => c + ρ * z, by fun_prop⟩
    have hf : ∀ z, f z ≠ p := fun z e => by
      have e' : ρ * z = p - c := by
        simp only [f, ContinuousMap.coe_mk] at e
        linear_combination e
      have hz := mem_closedBall_zero_iff.1 z.2
      rw [← e', norm_mul] at h
      nlinarith [norm_nonneg ρ, norm_nonneg (z : ℂ)]
    have he : Disc.directionFrom p g hne =
        Disc.directionFrom p (f.comp Circle.toClosedBall) fun _ => hf _ := by
      refine ContinuousMap.ext fun u => Circle.ext ?_
      rw [Disc.coe_directionFrom, Disc.coe_directionFrom, hg]
      rfl
    rw [he, Circle.degree_eq_zero_iff_nullhomotopic]
    exact Disc.nullhomotopic_directionFrom_of_extends p f hf

/-- A winding of a representative of a free loop is the degree of its direction. -/
theorem winding_eq_degree {x : FundamentalGroup twicePuncturedPlane pantsBase}
    {γ : C(Circle, twicePuncturedPlane)} (h : RepresentsLoop x γ) (j : Fin 2) :
    winding j x = Multiplicative.ofAdd (Circle.degree ((directionAt j).comp γ)) :=
  (Circle.representsLoop_iff _ _).1 (h.map (directionAt j))

/-- The windings of a representative of a round circle. -/
theorem winding_eq_of_representsLoop {x : FundamentalGroup twicePuncturedPlane pantsBase}
    {γ : C(Circle, twicePuncturedPlane)} (h : RepresentsLoop x γ) {c ρ : ℂ}
    (hγ : ∀ u, (γ u : ℂ) = c + ρ * u) (j : Fin 2) :
    (‖puncture j - c‖ < ‖ρ‖ → winding j x = Multiplicative.ofAdd 1) ∧
      (‖ρ‖ < ‖puncture j - c‖ → winding j x = 1) := by
  have hd := degree_directionFrom_circle (c := c) (ρ := ρ) (p := puncture j)
    ⟨fun u => (γ u : ℂ), continuous_subtype_val.comp γ.continuous⟩ hγ fun u => coe_ne_puncture j _
  have he : (directionAt j).comp γ = Disc.directionFrom (puncture j)
      ⟨fun u => (γ u : ℂ), continuous_subtype_val.comp γ.continuous⟩ fun u => coe_ne_puncture j _ :=
    ContinuousMap.ext fun _ => rfl
  rw [winding_eq_degree h, he]
  exact ⟨fun e => by rw [hd.1 e], fun e => by rw [hd.2 e]; rfl⟩

/-- A circle of radius less than one around an omitted point misses both. -/
theorem puncture_add_mem (j : Fin 2) {k : ℂ} (hk : k ≠ 0) (hk1 : ‖k‖ < 1) (u : Circle) :
    puncture j + k * u ∈ twicePuncturedPlane := by
  have h0 : k * u ≠ 0 := mul_ne_zero hk (Circle.coe_ne_zero u)
  have h1 : ‖k * u‖ < 1 := by rwa [norm_mul, Circle.norm_coe, mul_one]
  refine mem_twicePuncturedPlane.2 ?_
  fin_cases j <;> simp only [puncture, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, zero_add]
  · exact ⟨h0, fun e => by simp [e] at h1⟩
  · refine ⟨fun e => ?_, fun e => h0 (by linear_combination e)⟩
    rw [show k * u = -1 by linear_combination e] at h1
    simp at h1

/-- The class of the loop around an omitted point represents every small round circle around
it. -/
theorem representsLoop_pantsClass (j : Fin 2) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (γ : C(Circle, twicePuncturedPlane)) (hγ : ∀ u, (γ u : ℂ) = puncture j + r * u) :
    RepresentsLoop (pantsClass j) γ := by
  let θ : ℝ := ![0, π] j
  have hmem : ∀ s : unitInterval, (((1 - (s : ℝ)) * (1 / 2) + s * r : ℝ) : ℂ) *
      Complex.exp (((1 - (s : ℝ)) * θ : ℝ) * Complex.I) ≠ 0 ∧
      ‖(((1 - (s : ℝ)) * (1 / 2) + s * r : ℝ) : ℂ) *
        Complex.exp (((1 - (s : ℝ)) * θ : ℝ) * Complex.I)‖ < 1 := fun s => by
    obtain ⟨h0, h1⟩ := s.2
    have hp : 0 < (1 - (s : ℝ)) * (1 / 2) + s * r := by
      rcases h0.eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hp.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
    nlinarith
  let F : C(unitInterval × Circle, twicePuncturedPlane) :=
    ⟨fun x => ⟨_, puncture_add_mem j (hmem x.1).1 (hmem x.1).2 x.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let γ₀ : C(Circle, twicePuncturedPlane) := F.comp ⟨fun u => (0, u), by fun_prop⟩
  have hγ₀ : RepresentsLoop (pantsClass j) γ₀ := by
    have hv : ∀ u, (γ₀ u : ℂ) = puncture j + ((1 / 2 : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) * u := fun u => by simp [γ₀, F, mul_assoc]
    fin_cases j
    · refine representsLoop_fromPath pantsLoopZero γ₀ fun t => Subtype.ext ?_
      rw [hv]
      simp [θ, puncture, pantsLoopZero, Circle.loop]
      congr 2
      ring
    · refine representsLoop_fromPath pantsLoopOne γ₀ fun t => Subtype.ext ?_
      rw [hv]
      simp [θ, puncture, pantsLoopOne, Circle.loop]
      ring_nf
  refine hγ₀.of_homotopic ⟨⟨F, fun _ => rfl, fun u => Subtype.ext ?_⟩⟩
  rw [hγ]
  simp [F]

/-- The windings of the two loops. -/
theorem winding_pantsClass (i j : Fin 2) :
    winding i (pantsClass j) = if i = j then Multiplicative.ofAdd 1 else 1 := by
  let γ : C(Circle, twicePuncturedPlane) :=
    ⟨fun u => ⟨puncture j + ((1 / 4 : ℝ) : ℂ) * u, puncture_add_mem j (by norm_num) (by
      rw [Complex.norm_real]; norm_num) u⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have h := winding_eq_of_representsLoop
    (representsLoop_pantsClass j (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1) γ fun _ => rfl)
    (c := puncture j) (ρ := ((1 / 4 : ℝ) : ℂ)) (fun _ => rfl) i
  split_ifs with hij
  · subst hij
    exact h.1 (by simp)
  · refine h.2 ?_
    fin_cases i <;> fin_cases j <;> simp_all [puncture] <;> norm_num

/-- Homomorphisms to commutative groups are determined by the windings. -/
theorem map_eq_zpow_winding_mul {A : Type*} [CommGroup A]
    (f : FundamentalGroup twicePuncturedPlane pantsBase →* A)
    (x : FundamentalGroup twicePuncturedPlane pantsBase) :
    f x = f (pantsClass 0) ^ (winding 0 x).toAdd * f (pantsClass 1) ^ (winding 1 x).toAdd := by
  have h : f = (zpowersHom A (f (pantsClass 0))).comp (winding 0) *
      (zpowersHom A (f (pantsClass 1))).comp (winding 1) := by
    refine monoidHom_ext_pantsLoop ?_ ?_
    · change f (pantsClass 0) = zpowersHom A _ (winding 0 (pantsClass 0)) *
        zpowersHom A _ (winding 1 (pantsClass 0))
      simp [winding_pantsClass]
    · change f (pantsClass 1) = zpowersHom A _ (winding 0 (pantsClass 1)) *
        zpowersHom A _ (winding 1 (pantsClass 1))
      simp [winding_pantsClass]
  exact DFunLike.congr_fun h x

end Surface.PointPush
