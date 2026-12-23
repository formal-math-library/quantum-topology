/-
A round circle through the Clifford torus that winds past the lower circle of the standard
Heegaard diagram of genus one, and the reason why the disc of a pushed arc cannot wind.
-/
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

/-!
# A knot that winds past the lower circle

The standard Heegaard diagram of genus one on the Clifford torus, with two basepoints, is
compatible with the round circle `Knot.cliffordUnknot`
(`Manifold3.isKnotDiagram_cliffordUnknot`).  Here that circle is turned in the second complex
coordinate of `ℝ⁴ = ℂ²`, which is multiplied by `(-3 - 4i) / 5`.  The turned circle is still an
unknot; it still runs from one point of the torus to another inside the lower solid torus
`|z₁| ≤ |z₂|` and back inside the upper one, and its upper arc is still pushed from an arc of the
torus that misses the upper circle.  But between its two points on the torus the angle of the
second coordinate now passes `π`, where the lower circle `u ↦ (u / √2, -1 / √2)` lies, and the
lower arc of the knot bounds no disc with an arc of the torus that misses the lower circle: the
diagram is not compatible with the turned circle.

## Main definitions and results

* `Manifold3.not_disc_of_arg`: the disc of a pushed arc cannot wind.  If a continuous complex
  function without zeros on the handlebody keeps off the negative real axis on the surface off
  the curves and off the positive real axis on the knot, and takes values on different sides of
  the real axis at the two points of the knot on the surface, then there is no disc in the
  handlebody off the curves between an arc of the surface and the arc of the knot.
* `Knot.turn`: the turn of `ℝ⁴ = ℂ²` in the second complex coordinate.
* `Knot.cliffordTurnedCircle`, `Knot.cliffordTurnedUnknot`: the turned round circle and the knot
  it traces, with `Knot.isotopic_unknot_toSphere_cliffordTurnedUnknot`: it is an unknot.
* `Manifold3.not_isKnotDiagram_cliffordTurnedUnknot`: the standard diagram of genus one is not
  compatible with the turned knot, whatever the upper circle and the basepoints.
* `Manifold3.isKnotDiagram_clauses_cliffordTurnedUnknot`: with the two points of the turned knot
  on the torus as basepoints, every other clause of compatibility holds.
-/

open Real Metric Set Topology Knot
open scoped Manifold ContDiff RealInnerProductSpace

namespace Manifold3

/-! ### The disc of a pushed arc cannot wind -/

/-- Along a path on which a continuous function `G = exp ∘ L` keeps off the negative real axis,
the imaginary part of `L` changes exactly as the principal argument of `G` does. -/
theorem im_sub_arg_eq_of_mem_slitPlane {X : Type*} [TopologicalSpace X] {G L : X → ℂ}
    (hL : Continuous L) (hG : ∀ x, Complex.exp (L x) = G x) {c : ℝ → X} (hc : Continuous c)
    {a b : ℝ} (hab : a ≤ b) (hslit : ∀ t ∈ Icc a b, G (c t) ∈ Complex.slitPlane) :
    (L (c a)).im - (G (c a)).arg = (L (c b)).im - (G (c b)).arg := by
  have hGc : Continuous G := by
    have h : G = fun x => Complex.exp (L x) := funext fun x => (hG x).symm
    rw [h]
    exact Complex.continuous_exp.comp hL
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * π) : AddSubgroup ℝ) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples (2 * π))
  have hf : ContinuousOn (fun t => (L (c t)).im - (G (c t)).arg) (Icc a b) := by
    refine (Complex.continuous_im.comp (hL.comp hc)).continuousOn.sub fun t ht => ?_
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun t => G (c t))
      (Complex.continuousAt_arg (hslit t ht)) (hGc.comp hc).continuousAt).continuousWithinAt
  have hmaps : MapsTo (fun t => (L (c t)).im - (G (c t)).arg) (Icc a b)
      ((AddSubgroup.zmultiples (2 * π) : AddSubgroup ℝ) : Set ℝ) := by
    intro t ht
    have h0 : G (c t) ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have h1 : Complex.exp (L (c t)) = Complex.exp (Complex.log (G (c t))) := by
      rw [Complex.exp_log h0, hG]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h2
    simp only [h2, zsmul_eq_mul]
    ring
  exact isPreconnected_Icc.constant_of_mapsTo hT hf hmaps (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)

/-- **The disc of a pushed arc cannot wind.**  Let `p` be a continuous complex function without
zeros on the handlebody `H` whose values on the surface `H ∩ H'` off the curves `C` avoid the
negative real axis, and whose values on the part of the knot `k` in `H` avoid the positive real
axis.  If at any two distinct points of `k` on the surface the values of `p` lie on different
sides of the real axis, then no disc in `H` off `C` meets the other handlebody `H'` exactly
along the upper half of its boundary circle and `k` exactly along the lower half: along the
upper half the angle of `p` cannot pass `π`, along the lower half it cannot pass `0`, and the
disc gives the angle the same total change along both. -/
theorem not_disc_of_arg {M : Type*} [TopologicalSpace M] {H H' C k : Set M} (p : M → ℂ)
    (hp : ContinuousOn p H) (hp0 : ∀ x ∈ H, p x ≠ 0)
    (hsurf : ∀ x ∈ (H ∩ H') \ C, p x ∈ Complex.slitPlane)
    (hk : ∀ x ∈ k ∩ H, -p x ∈ Complex.slitPlane)
    (hends : ∀ x ∈ k ∩ (H ∩ H'), ∀ y ∈ k ∩ (H ∩ H'), x ≠ y → (p x).im * (p y).im < 0)
    {D : closedBall (0 : ℂ) 1 → M} (hD : Continuous D) (hinj : Function.Injective D)
    (hDH : range D ⊆ H \ C)
    (hDH' : ∀ x : closedBall (0 : ℂ) 1, D x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDk : ∀ x : closedBall (0 : ℂ) 1, D x ∈ k ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) : False := by
  have hπ := pi_pos
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := hconv.contractibleSpace ⟨0, h0⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hconv.locallyPathConnectedSpace
  -- the function `p ∘ D` on the disc, and a logarithm of it
  have hmem : ∀ x, D x ∈ H := fun x => (hDH (mem_range_self x)).1
  let G : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun x => p (D x), hp.comp_continuous hD hmem⟩
  have hG : ∀ x, G x = p (D x) := fun _ => rfl
  have hG0 : ∀ x, G x ∈ ({0}ᶜ : Set ℂ) := fun x => hp0 _ (hmem x)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G
    (a₀ := ⟨0, h0⟩) (e₀ := Complex.log (G ⟨0, h0⟩)) (Complex.exp_log (hG0 _)) hG0
  have hexp : ∀ x, Complex.exp (L x) = G x := fun x => congrFun hL x
  -- the boundary circle of the disc
  have hc : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  let c : ℝ → closedBall (0 : ℂ) 1 := fun t => ⟨_, hc t⟩
  have hcc : Continuous c :=
    (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _
  have hcn : ∀ t, ‖(c t : ℂ)‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  have hci : ∀ t, (c t : ℂ).im = sin t := fun t => Complex.exp_ofReal_mul_I_im t
  have hc0 : c 0 = c (2 * π) := Subtype.ext (by
    change Complex.exp ((0 : ℝ) * Complex.I) = Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I)
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast
    rw [Complex.exp_two_pi_mul_I])
  -- along the upper half the angle of `p ∘ D` is the principal one up to a constant
  have e1 := im_sub_arg_eq_of_mem_slitPlane L.continuous hexp hcc hπ.le fun t ht =>
    hsurf _ ⟨⟨hmem _, (hDH' _).2 ⟨hcn t, by
      rw [hci]
      exact sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩⟩, (hDH (mem_range_self _)).2⟩
  -- along the lower half it is the principal angle of `-p ∘ D` up to a constant
  have e2 := im_sub_arg_eq_of_mem_slitPlane (G := fun x => -G x)
    (L := fun x => L x + π * Complex.I) (L.continuous.add continuous_const)
    (fun x => by rw [Complex.exp_add, Complex.exp_pi_mul_I, hexp]; ring) hcc
    (a := π) (b := 2 * π) (by linarith) fun t ht =>
    hk _ ⟨(hDk _).2 ⟨hcn t, by
      rw [hci]
      have := sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith [ht.1])
        (by linarith [ht.2])
      rw [sin_sub_pi] at this
      linarith⟩, hmem _⟩
  rw [← hc0] at e2
  -- the two ends of the boundary arcs are distinct points of the knot on the surface
  have hends' : ∀ t, sin t = 0 → D (c t) ∈ k ∩ (H ∩ H') := fun t ht =>
    ⟨(hDk _).2 ⟨hcn t, by rw [hci, ht]⟩, hmem _, (hDH' _).2 ⟨hcn t, by rw [hci, ht]⟩⟩
  have hne : D (c 0) ≠ D (c π) := fun h => by
    have h1 := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) (hinj h)
    change (Complex.exp ((0 : ℝ) * Complex.I)).re = (Complex.exp ((π : ℝ) * Complex.I)).re at h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, cos_zero, cos_pi] at h1
    norm_num at h1
  have hsign := hends _ (hends' 0 sin_zero) _ (hends' π sin_pi) hne
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hG] at e1 e2
  have hne0 : (p (D (c 0))).im ≠ 0 := fun h => by
    rw [h, zero_mul] at hsign
    exact lt_irrefl _ hsign
  rcases lt_or_gt_of_ne hne0 with h1 | h1
  · have h2 : 0 < (p (D (c π))).im := pos_of_mul_neg_right hsign h1.le
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h2]
      at e2
    linarith
  · have h2 : (p (D (c π))).im < 0 := neg_of_mul_neg_right hsign h1.le
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1, Complex.arg_neg_eq_arg_add_pi_of_im_neg h2]
      at e2
    linarith

end Manifold3

namespace Knot

/-! ### The turn -/

/-- The turn of `ℝ⁴ = ℂ²` that multiplies the second complex coordinate by `c + s i`. -/
noncomputable def turn (c s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1, c * x 2 - s * x 3, s * x 2 + c * x 3]

/-- The coordinates of a turned point. -/
theorem turn_apply (c s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turn c s x 0 = x 0 ∧ turn c s x 1 = x 1 ∧ turn c s x 2 = c * x 2 - s * x 3 ∧
      turn c s x 3 = s * x 2 + c * x 3 := ⟨rfl, rfl, rfl, rfl⟩

/-- The turn by the angle zero is the identity. -/
theorem turn_one_zero (x : EuclideanSpace ℝ (Fin 4)) : turn 1 0 x = x := by
  rw [euclidean_four_ext_iff]
  obtain ⟨h0, h1, h2, h3⟩ := turn_apply 1 0 x
  exact ⟨h0, h1, by rw [h2]; ring, by rw [h3]; ring⟩

/-- A turn keeps the modulus of the second complex coordinate. -/
theorem turn_sq_add {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    turn c s x 2 ^ 2 + turn c s x 3 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  obtain ⟨-, -, h2, h3⟩ := turn_apply c s x
  rw [h2, h3]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * h

/-- A turn keeps inner products. -/
theorem inner_turn {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪turn c s x, turn c s y⟫ = ⟪x, y⟫ := by
  rw [real_inner_eq_sum_four, real_inner_eq_sum_four]
  obtain ⟨h0, h1, h2, h3⟩ := turn_apply c s x
  obtain ⟨k0, k1, k2, k3⟩ := turn_apply c s y
  rw [h0, h1, h2, h3, k0, k1, k2, k3]
  linear_combination (x 2 * y 2 + x 3 * y 3) * h

/-- A turn is an isometry. -/
theorem norm_turn {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖turn c s x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_turn h]

/-- A turn is continuous. -/
theorem continuous_turn (c s : ℝ) : Continuous (turn c s) := by
  unfold turn
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A turn is injective. -/
theorem turn_injective {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : Function.Injective (turn c s) := by
  intro x y hxy
  have h1 : ‖x - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_turn h, real_inner_self_eq_norm_sq]
    have h2 : turn c s (x - y) = 0 := by
      rw [euclidean_four_ext_iff] at hxy ⊢
      obtain ⟨h0, h1, h2, h3⟩ := turn_apply c s (x - y)
      obtain ⟨a0, a1, a2, a3⟩ := turn_apply c s x
      obtain ⟨b0, b1, b2, b3⟩ := turn_apply c s y
      rw [a0, a1, a2, a3, b0, b1, b2, b3] at hxy
      obtain ⟨e0, e1, e2, e3⟩ := hxy
      rw [h0, h1, h2, h3]
      simp only [PiLp.sub_apply, PiLp.zero_apply]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [h2, norm_zero]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- A turn carries round circles to round circles. -/
theorem turn_roundCurve (c s : ℝ) (C A B : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    turn c s (roundCurve C A B t) = roundCurve (turn c s C) (turn c s A) (turn c s B) t := by
  rw [euclidean_four_ext_iff]
  simp only [roundCurve, turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

/-- The turn of a fixed point by an angle that depends smoothly on a parameter is smooth. -/
theorem contDiff_turn {c s : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s)
    (x : EuclideanSpace ℝ (Fin 4)) : ContDiff ℝ ∞ fun u => turn (c u) (s u) x := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (hc.mul contDiff_const).sub (hs.mul contDiff_const)
  · exact (hs.mul contDiff_const).add (hc.mul contDiff_const)

/-- A turn, on the three-sphere. -/
noncomputable def turnSphere {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨turn c s x, by rw [mem_sphere_zero_iff_norm, norm_turn h]; exact mem_sphere_zero_iff_norm.1 x.2⟩

/-- The points of a turn of the three-sphere. -/
theorem coe_turnSphere {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (turnSphere h x : EuclideanSpace ℝ (Fin 4)) = turn c s x := rfl

/-- A turn of the three-sphere is continuous. -/
theorem continuous_turnSphere {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : Continuous (turnSphere h) :=
  ((continuous_turn c s).comp continuous_subtype_val).subtype_mk _

/-- A turn of the three-sphere is injective. -/
theorem turnSphere_injective {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Function.Injective (turnSphere h) := fun _ _ hxy =>
  Subtype.ext (turn_injective h (congrArg Subtype.val hxy))

/-! ### The turned round circle -/

/-- The round circle `Knot.cliffordCircle` turned in its second complex coordinate, which is
multiplied by `(-3 - 4i) / 5`.  It crosses the Clifford torus at the times `0`, in the point
`(i, (-3 - 4i) / 5) / √2`, and `π`, in the point `(1, (-4 + 3i) / 5) / √2`, and runs inside the
solid torus `|z₁| ≤ |z₂|` in between, where the angle of its second coordinate passes `π`. -/
noncomputable def cliffordTurnedCircle (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (1 / (2 * √2)) • !₂[1 - cos t - sin t, 1 + cos t - sin t, (-7 + cos t - 7 * sin t) / 5,
    (-1 - 7 * cos t - sin t) / 5]

/-- The numbers `-3 / 5` and `-4 / 5` are the cosine and the sine of an angle. -/
theorem neg_three_fifths_sq_add : (-3 / 5 : ℝ) ^ 2 + (-4 / 5) ^ 2 = 1 := by norm_num

/-- The turn by `(-3 - 4i) / 5` carries the round circle `Knot.cliffordCircle` to the turned
circle. -/
theorem turn_cliffordCircle (t : ℝ) :
    turn (-3 / 5) (-4 / 5) (cliffordCircle t) = cliffordTurnedCircle t := by
  rw [euclidean_four_ext_iff]
  simp only [turn, cliffordCircle, cliffordTurnedCircle, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

/-- The turned circle as a round circle. -/
theorem cliffordTurnedCircle_eq_roundCurve :
    cliffordTurnedCircle =
      roundCurve (turn (-3 / 5) (-4 / 5) (cliffordCentre (π / 4)))
        (turn (-3 / 5) (-4 / 5) (cliffordFirst (π / 4)))
        (turn (-3 / 5) (-4 / 5) (cliffordSecond (π / 4))) := by
  funext t
  rw [← turn_cliffordCircle, cliffordCircle_eq_roundCurve, turn_roundCurve]

/-- The knot of the three-sphere traced by the turned round circle. -/
noncomputable def cliffordTurnedUnknot :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ => cliffordTurnedCircle)
    (fun _ => by rw [cliffordTurnedCircle_eq_roundCurve]; exact contDiff_roundCurve _ _ _)
    (fun _ t => by
      rw [← turn_cliffordCircle, mem_sphere_zero_iff_norm, norm_turn neg_three_fifths_sq_add]
      exact mem_sphere_zero_iff_norm.1 (cliffordCircle_mem_sphere t))
    (fun _ t => by rw [← turn_cliffordCircle, ← turn_cliffordCircle, cliffordCircle_periodic t])
    (fun _ t => by
      rw [cliffordTurnedCircle_eq_roundCurve]
      refine deriv_roundCurve_ne_zero ?_ ?_ ?_ t
      · rw [inner_turn neg_three_fifths_sq_add, inner_cliffordFirst_cliffordSecond]
      · rw [norm_turn neg_three_fifths_sq_add, norm_turn neg_three_fifths_sq_add,
          norm_cliffordFirst_eq]
      · intro h
        have h1 := norm_turn neg_three_fifths_sq_add (cliffordFirst (π / 4))
        rw [h, norm_zero] at h1
        exact cliffordFirst_ne_zero cos_pi_div_four_ne_zero (norm_eq_zero.1 h1.symm))
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      rw [← turn_cliffordCircle, ← turn_cliffordCircle] at h
      exact cliffordCircle_eq_iff (turn_injective neg_three_fifths_sq_add h)⟩)

/-- The points of the turned knot. -/
theorem coe_cliffordTurnedUnknot (t : ℝ) :
    (cliffordTurnedUnknot 0 t : EuclideanSpace ℝ (Fin 4)) = cliffordTurnedCircle t := rfl

/-- The turn carries the knot `Knot.cliffordUnknot` to the turned knot. -/
theorem turnSphere_cliffordUnknot (t : ℝ) :
    turnSphere neg_three_fifths_sq_add (cliffordUnknot 0 t) = cliffordTurnedUnknot 0 t :=
  Subtype.ext (by rw [coe_turnSphere, coe_cliffordUnknot, turn_cliffordCircle,
    coe_cliffordTurnedUnknot])

/-- **The turned round circle is an unknot**: the knot `cliffordTurnedUnknot` is isotopic, in
the three-sphere, to the standard unknot `t ↦ (cos t, sin t, 0)` of `ℝ³` seen in the sphere.
The isotopy from the knot `cliffordUnknot` runs through the round circles turned by the angles
`θ u`, where `θ` is the angle of `(-3 - 4i) / 5`. -/
theorem isotopic_unknot_toSphere_cliffordTurnedUnknot :
    unknot.toSphere.IsotopicB cliffordTurnedUnknot := by
  refine isotopic_unknot_toSphere_cliffordUnknot.trans ?_
  have hv : ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ = 1 := by
    have h1 : ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    have h2 : 0 ≤ ‖(⟨-3 / 5, -4 / 5⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  obtain ⟨hcos, hsin⟩ := re_im_of_norm_eq_one hv
  set θ : ℝ := (⟨-3 / 5, -4 / 5⟩ : ℂ).arg with hθ
  have hθc : ContDiff ℝ ∞ fun u : ℝ => cos (θ * u) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hθs : ContDiff ℝ ∞ fun u : ℝ => sin (θ * u) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h1 : ∀ u : ℝ, cos (θ * u) ^ 2 + sin (θ * u) ^ 2 = 1 := fun u => cos_sq_add_sin_sq _
  refine Link.isotopic_of_roundCurve_family _ _
    (fun u => turn (cos (θ * u)) (sin (θ * u)) (cliffordCentre (π / 4)))
    (fun u => turn (cos (θ * u)) (sin (θ * u)) (cliffordFirst (π / 4)))
    (fun u => turn (cos (θ * u)) (sin (θ * u)) (cliffordSecond (π / 4)))
    (contDiff_turn hθc hθs _) (contDiff_turn hθc hθs _) (contDiff_turn hθc hθs _)
    (fun u _ => by rw [inner_turn (h1 u), inner_cliffordCentre_cliffordFirst])
    (fun u _ => by rw [inner_turn (h1 u), inner_cliffordCentre_cliffordSecond])
    (fun u _ => by rw [inner_turn (h1 u), inner_cliffordFirst_cliffordSecond])
    (fun u _ => by rw [norm_turn (h1 u), norm_turn (h1 u), norm_cliffordFirst_eq])
    (fun u _ h => by
      have h2 := norm_turn (h1 u) (cliffordFirst (π / 4))
      rw [h, norm_zero] at h2
      exact cliffordFirst_ne_zero cos_pi_div_four_ne_zero (norm_eq_zero.1 h2.symm))
    (fun u _ => by
      rw [norm_turn (h1 u), norm_turn (h1 u), norm_sq_cliffordCentre, norm_sq_cliffordFirst,
        sin_sq_add_cos_sq])
    (fun t => ?_) (fun t => ?_)
  · rw [mul_zero, cos_zero, sin_zero, ← turn_roundCurve, turn_one_zero, roundCurve_pi_div_four,
      coe_cliffordUnknot]
  · rw [mul_one, ← hcos, ← hsin, ← turn_roundCurve, roundCurve_pi_div_four, turn_cliffordCircle,
      coe_cliffordTurnedUnknot]

/-- Along the turned circle the difference of the squared moduli of the two complex coordinates
is `-sin t`, as for the circle `Knot.cliffordCircle`. -/
theorem cliffordTurnedCircle_sq_sub (t : ℝ) :
    cliffordTurnedCircle t 0 ^ 2 + cliffordTurnedCircle t 1 ^ 2 -
      (cliffordTurnedCircle t 2 ^ 2 + cliffordTurnedCircle t 3 ^ 2) = -sin t := by
  rw [← turn_cliffordCircle, turn_sq_add neg_three_fifths_sq_add,
    (turn_apply _ _ _).1, (turn_apply _ _ _).2.1]
  exact cliffordCircle_sq_sub t

/-- The turned knot lies in the solid torus `|z₁| ≤ |z₂|` exactly where `sin t ≥ 0`. -/
theorem cliffordTurnedUnknot_mem_lower_iff (t : ℝ) :
    cliffordTurnedUnknot 0 t ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ↔
      0 ≤ sin t := by
  rw [mem_ofPred_eq, coe_cliffordTurnedUnknot]
  have h := cliffordTurnedCircle_sq_sub t
  constructor <;> intro h1 <;> linarith

/-- The turned knot lies in the solid torus `|z₂| ≤ |z₁|` exactly where `sin t ≤ 0`. -/
theorem cliffordTurnedUnknot_mem_upper_iff (t : ℝ) :
    cliffordTurnedUnknot 0 t ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ↔
      sin t ≤ 0 := by
  rw [mem_ofPred_eq, coe_cliffordTurnedUnknot]
  have h := cliffordTurnedCircle_sq_sub t
  constructor <;> intro h1 <;> linarith

/-- The point of the turned circle at `t = 0`. -/
theorem cliffordTurnedCircle_zero :
    cliffordTurnedCircle 0 = !₂[0, 1 / √2, -3 / (5 * √2), -4 / (5 * √2)] := by
  have hr0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  rw [euclidean_four_ext_iff]
  simp only [cliffordTurnedCircle, cos_zero, sin_zero, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The point of the turned circle at `t = π`. -/
theorem cliffordTurnedCircle_pi :
    cliffordTurnedCircle π = !₂[1 / √2, 0, -4 / (5 * √2), 3 / (5 * √2)] := by
  have hr0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  rw [euclidean_four_ext_iff]
  simp only [cliffordTurnedCircle, cos_pi, sin_pi, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A point of the turned knot on the Clifford torus is its point at `t = 0` or at `t = π`. -/
theorem cliffordTurnedUnknot_eq_of_sin_eq_zero {t : ℝ} (h : sin t = 0) :
    (cos t = 1 ∧ cliffordTurnedUnknot 0 t = cliffordTurnedUnknot 0 0) ∨
      (cos t = -1 ∧ cliffordTurnedUnknot 0 t = cliffordTurnedUnknot 0 π) := by
  have h1 : (cos t - 1) * (cos t + 1) = 0 := by
    have := cos_sq_add_sin_sq t
    rw [h] at this
    linear_combination this
  rcases mul_eq_zero.1 h1 with h2 | h2
  · refine Or.inl ⟨sub_eq_zero.1 h2, Subtype.ext ?_⟩
    rw [coe_cliffordTurnedUnknot, coe_cliffordTurnedUnknot]
    simp only [cliffordTurnedCircle, h, sub_eq_zero.1 h2, cos_zero, sin_zero]
  · refine Or.inr ⟨eq_neg_of_add_eq_zero_left h2, Subtype.ext ?_⟩
    rw [coe_cliffordTurnedUnknot, coe_cliffordTurnedUnknot]
    simp only [cliffordTurnedCircle, h, eq_neg_of_add_eq_zero_left h2, cos_pi, sin_pi]

end Knot

namespace Manifold3

/-! ### The turned knot is not compatible -/

/-- **A knot that winds is not compatible.**  The standard lower circle
`u ↦ (u / √2, -1 / √2)` of genus one on the Clifford torus, with any upper circle and any two
basepoints, is not compatible with the turned knot: between its two points on the torus the
angle of the second complex coordinate of the knot passes `π`, where the lower circle lies, so
the arc of the knot in the lower solid torus bounds no disc with an arc of the torus that misses
the lower circle. -/
theorem not_isKnotDiagram_cliffordTurnedUnknot
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    {w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    ¬ IsKnotDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β w z cliffordTurnedUnknot := by
  intro h
  obtain ⟨D, hD, -, hDH', hDk, -⟩ := h.lower_arcs
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpos : (0 : ℝ) < 1 / (2 * √2) := by positivity
  have hcar : ∀ x ∈ cliffordTurnedUnknot.carrier, ∃ τ, cliffordTurnedUnknot 0 τ = x := by
    intro x hx
    obtain ⟨i, τ, rfl⟩ := mem_iUnion.1 hx
    exact ⟨τ, by rw [Subsingleton.elim i 0]⟩
  have h3 : ∀ τ, (cliffordTurnedUnknot 0 τ : EuclideanSpace ℝ (Fin 4)) 3 =
      1 / (2 * √2) * ((-1 - 7 * cos τ - sin τ) / 5) := fun _ => rfl
  refine not_disc_of_arg (k := cliffordTurnedUnknot.carrier)
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (((x : EuclideanSpace ℝ (Fin 4)) 2 : ℝ) : ℂ) +
        (((x : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) : ℂ) * Complex.I) ?_ ?_ ?_ ?_ ?_
    (hD 0).1.continuous (hD 0).1.injective (hD 0).2 (hDH' 0) (hDk 0)
  · exact Continuous.continuousOn (by fun_prop)
  · -- the second complex coordinate does not vanish in the lower solid torus
    intro x hx h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    have hn := norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 x.2] at hn
    have hx' : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := hx
    rw [hre, him] at hx' hn
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 0),
      sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1)]
  · -- on the torus off the lower circle its angle is not `π`
    rintro x ⟨⟨hx1, hx2⟩, hxC⟩
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨hre, him⟩ := hcon
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add] at hre him
    apply hxC
    have hn := norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 x.2] at hn
    have hx1' : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := hx1
    have hx2' : (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := hx2
    rw [him] at hx1' hx2' hn
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = -1 / √2 := by
      have h5 : ((x : EuclideanSpace ℝ (Fin 4)) 2 * √2 + 1) *
          ((x : EuclideanSpace ℝ (Fin 4)) 2 * √2 - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · field_simp
        linarith
      · nlinarith
    set v : ℂ := ⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 0, √2 * (x : EuclideanSpace ℝ (Fin 4)) 1⟩
      with hv
    have hv1 : ‖v‖ = 1 := by
      have h7 : ‖v‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [hv]
        nlinarith
      have h8 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith
    obtain ⟨hc, hsn⟩ := re_im_of_norm_eq_one hv1
    refine mem_circleSet.2 ⟨0, Circle.exp v.arg, Subtype.ext ?_⟩
    rw [hα, euclidean_four_ext_iff]
    simp only [Matrix.cons_val, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    refine ⟨?_, ?_, h2.symm, him.symm⟩
    · rw [← hc, hv]
      field_simp
    · rw [← hsn, hv]
      field_simp
  · -- on the knot in the lower solid torus its real part is negative
    rintro x ⟨hx, hxH⟩
    obtain ⟨τ, rfl⟩ := hcar x hx
    have hsin : 0 ≤ sin τ := (cliffordTurnedUnknot_mem_lower_iff τ).1 hxH
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have h2 : (cliffordTurnedUnknot 0 τ : EuclideanSpace ℝ (Fin 4)) 2 =
        1 / (2 * √2) * ((-7 + cos τ - 7 * sin τ) / 5) := rfl
    rw [h2]
    have hc := cos_le_one τ
    nlinarith
  · -- at the two points of the knot on the torus its imaginary parts have different signs
    rintro x ⟨hx, hx1, hx2⟩ y ⟨hy, hy1, hy2⟩ hxy
    obtain ⟨τ, rfl⟩ := hcar x hx
    obtain ⟨σ, rfl⟩ := hcar y hy
    have hτ : sin τ = 0 := le_antisymm ((cliffordTurnedUnknot_mem_upper_iff τ).1 hx2)
      ((cliffordTurnedUnknot_mem_lower_iff τ).1 hx1)
    have hσ : sin σ = 0 := le_antisymm ((cliffordTurnedUnknot_mem_upper_iff σ).1 hy2)
      ((cliffordTurnedUnknot_mem_lower_iff σ).1 hy1)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, h3, hτ, hσ]
    rcases cliffordTurnedUnknot_eq_of_sin_eq_zero hτ with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases cliffordTurnedUnknot_eq_of_sin_eq_zero hσ with ⟨h2, e2⟩ | ⟨h2, e2⟩
    · exact absurd (e1.trans e2.symm) hxy
    · rw [h1, h2]
      nlinarith
    · rw [h1, h2]
      nlinarith
    · exact absurd (e1.trans e2.symm) hxy

/-- **The turned circle passes every test of compatibility but one.**  On the standard diagram
of genus one on the Clifford torus, with the lower solid torus `H₁`, where `|z₁| ≤ |z₂|`, and the
upper solid torus `H₂`, where `|z₂| ≤ |z₁|`, take as basepoints the two points
`w = (1, (-4 + 3i) / 5) / √2` and `z = (i, (-3 - 4i) / 5) / √2` of the turned knot on the torus.
Then every clause of compatibility with the turned knot holds except the one on the arc in the
lower solid torus: with either basepoint the circles form a pointed Heegaard diagram; the knot
passes from `H₁` to `H₂` at `w` and from `H₂` to `H₁` at `z`; the basepoints are distinct; the
knot meets the torus exactly in them; and the arc of the knot in `H₂` bounds a disc with an arc
of the torus that misses the upper circle. -/
theorem isKnotDiagram_clauses_cliffordTurnedUnknot
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hH₁ : H₁ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
    (hH₂ : H₂ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, -4 / (5 * √2), 3 / (5 * √2)])
    (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, -3 / (5 * √2), -4 / (5 * √2)]) :
    (IsPointedHeegaardDiagram 1 1 H₁ H₂ α β ![w] ∧
      IsPointedHeegaardDiagram 1 1 H₁ H₂ α β ![z]) ∧
    (∀ i, ∃ s t ε : ℝ, 0 < ε ∧ cliffordTurnedUnknot 0 s = ![w] i ∧
      cliffordTurnedUnknot 0 t = ![z] i ∧ ∀ u ∈ Ioo 0 ε,
        cliffordTurnedUnknot 0 (s - u) ∉ H₂ ∧ cliffordTurnedUnknot 0 (s + u) ∉ H₁ ∧
          cliffordTurnedUnknot 0 (t - u) ∉ H₁ ∧ cliffordTurnedUnknot 0 (t + u) ∉ H₂) ∧
    Disjoint (range ![w]) (range ![z]) ∧
    cliffordTurnedUnknot.carrier ∩ (H₁ ∩ H₂) = range ![w] ∪ range ![z] ∧
    ∃ D : Fin 1 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H₂ \ circleSet β) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ H₁ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ cliffordTurnedUnknot.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      cliffordTurnedUnknot.carrier ∩ H₂ ⊆ ⋃ i, range (D i) := by
  subst hH₁ hH₂
  have hπ := pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hinv : (0 : ℝ) < 1 / √2 := by positivity
  have hneg : -1 / √2 < (0 : ℝ) := by
    rw [neg_div]
    linarith
  have h3pos : (0 : ℝ) < 3 / (5 * √2) := by positivity
  have h4neg : -4 / (5 * √2) < (0 : ℝ) := by
    have : (0 : ℝ) < 4 / (5 * √2) := by positivity
    rw [neg_div]
    linarith
  have hw0 : (w : EuclideanSpace ℝ (Fin 4)) 0 = 1 / √2 := by rw [hw]; rfl
  have hw3 : (w : EuclideanSpace ℝ (Fin 4)) 3 = 3 / (5 * √2) := by rw [hw]; rfl
  have hz0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by rw [hz]; rfl
  have hz3 : (z : EuclideanSpace ℝ (Fin 4)) 3 = -4 / (5 * √2) := by rw [hz]; rfl
  have hα3 : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) 3 = 0 := fun i u => by rw [hα]; rfl
  have hβ0 : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) 0 = -1 / √2 := fun j u => by
    rw [hβ]; rfl
  have hzero : cliffordTurnedUnknot 0 0 = z :=
    Subtype.ext (by rw [coe_cliffordTurnedUnknot, hz, cliffordTurnedCircle_zero])
  have hpi : cliffordTurnedUnknot 0 π = w :=
    Subtype.ext (by rw [coe_cliffordTurnedUnknot, hw, cliffordTurnedCircle_pi])
  have hwz : w ≠ z := fun h => by
    rw [h, hz0] at hw0
    linarith
  have hrange : ∀ b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ![b] = {b} := fun b => by
    ext y
    simp [eq_comm]
  have hmem : ∀ t, cliffordTurnedUnknot 0 t ∈ cliffordTurnedUnknot.carrier := fun t =>
    mem_iUnion.2 ⟨0, mem_range_self t⟩
  have hcar : ∀ x ∈ cliffordTurnedUnknot.carrier, ∃ τ, cliffordTurnedUnknot 0 τ = x := by
    intro x hx
    obtain ⟨i, τ, rfl⟩ := mem_iUnion.1 hx
    exact ⟨τ, by rw [Subsingleton.elim i 0]⟩
  have hd := (isHeegaardCode_clifford_exp_pi hα hβ (X := Fin 1)).1
  have htr := exists_isCrossingChart_clifford_sphere hα hβ
  refine ⟨⟨isPointedHeegaardDiagram_one_iff.2 ⟨hd, htr, ⟨?_, ?_⟩, ?_⟩,
    isPointedHeegaardDiagram_one_iff.2 ⟨hd, htr, ⟨?_, ?_⟩, ?_⟩⟩, fun i => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.cons_val_zero, ← hpi, cliffordTurnedUnknot_mem_lower_iff, sin_pi]
  · rw [Matrix.cons_val_zero, ← hpi, cliffordTurnedUnknot_mem_upper_iff, sin_pi]
  · rintro (h | h)
    · obtain ⟨i, u, hu⟩ := mem_circleSet.1 h
      have h3 := hα3 i u
      rw [hu, Matrix.cons_val_zero, hw3] at h3
      linarith
    · obtain ⟨j, u, hu⟩ := mem_circleSet.1 h
      have h0 := hβ0 j u
      rw [hu, Matrix.cons_val_zero, hw0] at h0
      linarith
  · rw [Matrix.cons_val_zero, ← hzero, cliffordTurnedUnknot_mem_lower_iff, sin_zero]
  · rw [Matrix.cons_val_zero, ← hzero, cliffordTurnedUnknot_mem_upper_iff, sin_zero]
  · rintro (h | h)
    · obtain ⟨i, u, hu⟩ := mem_circleSet.1 h
      have h3 := hα3 i u
      rw [hu, Matrix.cons_val_zero, hz3] at h3
      linarith
    · obtain ⟨j, u, hu⟩ := mem_circleSet.1 h
      have h0 := hβ0 j u
      rw [hu, Matrix.cons_val_zero, hz0] at h0
      linarith
  · -- the knot passes from `H₁` to `H₂` at `w`, at the time `π`, and back at `z`, at `0`
    refine ⟨π, 0, π, hπ, by rw [Matrix.cons_val_fin_one, hpi],
      by rw [Matrix.cons_val_fin_one, hzero], fun u hu => ?_⟩
    have hsin : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 hu.2
    rw [cliffordTurnedUnknot_mem_upper_iff, cliffordTurnedUnknot_mem_lower_iff,
      cliffordTurnedUnknot_mem_lower_iff, cliffordTurnedUnknot_mem_upper_iff, sin_pi_sub,
      add_comm π u, sin_add_pi, zero_sub, sin_neg, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [hrange, hrange]
    exact disjoint_singleton.2 hwz
  · -- the knot meets the torus where `sin t = 0`
    rw [hrange, hrange]
    ext x
    constructor
    · rintro ⟨hx, hx1, hx2⟩
      obtain ⟨τ, rfl⟩ := hcar x hx
      have hτ : sin τ = 0 := le_antisymm ((cliffordTurnedUnknot_mem_upper_iff τ).1 hx2)
        ((cliffordTurnedUnknot_mem_lower_iff τ).1 hx1)
      rcases cliffordTurnedUnknot_eq_of_sin_eq_zero hτ with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr (e.trans hzero)
      · exact Or.inl (e.trans hpi)
    · rintro (rfl | rfl)
      · rw [← hpi]
        exact ⟨hmem π, (cliffordTurnedUnknot_mem_lower_iff π).2 (by rw [sin_pi]),
          (cliffordTurnedUnknot_mem_upper_iff π).2 (by rw [sin_pi])⟩
      · rw [← hzero]
        exact ⟨hmem 0, (cliffordTurnedUnknot_mem_lower_iff 0).2 (by rw [sin_zero]),
          (cliffordTurnedUnknot_mem_upper_iff 0).2 (by rw [sin_zero])⟩
  · -- the arc in the upper solid torus is pushed from the turned half disc
    have h₂ : IsPushedArc
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        (circleSet β) w z (cliffordTurnedUnknot 0 '' Icc π (0 + 2 * π)) := by
      refine ⟨fun u => turnSphere neg_three_fifths_sq_add (cliffordHalfDisc (-1) u),
        ((continuous_turnSphere _).comp (continuous_cliffordHalfDisc (-1))).continuousOn,
        ((turnSphere_injective _).comp
          (injective_cliffordHalfDisc (neg_ne_zero.2 one_ne_zero))).injOn, ?_,
        fun u hu => ?_, ?_, ?_, ?_, fun u hu him h => ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        change turn _ _ _ 2 ^ 2 + turn _ _ _ 3 ^ 2 ≤ turn _ _ _ 0 ^ 2 + turn _ _ _ 1 ^ 2
        rw [turn_sq_add neg_three_fifths_sq_add]
        exact cliffordHalfDisc_neg_one_mem_snd_le hu.2
      · change turn _ _ _ 0 ^ 2 + turn _ _ _ 1 ^ 2 ≤ turn _ _ _ 2 ^ 2 + turn _ _ _ 3 ^ 2 ↔ _
        rw [turn_sq_add neg_three_fifths_sq_add]
        exact cliffordHalfDisc_neg_one_mem_fst_le_iff hu.2
      · change turnSphere _ (cliffordHalfDisc (-1) (-1)) = w
        rw [cliffordHalfDisc_neg_one_neg_one, turnSphere_cliffordUnknot, hpi]
      · change turnSphere _ (cliffordHalfDisc (-1) 1) = z
        rw [cliffordHalfDisc_neg_one_one, turnSphere_cliffordUnknot, hzero]
      · rw [← image_image (turnSphere _) (cliffordHalfDisc (-1)), cliffordHalfDisc_neg_one_image,
          image_image]
        exact image_congr fun t _ => turnSphere_cliffordUnknot t
      · obtain ⟨j, u', hu'⟩ := mem_circleSet.1 h
        have h0 := hβ0 j u'
        rw [hu', coe_turnSphere, (turn_apply _ _ _).1] at h0
        have h3 := cliffordHalfDisc_neg_one_apply_zero_nonneg hu.1 him
        linarith
    have hsub2 : cliffordTurnedUnknot 0 '' Icc π (0 + 2 * π) ⊆ cliffordTurnedUnknot.carrier := by
      rintro _ ⟨t, -, rfl⟩
      exact hmem t
    have hk2 : cliffordTurnedUnknot.carrier ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ⊆
        cliffordTurnedUnknot 0 '' Icc π (0 + 2 * π) := by
      rintro y ⟨hy, hyH⟩
      rw [← image_Icc_union_eq_carrier cliffordTurnedUnknot hπ.le (by linarith)] at hy
      rcases hy with ⟨τ, hτ, rfl⟩ | hy
      · have hτ0 : sin τ = 0 := le_antisymm ((cliffordTurnedUnknot_mem_upper_iff τ).1 hyH)
          (sin_nonneg_of_nonneg_of_le_pi hτ.1 hτ.2)
        rcases cliffordTurnedUnknot_eq_of_sin_eq_zero hτ0 with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e, ← cliffordTurnedUnknot.periodic 0 0]
          exact mem_image_of_mem _ ⟨by linarith, le_rfl⟩
        · rw [e]
          exact mem_image_of_mem _ ⟨le_rfl, by linarith⟩
      · exact hy
    obtain ⟨D, hD, hDH, hDH', hDk, hkD⟩ := h₂.exists_disc
      (iUnion_subset fun j => (hd.upper_subset j).trans inter_subset_left)
    refine ⟨fun _ => D, fun _ => ⟨hD, hDH⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => hDH', fun _ x => ?_, ?_⟩
    · rw [← hDk]
      exact ⟨fun h => hk2 ⟨h, (hDH (mem_range_self x)).1⟩, fun h => hsub2 h⟩
    · exact hk2.trans (hkD.trans (subset_iUnion (fun _ : Fin 1 => range D) 0))

end Manifold3
