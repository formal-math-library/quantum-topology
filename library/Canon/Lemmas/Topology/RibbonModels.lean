import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Model ribbons

Parametrised cylinders and strips in `ℝ³`, as maps out of the parameter domains of ribbon
tangles. They do not refer to ribbon tangles, so that examples and counter-examples can share them.

* `RibbonModels.cylinder m lo hi`: an annulus wrapped `m` times around the cylinder of radius `1`
  between the heights `lo` and `hi`;
* `RibbonModels.strip bend`: the strip of width `1/2` over slot `0`, bent in the direction `y`
  by the function `bend` of the height;
* `RibbonModels.strandRing c`: the straight strip over slot `0` together with the annulus of
  radius `1` about the axis through `(c, 0)`, linked with the strip for `c = 0` only;
* `RibbonModels.linked_not_unlinked`: no homeomorphism of space takes the linked pair to the
  unlinked one while the axis keeps to the side `x < 1`;
* `RibbonModels.twistedRing`: the annulus with the same edge `s = 0` as the cylinder
  `cylinder 1 (1/4) (1/2)` whose other edge winds once around that edge;
* `RibbonModels.meridian_not_separated`: no homeomorphism of space separates, by a horizontal
  plane, a horizontal circle from a curve winding once around it;
* `RibbonModels.swapMove c`: three horizontal shears, of size `c`; at `c = 1` they exchange the
  strips over slot `0` and slot `1` by translations.
-/

open Set unitInterval

noncomputable section

namespace RibbonModels

/-- An annulus wrapped `m` times around the cylinder `x² + y² = 1`, `lo ≤ z ≤ hi`. -/
def cylinder (m : ℕ) (lo hi : ℝ) : C((Fin 0 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0) (fun x => ((((x.2.1 : Circle) : ℂ) ^ m).re,
      (((x.2.1 : Circle) : ℂ) ^ m).im, lo + (hi - lo) * (x.2.2 : ℝ))),
    continuous_sumElim.2 ⟨(Topology.IsEmbedding.of_subsingleton _).continuous, by
      have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
      fun_prop⟩⟩

/-- The height of a point of the model cylinder lies between `lo` and `hi`. -/
theorem cylinder_height {m : ℕ} {lo hi : ℝ} (h : lo ≤ hi)
    (x : (Fin 0 × I × I) ⊕ (Fin 1 × Circle × I)) :
    (cylinder m lo hi x).2.2 ∈ Icc lo hi := by
  rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
  · exact b.elim0
  · show lo + (hi - lo) * (s : ℝ) ∈ Icc lo hi
    constructor <;> nlinarith [s.2.1, s.2.2]

/-- A cylinder wrapped once is injective. -/
theorem cylinder_one_injective {lo hi : ℝ} (h : lo < hi) :
    Function.Injective (cylinder 1 lo hi) := by
  rintro (⟨b, -⟩ | ⟨j, z, s⟩) (⟨b', -⟩ | ⟨j', z', s'⟩) e
  · exact b.elim0
  · exact b.elim0
  · exact b'.elim0
  · have h1 : ((z : ℂ) ^ 1).re = ((z' : ℂ) ^ 1).re := congrArg Prod.fst e
    have h2 : ((z : ℂ) ^ 1).im = ((z' : ℂ) ^ 1).im :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have h3 : lo + (hi - lo) * (s : ℝ) = lo + (hi - lo) * (s' : ℝ) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    rw [pow_one, pow_one] at h1 h2
    obtain rfl : z = z' := Circle.ext (Complex.ext h1 h2)
    obtain rfl : s = s' := Subtype.ext
      (mul_left_cancel₀ (sub_ne_zero.2 h.ne') (by linarith))
    rw [Subsingleton.elim j j']

/-- The model cylinder, read with an angle, is a smooth map with injective differential. -/
theorem cylinder_smooth {m : ℕ} {lo hi : ℝ} (hm : m ≠ 0) (h : lo < hi) (j : Fin 1) :
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = cylinder m lo hi (.inr (j, Circle.exp θ, s))) ∧
      ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ))) := by
  refine ⟨fun p => (Real.cos (m * p.1), Real.sin (m * p.1), lo + (hi - lo) * p.2), by fun_prop,
    fun θ s => ?_, fun θ s => ?_⟩
  · show (Real.cos (m * θ), Real.sin (m * θ), lo + (hi - lo) * (s : ℝ)) =
      (((Circle.exp θ : ℂ) ^ m).re, ((Circle.exp θ : ℂ) ^ m).im, lo + (hi - lo) * (s : ℝ))
    have e : (Circle.exp θ : ℂ) ^ m = Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · set p : ℝ × ℝ := (θ, (s : ℝ))
    have ha : HasFDerivAt (fun p : ℝ × ℝ => (m : ℝ) * p.1)
        ((m : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
    have hc := (Real.hasDerivAt_cos ((m : ℝ) * p.1)).comp_hasFDerivAt p ha
    have hs := (Real.hasDerivAt_sin ((m : ℝ) * p.1)).comp_hasFDerivAt p ha
    have hz : HasFDerivAt (fun p : ℝ × ℝ => lo + (hi - lo) * p.2)
        ((hi - lo) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd.const_mul (hi - lo)).const_add lo
    have hall : HasFDerivAt
        (fun p : ℝ × ℝ => (Real.cos (m * p.1), Real.sin (m * p.1), lo + (hi - lo) * p.2)) _ p :=
      hc.prodMk (hs.prodMk hz)
    rw [hall.fderiv]
    rintro ⟨u, v⟩ ⟨u', v'⟩ e
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hcs := Real.sin_sq_add_cos_sq ((m : ℝ) * θ)
    have hu : (m : ℝ) * u = m * u' := by
      linear_combination (-(Real.sin ((m : ℝ) * θ))) * e1 + Real.cos ((m : ℝ) * θ) * e2 -
        ((m : ℝ) * (u - u')) * hcs
    exact Prod.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 hm) hu)
      (mul_left_cancel₀ (sub_ne_zero.2 h.ne') e3)

/-- The strip `(t, s) ↦ ((s - 1/2) / 2, bend t, t)` over slot `0`. -/
def strip (bend : C(ℝ, ℝ)) : C((Fin 1 × I × I) ⊕ (Fin 0 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => (((x.2.2 : ℝ) - 1 / 2) / 2, bend x.2.1, (x.2.1 : ℝ)))
      (fun x => x.1.elim0),
    continuous_sumElim.2 ⟨by fun_prop, (Topology.IsEmbedding.of_subsingleton _).continuous⟩⟩

/-- A model strip is injective. -/
theorem strip_injective (bend : C(ℝ, ℝ)) : Function.Injective (strip bend) := by
  rintro (⟨b, t, s⟩ | ⟨j, -⟩) (⟨b', t', s'⟩ | ⟨j', -⟩) e
  · have h1 : ((s : ℝ) - 1 / 2) / 2 = ((s' : ℝ) - 1 / 2) / 2 := congrArg Prod.fst e
    have h3 : (t : ℝ) = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    obtain rfl : t = t' := Subtype.ext h3
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rw [Subsingleton.elim b b']
  all_goals first | exact j.elim0 | exact j'.elim0

/-- A point of a model strip at height `0` or `1` is on one of its two ends. -/
theorem strip_mem_Ioo (bend : C(ℝ, ℝ)) (x : (Fin 1 × I × I) ⊕ (Fin 0 × Circle × I)) :
    (strip bend x).2.2 ∈ Ioo (0 : ℝ) 1 ∨
      ∃ (b : Fin 1) (e : Bool) (s : I), x = .inl (b, if e then 1 else 0, s) := by
  rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
  · by_cases h0 : t = 0
    · exact Or.inr ⟨b, false, s, by rw [h0]; rfl⟩
    by_cases h1 : t = 1
    · exact Or.inr ⟨b, true, s, by rw [h1]; rfl⟩
    exact Or.inl ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  · exact j.elim0

/-- Two continuous angles of the same point of the circle differ by a constant. -/
theorem angle_sub_const {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, Circle.exp (f x) = Circle.exp (g x))
    (x y : A) : f x - g x = f y - g y :=
  Circle.isCoveringMap_exp.const_of_comp (hf.sub hg)
    (fun a b => by simp only [Pi.sub_apply, Circle.exp_sub, h, div_self']) x y

/-- The circle has no continuous angle. -/
theorem not_exists_angle : ¬ ∃ θ : C(Circle, ℝ), ∀ z, Circle.exp (θ z) = z := by
  rintro ⟨θ, hθ⟩
  have h := angle_sub_const (f := fun t : ℝ => θ (Circle.exp t)) (g := id)
    (by fun_prop) continuous_id (fun t => hθ _) (2 * Real.pi) 0
  simp only [id_eq, sub_zero, Circle.exp_two_pi, Circle.exp_zero] at h
  linarith [Real.pi_pos]

/-- No homeomorphism of space takes a circle around the axis `x = y = 0` into the half-space
`1 ≤ x` while it takes the whole axis into `x < 1`: such a circle would have a continuous angle. -/
theorem linked_not_unlinked (e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (c : ℝ)
    (haxis : ∀ z, (e (0, 0, z)).1 < 1)
    (hring : ∀ z : Circle, 1 ≤ (e ((z : ℂ).re, (z : ℂ).im, c)).1) : False := by
  let G : C(ℝ × ℝ × ℝ, ℂ) :=
    ⟨fun p => ((e.symm (max p.1 1, p.2)).1 : ℂ) +
      ((e.symm (max p.1 1, p.2)).2.1 : ℂ) * Complex.I, by
      have := e.symm.continuous
      fun_prop⟩
  have hG : ∀ p, G p ≠ 0 := fun p h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [G] at h1 h2
    have hp : e.symm (max p.1 1, p.2) = (0, 0, (e.symm (max p.1 1, p.2)).2.2) :=
      Prod.ext h1 (Prod.ext h2 rfl)
    have := haxis (e.symm (max p.1 1, p.2)).2.2
    rw [← hp, e.apply_symm_apply] at this
    exact absurd this (not_lt.2 (le_max_right p.1 1))
  have hF : ∀ p, G p / (‖G p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hG p))]
  let F : C(ℝ × ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨G p / (‖G p‖ : ℂ), hF p⟩, Continuous.subtype_mk
      (G.continuous.div (by fun_prop) fun p => by simpa using hG p) hF⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 _ (Circle.exp_arg (F 0))
  refine not_exists_angle ⟨θ.comp ⟨fun z => e ((z : ℂ).re, (z : ℂ).im, c), by fun_prop⟩,
    fun z => ?_⟩
  refine (congrFun hθ _).trans (Circle.ext ?_)
  show G (e ((z : ℂ).re, (z : ℂ).im, c)) / (‖G (e ((z : ℂ).re, (z : ℂ).im, c))‖ : ℂ) = z
  have hmax : ∀ q : ℝ × ℝ × ℝ, 1 ≤ q.1 → (max q.1 1, q.2) = q := fun q hq => by
    rw [max_eq_left hq]
  have e1 : G (e ((z : ℂ).re, (z : ℂ).im, c)) = z := by
    simp [G, hmax _ (hring z), Complex.re_add_im]
  rw [e1, Circle.norm_coe]
  simp

/-- Let `w ↦ m w` be a closed curve that winds once around the circle `x² + y² = 1`, `z = c`. No
homeomorphism of space takes the circle below a horizontal plane and the curve above it. -/
theorem meridian_not_separated (e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (c h r : ℝ) (hr : 0 < r)
    (m : C(Circle, ℝ × ℝ × ℝ))
    (hcircle : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 = 1 → p.2.2 = c → (e p).2.2 < h)
    (hm : ∀ w : Circle, √((m w).1 ^ 2 + (m w).2.1 ^ 2) - 1 = r * (w : ℂ).re ∧
      (m w).2.2 - c = r * (w : ℂ).im)
    (hcurve : ∀ w, h ≤ (e (m w)).2.2) : False := by
  let q : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) :=
    ⟨fun p => e.symm (p.1, p.2.1, max p.2.2 h), e.symm.continuous.comp (by fun_prop)⟩
  let G : C(ℝ × ℝ × ℝ, ℂ) :=
    ⟨fun p => ((√((q p).1 ^ 2 + (q p).2.1 ^ 2) - 1 : ℝ) : ℂ) +
      (((q p).2.2 - c : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hG : ∀ p, G p ≠ 0 := fun p h0 => by
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [G] at h1 h2
    have h3 : (q p).1 ^ 2 + (q p).2.1 ^ 2 = 1 := Real.sqrt_eq_one.1 (by linarith)
    have := hcircle _ h3 (by linarith)
    simp only [q, ContinuousMap.coe_mk, e.apply_symm_apply] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have hF : ∀ p, G p / (‖G p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hG p))]
  let F : C(ℝ × ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨G p / (‖G p‖ : ℂ), hF p⟩, Continuous.subtype_mk
      (G.continuous.div (by fun_prop) fun p => by simpa using hG p) hF⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 _ (Circle.exp_arg (F 0))
  refine not_exists_angle ⟨θ.comp ⟨fun w => e (m w), e.continuous.comp m.continuous⟩, fun w => ?_⟩
  refine (congrFun hθ _).trans (Circle.ext ?_)
  show G (e (m w)) / (‖G (e (m w))‖ : ℂ) = w
  have hq : q (e (m w)) = m w := by
    show e.symm ((e (m w)).1, (e (m w)).2.1, max (e (m w)).2.2 h) = m w
    rw [max_eq_left (hcurve w)]
    exact e.symm_apply_apply (m w)
  have hw : G (e (m w)) = (r : ℂ) * w := by
    apply Complex.ext <;> simp [G, hq, hm w]
  rw [hw, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The annulus `(w, s) ↦ ((1 + s Re w / 8) w, 1/4 + s Im w / 8)`: its edge `s = 0` is the circle of
radius `1` at height `1/4`, and its other edge winds once around this circle. -/
def twistedRing : C((Fin 0 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0) (fun x =>
      ((1 + (x.2.2 : ℝ) * ((x.2.1 : Circle) : ℂ).re / 8) * ((x.2.1 : Circle) : ℂ).re,
        (1 + (x.2.2 : ℝ) * ((x.2.1 : Circle) : ℂ).re / 8) * ((x.2.1 : Circle) : ℂ).im,
        1 / 4 + (x.2.2 : ℝ) * ((x.2.1 : Circle) : ℂ).im / 8)),
    continuous_sumElim.2 ⟨(Topology.IsEmbedding.of_subsingleton _).continuous, by
      have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
      fun_prop⟩⟩

/-- The twisted annulus is injective. -/
theorem twistedRing_injective : Function.Injective twistedRing := by
  rintro (⟨b, -⟩ | ⟨j, z, s⟩) (⟨b', -⟩ | ⟨j', z', s'⟩) e
  · exact b.elim0
  · exact b.elim0
  · exact b'.elim0
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [twistedRing, ContinuousMap.coe_mk, Sum.elim_inr] at e1 e2 e3
    have hn : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    have hpos : ∀ (t : I) (w : Circle), 0 < 1 + (t : ℝ) * (w : ℂ).re / 8 := fun t w => by
      nlinarith [t.2.1, t.2.2, hn w, sq_nonneg ((w : ℂ).im), sq_nonneg ((w : ℂ).re + 1)]
    have hrad : 1 + (s : ℝ) * (z : ℂ).re / 8 = 1 + (s' : ℝ) * (z' : ℂ).re / 8 := by
      refine (sq_eq_sq₀ (hpos s z).le (hpos s' z').le).1 ?_
      calc (1 + (s : ℝ) * (z : ℂ).re / 8) ^ 2
          = ((1 + (s : ℝ) * (z : ℂ).re / 8) * (z : ℂ).re) ^ 2 +
            ((1 + (s : ℝ) * (z : ℂ).re / 8) * (z : ℂ).im) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, hn, mul_one]
        _ = _ := by rw [e1, e2, mul_pow, mul_pow, ← mul_add, hn, mul_one]
    rw [← hrad] at e1 e2
    obtain rfl : z = z' := Circle.ext (Complex.ext (mul_left_cancel₀ (hpos s z).ne' e1)
      (mul_left_cancel₀ (hpos s z).ne' e2))
    obtain rfl : s = s' := Subtype.ext (by
      nlinarith [hn z, sq_nonneg ((s : ℝ) - s')])
    rw [Subsingleton.elim j j']

/-- The twisted annulus, read with an angle, is a smooth map with injective differential. -/
theorem twistedRing_smooth (j : Fin 1) :
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = twistedRing (.inr (j, Circle.exp θ, s))) ∧
      ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ))) := by
  refine ⟨fun p => ((1 + p.2 * Real.cos p.1 / 8) * Real.cos p.1,
    (1 + p.2 * Real.cos p.1 / 8) * Real.sin p.1, 1 / 4 + p.2 * Real.sin p.1 / 8), by fun_prop,
    fun θ s => ?_, fun θ s => ?_⟩
  · simp [twistedRing, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · set p : ℝ × ℝ := (θ, (s : ℝ))
    have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hc := (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hfst
    have hs := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hfst
    have hrho := ((hsnd.mul hc).mul_const ((8 : ℝ)⁻¹)).const_add (1 : ℝ)
    have hall := (hrho.mul hc).prodMk
      ((hrho.mul hs).prodMk (((hsnd.mul hs).mul_const ((8 : ℝ)⁻¹)).const_add (1 / 4 : ℝ)))
    have hall' : HasFDerivAt (fun p : ℝ × ℝ => ((1 + p.2 * Real.cos p.1 / 8) * Real.cos p.1,
        (1 + p.2 * Real.cos p.1 / 8) * Real.sin p.1, 1 / 4 + p.2 * Real.sin p.1 / 8)) _ p :=
      hall
    rw [hall'.fderiv]
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨u, v⟩ h
    simp [p, smul_eq_mul] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hcs := Real.sin_sq_add_cos_sq θ
    have hpos : 0 < 1 + (s : ℝ) * Real.cos θ / 8 := by
      nlinarith [s.2.1, s.2.2, Real.neg_one_le_cos θ]
    have hu : (1 + (s : ℝ) * Real.cos θ / 8) * u = 0 := by
      linear_combination (-(Real.sin θ)) * h1 + Real.cos θ * h2 -
        ((1 + (s : ℝ) * Real.cos θ / 8) * u) * hcs
    obtain rfl : u = 0 := (mul_eq_zero.1 hu).resolve_left hpos.ne'
    obtain rfl : v = 0 := by
      nlinarith [hcs, sq_nonneg v]
    rfl

/-- The twisted annulus lies between the heights `1/8` and `3/8`. -/
theorem twistedRing_height (x : (Fin 0 × I × I) ⊕ (Fin 1 × Circle × I)) :
    (twistedRing x).2.2 ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
  · exact b.elim0
  · show 1 / 4 + (s : ℝ) * (z : ℂ).im / 8 ∈ Icc (1 / 8 : ℝ) (3 / 8)
    have := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at this
    obtain ⟨l, u⟩ := abs_le.1 this
    constructor <;> nlinarith [s.2.1, s.2.2]

/-- A continuous map of space that fixes a circle about the axis below the slab, and takes no point
of the cylinder over it to the axis, does not turn an anticlockwise circle into a clockwise one. -/
theorem anticlockwise_ne_clockwise (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hf : Continuous f) (c : ℝ)
    (Θ : ℝ → ℝ) (hΘ : Continuous Θ) (hwind : Θ (2 * Real.pi) = Θ 0 + 2 * Real.pi)
    (havoid : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 = 1 → (f p).1 = 0 → (f p).2.1 = 0 → False)
    (hlow : ∀ θ, f (Real.cos θ, Real.sin θ, -1) = (Real.cos θ, Real.sin θ, -1))
    (hc : ∀ θ, f (Real.cos θ, Real.sin θ, c) = (Real.cos (Θ θ), -Real.sin (Θ θ), c)) : False := by
  let G : C(ℝ × ℝ, ℂ) :=
    ⟨fun q => ((f (Real.cos q.1, Real.sin q.1, q.2)).1 : ℂ) +
      ((f (Real.cos q.1, Real.sin q.1, q.2)).2.1 : ℂ) * Complex.I, by fun_prop⟩
  have hG : ∀ q, G q ≠ 0 := fun q h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [G] at h1 h2
    exact havoid _ (Real.cos_sq_add_sin_sq q.1) h1 h2
  have hF : ∀ q, G q / (‖G q‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun q => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hG q))]
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun q => ⟨G q / (‖G q‖ : ℂ), hF q⟩, Continuous.subtype_mk
      (G.continuous.div (by fun_prop) fun q => by simpa using hG q) hF⟩
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 _ (Circle.exp_arg (F 0))
  have key : ∀ (u : ℝ) (a : ℝ → ℝ), Continuous a →
      (∀ θ, G (θ, u) = Circle.exp (a θ)) → ∀ θ θ', l (θ, u) - a θ = l (θ', u) - a θ' := by
    intro u a ha h
    refine angle_sub_const (by fun_prop) ha fun θ => (congrFun hl _).trans (Circle.ext ?_)
    show G (θ, u) / (‖G (θ, u)‖ : ℂ) = _
    rw [h, Circle.norm_coe]
    simp
  have per : ∀ u, l (2 * Real.pi, u) - l (0, u) = l (2 * Real.pi, -1) - l (0, -1) := fun u =>
    angle_sub_const (f := fun u => l (2 * Real.pi, u)) (g := fun u => l (0, u)) (by fun_prop)
      (by fun_prop) (fun u => (congrFun hl _).trans (Eq.trans (Circle.ext (by
        show G (2 * Real.pi, u) / (‖G (2 * Real.pi, u)‖ : ℂ) = G (0, u) / (‖G (0, u)‖ : ℂ)
        simp [G])) (congrFun hl _).symm)) u (-1)
  have e1 := key (-1) id continuous_id (fun θ => by
    simp [G, hlow, Circle.coe_exp, Complex.exp_mul_I]) (2 * Real.pi) 0
  have e2 := key c (fun θ => -Θ θ) hΘ.neg (fun θ => by
    rw [Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]; simp [G, hc, Complex.cos_ofReal_re]
    · rw [Complex.exp_ofReal_mul_I_im]; simp [G, hc, Complex.sin_ofReal_re]) (2 * Real.pi) 0
  simp only [id_eq, hwind] at e1 e2
  linarith [per c, Real.pi_pos]

/-- The straight strip over slot `0`, and the annulus of radius `1` about the vertical axis
through `(c, 0)` between the heights `1/4` and `1/2`. -/
def strandRing (c : ℝ) : C((Fin 1 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => (((x.2.2 : ℝ) - 1 / 2) / 2, 0, (x.2.1 : ℝ)))
      (fun x => (c + ((x.2.1 : Circle) : ℂ).re, ((x.2.1 : Circle) : ℂ).im,
        (1 + (x.2.2 : ℝ)) / 4)),
    continuous_sumElim.2 ⟨by fun_prop, by
      have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
      fun_prop⟩⟩

/-- The ring centred at `(0, 0)` or at `(3, 0)` does not meet the strip. -/
theorem strandRing_injective {c : ℝ} (hc : c = 0 ∨ c = 3) :
    Function.Injective (strandRing c) := by
  have key : ∀ (s : I) (z : Circle), ((s : ℝ) - 1 / 2) / 2 = c + (z : ℂ).re →
      (z : ℂ).im = 0 → False := by
    intro s z e1 e2
    have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [e2, mul_zero, add_zero] at hn
    have hs := s.2.1; have hs' := s.2.2
    rcases mul_self_eq_one_iff.1 hn with h | h <;> rw [h] at e1 <;>
      rcases hc with rfl | rfl <;> linarith
  rintro (⟨b, t, s⟩ | ⟨j, z, s⟩) (⟨b', t', s'⟩ | ⟨j', z', s'⟩) e
  all_goals
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [strandRing, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at e1 e2 e3
  · obtain rfl : t = t' := Subtype.ext e3
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rw [Subsingleton.elim b b']
  · exact (key s z' e1 e2.symm).elim
  · exact (key s' z e1.symm e2).elim
  · obtain rfl : z = z' := Circle.ext (Complex.ext (by linarith) e2)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rw [Subsingleton.elim j j']

/-- The strip of the pair is smooth and immersed. -/
theorem strandRing_smooth_band (c : ℝ) (b : Fin 1) :
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ t s : I, g ((t : ℝ), (s : ℝ)) = strandRing c (.inl (b, t, s))) ∧
      ∀ t s : I, Function.Injective (fderiv ℝ g ((t : ℝ), (s : ℝ))) := by
  refine ⟨fun p => ((p.2 - 1 / 2) / 2, 0, p.1), by fun_prop, fun t s => rfl, fun t s => ?_⟩
  set p : ℝ × ℝ := ((t : ℝ), (s : ℝ))
  have hx : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - 1 / 2) / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul (2 : ℝ)⁻¹
  have hall : HasFDerivAt (fun p : ℝ × ℝ => ((p.2 - 1 / 2) / 2, (0 : ℝ), p.1)) _ p :=
    hx.prodMk ((hasFDerivAt_const (0 : ℝ) p).prodMk hasFDerivAt_fst)
  rw [hall.fderiv]
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Prod.mk.injEq] at h
  exact Prod.ext h.2.2 (mul_left_cancel₀ (by norm_num) h.1)

/-- The annulus of the pair is smooth and immersed. -/
theorem strandRing_smooth_annulus (c : ℝ) (j : Fin 1) :
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = strandRing c (.inr (j, Circle.exp θ, s))) ∧
      ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ))) := by
  obtain ⟨g, hg, hgs, hgi⟩ := cylinder_smooth (m := 1) (lo := (1/4 : ℝ)) (hi := 1/2)
    one_ne_zero (by norm_num) j
  refine ⟨fun p => (c, 0, 0) + g p, contDiff_const.add hg, fun θ s => ?_, fun θ s => ?_⟩
  · show (c, 0, 0) + g (θ, (s : ℝ)) = _
    rw [hgs]
    simp [strandRing, cylinder]
    ring
  · rw [fderiv_const_add]
    exact hgi θ s

/-- The pair stays in the slab, and only the two ends of the strip are at height `0` or `1`. -/
theorem strandRing_height (c : ℝ) (x : (Fin 1 × I × I) ⊕ (Fin 1 × Circle × I)) :
    (strandRing c x).2.2 ∈ Icc (0 : ℝ) 1 ∧ ((strandRing c x).2.2 ∈ Ioo (0 : ℝ) 1 ∨
      ∃ (b : Fin 1) (e : Bool) (s : I), x = .inl (b, if e then 1 else 0, s)) := by
  rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
  · refine ⟨t.2, ?_⟩
    by_cases h0 : t = 0
    · exact Or.inr ⟨b, false, s, by rw [h0]; rfl⟩
    by_cases h1 : t = 1
    · exact Or.inr ⟨b, true, s, by rw [h1]; rfl⟩
    exact Or.inl ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  · have h : (strandRing c (.inr (j, z, s))).2.2 ∈ Ioo (0 : ℝ) 1 := by
      show (1 + (s : ℝ)) / 4 ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith [s.2.1, s.2.2]
    exact ⟨⟨h.1.le, h.2.le⟩, Or.inl h⟩

/-- The shear `(x, y) ↦ (x, y + c (1 - 2 σ(2 x - 1/2)))`, `σ` the smooth transition: by `c` over
slot `0` and by `-c` over slot `1`. -/
def side (x : ℝ) : ℝ := 1 - 2 * Real.smoothTransition (2 * x - 1 / 2)

/-- The weight of the exchange at height `h`: `0` near and below the bottom, `1` from `2/3` up to
the top, and `0` again from height `2` on. -/
def weight (h : ℝ) : ℝ :=
  Real.smoothTransition (3 * h - 1) * Real.smoothTransition (2 - h)

/-- Three shears of size `c`, composed: up in `y`, along `x`, and up in `y` again. -/
def swapMove (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y₁ := p.2 + c * side p.1
  let x₂ := p.1 + c * y₁
  (x₂, y₁ + c * side x₂)

/-- The inverse of `swapMove c`. -/
def swapBack (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y₁ := p.2 - c * side p.1
  let x₀ := p.1 - c * y₁
  (x₀, y₁ - c * side x₀)

/-- `swapBack c` undoes `swapMove c`. -/
theorem swapBack_swapMove (c : ℝ) (p : ℝ × ℝ) : swapBack c (swapMove c p) = p := by
  simp only [swapBack, swapMove, add_sub_cancel_right]

/-- `swapMove c` undoes `swapBack c`. -/
theorem swapMove_swapBack (c : ℝ) (p : ℝ × ℝ) : swapMove c (swapBack c p) = p := by
  simp only [swapBack, swapMove, sub_add_cancel]

/-- The exchange at full size translates the middle segment of slot `0` onto that of slot `1`. -/
theorem swapMove_one_left {x : ℝ} (hx : x ≤ 1 / 4) (hx' : -(1 / 4) ≤ x) :
    swapMove 1 (x, 0) = (x + 1, 0) := by
  have a : side x = 1 := by
    rw [side, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have b : side (x + 1) = -1 := by
    rw [side, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  simp only [swapMove, one_mul, zero_add, a, b]
  norm_num

/-- The exchange at full size translates the middle segment of slot `1` onto that of slot `0`. -/
theorem swapMove_one_right {x : ℝ} (hx : 3 / 4 ≤ x) (hx' : x ≤ 5 / 4) :
    swapMove 1 (x, 0) = (x - 1, 0) := by
  have a : side x = -1 := by
    rw [side, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have b : side (x + -1) = 1 := by
    rw [side, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  simp only [swapMove, one_mul, zero_add, a, b]
  norm_num
  ring

/-- The exchange of size `0` moves nothing. -/
theorem swapMove_zero (p : ℝ × ℝ) : swapMove 0 p = p := by
  simp [swapMove]

/-- The motion of space that exchanges the two slots: at time `t` and height `h` it is the
exchange of size `t · weight h`. -/
def swapMotion (q : ℝ × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  let r := swapMove (q.1 * weight q.2.2.2) (q.2.1, q.2.2.1)
  (r.1, r.2, q.2.2.2)

/-- The motion `swapMotion` is smooth. -/
theorem contDiff_swapMotion : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) swapMotion := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  unfold swapMotion swapMove side weight
  fun_prop

/-- Every time of `swapMotion` is a diffeomorphism. -/
theorem exists_inverse_swapMotion (t : ℝ) :
    ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (swapMotion (t, p)) = p) ∧ ∀ p, swapMotion (t, ψ p) = p := by
  refine ⟨fun p => ((swapBack (t * weight p.2.2) (p.1, p.2.1)).1,
    (swapBack (t * weight p.2.2) (p.1, p.2.1)).2, p.2.2), ?_, fun p => ?_, fun p => ?_⟩
  · have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff
    unfold swapBack side weight
    fun_prop
  · simp only [swapMotion, Prod.mk.eta, swapBack_swapMove]
  · simp only [swapMotion, Prod.mk.eta, swapMove_swapBack]

/-- Nothing moves below height `1/3` or above height `2`. -/
theorem swapMotion_fix (t : ℝ) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 1 / 3 ∨ 2 ≤ p.2.2) :
    swapMotion (t, p) = p := by
  have hw : weight p.2.2 = 0 := by
    rcases h with h | h
    · rw [weight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [weight, Real.smoothTransition.zero_of_nonpos (x := 2 - p.2.2) (by linarith), mul_zero]
  simp only [swapMotion, hw, mul_zero, swapMove_zero]

end RibbonModels
