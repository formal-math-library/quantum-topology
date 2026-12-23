/-
Three systems of one curve each on the flat torus, and their images under shears.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Trisection.Code
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three curves on the torus

On the torus `ℝ² / (2 π ℤ)²` with the angles `(X, Y)`, a shear `σ = (f, g)` sends `(X, Y)` to
`(X + f Y, g Y)`. Its values on the three closed geodesics `(t, 0)`, `(0, t)`, `(t, r + t)` are
curves each two of which are the two circles of the Heegaard diagram of genus one of the 3-sphere.

* `Trisection.TorusCurves.curves σ r`: the three curves.
* `Trisection.TorusCurves.exists_heegaard`: each consecutive pair of them is a Heegaard diagram
  of the 3-sphere.
* `Trisection.TorusCurves.curves_eq_iff`: their common points.
* `Trisection.TorusCurves.code`: the datum of three curves with pairwise one crossing.
* `Trisection.TorusCurves.tangent`, `Trisection.TorusCurves.stall`: the shears after which two
  of the curves touch, or one of them stops.
-/

open Set Module Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.TorusCurves

open Manifold

/-- A smooth shear of the torus: a shift by a periodic function and a reparametrisation. -/
structure Shear where
  /-- The shift of the first angle. -/
  f : ℝ → ℝ
  /-- The reparametrisation of the second angle. -/
  g : ℝ → ℝ
  contDiff_f : ContDiff ℝ ∞ f
  contDiff_g : ContDiff ℝ ∞ g
  periodic_f : Function.Periodic f (2 * π)
  g_add : ∀ t, g (t + 2 * π) = g t + 2 * π
  strictMono_g : StrictMono g

/-- No shear. -/
def Shear.id : Shear where
  f _ := 0
  g t := t
  contDiff_f := contDiff_const
  contDiff_g := contDiff_id
  periodic_f _ := rfl
  g_add _ := rfl
  strictMono_g _ _ h := h

variable (σ : Shear) (r : ℝ)

theorem Shear.g_add_int (n : ℤ) (t : ℝ) : σ.g (t + n * (2 * π)) = σ.g t + n * (2 * π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + (n + 1) * (2 * π) = t + n * (2 * π) + 2 * π by ring, σ.g_add, ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := σ.g_add (t + (-(n : ℝ) - 1) * (2 * π))
    rw [show t + (-(n : ℝ) - 1) * (2 * π) + 2 * π = t + -(n : ℝ) * (2 * π) by ring, ih] at h
    linarith

/-- The angles of the three geodesics. -/
def angles : Fin 3 → ℝ → ℝ × ℝ :=
  ![fun t => (t, 0), fun t => (0, t), fun t => (t, r + t)]

/-- The directions of the three geodesics. -/
def dir : Fin 3 → ℝ × ℝ :=
  ![(1, 0), (0, 1), (1, 1)]

theorem hasDerivAt_angles (c : Fin 3) (t : ℝ) : HasDerivAt (angles r c) (dir c) t := by
  fin_cases c
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  · exact (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  · exact (hasDerivAt_id t).prodMk ((hasDerivAt_id t).const_add r)

theorem contDiff_angles (c : Fin 3) : ContDiff ℝ ∞ (angles r c) := by
  fin_cases c <;> simp [angles] <;> fun_prop

/-- The sheared path, with the period one in both coordinates. -/
def path (c : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * π)⁻¹ • !₂[(angles r c t).1 + σ.f (angles r c t).2, σ.g (angles r c t).2]

/-- The derivative of the sheared path. -/
def vel (c : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * π)⁻¹ •
    !₂[(dir c).1 + deriv σ.f (angles r c t).2 * (dir c).2,
      deriv σ.g (angles r c t).2 * (dir c).2]

theorem contDiff_path (c : Fin 3) : ContDiff ℝ ∞ (path σ r c) := by
  have h1 : ContDiff ℝ ∞ fun t => (angles r c t).1 := (contDiff_angles r c).fst
  have h2 : ContDiff ℝ ∞ fun t => (angles r c t).2 := (contDiff_angles r c).snd
  have hf := σ.contDiff_f.comp h2
  have hg := σ.contDiff_g.comp h2
  refine ContDiff.const_smul _ (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact h1.add hf
  · exact hg

theorem hasDerivAt_path (c : Fin 3) (t : ℝ) : HasDerivAt (path σ r c) (vel σ r c t) t := by
  have h := hasDerivAt_angles r c t
  have h1 : HasDerivAt (fun t => (angles r c t).1) (dir c).1 t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h
  have h2 : HasDerivAt (fun t => (angles r c t).2) (dir c).2 t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h
  have hf := ((σ.contDiff_f.differentiable (by simp)) (angles r c t).2).hasDerivAt.comp t h2
  have hg := ((σ.contDiff_g.differentiable (by simp)) (angles r c t).2).hasDerivAt.comp t h2
  have hx : HasDerivAt (fun t => ![(angles r c t).1 + σ.f (angles r c t).2,
      σ.g (angles r c t).2]) ![(dir c).1 + deriv σ.f (angles r c t).2 * (dir c).2,
        deriv σ.g (angles r c t).2 * (dir c).2] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h1.add hf
    · exact hg
  exact (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt
    ).comp_hasDerivAt t hx).const_smul (2 * π)⁻¹

theorem periodic_proj_path (c : Fin 3) :
    Function.Periodic (fun t => FlatTorus.proj (path σ r c t)) (2 * π) := fun t => by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_)
  have hpi := Real.pi_ne_zero
  fin_cases c
  · refine ⟨if i = 0 then -1 else 0, ?_⟩
    fin_cases i <;> simp [path, angles]
    field_simp
    ring
  · refine ⟨if i = 0 then 0 else -1, ?_⟩
    fin_cases i <;> simp [path, angles, σ.periodic_f t, σ.g_add]
    field_simp
    ring
  · refine ⟨-1, ?_⟩
    fin_cases i <;> simp [path, angles, ← add_assoc, σ.periodic_f (r + t), σ.g_add] <;>
      (field_simp; ring)

/-- The three curves. -/
def curves (c : Fin 3) (_ : Fin 1) : Circle → FlatTorus 2 :=
  circleDescent fun t => FlatTorus.proj (path σ r c t)

theorem curves_exp (c : Fin 3) (i : Fin 1) (t : ℝ) :
    curves σ r c i (Circle.exp t) = FlatTorus.proj (path σ r c t) :=
  circleDescent_exp (periodic_proj_path σ r c) t

theorem contMDiff_proj_path (c : Fin 3) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun t => FlatTorus.proj (path σ r c t) :=
  (FlatTorus.contMDiff_proj ∞).comp (contDiff_path σ r c).contMDiff

theorem mfderiv_proj_path (c : Fin 3) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun t => FlatTorus.proj (path σ r c t)) t (1 : ℝ) = vel σ r c t := by
  have hm : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t => FlatTorus.proj (path σ r c t)) t
      ((mfderiv (𝓡 2) (𝓡 2) (FlatTorus.proj (d := 2)) (path σ r c t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (vel σ r c t))) :=
    (((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero).hasMFDerivAt).comp t
      (hasDerivAt_path σ r c t).hasFDerivAt.hasMFDerivAt
  rw [hm.mfderiv, FlatTorus.mfderiv_proj]
  exact one_smul ℝ _

/-- The velocity of a curve, read along the angle. -/
theorem mfderiv_curves (c : Fin 3) (i : Fin 1) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => curves σ r c i (Circle.exp θ)) t (1 : ℝ) = vel σ r c t := by
  rw [show (fun θ : ℝ => curves σ r c i (Circle.exp θ)) = fun t => FlatTorus.proj (path σ r c t)
    from funext (curves_exp σ r c i)]
  exact mfderiv_proj_path σ r c t

/-- The coordinates of the torus as two points of the circle. -/
def coord (q : FlatTorus 2) : Circle × Circle :=
  (AddCircle.toCircle (T := (1 : ℝ)) (q 0), AddCircle.toCircle (T := (1 : ℝ)) (q 1))

theorem coord_proj (x : EuclideanSpace ℝ (Fin 2)) :
    coord (FlatTorus.proj x) = (Circle.exp (2 * π * x 0), Circle.exp (2 * π * x 1)) := by
  change (AddCircle.toCircle (T := (1 : ℝ)) ((x 0 : ℝ) : AddCircle (1 : ℝ)),
    AddCircle.toCircle (T := (1 : ℝ)) ((x 1 : ℝ) : AddCircle (1 : ℝ))) = _
  simp [AddCircle.toCircle_apply_mk]

theorem continuous_coord : Continuous coord :=
  (AddCircle.continuous_toCircle.comp (continuous_apply (0 : Fin 2) : Continuous
    fun q : UnitAddTorus (Fin 2) => q 0)).prodMk
    (AddCircle.continuous_toCircle.comp (continuous_apply (1 : Fin 2) : Continuous
      fun q : UnitAddTorus (Fin 2) => q 1))

theorem coord_bijective : Function.Bijective coord := by
  constructor
  · intro q q' h
    simp only [coord, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact AddCircle.injective_toCircle one_ne_zero h.1
    · exact AddCircle.injective_toCircle one_ne_zero h.2
  · rintro ⟨u, u'⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u'
    refine ⟨FlatTorus.proj !₂[s / (2 * π), t / (2 * π)], ?_⟩
    rw [coord_proj]
    have hpi := Real.pi_ne_zero
    refine Prod.ext ?_ ?_ <;> simp <;> congr 1 <;> field_simp

/-- The shear on pairs of points of the circle. -/
def shearMap (p : Circle × Circle) : Circle × Circle :=
  (p.1 * circleDescent (fun t => Circle.exp (σ.f t)) p.2,
    circleDescent (fun t => Circle.exp (σ.g t)) p.2)

theorem periodic_exp_f : Function.Periodic (fun t => Circle.exp (σ.f t)) (2 * π) := fun t => by
  simp [σ.periodic_f t]

theorem periodic_exp_g : Function.Periodic (fun t => Circle.exp (σ.g t)) (2 * π) := fun t => by
  simp [σ.g_add, Circle.exp_add]

theorem continuous_circleDescent {γ : ℝ → Circle} (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * π)) : Continuous (circleDescent γ) :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 (by
    rw [show circleDescent γ ∘ Circle.exp = γ from funext (circleDescent_exp hp)]
    exact hc)

theorem continuous_shearMap : Continuous (shearMap σ) := by
  refine (continuous_fst.mul ((continuous_circleDescent ?_ (periodic_exp_f σ)).comp
    continuous_snd)).prodMk ((continuous_circleDescent ?_ (periodic_exp_g σ)).comp continuous_snd)
  · exact Circle.exp.continuous.comp σ.contDiff_f.continuous
  · exact Circle.exp.continuous.comp σ.contDiff_g.continuous

theorem shearMap_bijective : Function.Bijective (shearMap σ) := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective v
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v'
    simp only [shearMap, circleDescent_exp (periodic_exp_g σ),
      circleDescent_exp (periodic_exp_f σ), Prod.mk.injEq] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.2
    have hab : a = b + m * (2 * π) := σ.strictMono_g.injective (by rw [σ.g_add_int]; linarith)
    have hexp : Circle.exp a = Circle.exp b := Circle.exp_eq_exp.2 ⟨m, hab⟩
    have hf : σ.f a = σ.f b := by rw [hab]; exact σ.periodic_f.int_mul m b
    rw [hf] at h
    exact Prod.ext (mul_right_cancel h.1) hexp
  · rintro ⟨u, v⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    have hp := Real.two_pi_pos
    let n : ℤ := ⌊(y - σ.g 0) / (2 * π)⌋
    have h1 : σ.g (0 + n * (2 * π)) ≤ y := by
      rw [σ.g_add_int]
      have := Int.floor_le ((y - σ.g 0) / (2 * π))
      rw [le_div_iff₀ hp] at this
      linarith
    have h2 : y ≤ σ.g (0 + ((n + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [σ.g_add_int]
      have := Int.lt_floor_add_one ((y - σ.g 0) / (2 * π))
      rw [div_lt_iff₀ hp] at this
      push_cast
      linarith
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by push_cast; linarith)
      σ.contDiff_g.continuous.continuousOn (⟨h1, h2⟩ : y ∈ Icc _ _)
    refine ⟨(u / Circle.exp (σ.f a), Circle.exp a), ?_⟩
    simp [shearMap, circleDescent_exp (periodic_exp_g σ),
      circleDescent_exp (periodic_exp_f σ), ha]

/-- The two angles of a point before the shear, as points of the circle. -/
def unsheared : FlatTorus 2 → Circle × Circle :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (shearMap_bijective σ))
    (continuous_shearMap σ)).symm ∘ coord

theorem continuous_unsheared : Continuous (unsheared σ) :=
  (Homeomorph.continuous _).comp continuous_coord

theorem unsheared_bijective : Function.Bijective (unsheared σ) :=
  (Homeomorph.bijective _).comp coord_bijective

theorem unsheared_curves_exp (c : Fin 3) (i : Fin 1) (t : ℝ) :
    unsheared σ (curves σ r c i (Circle.exp t)) =
      (Circle.exp (angles r c t).1, Circle.exp (angles r c t).2) := by
  have hpi := Real.pi_ne_zero
  rw [unsheared, Function.comp_apply, Homeomorph.symm_apply_eq, curves_exp, coord_proj]
  change _ = shearMap σ (Circle.exp (angles r c t).1, Circle.exp (angles r c t).2)
  simp [shearMap, path, circleDescent_exp (periodic_exp_g σ),
    circleDescent_exp (periodic_exp_f σ), ← mul_assoc, mul_inv_cancel₀, hpi, Circle.exp_add]

/-- The three curves in the angles before the shear. -/
theorem unsheared_curves (i : Fin 1) (u : Circle) :
    unsheared σ (curves σ r 0 i u) = (u, 1) ∧ unsheared σ (curves σ r 1 i u) = (1, u) ∧
      unsheared σ (curves σ r 2 i u) = (u, Circle.exp r * u) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  simp only [unsheared_curves_exp]
  simp [angles, Circle.exp_add]

/-- The point `(u, u') / √2` of the Clifford torus. -/
def clifford (p : Circle × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold3.cliffordLower p.2 p.1

theorem coe_clifford (p : Circle × Circle) : (clifford p : EuclideanSpace ℝ (Fin 4)) =
    !₂[(p.1 : ℂ).re / √2, (p.1 : ℂ).im / √2, (p.2 : ℂ).re / √2, (p.2 : ℂ).im / √2] :=
  Manifold3.coe_cliffordLower p.2 p.1

theorem range_clifford {f : FlatTorus 2 → Circle × Circle} (hf : Function.Surjective f) :
    range (clifford ∘ f) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    have e : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      linear_combination this
    simp [coe_clifford, div_pow, ← add_div, e]
  · rintro ⟨h₁, h₂⟩
    simp only [mem_ofPred_eq] at h₁ h₂
    have hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
        ((x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1 := by
      have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.1 x.2)
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
        one_pow] at this
      linarith
    have h := le_antisymm h₁ h₂
    let u : Circle := ⟨⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 0,
      √2 * (x : EuclideanSpace ℝ (Fin 4)) 1⟩, mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        linear_combination (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 * hs +
          (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 * hs + hx + h)⟩
    let u' : Circle := ⟨⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 2,
      √2 * (x : EuclideanSpace ℝ (Fin 4)) 3⟩, mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        linear_combination (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 * hs +
          (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 * hs + hx - h)⟩
    obtain ⟨q, hq⟩ := hf (u, u')
    refine ⟨q, Subtype.ext ?_⟩
    simp only [Function.comp_apply, hq, coe_clifford]
    ext i
    fin_cases i <;> simp [u, u', h2]

theorem isEmbedding_clifford {f : FlatTorus 2 → Circle × Circle} (hf : Continuous f)
    (hi : Function.Injective f) : Topology.IsEmbedding (clifford ∘ f) := by
  refine (Continuous.isClosedEmbedding ?_ fun q q' h => hi ?_).isEmbedding
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have hh := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => fun i =>
      (y : EuclideanSpace ℝ (Fin 4)) i) h
    simp only [Function.comp_apply, coe_clifford] at hh
    refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Circle.ext (Complex.ext ?_ ?_))
    · exact (div_left_inj' h2).1 (congrFun hh 0)
    · exact (div_left_inj' h2).1 (congrFun hh 1)
    · exact (div_left_inj' h2).1 (congrFun hh 2)
    · exact (div_left_inj' h2).1 (congrFun hh 3)

/-- Two curves that are a first and a second coordinate circle in some coordinates form a
Heegaard diagram of the 3-sphere. -/
theorem exists_heegaard_of_coord {f : FlatTorus 2 → Circle × Circle} (hf : Continuous f)
    (hb : Function.Bijective f) (c : Fin 3) (a b : Circle)
    (ha : ∀ i u, f (curves σ r c i u) = (u, a))
    (hb' : ∀ i u, f (curves σ r (c + 1) i u) = (b, u)) :
    ∃ (j : FlatTorus 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => j ∘ curves σ r c i)
          fun i => j ∘ curves σ r (c + 1) i :=
  ⟨clifford ∘ f, _, _, isEmbedding_clifford hf hb.1, range_clifford hb.2,
    Manifold3.isHeegaardDiagram_clifford_sphere a b
      (fun i u => by simp [coe_clifford, ha]) fun i u => by simp [coe_clifford, hb']⟩

/-- Each two consecutive curves form a Heegaard diagram of genus one of the 3-sphere. -/
theorem exists_heegaard (c : Fin 3) :
    ∃ (j : FlatTorus 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => j ∘ curves σ r c i)
          fun i => j ∘ curves σ r (c + 1) i := by
  have hu := continuous_unsheared σ
  have hb := unsheared_bijective σ
  have h := unsheared_curves σ r
  fin_cases c
  · exact exists_heegaard_of_coord σ r hu hb 0 1 1 (fun i u => (h i u).1) fun i u => (h i u).2.1
  · refine exists_heegaard_of_coord σ r
      (f := fun q => ((unsheared σ q).2 / (unsheared σ q).1, (unsheared σ q).1))
      ((hu.snd.div' hu.fst).prodMk hu.fst)
      (Function.Bijective.comp (g := fun p : Circle × Circle => (p.2 / p.1, p.1))
        ⟨fun p p' e => ?_, fun p => ⟨(p.2, p.1 * p.2), by simp⟩⟩ hb) 1 1
      (Circle.exp r) (fun i u => ?_) fun i u => ?_
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e2] at e1
      exact Prod.ext e2 (div_left_injective e1)
    · simp [(h i u).2.1]
    · simp [(h i u).2.2]
  · refine exists_heegaard_of_coord σ r
      (f := fun q => ((Circle.exp r)⁻¹ * (unsheared σ q).2, (unsheared σ q).1 / (unsheared σ q).2))
      ((continuous_const.mul hu.snd).prodMk (hu.fst.div' hu.snd))
      (Function.Bijective.comp
        (g := fun p : Circle × Circle => ((Circle.exp r)⁻¹ * p.2, p.1 / p.2))
        ⟨fun p p' e => ?_, fun p => ⟨(p.2 * (Circle.exp r * p.1), Circle.exp r * p.1),
          by simp⟩⟩ hb) 2 (Circle.exp r)⁻¹ (Circle.exp r)⁻¹ (fun i u => ?_) fun i u => ?_
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have e3 := mul_left_cancel e1
      rw [e3] at e2
      exact Prod.ext (div_left_injective e2) e3
    · simp [(h i u).2.2, div_mul_cancel_right]
    · simp [show (2 : Fin 3) + 1 = 0 from rfl, (h i u).1]

/-- The common points of the curves. -/
theorem curves_eq_iff (i j : Fin 1) (u v : Circle) :
    (curves σ r 0 i u = curves σ r 1 j v ↔ u = 1 ∧ v = 1) ∧
      (curves σ r 1 i u = curves σ r 2 j v ↔ u = Circle.exp r ∧ v = 1) ∧
      (curves σ r 2 i u = curves σ r 0 j v ↔
        u = (Circle.exp r)⁻¹ ∧ v = (Circle.exp r)⁻¹) := by
  obtain ⟨a0, a1, a2⟩ := unsheared_curves σ r i u
  obtain ⟨b0, b1, b2⟩ := unsheared_curves σ r j v
  simp only [← (unsheared_bijective σ).1.eq_iff, a0, a1, a2, b0, b1, b2, Prod.mk.injEq]
  refine ⟨⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩,
    ⟨fun h => ⟨by rw [h.2, ← h.1, mul_one], h.1.symm⟩,
      fun h => ⟨h.2.symm, by rw [h.1, h.2, mul_one]⟩⟩,
    ⟨fun h => ?_, fun h => ⟨h.1.trans h.2.symm, by rw [h.1, mul_inv_cancel]⟩⟩⟩
  have h2 : u = (Circle.exp r)⁻¹ := eq_inv_of_mul_eq_one_right h.2
  exact ⟨h2, h.1.symm.trans h2⟩

/-- Unless all three geodesics pass through one point, no point is on all three curves. -/
theorem disjoint_curves (hr : Circle.exp r ≠ 1) (i j l : Fin 1) :
    Disjoint (range (curves σ r 0 i) ∩ range (curves σ r 1 j)) (range (curves σ r 2 l)) := by
  rw [disjoint_left]
  rintro q ⟨⟨u, rfl⟩, v, hv⟩ ⟨w, hw⟩
  have h1 := ((curves_eq_iff σ r i j u v).1.1 hv.symm).1
  have h2 := ((curves_eq_iff σ r l i w u).2.2.1 hw).2
  exact hr (inv_eq_one.1 (h2.symm.trans h1))

/-- A curve that never stops is a smoothly embedded circle. -/
theorem isSmoothEmbedding_curves (c : Fin 3) (i : Fin 1) (h : ∀ t, vel σ r c t ≠ 0) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (curves σ r c i) := by
  refine isSmoothEmbedding_circleDescent (by simp) (contMDiff_proj_path σ r c)
    (periodic_proj_path σ r c) (fun t h0 => h t ?_) fun s t hst => ?_
  · exact (mfderiv_proj_path σ r c t).symm.trans
      (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A (1 : ℝ)) h0)
  · have h' : unsheared σ (curves σ r c i (Circle.exp s)) =
        unsheared σ (curves σ r c i (Circle.exp t)) := by rw [curves_exp, curves_exp, hst]
    simp only [unsheared_curves_exp, Prod.mk.injEq] at h'
    have he : Circle.exp s = Circle.exp t := by
      fin_cases c
      · simpa [angles] using h'.1
      · simpa [angles] using h'.2
      · simpa [angles] using h'.1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    exact ⟨m, by linarith⟩

theorem eq_of_exp_eq {s t : ℝ} (hs : s ∈ Ico 0 (2 * π)) (ht : t ∈ Ico 0 (2 * π))
    (h : Circle.exp s = Circle.exp t) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have h1 : (m : ℝ) < 1 := by
    by_contra hc
    nlinarith [hs.2, ht.1, Real.pi_pos, not_lt.1 hc]
  have h2 : (-1 : ℝ) < m := by
    by_contra hc
    nlinarith [hs.1, ht.2, Real.pi_pos, not_lt.1 hc]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  rw [show m = 0 by omega] at hm
  simpa using hm

theorem exp_eq_one_of_mem {s : ℝ} (hs : s ∈ Ico 0 (2 * π)) (h : Circle.exp s = 1) : s = 0 :=
  eq_of_exp_eq hs ⟨le_rfl, Real.two_pi_pos⟩ (h.trans Circle.exp_zero.symm)

theorem exp_pi_inv : (Circle.exp π)⁻¹ = Circle.exp π :=
  inv_eq_of_mul_eq_one_right (by rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi])

/-- The common points of the geodesics through `0`, `0` and `(0, π)`, in the angles of
`[0, 2π)`. -/
theorem angle_eq_of_curves_eq {i j : Fin 1} {s t : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (ht : t ∈ Ico 0 (2 * π)) :
    (curves σ π 0 i (Circle.exp s) = curves σ π 1 j (Circle.exp t) ↔ s = 0 ∧ t = 0) ∧
      (curves σ π 1 i (Circle.exp s) = curves σ π 2 j (Circle.exp t) ↔ s = π ∧ t = 0) ∧
      (curves σ π 2 i (Circle.exp s) = curves σ π 0 j (Circle.exp t) ↔ s = π ∧ t = π) := by
  have h0 : ∀ {x : ℝ}, x ∈ Ico 0 (2 * π) → (Circle.exp x = 1 ↔ x = 0) := fun hx =>
    ⟨exp_eq_one_of_mem hx, fun h => by rw [h, Circle.exp_zero]⟩
  have hπ : ∀ {x : ℝ}, x ∈ Ico 0 (2 * π) → (Circle.exp x = Circle.exp π ↔ x = π) := fun hx =>
    ⟨eq_of_exp_eq hx ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, fun h => by rw [h]⟩
  obtain ⟨e1, e2, e3⟩ := curves_eq_iff σ π i j (Circle.exp s) (Circle.exp t)
  rw [e1, e2, e3, exp_pi_inv, h0 hs, h0 ht, hπ hs, hπ ht]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Two vectors with positive determinant are a positive frame of the torus. -/
theorem det_pos {q : FlatTorus 2}
    {e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2))}
    (he : e.orientation = (FlatTorus.orientation 2).toFun q) {x : ℝ}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : 0 < x * (v 0 * w 1 - v 1 * w 0)) :
    0 < x * e.det fun i => ![v, w] (finCongr finrank_euclideanSpace_fin i) := by
  let e₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  have hor' : e.orientation = e₀.orientation := by
    rw [Basis.orientation_reindex]
    exact he
  have h₀ : e₀.det (fun k => ![v, w] (finCongr finrank_euclideanSpace_fin k)) =
      v 0 * w 1 - v 1 * w 0 := by
    rw [Basis.det_reindex]
    change (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![v, w] = _
    simp only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e.det.eq_smul_basis_det e₀]
  change 0 < x * (e.det e₀ * e₀.det fun k => ![v, w] (finCongr finrank_euclideanSpace_fin k))
  rw [h₀]
  have h1 : 0 < e.det e₀ := (e.orientation_eq_iff_det_pos e₀).1 hor'
  calc (0 : ℝ) < e.det e₀ * (x * (v 0 * w 1 - v 1 * w 0)) := mul_pos h1 h
    _ = _ := by ring

theorem linearIndependent_pair {v w : EuclideanSpace ℝ (Fin 2)}
    (h : v 0 * w 1 - v 1 * w 0 ≠ 0) : LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h0 : x * v 0 + y * w 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
  have h1 : x * v 1 + y * w 1 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
  exact ⟨(mul_eq_zero.1 (show x * (v 0 * w 1 - v 1 * w 0) = 0 by
      linear_combination w 1 * h0 - w 0 * h1)).resolve_right h,
    (mul_eq_zero.1 (show y * (v 0 * w 1 - v 1 * w 0) = 0 by
      linear_combination v 0 * h1 - v 1 * h0)).resolve_right h⟩

theorem vel_id (c : Fin 3) (t : ℝ) :
    vel Shear.id r c t = (2 * π)⁻¹ • !₂[(dir c).1, (dir c).2] := by
  simp [vel, Shear.id]

/-- The orientation of the torus has a basis. -/
theorem exists_basis (q : FlatTorus 2) :
    ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      e.orientation = (FlatTorus.orientation 2).toFun q :=
  ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm),
    Basis.orientation_reindex _ _⟩

/-- Where two of the geodesics through `0`, `0` and `(0, π)` cross, the sine of the second angle
vanishes. -/
theorem sin_eq_zero_of_eq {c c' : Fin 3} (hc : c ≠ c') {i j : Fin 1} {s t : ℝ}
    (h : curves σ π c i (Circle.exp s) = curves σ π c' j (Circle.exp t)) :
    Real.sin (angles π c s).2 = 0 ∧ Real.sin (angles π c' t).2 = 0 := by
  have h' := congrArg (unsheared σ) h
  simp only [unsheared_curves_exp, Prod.mk.injEq] at h'
  have h1 := congrArg (fun z : Circle => (z : ℂ).im) h'.1
  have h2 := congrArg (fun z : Circle => (z : ℂ).im) h'.2
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1 h2
  fin_cases c <;> fin_cases c' <;>
    first
    | exact absurd rfl hc
    | (simp [angles, Real.sin_add] at h1 h2 ⊢
       constructor <;> linarith)
    | (simp [angles, Real.sin_add] at h1 h2 ⊢
       linarith)

/-- The unit disc of the first two coordinates thickened by round discs is the unit ball, and its
frontier is the 3-sphere. -/
theorem frontier_ball :
    {q : EuclideanSpace ℝ (Fin 4) | q 2 ^ 2 + q 3 ^ 2 ≤ 1 - q 0 ^ 2 - q 1 ^ 2} =
        closedBall 0 1 ∧
      frontier (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = sphere 0 1 := by
  refine ⟨?_, frontier_closedBall _ one_ne_zero⟩
  ext q
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg q), EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four]
  constructor <;> intro h <;> linarith

/-- The datum of three curves that cross pairwise once, the first crossing positive and the
other two negative. -/
def code : Code 1 where
  numAB := 1
  numBC := 1
  numCA := 1
  curveA := fun _ => [Sum.inl 0, Sum.inr 0]
  curveB := fun _ => [Sum.inl 0, Sum.inr 0]
  curveC := fun _ => [Sum.inl 0, Sum.inr 0]
  signAB := fun _ => 1
  signBC := fun _ => -1
  signCA := fun _ => -1
  curveA_once := ⟨by simp, by rintro (x | x) <;> simp [Subsingleton.elim x 0]⟩
  curveB_once := ⟨by simp, by rintro (x | x) <;> simp [Subsingleton.elim x 0]⟩
  curveC_once := ⟨by simp, by rintro (x | x) <;> simp [Subsingleton.elim x 0]⟩

/-- The shear after which the first two curves touch at their common point. -/
def tangent : Shear where
  f := Real.sin
  g t := t - Real.sin t
  contDiff_f := Real.contDiff_sin
  contDiff_g := contDiff_id.sub Real.contDiff_sin
  periodic_f := Real.sin_periodic
  g_add t := by rw [Real.sin_add_two_pi]; ring
  strictMono_g s t h := by
    have h1 := Real.abs_sin_lt_abs (x := (t - s) / 2) (by linarith)
    rw [abs_of_pos (by linarith : (0 : ℝ) < (t - s) / 2)] at h1
    have h2 : Real.sin t - Real.sin s ≤ 2 * |Real.sin ((t - s) / 2)| := by
      rw [Real.sin_sub_sin]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    linarith

/-- The shear after which the second curve stops at the angle `π / 2`. -/
def stall : Shear where
  f _ := 0
  g t := t + Real.cos t
  contDiff_f := contDiff_const
  contDiff_g := contDiff_id.add Real.contDiff_cos
  periodic_f _ := rfl
  g_add t := by rw [Real.cos_add_two_pi]; ring
  strictMono_g s t h := by
    have h1 := Real.abs_sin_lt_abs (x := (t - s) / 2) (by linarith)
    rw [abs_of_pos (by linarith : (0 : ℝ) < (t - s) / 2)] at h1
    have h2 : Real.cos s - Real.cos t ≤ 2 * |Real.sin ((t - s) / 2)| := by
      rw [Real.cos_sub_cos, show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one _)) (abs_nonneg _)
    linarith

end Trisection.TorusCurves
