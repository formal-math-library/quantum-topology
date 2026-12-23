/-
The three-torus with its three angles, oriented by them, for the examples of excision.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The three-torus of three angles

The three-torus over Euclidean space, with the orientation for which the covering by three angles
is positive, an angle on the circle that is smooth off one point, and the chart of the torus at a
point of the circle on which the first two angles vanish.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Filter Module
open InstantonWeb

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The three-torus. -/
abbrev Torus : Type := Manifold.FlatTorus 3

/-- The point with three given angles. -/
def mk (a b u : Circle) : Torus := Manifold.FlatTorus.piCircle.symm ![a, b, u]

/-- The three angles of a point. -/
def angles (y : Torus) : Circle × Circle × Circle :=
  (Manifold.FlatTorus.piCircle y 0, Manifold.FlatTorus.piCircle y 1,
    Manifold.FlatTorus.piCircle y 2)

/-- The angles of the point with three given angles. -/
theorem angles_mk (a b u : Circle) : angles (mk a b u) = (a, b, u) := by
  simp [angles, mk]

/-- A point is the point with its three angles. -/
theorem mk_angles (y : Torus) : mk (angles y).1 (angles y).2.1 (angles y).2.2 = y := by
  refine (congrArg Manifold.FlatTorus.piCircle.symm ?_).trans
    (Manifold.FlatTorus.piCircle.symm_apply_apply y)
  funext k
  fin_cases k <;> rfl

/-- The point with three given angles is a smooth function of the triple of angles. -/
theorem contMDiff_mk_triple : ContMDiff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞
    fun q : Circle × Circle × Circle => mk q.1 q.2.1 q.2.2 :=
  Manifold.FlatTorus.piCircle.symm.contMDiff.comp
    (Manifold.contMDiff_pi (fun _ : Fin 3 => 𝓡 1)
      (f := fun q : Circle × Circle × Circle => ![q.1, q.2.1, q.2.2]) fun k => by
        fin_cases k
        exacts [contMDiff_fst, contMDiff_fst.comp contMDiff_snd, contMDiff_snd.comp contMDiff_snd])

/-- The point with three angles depends smoothly on them. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g h : M → Circle} {x : M} (hf : ContMDiffAt I (𝓡 1) ∞ f x)
    (hg : ContMDiffAt I (𝓡 1) ∞ g x) (hh : ContMDiffAt I (𝓡 1) ∞ h x) :
    ContMDiffAt I (𝓡 3) ∞ (fun z => mk (f z) (g z) (h z)) x :=
  contMDiff_mk_triple.contMDiffAt.comp x (hf.prodMk (hg.prodMk hh))

/-- The point with three angles depends continuously on them. -/
theorem continuous_mk : Continuous fun q : Circle × Circle × Circle => mk q.1 q.2.1 q.2.2 :=
  contMDiff_mk_triple.continuous

/-- The three angles are smooth. -/
theorem contMDiff_angles :
    ContMDiff (𝓡 3) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞ angles :=
  have h : ∀ k, ContMDiff (𝓡 3) (𝓡 1) ∞ fun y : Torus => Manifold.FlatTorus.piCircle y k :=
    fun k => (Manifold.contMDiff_pi_apply (M := fun _ : Fin 3 => Circle)
        (fun _ : Fin 3 => 𝓡 1) k).comp
      Manifold.FlatTorus.piCircle.contMDiff
  (h 0).prodMk ((h 1).prodMk (h 2))

/-- The first angle is smooth. -/
theorem contMDiff_angle_one : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (angles y).1 :=
  contMDiff_fst.comp contMDiff_angles

/-- The second angle is smooth. -/
theorem contMDiff_angle_two : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (angles y).2.1 :=
  (contMDiff_fst.comp contMDiff_snd).comp contMDiff_angles

/-- The third angle is smooth. -/
theorem contMDiff_angle_three : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (angles y).2.2 :=
  (contMDiff_snd.comp contMDiff_snd).comp contMDiff_angles

/-- The covering of the torus by three numbers. -/
def cover (x : Coord 3) : Torus := Manifold.FlatTorus.proj ((2 * Real.pi)⁻¹ • x)

/-- The covering sends three numbers to the three angles they give. -/
theorem cover_eq (x : Coord 3) :
    cover x = mk (Circle.exp (x 0)) (Circle.exp (x 1)) (Circle.exp (x 2)) := by
  refine (Manifold.FlatTorus.piCircle.symm_apply_apply (cover x)).symm.trans
    (congrArg Manifold.FlatTorus.piCircle.symm ?_)
  funext k
  rw [cover, Manifold.FlatTorus.piCircle_proj]
  fin_cases k <;> simp [Real.pi_ne_zero, ← mul_assoc]

/-- The covering is smooth. -/
theorem contMDiff_cover : ContMDiff (𝓡 3) (𝓡 3) ∞ cover :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp (contDiff_const_smul _).contMDiff

/-- The differential of the covering is invertible. -/
theorem bijective_mfderiv_cover (x : Coord 3) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) cover x) := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hs : HasFDerivAt (fun z : Coord 3 => (2 * Real.pi)⁻¹ • z)
      ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Coord 3)) x :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Coord 3)).hasFDerivAt
  have h := mfderiv_comp x
    ((Manifold.FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp) (x := (2 * Real.pi)⁻¹ • x))
    hs.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv, Manifold.FlatTorus.mfderiv_proj] at h
  show Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (Manifold.FlatTorus.proj ∘ _) x)
  rw [h]
  exact ⟨fun v w e => smul_right_injective (Coord 3) hc e,
    fun v => ⟨(2 * Real.pi) • v, by
      show (2 * Real.pi)⁻¹ • (2 * Real.pi) • v = v
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]⟩⟩

/-- The coordinate frame of space. -/
def stdFrame : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin).symm

/-- The members of the coordinate frame. -/
theorem stdFrame_apply (k : Fin (finrank ℝ (Coord 3))) :
    stdFrame k = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1 := by
  simp [stdFrame]

/-- The orientation of space of the coordinate frame. -/
def spaceOrientation : Manifold.Orientation (𝓡 3) (Coord 3) :=
  Manifold.Orientation.ofModel (𝓡 3) stdFrame.orientation

/-- A family of vectors that a linear isomorphism makes of a positive basis is positive. -/
theorem frameSign_of_map {o o' : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3)))}
    {b : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3)} (hb : b.orientation = o)
    (A : Coord 3 ≃ₗ[ℝ] Coord 3) (h : finrank ℝ (Coord 3) = finrank ℝ (Coord 3))
    (ho : _root_.Orientation.reindex ℝ (Coord 3) (finCongr h)
      (_root_.Orientation.map (Fin (finrank ℝ (Coord 3))) A o) = o')
    {v : Fin (finrank ℝ (Coord 3)) → Coord 3} (hv : ∀ k, v k = A (b k)) :
    Manifold.frameSign o' v = 1 := by
  have hv' : v = ⇑((b.map A).reindex (finCongr h)) := funext fun k => by
    rw [hv, Basis.reindex_apply, Basis.map_apply]
    rfl
  rw [hv']
  exact Manifold.frameSign_basis_of_eq
    (by rw [Basis.orientation_reindex, Basis.orientation_map, hb, ho])

open Classical in
/-- The orientation for which the three angles are positive. -/
def orientation : Manifold.Orientation (𝓡 3) Torus :=
  if spaceOrientation.PreservesAt (Manifold.FlatTorus.orientation 3) cover 0 then
    Manifold.FlatTorus.orientation 3
  else -Manifold.FlatTorus.orientation 3

/-- The covering by the three angles preserves the orientation everywhere. -/
theorem preservesAt_cover (x : Coord 3) :
    spaceOrientation.PreservesAt orientation cover x := by
  have h1 : ∀ z, ContMDiffAt (𝓡 3) (𝓡 3) 1 cover z :=
    fun z => (contMDiff_cover z).of_le (by simp)
  have hb := bijective_mfderiv_cover
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ (fun y _ => h1 y)
    (fun y _ => hb y) (mem_univ (0 : Coord 3)) ?_ (mem_univ x)
  unfold orientation
  split_ifs with h
  · exact h
  · exact (Manifold.Orientation.preservesAt_or_neg spaceOrientation
      (Manifold.FlatTorus.orientation 3) (hb 0)).resolve_left h

/-! ### An angle on the circle without one point -/

/-- The angle in `(0, 2π)` of a point of the circle other than `1`. -/
def turn (u : Circle) : ℝ := Real.pi + Complex.arg (-(u : ℂ))

/-- The angle `turn u` gives back `u`. -/
theorem exp_turn (u : Circle) : Circle.exp (turn u) = u := by
  refine Subtype.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [turn, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, h]
  simp [Complex.exp_pi_mul_I]

/-- Off `1` the angle lies strictly between `0` and a whole turn. -/
theorem turn_mem {u : Circle} (hu : u ≠ 1) : 0 < turn u ∧ turn u < 2 * Real.pi := by
  refine ⟨by unfold turn; linarith [Complex.neg_pi_lt_arg (-(u : ℂ))],
    lt_of_le_of_ne (by unfold turn; linarith [Complex.arg_le_pi (-(u : ℂ))]) fun h => hu ?_⟩
  rw [← exp_turn u, h, Circle.exp_two_pi]

/-- An angle strictly between `0` and a whole turn is recovered by `turn`. -/
theorem turn_exp {t : ℝ} (h : 0 < t) (h' : t < 2 * Real.pi) : turn (Circle.exp t) = t := by
  have e : -((Circle.exp t : Circle) : ℂ) = ((Circle.exp (t - Real.pi) : Circle) : ℂ) := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]
  rw [turn, e, Circle.arg_exp (by linarith) (by linarith)]
  ring

/-- The angle `turn` is smooth off `1`. -/
theorem contMDiffAt_turn {u : Circle} (hu : u ≠ 1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ turn u := by
  have hs : -(u : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, by simp⟩
    exact (turn_mem hu).2.ne (by rw [turn, h]; ring)
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Real.pi + (Complex.log (-z)).im) (u : ℂ) :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _
      (((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ).comp _ contDiffAt_id.neg))
  have h2 : turn = (fun z : ℂ => Real.pi + (Complex.log (-z)).im) ∘ Subtype.val :=
    funext fun z => by simp [turn, Complex.log_im, Function.comp_def]
  rw [h2]
  exact h1.contMDiffAt.comp u contMDiff_coe_sphere.contMDiffAt

/-! ### Charts along the circle where the first two angles vanish -/

/-- The two angles of a point and the third relative to `e`, none of them `-1`. -/
def chartDomain (e : Circle) : Set Torus :=
  {y | (angles y).1 ≠ Circle.exp Real.pi ∧ (angles y).2.1 ≠ Circle.exp Real.pi ∧
    (angles y).2.2 ≠ e}

/-- The domain of the chart is open. -/
theorem isOpen_chartDomain (e : Circle) : IsOpen (chartDomain e) :=
  (isOpen_ne_fun contMDiff_angle_one.continuous continuous_const).inter
    ((isOpen_ne_fun contMDiff_angle_two.continuous continuous_const).inter
      (isOpen_ne_fun contMDiff_angle_three.continuous continuous_const))

/-- The box of the chart. -/
def chartBox : Set (Coord 3) :=
  {x | x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo (-Real.pi) Real.pi ∧
    x 2 ∈ Ioo (-Real.pi) Real.pi}

/-- The box of the chart is open. -/
theorem isOpen_chartBox : IsOpen chartBox :=
  (isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))

/-- An angle strictly between minus and plus a half turn is not a half turn. -/
theorem exp_ne_pi {t : ℝ} (h : t ∈ Ioo (-Real.pi) Real.pi) :
    Circle.exp t ≠ Circle.exp Real.pi := fun e => by
  have h' := Circle.arg_exp h.1 h.2.le
  rw [e, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h'
  exact h.2.ne h'.symm

/-- The chart: the third angle after `e` first, then the first two. -/
def chart (e : Circle) : OpenPartialHomeomorph Torus (Coord 3) where
  toFun y := WithLp.toLp 2 ![turn ((angles y).2.2 * e⁻¹),
    Complex.arg ((angles y).1 : ℂ), Complex.arg ((angles y).2.1 : ℂ)]
  invFun x := mk (Circle.exp (x 1)) (Circle.exp (x 2)) (Circle.exp (x 0) * e)
  source := chartDomain e
  target := chartBox
  map_source' y := by
    rintro ⟨h1, h2, h3⟩
    have key : ∀ a : Circle, a ≠ Circle.exp Real.pi →
        Complex.arg (a : ℂ) ∈ Ioo (-Real.pi) Real.pi := fun a ha =>
      ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun h =>
        ha (by rw [← Circle.exp_arg a, h])⟩
    exact ⟨turn_mem (fun h => h3 (by simpa [mul_inv_eq_one] using h)), key _ h1, key _ h2⟩
  map_target' x := by
    rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [angles_mk]
    · exact exp_ne_pi h1
    · exact exp_ne_pi h2
    · intro h
      have : Circle.exp (x 0) = 1 := by simpa using h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 this
      have a : (0 : ℝ) < m := by nlinarith [h0.1, Real.two_pi_pos]
      have b : (m : ℝ) < 1 := by nlinarith [h0.2, Real.two_pi_pos]
      norm_cast at a b
      omega
  left_inv' y _ := by
    conv_rhs => rw [← mk_angles y]
    simp [exp_turn, Circle.exp_arg, mul_assoc]
  right_inv' x := by
    rintro ⟨h0, h1, h2⟩
    ext k
    fin_cases k
    · simp [angles_mk, turn_exp h0.1 h0.2]
    · simpa [angles_mk] using Circle.arg_exp h1.1 h1.2.le
    · simpa [angles_mk] using Circle.arg_exp h2.1 h2.2.le
  open_source := isOpen_chartDomain e
  open_target := isOpen_chartBox
  continuousOn_toFun := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have harg : ∀ a : Circle, a ≠ Circle.exp Real.pi →
        ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) a := fun a ha =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
        ⟨fun h => ha (by rw [← Circle.exp_arg a, h]), by simp⟩)).comp
        continuous_subtype_val.continuousAt
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun k => ?_)
    fin_cases k
    · exact ((contMDiffAt_turn fun h => hy.2.2
        (by simpa [mul_inv_eq_one] using h)).continuousAt).comp
        (contMDiff_angle_three.continuous.mul continuous_const).continuousAt
    · exact (harg _ hy.1).comp (f := fun z => (angles z).1)
        contMDiff_angle_one.continuous.continuousAt
    · exact (harg _ hy.2.1).comp (f := fun z => (angles z).2.1)
        contMDiff_angle_two.continuous.continuousAt
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    exact continuous_mk.comp (
        ((Circle.exp.continuous.comp (by fun_prop)).prodMk
          ((Circle.exp.continuous.comp (by fun_prop)).prodMk
            ((Circle.exp.continuous.comp (by fun_prop)).mul continuous_const))))

/-- The argument is smooth on the circle off `-1`. -/
theorem contMDiffAt_arg {a : Circle} (ha : a ≠ Circle.exp Real.pi) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => Complex.arg (z : ℂ)) a := by
  have hs : (a : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ha (by rw [← Circle.exp_arg a, h]), by simp⟩
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (a : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ)
  have h2 : (fun z : Circle => Complex.arg (z : ℂ)) =
      (fun z : ℂ => (Complex.log z).im) ∘ Subtype.val :=
    funext fun z => (Complex.log_im _).symm
  rw [h2]
  exact h1.contMDiffAt.comp a contMDiff_coe_sphere.contMDiffAt

/-- The chart is smooth. -/
theorem contMDiffOn_chart (e : Circle) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chart e) (chartDomain e) := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h0 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => turn ((angles z).2.2 * e⁻¹)) y :=
    (contMDiffAt_turn fun h => hy.2.2 (by simpa [mul_inv_eq_one] using h)).comp y
      (contMDiff_angle_three.mul contMDiff_const).contMDiffAt
  have h1 := (contMDiffAt_arg hy.1).comp y contMDiff_angle_one.contMDiffAt
  have h2 := (contMDiffAt_arg hy.2.1).comp y contMDiff_angle_two.contMDiffAt
  refine (PiLp.contDiff_toLp (p := 2)).contMDiff.contMDiffAt.comp y
    (contMDiffAt_pi_space.2 fun k => ?_)
  fin_cases k
  exacts [h0, h1, h2]

/-- The inverse chart is smooth. -/
theorem contMDiffOn_chart_symm (e : Circle) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chart e).symm chartBox := by
  intro x _
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hp : ∀ k : Fin 3, ContMDiffAt (𝓡 3) (𝓡 1) ∞ (fun z : Coord 3 => Circle.exp (z k)) x :=
    fun k => contMDiff_circleExp.contMDiffAt.comp x
      (contDiff_piLp_apply (p := 2) (i := k)).contMDiff.contMDiffAt
  exact contMDiff_mk (hp 1) (hp 2) ((hp 0).mul contMDiffAt_const)

end FarTopology.Excision.TorusModel

end
