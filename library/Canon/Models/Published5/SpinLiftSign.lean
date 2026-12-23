import Canon.Lemmas.Checks.Cases.TautSphere.Rotation
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Manifold3.ColourCover.DeckHom
import Canon.Lemmas.Surface.SpinDoubleCover
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Lemmas.Surface.SpinTwist
import Canon.Models.Published5.SpinLiftFlow

/-!
# The sign of a covering transformation of a hyperbolic surface

Let `p : ℍ → S` be the universal covering of a hyperbolic surface with a spin structure.  A path of
matrices from `1` to a matrix `A` over a covering transformation moves a tangent vector of the upper
half-plane along a path whose image in the surface is a loop of tangent vectors.  The value of the
spin structure on this loop is the sign of `A`.

## Main definitions and results

* `HasSign`: the sign of a matrix; it is unique and multiplicative, and the sign of `-1` is `-1`.
* `hasSign_of_curve`: the matrix that follows the direction of a closed curve has as its sign the
  value of the spin structure on the curve.
* `signGroup`: the matrices of sign `1`.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle FundamentalGroup
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published5.SpinLiftModel

attribute [local instance] Complex.finrank_real_complex_fact

/-- The upper half-plane has a global chart. -/
local instance : HasGlobalChart ℂ ℍ where
  chartAt_eq _ _ := rfl
  chartAt_source _ := rfl

/-- The upper half-plane is a surface. -/
local instance : IsManifold 𝓘(ℝ, ℂ) 1 ℍ := isOpenEmbedding_coe.isManifold_singleton

/-- The action of `SL(2, ℝ)` on the tangent vectors of the upper half-plane. -/
def act (g : SL(2, ℝ)) (w : ℍ × ℂ) : ℍ × ℂ :=
  (g • w.1, w.2 / ((g 1 0 : ℝ) * (w.1 : ℂ) + (g 1 1 : ℝ)) ^ 2)

theorem act_one (w : ℍ × ℂ) : act 1 w = w := by
  simp [act]

theorem act_mul (g h : SL(2, ℝ)) (w : ℍ × ℂ) : act (g * h) w = act g (act h w) := by
  refine Prod.ext (mul_smul g h w.1) ?_
  show _ / _ ^ 2 = _ / _ ^ 2 / (_ * ((h • w.1 : ℍ) : ℂ) + _) ^ 2
  rw [Teichmuller.sl2_denom_mul, mul_pow, div_div, mul_comm]

theorem act_neg (g : SL(2, ℝ)) (w : ℍ × ℂ) : act (-g) w = act g w := by
  refine Prod.ext (Teichmuller.neg_smul_eq g w.1) ?_
  simp only [act, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  congr 1
  push_cast
  ring

theorem act_snd_ne_zero (g : SL(2, ℝ)) {w : ℍ × ℂ} (hw : w.2 ≠ 0) : (act g w).2 ≠ 0 :=
  div_ne_zero hw (pow_ne_zero 2 (Teichmuller.sl2_denom_ne_zero g w.1))

theorem continuous_act {X : Type*} [TopologicalSpace X] {f : X → SL(2, ℝ)} {g : X → ℍ × ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => act (f x) (g x) := by
  have hc (i j : Fin 2) : Continuous fun x => ((f x i j : ℝ) : ℂ) := by fun_prop
  refine (by fun_prop : Continuous fun x => f x • (g x).1).prodMk
    ((continuous_snd.comp hg).div ((((hc 1 0).mul (continuous_coe.comp
      (continuous_fst.comp hg))).add (hc 1 1)).pow 2) fun x => ?_)
  exact pow_ne_zero 2 (Teichmuller.sl2_denom_ne_zero (f x) (g x).1)

/-- The differential of a Möbius transformation. -/
theorem hasMFDerivAt_smul (A : SL(2, ℝ)) (z : ℍ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℍ => A • w) z
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (1 / ((A 1 0 : ℝ) * (z : ℂ) + (A 1 1 : ℝ)) ^ 2 : ℂ)).restrictScalars ℝ) := by
  refine ⟨(continuous_const_smul A).continuousAt, ?_⟩
  have h := (hasStrictDerivAt_smul (g := (A : GL (Fin 2) ℝ)) (by simp) z).hasDerivAt
  have e : ((A : GL (Fin 2) ℝ).val.det / denom (A : GL (Fin 2) ℝ) z ^ 2 : ℂ) =
      1 / ((A 1 0 : ℝ) * (z : ℂ) + (A 1 1 : ℝ)) ^ 2 := by
    simp [denom]
  rw [e] at h
  exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {p : ℍ → S}

/-- The nonzero tangent vectors of the upper half-plane. -/
abbrev Vec : Type := {w : ℍ × ℂ // w.2 ≠ 0}

/-- The action of `SL(2, ℝ)` on the nonzero tangent vectors. -/
def move (g : SL(2, ℝ)) (w : Vec) : Vec := ⟨act g w.1, act_snd_ne_zero g w.2⟩

theorem move_one (w : Vec) : move 1 w = w := Subtype.ext (act_one w.1)

theorem move_mul (g h : SL(2, ℝ)) (w : Vec) : move (g * h) w = move g (move h w) :=
  Subtype.ext (act_mul g h w.1)

theorem move_neg (g : SL(2, ℝ)) (w : Vec) : move (-g) w = move g w :=
  Subtype.ext (act_neg g w.1)

theorem continuous_move {X : Type*} [TopologicalSpace X] {f : X → SL(2, ℝ)} {g : X → Vec}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => move (f x) (g x) :=
  (continuous_act hf (continuous_subtype_val.comp hg)).subtype_mk _

section Push

variable [IsManifold I 1 S]

/-- The image of a tangent vector of the upper half-plane under the differential of a local
diffeomorphism. -/
def push (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (w : Vec) : PuncturedTangentBundle I S :=
  ⟨⟨p w.1.1, mfderiv 𝓘(ℝ, ℂ) I p w.1.1 w.1.2⟩, fun h => w.2 <|
    ((hp w.1.1).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h⟩

theorem continuous_push (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) : Continuous (push hp) :=
  ((hp.contMDiff.continuous_tangentMap (by simp)).comp
    (continuous_tangentBundle_mk.comp continuous_subtype_val)).subtype_mk _

omit [IsManifold I 1 S] in
/-- A covering transformation does not change the image of a tangent vector. -/
theorem push_move (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {A : SL(2, ℝ)}
    (hA : ∀ z, p (A • z) = p z) (w : Vec) : push hp (move A w) = push hp w := by
  have h := (hp.contMDiff.mdifferentiable (by simp) (A • w.1.1)).hasMFDerivAt.comp w.1.1
    (hasMFDerivAt_smul A w.1.1)
  have e : p ∘ (fun z : ℍ => A • z) = p := funext hA
  rw [e] at h
  have e' : (act A w.1).2 = w.1.2 * (1 / ((A 1 0 : ℝ) * (w.1.1 : ℂ) + (A 1 1 : ℝ)) ^ 2) := by
    rw [mul_one_div]
    rfl
  exact Subtype.ext (Bundle.TotalSpace.ext (hA _)
    (heq_of_eq ((congrArg (mfderiv 𝓘(ℝ, ℂ) I p (A • w.1.1) : ℂ → E) e').trans
      (congrArg (fun L : ℂ →L[ℝ] E => L w.1.2) h.mfderiv).symm)))

end Push

section Sign

variable [Fact (Module.finrank ℝ E = 2)] [IsManifold I 1 S] [ConnectedSpace S]
  (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (w : Vec)
  (ξ : Surface.SpinStructureB I S (push hp w))

/-- The matrix `A` has the sign `ε`: some path of matrices from `1` to `A` moves the tangent vector
`w` along a path whose image in the surface is a closed path with the value `ε`. -/
def HasSign (A : SL(2, ℝ)) (ε : ℤˣ) : Prop :=
  ∃ (c : Path 1 A) (F : Path (push hp w) (push hp w)), (∀ t, F t = push hp (move (c t) w)) ∧
    ξ.toMonoidHom (fromPath (Path.Homotopic.Quotient.mk F)) = ε

variable {hp w ξ} {A B : SL(2, ℝ)} {ε ε' : ℤˣ}

theorem exists_hasSign (hA : ∀ z, p (A • z) = p z) : ∃ ε, HasSign hp w ξ A ε := by
  have := Checks.TautSphere.pathConnectedSpace
  let c : Path (1 : SL(2, ℝ)) A := PathConnectedSpace.somePath 1 A
  have hc : Continuous fun t => push hp (move (c t) w) :=
    (continuous_push hp).comp (continuous_move c.continuous continuous_const)
  let F : Path (push hp w) (push hp w) := ⟨⟨_, hc⟩, by
    show push hp (move (c 0) w) = _
    rw [c.source, move_one], by
    show push hp (move (c 1) w) = _
    rw [c.target, push_move hp hA]⟩
  exact ⟨_, c, F, fun _ => rfl, rfl⟩

theorem HasSign.mul (hA : ∀ z, p (A • z) = p z) (h : HasSign hp w ξ A ε)
    (h' : HasSign hp w ξ B ε') : HasSign hp w ξ (A * B) (ε * ε') := by
  obtain ⟨c, F, hF, rfl⟩ := h
  obtain ⟨c', F', hF', rfl⟩ := h'
  refine ⟨c.trans ((c'.map (continuous_const_mul A)).cast (mul_one A).symm rfl), F.trans F',
    fun t => ?_, ?_⟩
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hF _
    · rw [hF', Path.cast_coe, Path.map_coe, Function.comp_apply, move_mul, push_move hp hA]
  · have h : fromPath (Path.Homotopic.Quotient.mk (F.trans F')) =
        fromPath (Path.Homotopic.Quotient.mk F') * fromPath (Path.Homotopic.Quotient.mk F) :=
      (Path.Homotopic.Quotient.mk_trans F F').trans mul_def.symm
    rw [h, map_mul, mul_comm]

theorem HasSign.inv (hA : ∀ z, p (A • z) = p z) (h : HasSign hp w ξ A ε) :
    HasSign hp w ξ A⁻¹ ε := by
  obtain ⟨c, F, hF, rfl⟩ := h
  refine ⟨(c.symm.map (continuous_const_mul A⁻¹)).cast (inv_mul_cancel A).symm (mul_one _).symm,
    F.symm, fun t => ?_, ?_⟩
  · have hA' : ∀ z, p (A⁻¹ • z) = p z := fun z => by rw [← hA (A⁻¹ • z), smul_inv_smul]
    show F (unitInterval.symm t) = push hp (move (A⁻¹ * c (unitInterval.symm t)) w)
    rw [hF, move_mul, push_move hp hA']
  · have h : fromPath (Path.Homotopic.Quotient.mk F.symm) =
        (fromPath (Path.Homotopic.Quotient.mk F))⁻¹ := rfl
    rw [h, map_inv, Int.units_inv_eq_self]

/-- The turns about the foot point of a tangent vector turn the vector twice as fast. -/
theorem move_turn (w : Vec) (θ : ℝ) : move (Checks.TautSphere.turn w.1.1 θ) w =
    ⟨(w.1.1, w.1.2 * Complex.exp (-(2 * θ) * Complex.I)),
      mul_ne_zero w.2 (Complex.exp_ne_zero _)⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Checks.TautSphere.turn_entries w.1.1 θ
  have hy : ((w.1.1.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast w.1.1.im_ne_zero
  have hz : (w.1.1 : ℂ) = w.1.1.re + w.1.1.im * Complex.I := (Complex.re_add_im _).symm
  have hd : ((Checks.TautSphere.turn w.1.1 θ 1 0 : ℝ) : ℂ) * (w.1.1 : ℂ) +
      (Checks.TautSphere.turn w.1.1 θ 1 1 : ℝ) = Complex.exp (θ * Complex.I) := by
    rw [h₂, h₃, Complex.exp_mul_I, hz]
    push_cast
    field_simp
    ring
  refine Subtype.ext (Prod.ext (UpperHalfPlane.ext ?_) ?_)
  · show ((Checks.TautSphere.turn w.1.1 θ • w.1.1 : ℍ) : ℂ) = w.1.1
    rw [Teichmuller.sl2_smul_coe, hd, div_eq_iff (Complex.exp_ne_zero _), h₀, h₁,
      Complex.exp_mul_I, hz]
    push_cast
    field_simp
    linear_combination (-(w.1.1.im : ℂ) ^ 2 * Complex.sin θ) * Complex.I_sq
  · show w.1.2 / (_ : ℂ) ^ 2 = _
    rw [hd, ← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    push_cast
    ring

/-- A full turn of the tangent vector about its foot point ends at the matrix `-1`, with the sign
`-1`. -/
theorem hasSign_neg_one : HasSign hp w ξ (-1) (-1) := by
  have hpi : Checks.TautSphere.turn w.1.1 Real.pi = -1 := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := Checks.TautSphere.turn_entries w.1.1 Real.pi
    refine Checks.TautSphere.ext_entries ?_ ?_ ?_ ?_ <;> simp [h₀, h₁, h₂, h₃]
  let c : Path (1 : SL(2, ℝ)) (-1) :=
    ⟨⟨fun t => Checks.TautSphere.turn w.1.1 (Real.pi * t),
      Checks.TautSphere.continuous_turn continuous_const (by fun_prop)⟩, by simp, by simp [hpi]⟩
  have hc : Continuous fun t => push hp (move (c t) w) :=
    (continuous_push hp).comp (continuous_move c.continuous continuous_const)
  let F : Path (push hp w) (push hp w) := ⟨⟨_, hc⟩, by
    show push hp (move (c 0) w) = _
    rw [c.source, move_one], by
    show push hp (move (c 1) w) = _
    rw [c.target, move_neg, move_one]⟩
  refine ⟨c, F, fun _ => rfl, ?_⟩
  let L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I p w.1.1
  have hL : ∀ v, L v = 0 → v = 0 := fun v h =>
    ((hp w.1.1).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h
  have hli : LinearIndependent ℝ ![(push hp w).1.2, L (-(Complex.I * w.1.2))] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 : L (a • w.1.2 + b • -(Complex.I * w.1.2)) = 0 := by
      rw [map_add, map_smul, map_smul]
      exact hab
    have h2 := LinearIndependent.pair_iff.1 (Surface.linearIndependent_mul_I w.2) a (-b)
      (by rw [_root_.neg_smul, ← smul_neg, hL _ h1])
    exact ⟨h2.1, neg_eq_zero.1 h2.2⟩
  refine ξ.map_fibreCircle (push hp w) _ hli _ (representsLoop_fromPath F _ fun t => ?_)
  show _ = push hp (move (Checks.TautSphere.turn w.1.1 (Real.pi * t)) w)
  rw [move_turn]
  refine Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show (Circle.exp (2 * Real.pi * t) : ℂ).re • L w.1.2 +
    (Circle.exp (2 * Real.pi * t) : ℂ).im • L (-(Complex.I * w.1.2)) = L _
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  show _ = w.1.2 * Complex.exp (-(2 * ((Real.pi * t : ℝ) : ℂ)) * Complex.I)
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.real_smul, Complex.real_smul, Complex.ofReal_cos,
    Complex.ofReal_sin, show (2 * ((Real.pi * t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) by
      push_cast; ring]
  ring

omit [ConnectedSpace S] [Fact (Module.finrank ℝ E = 2)] in
/-- Homotopic paths stay homotopic when their end points are named in another way. -/
theorem homotopic_of_apply_eq {X : Type*} [TopologicalSpace X] {a b a' b' : X} {f g : Path a b}
    (h : f.Homotopic g) {f' g' : Path a' b'} (hf : ∀ t, f' t = f t) (hg : ∀ t, g' t = g t) :
    f'.Homotopic g' := by
  obtain rfl : a' = a := by simpa using hf 0
  obtain rfl : b' = b := by simpa using hf 1
  rwa [show f' = f from Path.ext (funext hf), show g' = g from Path.ext (funext hg)]

/-- A closed path of matrices has the sign `1`: it is homotopic to a path of rotations that moves
the tangent vector twice around one closed path. -/
theorem HasSign.eq_one (h : HasSign hp w ξ 1 ε) : ε = 1 := by
  obtain ⟨c, F, hF, rfl⟩ := h
  obtain ⟨n, hK⟩ := Checks.TautSphere.exists_homotopic_turnLoop c
  set r : ℝ → SL(2, ℝ) := fun t => Checks.TautSphere.turn UpperHalfPlane.I t with hr
  have hn : r (Real.pi * n) = 1 ∨ r (Real.pi * n) = -1 := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := Checks.TautSphere.turn_entries UpperHalfPlane.I (Real.pi * n)
    have hs : Real.sin (Real.pi * n) = 0 := by rw [mul_comm, Real.sin_int_mul_pi]
    rcases Int.even_or_odd n with hn | hn
    · left
      have hc : Real.cos (Real.pi * n) = 1 := by
        rw [mul_comm, Real.cos_int_mul_pi, hn.neg_one_zpow]
      refine Checks.TautSphere.ext_entries ?_ ?_ ?_ ?_ <;> simp [hr, h₀, h₁, h₂, h₃, hs, hc]
    · right
      have hc : Real.cos (Real.pi * n) = -1 := by
        rw [mul_comm, Real.cos_int_mul_pi, hn.neg_one_zpow]
      refine Checks.TautSphere.ext_entries ?_ ?_ ?_ ?_ <;> simp [hr, h₀, h₁, h₂, h₃, hs, hc]
  have hmove : move (r (Real.pi * n)) w = w := by
    rcases hn with h | h <;> rw [h]
    · exact move_one w
    · rw [move_neg, move_one]
  have hG : Continuous fun t : unitInterval => push hp (move (r (Real.pi * n * t)) w) :=
    (continuous_push hp).comp (continuous_move (Checks.TautSphere.continuous_turn continuous_const
      (by fun_prop)) continuous_const)
  let G : Path (push hp w) (push hp w) := ⟨⟨_, hG⟩, by
    show push hp (move (r (Real.pi * n * (0 : ℝ))) w) = _
    rw [mul_zero, hr]
    simp [move_one], by
    show push hp (move (r (Real.pi * n * (1 : ℝ))) w) = _
    rw [mul_one, hmove]⟩
  have hf : Continuous fun g => push hp (move g w) :=
    (continuous_push hp).comp (continuous_move continuous_id continuous_const)
  have hFG : F.Homotopic (G.trans G) := by
    refine homotopic_of_apply_eq (hK.map ⟨_, hf⟩) hF fun t => ?_
    show _ = push hp (move (r (2 * Real.pi * n * t)) w)
    rw [Path.trans_apply]
    split_ifs with ht
    · show push hp (move (r (Real.pi * n * (2 * t))) w) = _
      rw [show Real.pi * n * (2 * (t : ℝ)) = 2 * Real.pi * n * t by ring]
    · show push hp (move (r (Real.pi * n * (2 * t - 1))) w) = _
      have e : r (2 * Real.pi * n * t) = r (Real.pi * n * (2 * t - 1)) * r (Real.pi * n) := by
        rw [hr, ← Checks.TautSphere.turn_add]
        ring_nf
      rw [e, move_mul, hmove]
  have h : fromPath (Path.Homotopic.Quotient.mk F) =
      fromPath (Path.Homotopic.Quotient.mk G) * fromPath (Path.Homotopic.Quotient.mk G) :=
    (congrArg fromPath (Quotient.sound hFG)).trans
      ((Path.Homotopic.Quotient.mk_trans G G).trans mul_def.symm)
  rw [h, map_mul, Int.units_mul_self]

/-- The nonzero tangent vectors of the upper half-plane form a path-connected space. -/
theorem pathConnectedSpace_vec : PathConnectedSpace Vec := by
  have h1 : PathConnectedSpace ({0}ᶜ : Set ℂ) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0)
  exact Function.Surjective.pathConnectedSpace
    (f := fun q : ℍ × ({0}ᶜ : Set ℂ) => (⟨(q.1, q.2.1), q.2.2⟩ : Vec))
    (fun w => ⟨(w.1.1, ⟨w.1.2, w.2⟩), rfl⟩) (by fun_prop)

/-- The tangent vectors along a curve of the upper half-plane, at the speed of the unit circle. -/
def along {κ : ℝ → ℍ} (hκ : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0) (t : ℝ) : Vec :=
  ⟨(κ t, (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) t),
    smul_ne_zero (inv_ne_zero (by positivity)) (hκ t)⟩

theorem continuous_along {κ : ℝ → ℍ} (hκ : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    (hsm : ContDiff ℝ 1 fun t => (κ t : ℂ)) : Continuous (along hκ) :=
  have h : Continuous fun t => (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) t :=
    (continuous_const_smul (2 * Real.pi)⁻¹).comp (hsm.continuous_deriv le_rfl)
  ((Teichmuller.continuous_of_coe κ hsm.continuous).prodMk h).subtype_mk _

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- The tangent lift of a closed curve of the surface, in terms of a lift of the curve. -/
theorem tangentLift_exp (γ : C(Circle, S))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {κ : ℝ → ℍ} (hκγ : ∀ t, p (κ t) = γ (Circle.exp (2 * Real.pi * t)))
    (hsm : ContDiff ℝ 1 fun t => (κ t : ℂ)) (hκ : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0) (t : ℝ) :
    tangentLift γ hγ hreg (Circle.exp (2 * Real.pi * t)) = push hp (along hκ t) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set r : ℝ := (2 * Real.pi)⁻¹ with hr
  set v : ℂ := deriv (fun s => (κ s : ℂ)) t with hv
  have hκc := Teichmuller.continuous_of_coe κ hsm.continuous
  have ht : t + r * 0 = t := by ring
  have h1 : HasDerivAt (fun s : ℝ => t + r * s) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add t
  have h2 : HasDerivAt (fun s : ℝ => (κ (t + r * s) : ℂ)) (r • v) 0 :=
    HasDerivAt.scomp_of_eq (0 : ℝ) ((hsm.differentiable (by simp)) t).hasDerivAt h1 ht.symm
  have h3 := (hp.contMDiff.mdifferentiable (by simp) (κ (t + r * 0))).hasMFDerivAt.comp (0 : ℝ)
    (hasMFDerivAt_curve h2 (by fun_prop))
  have e : p ∘ (fun s : ℝ => κ (t + r * s)) =
      fun s => γ (Circle.exp (2 * Real.pi * t) * Circle.exp s) := by
    funext s
    rw [Function.comp_apply, hκγ, ← Circle.exp_add, mul_add, hr, mul_inv_cancel_left₀ hpi]
  rw [e] at h3
  refine Subtype.ext (Bundle.TotalSpace.ext (hκγ t).symm (heq_of_eq ?_))
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h3.mfderiv).trans ?_
  refine Eq.trans ?_ (congrArg (fun x => (mfderiv 𝓘(ℝ, ℂ) I p (κ x) : ℂ → E) (r • v)) ht)
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) I p (κ (t + r * 0)) : ℂ → E) (one_smul ℝ (r • v))

/-- A matrix that moves a curve of the upper half-plane along itself moves its tangent vectors
in the same way. -/
theorem move_along {κ : ℝ → ℍ} (hreg : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    (hsm : ContDiff ℝ 1 fun t => (κ t : ℂ)) {M : SL(2, ℝ)} (hM : ∀ t, κ (t + 1) = M • κ t)
    (t : ℝ) : move M (along hreg t) = along hreg (t + 1) := by
  have h1 := Teichmuller.hasDerivAt_sl2_smul M κ _ t
    ((hsm.differentiable (by simp)) t).hasDerivAt
  have h2 := deriv_comp_add_const (fun s => (κ s : ℂ)) 1 t
  simp_rw [hM] at h2
  refine Subtype.ext (Prod.ext (hM t).symm ?_)
  show (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) t / _ =
    (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) (t + 1)
  rw [← h2, h1.deriv, smul_div_assoc]
  rfl

/-- The matrix that follows the direction of a closed curve of the surface has, as its sign, the
value of the spin structure on the tangent vectors of the curve. -/
theorem hasSign_of_curve (γ : C(Circle, S))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {M : SL(2, ℝ)} (hM : ∀ z, p (M • z) = p z) {κ : ℝ → ℍ}
    (hκγ : ∀ t, p (κ t) = γ (Circle.exp (2 * Real.pi * t)))
    (hsm : ContDiff ℝ 1 fun t => (κ t : ℂ)) (hκ' : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    (hκM : ∀ t, κ (t + 1) = M • κ t) (hT : Teichmuller.IsTangentLift κ M)
    {x : FundamentalGroup (PuncturedTangentBundle I S) (push hp w)}
    (hx : RepresentsLoop x (tangentLift γ hγ hreg)) : HasSign hp w ξ M (ξ.toMonoidHom x) := by
  obtain ⟨g, hg, hg0, hg1, H⟩ := hT
  let c : Path (1 : SL(2, ℝ)) M := ⟨⟨fun t => g t, by fun_prop⟩, by simpa, by simpa⟩
  have := pathConnectedSpace_vec
  -- the closed path of a tangent vector that is moved by the matrices
  have hF (v : Vec) : ∃ F : Path (push hp v) (push hp v), ∀ t, F t = push hp (move (c t) v) :=
    ⟨⟨⟨fun t => push hp (move (c t) v),
      (continuous_push hp).comp (continuous_move c.continuous continuous_const)⟩, by
        show push hp (move (c 0) v) = _
        rw [c.source, move_one], by
        show push hp (move (c 1) v) = _
        rw [c.target, push_move hp hM]⟩, fun _ => rfl⟩
  obtain ⟨F, hFw⟩ := hF w
  obtain ⟨F', hFu⟩ := hF (along hκ' 0)
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap F
  obtain ⟨ℓ', hℓ'⟩ := exists_circleMap F'
  refine ⟨c, F, hFw, (representsLoop_fromPath F ℓ hℓ).map_eq _ (hx.of_homotopic ?_)⟩
  let b : Path w (along hκ' 0) := PathConnectedSpace.somePath _ _
  have h1 : ℓ.Homotopic ℓ' := by
    refine homotopic_of_square ⟨fun q => push hp (move (c q.2) (b q.1)),
      (continuous_push hp).comp (continuous_move (by fun_prop) (by fun_prop))⟩ (fun s => ?_)
      (fun t => ?_) fun t => ?_
    · show push hp (move (c 0) (b s)) = push hp (move (c 1) (b s))
      rw [c.source, c.target, move_one, push_move hp hM]
    · rw [hℓ, hFw]
      show _ = push hp (move (c t) (b 0))
      rw [b.source]
    · rw [hℓ', hFu]
      show _ = push hp (move (c t) (b 1))
      rw [b.target]
  refine (h1.trans ?_).symm
  -- the moved tangent vector and the tangent vector of the curve have the same direction
  have hμ (t : unitInterval) : c t • κ 0 = κ t ∧ ∃ μ : ℝ, 0 < μ ∧
      (move (c t) (along hκ' 0)).1.2 = μ • (along hκ' t).1.2 := by
    obtain ⟨h, μ, hμ, hd⟩ := H t t.2
    refine ⟨h, μ, hμ, ?_⟩
    have h1 := Teichmuller.hasDerivAt_sl2_smul (c t) κ _ 0
      ((hsm.differentiable (by simp)) 0).hasDerivAt
    rw [show (fun s => ((c t • κ s : ℍ) : ℂ)) = fun s => ((g t • κ s : ℍ) : ℂ) from rfl] at h1
    show (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) 0 / _ =
      μ • (2 * Real.pi)⁻¹ • deriv (fun s => (κ s : ℂ)) t
    rw [smul_comm, Complex.real_smul (x := μ), ← hd, h1.deriv, smul_div_assoc]
    rfl
  have hne (q : unitInterval × unitInterval) : (1 - (q.1 : ℝ)) •
      (move (c q.2) (along hκ' 0)).1.2 + (q.1 : ℝ) • (along hκ' q.2).1.2 ≠ 0 := by
    obtain ⟨-, μ, hμ, h⟩ := hμ q.2
    rw [h, smul_smul, ← add_smul]
    refine smul_ne_zero (ne_of_gt ?_) (along hκ' q.2).2
    rcases eq_or_lt_of_le q.1.2.2 with h | h
    · rw [h]
      norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hμ) q.1.2.1
  let W (q : unitInterval × unitInterval) : Vec := ⟨(κ q.2, _), hne q⟩
  have hW : Continuous W := by
    have h1 := continuous_snd.comp (continuous_subtype_val.comp
      (continuous_move c.continuous (continuous_const (y := along hκ' 0))))
    have h2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_along hκ' hsm))
    have hs : Continuous fun q : unitInterval × unitInterval => (q.1 : ℝ) := by fun_prop
    have ht : Continuous fun q : unitInterval × unitInterval => (q.2 : ℝ) := by fun_prop
    exact (((Teichmuller.continuous_of_coe κ hsm.continuous).comp ht).prodMk
      (((continuous_const.sub hs).smul (h1.comp continuous_snd)).add
        (hs.smul (h2.comp ht)))).subtype_mk _
  have hend (t : unitInterval) (h : move (c t) (along hκ' 0) = along hκ' t) (s : unitInterval) :
      W (s, t) = along hκ' t := by
    refine Subtype.ext (Prod.ext rfl ?_)
    show (1 - (s : ℝ)) • (move (c t) (along hκ' 0)).1.2 + (s : ℝ) • (along hκ' t).1.2 = _
    rw [h, ← add_smul, sub_add_cancel, one_smul]
  refine homotopic_of_square ⟨fun q => push hp (W q), (continuous_push hp).comp hW⟩ (fun s => ?_)
    (fun t => ?_) fun t => ?_
  · show push hp (W (s, 0)) = push hp (W (s, 1))
    have e := move_along hκ' hsm hκM 0
    rw [zero_add] at e
    rw [hend 0 (by rw [c.source, move_one]; rfl), hend 1 (by rw [c.target, e]; rfl)]
    show push hp (along hκ' 0) = push hp (along hκ' 1)
    rw [← e, push_move hp hM]
  · rw [hℓ', hFu]
    refine congrArg (push hp) (Subtype.ext (Prod.ext (hμ t).1 ?_))
    show _ = (1 - ((0 : unitInterval) : ℝ)) • (move (c t) (along hκ' 0)).1.2 +
      ((0 : unitInterval) : ℝ) • (along hκ' t).1.2
    simp
  · rw [tangentLift_exp γ hγ hreg hκγ hsm hκ']
    refine congrArg (push hp) (Subtype.ext (Prod.ext rfl ?_))
    show _ = (1 - ((1 : unitInterval) : ℝ)) • (move (c t) (along hκ' 0)).1.2 +
      ((1 : unitInterval) : ℝ) • (along hκ' t).1.2
    simp [along]

/-- The sign of a covering transformation does not depend on the path. -/
theorem HasSign.unique (hA : ∀ z, p (A • z) = p z) (h : HasSign hp w ξ A ε)
    (h' : HasSign hp w ξ A ε') : ε = ε' := by
  have h1 := h.mul hA (h'.inv hA)
  rw [mul_inv_cancel] at h1
  rw [← Int.units_inv_eq_self ε']
  exact eq_inv_of_mul_eq_one_left h1.eq_one

end Sign

section Group

variable [Fact (Module.finrank ℝ E = 2)] [IsManifold I 1 S] [ConnectedSpace S]

omit [Fact (Module.finrank ℝ E = 2)] [IsManifold I 1 S] [ConnectedSpace S] in
/-- Every nonzero tangent vector of the surface is the image of one at each point above its foot
point. -/
theorem exists_push_eq (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (v₀ : PuncturedTangentBundle I S)
    {z : ℍ} (hz : p z = v₀.1.1) : ∃ w : Vec, w.1.1 = z ∧ push hp w = v₀ := by
  obtain ⟨⟨x, v⟩, hv⟩ := v₀
  obtain rfl : p z = x := hz
  let L := (hp z).mfderivToContinuousLinearEquiv (by simp)
  refine ⟨⟨(z, L.symm v), fun h => hv ?_⟩, rfl,
    Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))⟩
  · exact L.symm.map_eq_zero_iff.1 h
  · exact L.apply_symm_apply v

omit [Fact (Module.finrank ℝ E = 2)] [IsManifold I 1 S] [ConnectedSpace S] in
theorem push_surjective (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (hs : Function.Surjective p) :
    Function.Surjective (push hp) := fun v₀ =>
  have ⟨_, hz⟩ := hs v₀.1.1
  have ⟨w, _, hw⟩ := exists_push_eq hp v₀ hz
  ⟨w, hw⟩

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- The nonzero tangent vectors of a hyperbolic surface form a path-connected space. -/
theorem pathConnectedSpace_tangent (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p)
    (hs : Function.Surjective p) : PathConnectedSpace (PuncturedTangentBundle I S) :=
  have := pathConnectedSpace_vec
  (push_surjective hp hs).pathConnectedSpace (continuous_push hp)

/-- The matrices over the covering transformations that have the sign `1`. -/
def signGroup (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (w : Vec)
    (ξ : Surface.SpinStructureB I S (push hp w)) : Subgroup SL(2, ℝ) where
  carrier := {A | (∀ z, p (A • z) = p z) ∧ HasSign hp w ξ A 1}
  mul_mem' := fun {A B} hA hB => ⟨fun z => by rw [mul_smul, hA.1, hB.1], by
    simpa using hA.2.mul hA.1 hB.2⟩
  one_mem' := ⟨fun z => by rw [one_smul], by
    obtain ⟨ε, hε⟩ := exists_hasSign (hp := hp) (w := w) (ξ := ξ) (A := 1) fun z => by
      rw [one_smul]
    rwa [hε.eq_one] at hε⟩
  inv_mem' := fun {A} hA => ⟨fun z => by rw [← hA.1 (A⁻¹ • z), smul_inv_smul], hA.2.inv hA.1⟩

/-- A twist of the spin structure by a class of the surface changes the sign of a matrix by the
value of the class on the image of a path that the matrix closes up. -/
theorem HasSign.twist {hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p} {w : Vec}
    {ξ : Surface.SpinStructureB I S (push hp w)} (α : FundamentalGroup S (proj (push hp w)) →* ℤˣ)
    {A : SL(2, ℝ)} {ε : ℤˣ} (h : HasSign hp w ξ A ε) (c : Path w.1.1 (A • w.1.1))
    (ℓ : Path (proj (push hp w)) (proj (push hp w))) (hℓ : ∀ t, p (c t) = ℓ t) :
    HasSign hp w (ξ.twist α) A (ε * α (fromPath (Path.Homotopic.Quotient.mk ℓ))) := by
  obtain ⟨C, F, hF, rfl⟩ := h
  refine ⟨C, F, hF, ?_⟩
  -- the two paths of the upper half-plane have the same end points
  let C' : Path w.1.1 (A • w.1.1) := ⟨⟨fun t => C t • w.1.1, by fun_prop⟩, by simp, by simp⟩
  have h : (F.map (proj : C(PuncturedTangentBundle I S, S)).continuous).Homotopic ℓ := by
    refine homotopic_of_apply_eq ((SimplyConnectedSpace.paths_homotopic C' c).map
      ⟨p, hp.contMDiff.continuous⟩) (fun t => ?_) fun t => (hℓ t).symm
    exact congrArg (proj : C(PuncturedTangentBundle I S, S)) (hF t)
  exact congrArg (fun y => _ * α (fromPath y)) (Quotient.sound h)

/-- The signs of the matrices of a group that lie over covering transformations. -/
def signHom (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (w : Vec)
    (ξ : Surface.SpinStructureB I S (push hp w)) {Γ : Subgroup SL(2, ℝ)}
    (hΓ : ∀ A ∈ Γ, ∀ z, p (A • z) = p z) : Γ →* ℤˣ :=
  MonoidHom.mk' (fun A => (exists_hasSign (hp := hp) (w := w) (ξ := ξ) (hΓ A.1 A.2)).choose)
    fun A B => (exists_hasSign (hΓ _ (A * B).2)).choose_spec.unique (hΓ _ (A * B).2)
      ((exists_hasSign (hΓ A.1 A.2)).choose_spec.mul (hΓ A.1 A.2)
        (exists_hasSign (hΓ B.1 B.2)).choose_spec)

theorem hasSign_signHom {hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p} {w : Vec}
    {ξ : Surface.SpinStructureB I S (push hp w)} {Γ : Subgroup SL(2, ℝ)}
    (hΓ : ∀ A ∈ Γ, ∀ z, p (A • z) = p z) (A : Γ) : HasSign hp w ξ A (signHom hp w ξ hΓ A) :=
  (exists_hasSign (hp := hp) (w := w) (ξ := ξ) (hΓ A.1 A.2)).choose_spec

end Group

/-- A circle of the hyperbolic plane: the matrix that follows its direction is `-1`, and a spin
structure has the value `-1` on its tangent vectors. -/
theorem exists_planeCurve : ∃ (γ : C(Circle, ℍ))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
    Teichmuller.IsHolonomyLift id id (fun t => γ (Circle.exp (2 * Real.pi * t))) (-1) ∧
      ∀ {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℍ} (ξ : Surface.SpinStructureB 𝓘(ℝ, ℂ) ℍ v₀) x,
        RepresentsLoop x (tangentLift γ hγ hreg) → ξ.toMonoidHom x = -1 := by
  have hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (id : ℍ → ℍ) :=
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  have hc := Teichmuller.HolonomyLiftSanity.isHolonomyLift_circle
  have hsm : ContDiff ℝ ∞ fun t => (Teichmuller.HolonomyLiftSanity.circle t : ℂ) :=
    Teichmuller.contDiff_rot_smul Real.pi _
  obtain ⟨γ, hγ, hreg, h⟩ := exists_closedCurve hp hsm
    Teichmuller.HolonomyLiftSanity.circle_regular Teichmuller.HolonomyLiftSanity.circle_add_one
  refine ⟨γ, hγ, hreg, by simp only [h]; exact hc, fun {v₀} ξ x hx => ?_⟩
  obtain ⟨w, rfl⟩ := push_surjective hp Function.surjective_id v₀
  have h1 : HasSign hp w ξ (-1) (ξ.toMonoidHom x) := hasSign_of_curve γ hγ hreg
    (fun z => Teichmuller.neg_one_smul_eq z) (fun t => (h t).symm) (hsm.of_le (by simp))
    Teichmuller.HolonomyLiftSanity.circle_regular (fun t => by
      rw [Teichmuller.neg_one_smul_eq, Teichmuller.HolonomyLiftSanity.circle_add_one])
    Teichmuller.HolonomyLiftSanity.isTangentLift_circle hx
  exact h1.unique (fun z => Teichmuller.neg_one_smul_eq z) hasSign_neg_one

end Published5.SpinLiftModel
