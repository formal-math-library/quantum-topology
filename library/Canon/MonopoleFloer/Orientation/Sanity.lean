/-
Tests of the orientations of monopole Floer theory: the complex structure, the extended operator
at a reducible critical point of the flat torus, weighted paths and the sign of a trajectory.
-/
import Canon.MonopoleFloer.Orientation
import Canon.MonopoleFloer.Witnesses.FlatTorusHessian
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.Exchange
-- For `eventually_isFraming_endOperator_iff` and `mem_squarePaths_iff`.  The name of this module is a
-- guess from the names of the lemmas: if it is unknown, import the file that declares them instead.
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.SquarePaths
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.PathSign
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Trajectories
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportUnique
import Canon.Lemmas.Supplements.Monopole.EndFramings
import Canon.Lemmas.Supplements.Monopole.FramingSigns
import Canon.Lemmas.MonopoleFloer.GaugeSigns
import Canon.Lemmas.MonopoleFloer.Signs.Equations
import Canon.Lemmas.MonopoleFloer.Signs.Independence
import Canon.Lemmas.MonopoleFloer.Signs.Kernel
import Canon.Lemmas.MonopoleFloer.Tower.Numbers
import Canon.Lemmas.MonopoleFloer.Tower.SphereDatum
import Canon.Lemmas.MonopoleFloer.Tower.Trajectories
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.MonopoleFloer.Signs.SpareUnknowns
import Canon.Lemmas.Supplements.Monopole.OrientedEnds

/-!
# Tests of orientations

On the flat three-torus, at the reducible critical point of a constant spinor, the extended
operator is computed: it is `Λ` on the normal to the boundary, its gauge fixing is one on the
orbit and on functions and one-forms it is the quaternionic Dirac operator, so it commutes to
first order with the complex structure.  At radius `r` the gauge fixing is `r² + 1` on the orbit.
In general the operator takes the spinor of a point to its image under the Dirac operator and the
velocity of a trajectory to minus its derivative.  It is gauge equivariant, it lies over the extended
Hessian of the configuration space off the boundary and is injective at non-degenerate irreducible
critical points.  The complex structure squares to minus one and the deformed operator joins the
operator to a complex linear one.

For a tame perturbation with non-degenerate critical points every trajectory has exactly one sign
for given orientations of it and of its ends.  Other framings change it by their relative signs, a
gauge transformation keeps it, and reversing one of the three orientations reverses it.  The signs
do not depend on the multiple of the complex structure that the operators of the critical points
contain early on.  These operators give the same orientations on the smooth elements of the spaces
`exp (-ε t) L²`, and along a trajectory the weights do not matter.  An irreducible trajectory on the
torus, oriented by the direction of time, is an example.  A constant path has a sign only at a
critical point.  Nothing has one over the empty manifold, and on the torus a border by a path that
does not decay gives none.
-/

noncomputable section

namespace MonopoleFloer.OrientationSanity

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten
open SingularInstanton (Border TransportSign relSign relSign_self)

section Order

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The fewest unknowns of a framing of a linear map are the dimension of its cokernel. -/
theorem spareSign_eq_finrank (D : U →ₗ[ℝ] T) {b : Border U T} (hb : b.IsFraming D univ univ univ)
    (f : Border U T) :
    spareSign D univ univ univ b f =
      (-1) ^ ((b.m - Module.finrank ℝ (T ⧸ LinearMap.range D)) * (f.m + f.n)) := by
  have h0 {b' : Border U T} (hb' : b'.IsFraming D univ univ univ) :
      Function.Surjective ((LinearMap.range D).mkQ ∘ₗ Fintype.linearCombination ℝ b'.ψ) := by
    intro x
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨⟨u, p⟩, ⟨-, h⟩, -⟩ := hb'.2.2.2.2 f (mem_univ _) 0
    refine ⟨p, (Submodule.Quotient.eq _).2 ⟨-u, ?_⟩⟩
    rw [map_neg, neg_eq_iff_add_eq_zero, ← add_sub_assoc, sub_eq_zero]
    exact congrArg Prod.fst h
  suffices h1 : sInf {m | ∃ b' : Border U T, b'.m = m ∧ b'.IsFraming D univ univ univ} =
      Module.finrank ℝ (T ⧸ LinearMap.range D) by rw [spareSign, h1]
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨_, b, rfl, hb⟩ ?_)
  · have := Module.Finite.of_surjective _ (h0 hb)
    -- bases of the kernel and of the cokernel give a framing
    let Q : U →ₗ[ℝ] Fin b.n → ℝ := ⟨⟨b.Q, fun u v => hb.2.2.1 u (mem_univ _) v (mem_univ _)⟩,
      fun c u => hb.2.2.2.1 c u (mem_univ _)⟩
    have hQ : Function.Injective (Q ∘ₗ (LinearMap.ker D).subtype) :=
      (injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext <| congrArg Prod.fst <|
        (hb.2.2.2.2 0 (mem_univ _) 0).unique (y₁ := ((u : U), 0)) (y₂ := (0, 0))
          ⟨mem_univ _, Prod.ext (by simp [Border.extend])
            ((congrArg (_ + ·) (Matrix.mulVec_zero _)).trans ((add_zero _).trans hu))⟩
          ⟨mem_univ _, Prod.ext (by simp [Border.extend])
            ((congrArg (_ + ·) (Matrix.mulVec_zero _)).trans ((add_zero _).trans (map_zero Q)))⟩
    have := Module.Finite.of_injective _ hQ
    obtain ⟨Q', h2⟩ := LinearMap.exists_extend
      (Module.finBasis ℝ (LinearMap.ker D)).equivFun.toLinearMap
    let B := Module.finBasis ℝ (T ⧸ LinearMap.range D)
    refine ⟨⟨_, _, fun j => (B j).out, Q', 0⟩, rfl, fun _ => mem_univ _, fun _ => mem_univ _,
      fun u _ v _ => map_add Q' u v, fun c u _ => map_smul Q' c u, fun f _ y => ?_⟩
    have h3 (p : Fin (Module.finrank ℝ (T ⧸ LinearMap.range D)) → ℝ) :
        (LinearMap.range D).mkQ (∑ j, p j • (B j).out) = B.equivFun.symm p := by
      simp [B.equivFun_symm_apply]
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq (LinearMap.range D)).1
      ((h3 (B.equivFun ((LinearMap.range D).mkQ f))).trans (B.equivFun.symm_apply_apply _)).symm
    have h4 (k : LinearMap.ker D) : Q' k = (Module.finBasis ℝ (LinearMap.ker D)).equivFun k :=
      LinearMap.congr_fun h2 k
    set k := (Module.finBasis ℝ (LinearMap.ker D)).equivFun.symm (y - Q' u) with hk
    have h5 : Q' k = y - Q' u := (h4 k).trans (LinearEquiv.apply_symm_apply _ _)
    refine ⟨(u + k, B.equivFun ((LinearMap.range D).mkQ f)), ⟨mem_univ _, Prod.ext ?_ ?_⟩,
      fun ⟨v, p⟩ ⟨_, hx⟩ => ?_⟩
    · exact (congrArg (· + _) ((map_add D u k).trans
        ((congrArg (D u + ·) k.2).trans ((add_zero _).trans hu)))).trans (sub_add_cancel _ _)
    · exact (congrArg (_ + ·) (Matrix.zero_mulVec _)).trans ((add_zero _).trans
        ((map_add Q' u k).trans ((congrArg _ h5).trans (add_sub_cancel _ _))))
    · have h6 : D v + ∑ j, p j • (B j).out = f := congrArg Prod.fst hx
      have h7 : Q' v = y := .trans (.trans (add_zero _).symm
        (congrArg (_ + ·) (Matrix.zero_mulVec _)).symm) (congrArg Prod.snd hx)
      obtain rfl : p = B.equivFun ((LinearMap.range D).mkQ f) := by
        rw [← LinearEquiv.symm_apply_eq, ← h3, ← h6, map_add]
        simp
      have h8 : D (v - u) = 0 := by rw [map_sub, hu, sub_sub_eq_add_sub, h6, sub_self]
      refine Prod.ext (sub_eq_iff_eq_add'.1 ?_) rfl
      refine congrArg Subtype.val (a₁ := (⟨v - u, h8⟩ : LinearMap.ker D)) ?_
      rw [hk, LinearEquiv.eq_symm_apply, ← h4, ← h7, ← map_sub]
  · rintro _ ⟨b', rfl, hb'⟩
    simpa using LinearMap.finrank_le_finrank_of_surjective (h0 hb')

/-- **The order of two borders.**  With `a` unknowns and equations more, joined by the identity
matrix, a framing `b` of the operator `D'` gives the same orientation.  Put before a border `f`, the
two orient a joint operator `D` in the same way up to a sign, and the correction is this sign. -/
theorem spareSign_mul_spareSign {D D' : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 Q1 : Set (U → ℝ)} {U1 : Set U} {T1 : Set T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) {b f : Border U T} (hb : b.IsFraming D' U1 T1 Q1)
    (hf : (b.append f).IsFraming D U0 T0 Q0) (a : ℕ) :
    spareSign D' U1 T1 Q1 (b.append ⟨a, a, 0, fun _ => 0, 1⟩) f * spareSign D' U1 T1 Q1 b f =
      relSign D (U0 : Set U) T0 Q0 ((b.append ⟨a, a, 0, fun _ => 0, 1⟩).append f) (b.append f) := by
  have h1 : (b.append ⟨a, a, 0, fun _ => 0, 1⟩).m = b.m + a :=
    (FloerAnalysis.Orientation.stabilise_level b a).1
  have h2 := Nat.sInf_le (s := {m | ∃ b' : Border U T, b'.m = m ∧ b'.IsFraming D' U1 T1 Q1})
    ⟨b, rfl, hb⟩
  refine .trans ?_ (FloerAnalysis.Orientation.relSign_stabilise_append hD h0 hf a).symm
  rw [spareSign, spareSign, h1, ← pow_add, ← add_mul]
  refine neg_one_pow_congr (Nat.even_mul.trans (.trans (or_congr_left ?_) Nat.even_mul.symm))
  rw [Nat.even_iff, Nat.even_iff]
  omega

end Order

section Structure

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The quaternion with real part `a` and imaginary part `b`. -/
def quaternionOf (a : ℝ) (b : Fin 3 → ℝ) : ℍ[ℝ] :=
  (a : ℍ[ℝ]) + imQ b

/-- The components of `quaternionOf`. -/
theorem quaternionOf_components (a : ℝ) (b : Fin 3 → ℝ) :
    (quaternionOf a b).re = a ∧ (quaternionOf a b).imI = b 0 ∧ (quaternionOf a b).imJ = b 1 ∧
      (quaternionOf a b).imK = b 2 := by
  simp [quaternionOf, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The quaternion `-2 ξ + b` of the function and the one-form of an extended variation. -/
def formQuaternion (x : Extended Y) (y : Y) : ℍ[ℝ] :=
  quaternionOf (-2 * x.1 y) (x.2.1 y)

/-- On functions and one-forms the complex structure is right multiplication by the first
imaginary unit, so it commutes with left multiplications. -/
theorem formQuaternion_extendedI (x : Extended Y) (y : Y) :
    formQuaternion (extendedI he u x) y = formQuaternion x y * imQ (Pi.single 0 1) := by
  ext <;> simp [formQuaternion, quaternionOf_components, extendedI, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- On spinors it commutes with Clifford multiplication. -/
theorem extendedI_clifford (v : Fin 3 → ℝ) (x : Extended Y) (y : Y) :
    (extendedI he u (x.1, (x.2.1, fun z => clifford v (x.2.2 z)))).2.2 y =
      clifford v ((extendedI he u x).2.2 y) := by
  simp [extendedI, clifford, spinorSMul, mul_assoc]

/-- The complex structure squares to minus the identity where the direction of the field is a
unit vector. -/
theorem extendedI_extendedI (x : Extended Y)
    (hu : ∀ y, ∑ i, direction he u y i ^ 2 = 1) :
    extendedI he u (extendedI he u x) = -x := by
  refine Prod.ext ?_ (Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_))
  · funext y
    simp [extendedI]
    ring
  · fin_cases i <;> simp [extendedI]
    ring
  · have h : imQ (direction he u y) * imQ (direction he u y) = -1 := by
      have h3 := hu y
      rw [Fin.sum_univ_three] at h3
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> linarith
    simp [extendedI, spinorSMul, mul_assoc, h]

/-- On spinors it is the complex structure of the spin-c structure: the gauge transformation with
the constant value `i` acts in the same way. -/
theorem extendedI_gaugeField (x : Extended Y) :
    (extendedI he u x).2.2 = (gaugeField he u (fun _ => Complex.I) x.2).2 :=
  rfl

/-- The complex structure is additive. -/
theorem extendedI_add (x x' : Extended Y) :
    extendedI he u (x + x') = extendedI he u x + extendedI he u x' := by
  refine Prod.ext ?_ (Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_))
  · funext y
    simp [extendedI]
    ring
  · fin_cases i <;> simp [extendedI] <;> ring
  · simp [extendedI, spinorSMul, add_mul]
    abel

/-- The complex structure is homogeneous. -/
theorem extendedI_smul (r : ℝ) (x : Extended Y) :
    extendedI he u (r • x) = r • extendedI he u x := by
  refine Prod.ext ?_ (Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_))
  · funext y
    simp [extendedI]
    ring
  · fin_cases i <;> simp [extendedI]
    ring
  · simp [extendedI, spinorSMul]

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

/-- At every point `(a, r, φ)` of the blow-up, also where the gradient does not vanish, the operator
`K` takes the spinor `φ` to its image under the Dirac operator. -/
theorem extendedHessian_spinor {c : BlownUp Y} (hc : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e = 1) :
    (extendedHessian he u 0 c (0, (0, c.spinor))).2.2 = diracOperator he u c.form c.spinor := by
  obtain ⟨a, r, φ⟩ := c
  have ht : toTangent e (⟨a, r, φ⟩ : BlownUp Y) ((0 : Y → Fin 3 → ℝ), φ) = (0, 1, 0) := by
    simp only [BlownUp.spinor_mk] at hc
    simp only [toTangent, real_inner_self_eq_norm_sq, hc, BlownUp.spinor_mk]
    simp
    rfl
  have hX : ∀ s : ℝ, spinorGradient he u 0 (⟨a, s, φ⟩ : BlownUp Y) = diracOperator he u a φ :=
    fun s => funext fun y => by simp [spinorGradient, blownPerturbation]
  have hm : ∀ s : ℝ, BlownUp.move ⟨a, r, φ⟩ s ((0, 1, 0) : Tangent Y) = ⟨a, r + s, φ⟩ := fun s => by
    simp [BlownUp.move]
  have hr : ∀ s : ℝ, rate he u 0 (⟨a, s, φ⟩ : BlownUp Y) = rate he u 0 (⟨a, r, φ⟩ : BlownUp Y) :=
    fun s => by simp only [rate, hX, BlownUp.spinor_mk]
  have hd : ∀ C : ℝ, deriv (fun s : ℝ => C * (r + s)) 0 = C := fun C => by simp
  funext y
  simp only [extendedHessian, ht, hessian, hm, blownGradient, hr, hX, BlownUp.radius_mk,
    BlownUp.spinor_mk, BlownUp.form_mk, hd, deriv_const, gaugeDirection, Prod.snd_add, Prod.fst_add,
    Pi.add_apply, Pi.zero_apply, zero_smul, add_zero, zero_add, one_smul]
  exact add_sub_cancel _ _

/-- At the parameter zero the deformed operator is the extended one. -/
theorem deformedHessian_zero (c : BlownUp Y) (x : Extended Y) :
    deformedHessian he u q 0 c x = extendedHessian he u q c x := by
  simp [deformedHessian]

/-- At the parameter one it commutes with the complex structure, where the extended operator is
linear. -/
theorem deformedHessian_one (c : BlownUp Y) (hu : ∀ y, ∑ i, direction he u y i ^ 2 = 1)
    (hK : IsLinearMap ℝ (extendedHessian he u q c)) (x : Extended Y) :
    deformedHessian he u q 1 c (extendedI he u x) =
      extendedI he u (deformedHessian he u q 1 c x) := by
  have hneg : ∀ z : Extended Y, extendedI he u (-z) = -extendedI he u z := fun z => by
    rw [← neg_one_smul ℝ, extendedI_smul, neg_one_smul]
  simp only [deformedHessian, sub_eq_add_neg, extendedI_add, extendedI_smul, hneg,
    extendedI_extendedI he u _ hu, hK.map_neg]
  module

/-- Before the time `-1` the operator of a critical point is the deformed one at parameter one. -/
theorem endOperator_of_le (c : BlownUp Y) (v : ExtendedPath Y) {t : ℝ} (ht : t ≤ -1) :
    endOperator he u q c v t = extendedTimeDeriv v t + deformedHessian he u q 1 c (v t) := by
  simp [endOperator, pathOperator,
    Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]

/-- After the time `0` it is the linearised operator of the constant path. -/
theorem endOperator_of_nonneg (c : BlownUp Y) (v : ExtendedPath Y) {t : ℝ} (ht : 0 ≤ t) :
    endOperator he u q c v t = extendedTimeDeriv v t + extendedHessian he u q c (v t) := by
  simp [endOperator, pathOperator, deformedHessian_zero,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]

/-- At the end `r = 1` of the family the operator is linearised along the path moved back by `T`,
up to the time `T`. -/
theorem switchFamily_one (γ : ℝ → BlownUp Y) (T : ℝ) (v : ExtendedPath Y) {t : ℝ} (ht : T ≤ t) :
    switchFamily he u q γ T 1 v t =
      extendedTimeDeriv v t + extendedHessian he u q (γ (t + T)) (v t) := by
  have h : Real.smoothTransition (-(t + T - 2 * 1 * T)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h' : t - T + 2 * 1 * T = t + T := by ring
  simp only [switchFamily, pathOperator, h, h', deformedHessian_zero]

/-- At the start `r = 0` of the family the operator is complex linear before the time `-T - 1`. -/
theorem switchFamily_zero (γ : ℝ → BlownUp Y) (T : ℝ) (v : ExtendedPath Y) {t : ℝ}
    (ht : t ≤ -T - 1) :
    switchFamily he u q γ T 0 v t =
      extendedTimeDeriv v t + deformedHessian he u q 1 (γ (t - T)) (v t) := by
  have h : Real.smoothTransition (-(t + T - 2 * 0 * T)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h' : t - T + 2 * 0 * T = t - T := by ring
  simp only [switchFamily, pathOperator, h, h']

/-- The operator along a path that runs later by `T` is the operator along the path itself, moved
by `T`. -/
theorem pathOperator_shift (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) (T : ℝ) (v : ExtendedPath Y) :
    pathOperator he u q (fun t => γ (t - T)) (fun t => s (t - T)) (shift T v) =
      shift T (pathOperator he u q γ s v) := by
  funext t
  refine congrArg (· + deformedHessian he u q (s (t - T)) (γ (t - T)) (v (t - T))) ?_
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun i => ?_)
    (funext fun y => ?_))
  · exact deriv_comp_sub_const (f := fun r => (v r).1 y) T t
  · exact deriv_comp_sub_const (f := fun r => (v r).2.1 y i) T t
  · exact deriv_comp_sub_const (f := fun r => (v r).2.2 y) T t

/-- The product rule: on the multiples `f(t) x` of one variation the operator is `f'(t) x` and the
operator of the time `t` on `f(t) x`. -/
theorem pathOperator_smul (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (x : Extended Y) :
    pathOperator he u q γ s (fun t => f t • x) t =
      deriv f t • x + deformedHessian he u q (s t) (γ t) (f t • x) := by
  simp only [pathOperator, add_left_inj]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun i => ?_)
    (funext fun y => ?_))
  · exact deriv_mul_const hf _
  · exact deriv_mul_const hf _
  · exact deriv_smul_const hf _

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The evaluations are closed under change of sign. -/
theorem neg_mem_evalForms {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => -l v) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨p, -a, -w, -z, funext fun v => ?_⟩
  simp [inner_neg_left, Finset.sum_neg_distrib]
  ring

/-- Reversing an equation of a border: its function and its row of the matrix change their signs. -/
theorem negRow_eq {U T : Type*} (b : Border U T) (i : Fin b.n) :
    b.negRow i = ⟨b.m, b.n, b.ψ, fun u => Function.update (b.Q u) i (-b.Q u i),
      b.M.updateRow i (-b.M i)⟩ :=
  rfl

/-- Reversing an equation of the second of two borders before they are joined reverses that
equation of the joined border. -/
theorem append_transport_negRow {U T : Type*} (b a : Border U T) (f : T → T) (f' : U → U)
    (i : Fin a.n) :
    b.append ((a.negRow i).transport f f') =
      (b.append (a.transport f f')).negRow (Fin.natAdd b.n i) := by
  obtain ⟨mb, nb, ψb, Qb, Mb⟩ := b
  obtain ⟨ma, na, ψa, Qa, Ma⟩ := a
  change Fin na at i
  have hne : ∀ j₁ : Fin nb, Fin.castAdd na j₁ ≠ Fin.natAdd nb i := fun j₁ h => by
    have := congrArg Fin.val h
    simp at this
    omega
  refine congrArg (Sigma.mk (mb + ma)) (congrArg (Sigma.mk (nb + na)) ?_)
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) (Matrix.ext fun j k => ?_))
  · show Fin.append (Qb v) (Function.update (Qa (f' v)) i (-Qa (f' v) i)) =
      Function.update (Fin.append (Qb v) (Qa (f' v))) (Fin.natAdd nb i)
        (-Fin.append (Qb v) (Qa (f' v)) (Fin.natAdd nb i))
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rw [Fin.append_left, Function.update_of_ne (hne j₁), Fin.append_left]
    · rcases eq_or_ne j₂ i with rfl | hj
      · simp
      · rw [Fin.append_right, Function.update_of_ne hj, Function.update_of_ne (by simpa using hj),
          Fin.append_right]
  · let rows := fun (M : Matrix (Fin na) (Fin ma) ℝ) (r : Fin (nb + na)) (c : Fin (mb + ma)) =>
      Fin.addCases (motive := fun _ => ℝ) (fun r₁ => Fin.addCases (Mb r₁) 0 c)
        (fun r₂ => Fin.addCases 0 (M r₂) c) r
    show rows (Ma.updateRow i (-Ma i)) j k =
      (Matrix.of (rows Ma)).updateRow (Fin.natAdd nb i)
        (-(Matrix.of (rows Ma)) (Fin.natAdd nb i)) j k
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rw [Matrix.updateRow_ne (hne j₁)]
      simp [rows]
    · rcases eq_or_ne j₂ i with rfl | hj
      · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k <;> simp [rows]
      · rw [Matrix.updateRow_ne (by simpa using hj)]
        simp [rows, Matrix.updateRow_ne hj]

/-- Reversing the orientation of the start reverses the glued sign. -/
theorem gluesWithSign_negRow_start {γ : ℝ → BlownUp Y}
    {b c fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : GluesWithSign he u q γ b c fα fβ σ) (i : Fin fα.n) :
    GluesWithSign he u q γ b c (fα.negRow i) fβ (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨T₀, fun T hT' => ?_⟩
  obtain ⟨-, F, hF⟩ := (hT T hT').1 0 ⟨le_rfl, zero_le_one⟩
  rw [append_transport_negRow]
  exact (hT T hT').negRow_left (fun _ => neg_mem_evalForms) (hF ▸ F.zero_mem)
    (fun a ha a' ha' => by rw [← hF] at ha ha' ⊢; exact F.sub_mem ha ha') _

/-- Reversing the orientation of the end reverses the glued sign. -/
theorem gluesWithSign_negRow_end {γ : ℝ → BlownUp Y}
    {b c fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : GluesWithSign he u q γ b c fα fβ σ) (i : Fin fβ.n) :
    GluesWithSign he u q γ b c fα (fβ.negRow i) (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨T₀, fun T hT' => ?_⟩
  obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := (hT T hT').1 1 ⟨zero_le_one, le_rfl⟩
  have h' := hT T hT'
  rw [append_transport_negRow]
  rw [show weightedPaths Y = (E : Set (ExtendedPath Y)) from hE.symm] at h' ⊢
  rw [show (E : Set (ExtendedPath Y)) = (F : Set (ExtendedPath Y)) from hE.trans hF.symm] at h'
  have hEF : E = F := SetLike.coe_injective (hE.trans hF.symm)
  subst hEF
  exact h'.negRow_right hlin (fun _ => neg_mem_evalForms) _

/-- Reversing the orientation of the start reverses the sign of a trajectory. -/
theorem isTrajectorySign_negRow_start {γ : ℝ → BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) (i : Fin fα.n) :
    IsTrajectorySign he u q γ b (fα.negRow i) fβ (-σ) := by
  obtain ⟨⟨h1, h2, h3, h4, ⟨x, hx, hx', h5⟩, h6⟩, τ, rfl, hu, ⟨c, hc, hg⟩, huniq⟩ := h
  refine ⟨⟨h1, h2, h3, h4, ⟨x, hx, hx', h5.negRow (fun _ => neg_mem_evalForms) i⟩, h6⟩, -τ,
    (mul_neg _ _).symm, hu.neg, ⟨c, hc, gluesWithSign_negRow_start he u q hg i⟩,
    fun c' τ hc' hτ hg' => ?_⟩
  have h' := gluesWithSign_negRow_start he u q hg' i
  simp only [Border.negRow_negRow] at h'
  rw [← huniq c' (-τ) hc' hτ.neg h', neg_neg]

/-- Reversing the orientation of the end reverses the sign of a trajectory. -/
theorem isTrajectorySign_negRow_end {γ : ℝ → BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) (i : Fin fβ.n) :
    IsTrajectorySign he u q γ b fα (fβ.negRow i) (-σ) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, x, hx, hx', h6⟩, τ, rfl, hu, ⟨c, hc, hg⟩, huniq⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, x, hx, hx', h6.negRow (fun _ => neg_mem_evalForms) i⟩, -τ,
    (mul_neg _ _).symm, hu.neg, ⟨c, hc, gluesWithSign_negRow_end he u q hg i⟩,
    fun c' τ hc' hτ hg' => ?_⟩
  have h' := gluesWithSign_negRow_end he u q hg' i
  simp only [Border.negRow_negRow] at h'
  rw [← huniq c' (-τ) hc' hτ.neg h', neg_neg]

/-- Reversing an equation of the first of two borders before they are joined reverses that
equation of the joined border. -/
theorem negRow_transport_append {U T : Type*} (b a : Border U T) (f : T → T) (f' : U → U)
    (i : Fin b.n) :
    ((b.negRow i).transport f f').append a =
      ((b.transport f f').append a).negRow (Fin.castAdd a.n i) := by
  obtain ⟨mb, nb, ψb, Qb, Mb⟩ := b
  obtain ⟨ma, na, ψa, Qa, Ma⟩ := a
  change Fin nb at i
  have hne : ∀ j₂ : Fin na, Fin.natAdd nb j₂ ≠ Fin.castAdd na i := fun j₂ h => by
    have := congrArg Fin.val h
    simp at this
    omega
  refine congrArg (Sigma.mk (mb + ma)) (congrArg (Sigma.mk (nb + na)) ?_)
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) (Matrix.ext fun j k => ?_))
  · show Fin.append (Function.update (Qb (f' v)) i (-Qb (f' v) i)) (Qa v) =
      Function.update (Fin.append (Qb (f' v)) (Qa v)) (Fin.castAdd na i)
        (-Fin.append (Qb (f' v)) (Qa v) (Fin.castAdd na i))
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rcases eq_or_ne j₁ i with rfl | hj
      · simp
      · rw [Fin.append_left, Function.update_of_ne hj, Function.update_of_ne (by simpa using hj),
          Fin.append_left]
    · rw [Fin.append_right, Function.update_of_ne (hne j₂), Fin.append_right]
  · let rows := fun (M : Matrix (Fin nb) (Fin mb) ℝ) (r : Fin (nb + na)) (c : Fin (mb + ma)) =>
      Fin.addCases (motive := fun _ => ℝ) (fun r₁ => Fin.addCases (M r₁) 0 c)
        (fun r₂ => Fin.addCases 0 (Ma r₂) c) r
    show rows (Mb.updateRow i (-Mb i)) j k =
      (Matrix.of (rows Mb)).updateRow (Fin.castAdd na i)
        (-(Matrix.of (rows Mb)) (Fin.castAdd na i)) j k
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rcases eq_or_ne j₁ i with rfl | hj
      · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k <;> simp [rows]
      · rw [Matrix.updateRow_ne (by simpa using hj)]
        simp [rows, Matrix.updateRow_ne hj]
    · rw [Matrix.updateRow_ne (hne j₂)]
      simp [rows]

/-- Reversing the orientation of the trajectory reverses the glued sign. -/
theorem gluesWithSign_negRow_path {γ : ℝ → BlownUp Y}
    {b c fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : GluesWithSign he u q γ b c fα fβ σ) (i : Fin b.n) :
    GluesWithSign he u q γ (b.negRow i) c fα fβ (-σ) := by
  obtain ⟨T₀, hT⟩ := h
  refine ⟨T₀, fun T hT' => ?_⟩
  obtain ⟨-, F, hF⟩ := (hT T hT').1 0 ⟨le_rfl, zero_le_one⟩
  rw [negRow_transport_append]
  exact (hT T hT').negRow_left (fun _ => neg_mem_evalForms) (hF ▸ F.zero_mem)
    (fun a ha a' ha' => by rw [← hF] at ha ha' ⊢; exact F.sub_mem ha ha') _

/-- Reversing the orientation of the trajectory itself reverses its sign. -/
theorem isTrajectorySign_negRow_path {γ : ℝ → BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) (i : Fin b.n) :
    IsTrajectorySign he u q γ (b.negRow i) fα fβ (-σ) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, τ, rfl, hu, ⟨c, hc, hg⟩, huniq⟩ := h
  refine ⟨⟨h1, h2, h3, h4.negRow (fun _ => neg_mem_evalForms) i, h5⟩, -τ, (mul_neg _ _).symm,
    hu.neg, ⟨c, hc, gluesWithSign_negRow_path he u q hg i⟩, fun c' τ hc' hτ hg' => ?_⟩
  have h' := gluesWithSign_negRow_path he u q hg' i
  simp only [Border.negRow_negRow] at h'
  rw [← huniq c' (-τ) hc' hτ.neg h', neg_neg]

/-- A trajectory has at most one sign. -/
theorem isTrajectorySign_unique {γ : ℝ → BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ τ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) (h' : IsTrajectorySign he u q γ b fα fβ τ) :
    σ = τ := by
  obtain ⟨-, σ, rfl, hu, ⟨c, hc, hg⟩, -⟩ := h
  obtain ⟨-, τ, rfl, -, -, h'⟩ := h'
  rw [h' c σ hc hu hg]

/-- A trajectory sign is `1` or `-1`. -/
theorem isTrajectorySign_range {γ : ℝ → BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) : σ = 1 ∨ σ = -1 := by
  obtain ⟨-, σ, rfl, hu, -⟩ := h
  exact Int.isUnit_iff.1 ((isUnit_neg_one.pow _).mul hu)

/-- **The oriented ends are those of the trajectory.**  If `γ` leads from the class `x` to the class
`y` and has a sign, then `fα` frames the operator of a representative of `x` and `fβ` that of one of
`y`. -/
theorem isTrajectorySign_ends {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ) {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) :
    (∃ c, x.IsRepresentedBy he u q c ∧ fα.IsFraming (endOperator he u q c) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y)) ∧
    ∃ c, y.IsRepresentedBy he u q c ∧ fβ.IsFraming (endOperator he u q c) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y) := by
  obtain ⟨⟨-, -, -, -, ⟨c, -, hc, hf⟩, c', -, hc', hf'⟩, -⟩ := h
  obtain ⟨-, -, -, ⟨d, hd, hdc⟩, d', hd', hdc'⟩ := hγ
  exact ⟨⟨c, hdc.unique hc ▸ hd, hf⟩, c', hdc'.unique hc' ▸ hd', hf'⟩

/-- A constant path has a sign only at a critical point: elsewhere it is no trajectory. -/
theorem isCriticalPoint_of_isTrajectorySign {c : BlownUp Y}
    {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}
    (h : IsTrajectorySign he u q (fun _ => c) b fα fβ σ) : IsCriticalPoint he u q c := by
  obtain ⟨⟨-, -, ⟨x, y, -, h1, h2, -⟩, -⟩, -⟩ := h
  refine ⟨h1 0, ?_⟩
  rw [← neg_eq_zero, ← h2 0]
  simp only [tangentTimeDeriv, coordinates, deriv_const]
  rfl

/-- A path at rest has no rigid border: its velocity is zero, and the equation of a border is not
positive there. -/
theorem not_isRigidBorder_const (c : BlownUp Y) (b : Border (ExtendedPath Y) (ExtendedPath Y)) :
    ¬ IsRigidBorder he u q (fun _ => c) b := by
  rintro ⟨h, hn, hQ⟩
  have h0 : velocity (fun _ : ℝ => c) = (0 : ℝ) • (0 : ExtendedPath Y) := by
    funext t
    refine Prod.ext ?_ (Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)) <;>
      simp [velocity, tangentTimeDeriv, coordinates]
  have h1 : (0 : ExtendedPath Y) ∈ weightedPaths Y :=
    ⟨contMDiff_const, ⟨contMDiff_const, contMDiff_const⟩, ⟨1, one_pos, 0, fun t _ y => by simp⟩,
      fun η _ => ⟨0, fun t _ y => by simp⟩⟩
  have h2 := hQ ⟨0, hn ▸ one_pos⟩
  rw [h0, h.2.2.2.1 0 0 h1, zero_smul] at h2
  exact lt_irrefl _ h2

/-- A rigid border gives the trajectory one direction of time: it is not rigid any more once its
equation is reversed. -/
theorem not_isRigidBorder_negRow {γ : ℝ → BlownUp Y}
    {b : Border (ExtendedPath Y) (ExtendedPath Y)} (h : IsRigidBorder he u q γ b) (i : Fin b.n) :
    ¬ IsRigidBorder he u q γ (b.negRow i) := by
  rintro ⟨-, -, hQ⟩
  have h1 := hQ i
  have h2 : (b.negRow i).Q (velocity γ) i = -b.Q (velocity γ) i := Function.update_self ..
  linarith [h.2.2 i]

end Structure

section Empty

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [IsEmpty Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- Over the empty manifold, where every operator is bijective, the complex linear operator has
complex framings, and borders without unknowns and equations glue with the sign `1` alone. -/
theorem gluesWithSign_iff_of_isEmpty (γ : ℝ → BlownUp Y) :
    (∃ c, IsComplexEndFraming he u q γ c) ∧ ∀ c, IsComplexEndFraming he u q γ c →
      ∀ σ : ℤ, IsUnit σ → (GluesWithSign he u q γ
        (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border (ExtendedPath Y) (ExtendedPath Y)) c
        ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ σ ↔
          σ = 1) := by
  have hU : weightedPaths Y = {0} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨fun p => isEmptyElim p.2, ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩,
      ⟨1, one_pos, 0, fun _ _ y => isEmptyElim y⟩, fun _ _ => ⟨0, fun _ _ y => isEmptyElim y⟩⟩,
      fun v _ => Subsingleton.elim _ _⟩
  have hQ : evalForms Y = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2
  have hfr : ∀ (D : ExtendedPath Y → ExtendedPath Y) (b : Border (ExtendedPath Y) (ExtendedPath Y)),
      b.IsFraming D (weightedPaths Y) (weightedPaths Y) (evalForms Y) ↔ b.m = 0 ∧ b.n = 0 := by
    intro D b
    rw [hU, hQ]
    exact ⟨Border.IsFraming.level_zero (Subsingleton.elim _ _),
      Border.isFraming_of_level_zero (Subsingleton.elim _ _)⟩
  have hrel : ∀ (D : ExtendedPath Y → ExtendedPath Y)
      (b b' : Border (ExtendedPath Y) (ExtendedPath Y)), b.m = 0 ∧ b.n = 0 → b'.m = 0 ∧ b'.n = 0 →
      relSign D (weightedPaths Y) (weightedPaths Y) (evalForms Y) b b' = 1 := by
    intro D b b' hb hb'
    obtain rfl : b = b' := Border.eq_of_level_zero hb hb'
    exact relSign_self ((hfr D b).2 hb) (by rw [hU]; rfl) (by rw [hU]; rfl) (Subsingleton.elim _ _)
  refine ⟨⟨Border.ofComplex (fun v t => extendedI he u (v t)) 0 0 Fin.elim0 (fun _ => Fin.elim0) 0,
    0, 0, _, _, _, rfl, fun _ _ i => i.elim0, (hfr _ _).2 ⟨rfl, rfl⟩⟩, ?_⟩
  rintro c ⟨k, l, ψ, Q, M, rfl, -, hF⟩ τ hτ
  obtain ⟨hm, hn⟩ := (hfr _ _).1 hF
  obtain rfl : k = 0 := by change k * 2 = 0 at hm; omega
  obtain rfl : l = 0 := by change l * 2 = 0 at hn; omega
  constructor
  · rintro ⟨T₀, hT⟩
    have h := hT T₀ le_rfl
    obtain ⟨-, N, r, g, -, -, hr, hg, -, hprod⟩ := h
    have hgl : ∀ i, (g i).m = 0 ∧ (g i).n = 0 := fun i =>
      (hfr _ _).1 (hg i (r i.castSucc) ⟨le_rfl, (hr Fin.castSucc_lt_succ).le⟩)
    rw [hrel _ _ _ ?_ (hgl 0), hrel _ _ _ (hgl (Fin.last N)) ?_,
      Finset.prod_eq_one fun i _ => hrel _ _ _ (hgl i.castSucc) (hgl i.succ)] at hprod
    · simpa using hprod.symm
    all_goals exact ⟨rfl, rfl⟩
  · rintro rfl
    refine ⟨0, fun T _ => ⟨fun t _ => ⟨⟨⊥, by rw [hU]; rfl,
        ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩,
      ⊥, by rw [hU]; rfl⟩, 0, ![0, 1], fun _ => ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩,
      rfl, rfl,
      Fin.strictMono_iff_lt_succ.2 (fun i => ?_), fun _ _ _ => (hfr _ _).2 ⟨rfl, rfl⟩,
      fun i f _ y => ⟨?_, fun p hp => ?_⟩, ?_⟩⟩
    · fin_cases i
      simp
    · exact (continuousOn_const (c := (0 : Fin 0 → ℝ))).congr fun t _ => Subsingleton.elim _ _
    · rw [hQ] at hp
      exact hp.elim
    · dsimp only
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact (congrArg₂ (· * ·) (hrel _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
        (hrel _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)).trans (mul_one 1)

/-- Over the empty manifold there are no trajectories, so nothing has a sign. -/
theorem not_isTrajectorySign_of_isEmpty (γ : ℝ → BlownUp Y)
    (b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)) (σ : ℤ) :
    ¬ IsTrajectorySign he u q γ b fα fβ σ := by
  rintro ⟨⟨-, -, ⟨x, y, h⟩, -⟩, -⟩
  have h1 := (h.2.1 0).2.2
  rw [Measure.eq_zero_of_isEmpty (frameVolume e), integral_zero_measure] at h1
  exact zero_ne_one h1

end Empty

section Trajectories

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y} {b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ}

include hq

/-- **Every trajectory has exactly one sign** for given orientations of it and of its ends, if the
perturbation is tame and its critical points are non-degenerate. -/
theorem existsUnique_isTrajectorySign [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (h : Supplements.OrientsTrajectory he u q γ b fα fβ) :
    ∃! σ, IsTrajectorySign he u q γ b fα fβ σ := by
  obtain ⟨hu, hu0, ⟨x, y, hγ⟩, hb, ⟨c, hc, h0, hf⟩, c', hc', h1, hg⟩ := id h
  obtain ⟨σ, hσ⟩ := exists_isGluingSign hu hu0 hq hγ (hN c hc) (hN c' hc') h0 h1 hb hf hg
  exact ⟨_, ⟨h, σ, rfl, hσ⟩, fun τ hτ => isTrajectorySign_unique he u q hτ ⟨h, σ, rfl, hσ⟩⟩

/-- The operator of a non-degenerate critical point has framings. -/
theorem exists_isFraming_of_isNondegenerate [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : BlownUp Y}
    (hc : IsNondegenerate he u q c) : ∃ f : Border (ExtendedPath Y) (ExtendedPath Y),
      f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
  by_cases h0 : c.radius = 0
  · exact exists_isFraming_endOperator_reducible hu hu0 hq hc h0
  · obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
    exact FurtherProofs.MonopoleKnot.SliceDatum.exists_isFraming_endOperator
      (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hc h0

/-- **Every trajectory has orientations**, and so have its ends. -/
theorem exists_orientsTrajectory [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {x y : CriticalClass he u q}
    (hγ : IsTrajectory he u q x y γ) :
    ∃ b fα fβ, Supplements.OrientsTrajectory he u q γ b fα fβ := by
  obtain ⟨-, -, -, ⟨c, ⟨hc, -⟩, h0⟩, c', ⟨hc', -⟩, h1⟩ := id hγ
  obtain ⟨b, hb⟩ := exists_isFraming_pathOperator hu hu0 hq hγ (hN c hc) (hN c' hc') h0 h1
  obtain ⟨f, hf⟩ := exists_isFraming_of_isNondegenerate hq hu hu0 (hN c hc)
  obtain ⟨g, hg⟩ := exists_isFraming_of_isNondegenerate hq hu hu0 (hN c' hc')
  exact ⟨b, f, g, hu, hu0, ⟨x, y, hγ⟩, hb, ⟨c, hc, h0, hf⟩, c', hc', h1, hg⟩

/-- **The sign compares orientations**: for other framings of the trajectory and of its ends it
changes by their relative signs. -/
theorem isTrajectorySign_mul [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {c c' : BlownUp Y}
    (h₀ : TendsToPoint e Filter.atBot γ c) (h₁ : TendsToPoint e Filter.atTop γ c')
    {b' fα' fβ' : Border (ExtendedPath Y) (ExtendedPath Y)} {τ : ℤ}
    (h : IsTrajectorySign he u q γ b fα fβ σ) (h' : IsTrajectorySign he u q γ b' fα' fβ' τ) :
    τ * σ = relSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
        (evalForms Y) b' b *
      relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) fα' fα *
      relSign (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) fβ' fβ := by
  obtain ⟨⟨hu, hu0, ⟨x, y, hγ⟩, hb, ⟨d, hd, k0, hf⟩, d', hd', k1, hg⟩, s, rfl, hs⟩ := h
  obtain ⟨⟨-, -, -, hb', ⟨a, -, l0, hf'⟩, a', -, l1, hg'⟩, s', rfl, hs'⟩ := h'
  obtain rfl := k0.unique h₀
  obtain rfl := k1.unique h₁
  obtain rfl := l0.unique h₀
  obtain rfl := l1.unique h₁
  have h2 := mul_eq_relSign_of_isGluingSign hu hu0 hq hγ (hN _ hd) (hN _ hd') h₀ h₁ hb hf hf' hg hg'
    hb' hs hs'
  -- framings of the start have the same parity
  have h3 : fα'.n + fα.m = fα.n + fα'.m := by_contra fun h3 => (hs'.1.mul hs.1).ne_zero <| by
    simp [h2, show relSign (endOperator he u q _) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) fα' fα = 0 from if_neg fun h => h3 h.2.2]
  have h4 := Nat.sInf_le (s := {m | ∃ b' : Border (ExtendedPath Y) (ExtendedPath Y), b'.m = m ∧
    b'.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)}) ⟨b, rfl, hb⟩
  have h5 := Nat.sInf_le (s := {m | ∃ b' : Border (ExtendedPath Y) (ExtendedPath Y), b'.m = m ∧
    b'.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)}) ⟨b', rfl, hb'⟩
  rw [mul_mul_mul_comm, h2, ← mul_assoc, spareSign, spareSign, ← pow_add, ← pow_add,
    Even.neg_one_pow, one_mul]
  have h6 : Even (fα'.m + fα'.n) ↔ Even (fα.m + fα.n) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [Nat.even_add, Nat.even_add, Nat.even_mul, Nat.even_mul, Nat.even_mul, Nat.even_sub h4,
    Nat.even_sub h5, Nat.even_add (m := b.m), h6]
  tauto

/-- **The sign depends on the orientations only**: framings which give the same orientations of the
trajectory and of its ends, with any numbers of unknowns, give the same sign. -/
theorem isTrajectorySign_iff_of_relSign_eq_one [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {c c' : BlownUp Y}
    (h₀ : TendsToPoint e Filter.atBot γ c) (h₁ : TendsToPoint e Filter.atTop γ c')
    {b' fα' fβ' : Border (ExtendedPath Y) (ExtendedPath Y)}
    (h : Supplements.OrientsTrajectory he u q γ b fα fβ)
    (h' : Supplements.OrientsTrajectory he u q γ b' fα' fβ')
    (hb : relSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) b' b = 1)
    (hα : relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y)
      fα' fα = 1)
    (hβ : relSign (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y)
      fβ' fβ = 1) :
    IsTrajectorySign he u q γ b' fα' fβ' σ ↔ IsTrajectorySign he u q γ b fα fβ σ := by
  obtain ⟨s, hs, hs'⟩ := existsUnique_isTrajectorySign hq hN h
  obtain ⟨t, ht, ht'⟩ := existsUnique_isTrajectorySign hq hN h'
  have h2 := isTrajectorySign_mul hq hN h₀ h₁ hs ht
  rw [hb, hα, hβ, one_mul, one_mul] at h2
  obtain rfl : t = s := Int.eq_of_mul_eq_one h2
  exact ⟨fun h => ht' σ h ▸ hs, fun h => hs' σ h ▸ ht⟩

/-- **Time orients a rigid trajectory**: all borders without unknowns that are positive on the
velocity give the same sign, and translates in time have it as well. -/
theorem isTrajectorySign_translate [ConnectedSpace Y]
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {τ : ℝ}
    {b' : Border (ExtendedPath Y) (ExtendedPath Y)} (hb : IsRigidBorder he u q γ b)
    (hb' : IsRigidBorder he u q (fun t => γ (t + τ)) b') (hm : b.m = 0) (hm' : b'.m = 0)
    (h : IsTrajectorySign he u q γ b fα fβ σ)
    (h' : Supplements.OrientsTrajectory he u q (fun t => γ (t + τ)) b' fα fβ) :
    IsTrajectorySign he u q (fun t => γ (t + τ)) b' fα fβ σ := by
  obtain ⟨⟨hu, hu0, ⟨x, y, hγ⟩, -, ⟨c, hc, h0, hf⟩, c', hc', h1, hg⟩, s, rfl, hσ⟩ := h
  have : IsEmpty (Fin b.m) := by rw [hm]; infer_instance
  have hv := velocity_translate γ τ
  refine ⟨h', s, by rw [spareSign_of_m_eq_zero hm, spareSign_of_m_eq_zero hm'],
    isGluingSign_of_isPositiveOn hu hu0 hq hγ (hN c hc) (hN c' hc') h0 h1 hb.1 hb'.1 hf hg
    (hm'.trans hm.symm) (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    (w := fun _ : Fin 1 => velocity γ)
    (fun _ => ⟨velocity_mem_weightedPaths hu hu0 hq hγ (hN c hc) (hN c' hc') h0 h1,
      pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1⟩) ⟨hb.2.1, ?_⟩ ⟨hb'.2.1, ?_⟩ hσ⟩
  · simpa using hb.2.2 _
  · simpa [← hv] using hb'.2.2 _

/-- **The sign is gauge invariant**: a gauge transformation turns the spinors of the trajectory and
of the three framings, and the sign stays. -/
theorem isTrajectorySign_gauge {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (h : IsTrajectorySign he u q γ b fα fβ σ) :
    let turn (g : Y → ℂ) (v : ExtendedPath Y) : ExtendedPath Y := fun t =>
      ((v t).1, (v t).2.1, fun y => spinorSMul (direction he u y) (g y) ((v t).2.2 y))
    let move (f : Border (ExtendedPath Y) (ExtendedPath Y)) :=
      f.transport (turn g) (turn fun y => (g y)⁻¹)
    IsTrajectorySign he u q (fun t => (γ t).gauge (e := e) he u g) (move b) (move fα) (move fβ)
      σ := by
  obtain ⟨⟨hu, hu0, ⟨x, y, hγ⟩, hb, ⟨c, hc, h0, hf⟩, c', hc', h1, hg'⟩, s, rfl, hσ⟩ := h
  have hn := contMDiff_direction he u hu hu0
  have hs (t : ℝ) := (hγ.2.1 t).1
  exact ⟨⟨hu, hu0, ⟨x, y, hγ.gauge hu hu0 hq hg⟩, isFraming_gauge hu hu0 hq hg hs hb,
    ⟨_, hc.gauge hu hu0 hq hg, h0.gauge hn hg hs hc.1.1,
      isFraming_gauge hu hu0 hq hg (fun _ => hc.1.1) hf⟩,
    _, hc'.gauge hu hu0 hq hg, h1.gauge hn hg hs hc'.1.1,
      isFraming_gauge hu hu0 hq hg (fun _ => hc'.1.1) hg'⟩,
    s, congrArg (· * s) (spareSign_gauge hu hu0 hq hg hs _ b fα).symm,
    (isGluingSign_gauge_iff hu hu0 hq hg hs).2 hσ⟩

open ComplementaryLemmas.MonopoleReference in
/-- **The summand `J` does not matter.**  Let the operators `A` that orient the critical points be,
early on, the complex linear part of `K` plus `κ J` instead of `J`, so the complex linear part alone
for `κ = 0`.  Then the orientations of the critical points can be carried over so that every
trajectory keeps its sign, with the same correction for unknowns that the cokernel does not need. -/
theorem exists_isTrajectorySign_iff_isSign [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) (κ : ℝ) :
    let K := extendedHessian he u q
    let J := extendedI he u
    let A (s : ℝ) (c : BlownUp Y) (x : Extended Y) : Extended Y :=
      (1 - s / 2) • K c x - (s / 2) • J (K c (J x)) + (κ * s) • J x
    ∃ Φ : BlownUp Y → Border (ExtendedPath Y) (ExtendedPath Y) →
        Border (ExtendedPath Y) (ExtendedPath Y),
      ∀ {γ b fα fβ c c'}, Supplements.OrientsTrajectory he u q γ b fα fβ →
        TendsToPoint e Filter.atBot γ c → TendsToPoint e Filter.atTop γ c' →
        (Φ c fα).IsFraming (operatorAt A c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
          (Φ c' fβ).IsFraming (operatorAt A c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
          ∀ σ, IsTrajectorySign he u q γ b fα fβ σ ↔
            ∃ s, σ = spareSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
              (weightedPaths Y) (evalForms Y) b fα * s ∧
                IsSign A he u γ b (Φ c fα) (Φ c' fβ) s := by
  obtain ⟨Φ, hΦ⟩ := exists_isGluingSign_iff hu hu0 hq κ
  refine ⟨Φ, fun {γ b fα fβ c c'} h h₀ h₁ => ?_⟩
  obtain ⟨-, -, ⟨x, y, hγ⟩, hb, ⟨d, hd, k₀, hf⟩, d', hd', k₁, hg⟩ := id h
  obtain rfl := k₀.unique h₀
  obtain rfl := k₁.unique h₁
  have H := hΦ hγ h₀ h₁ (hN _ hd) (hN _ hd') hb hf hg
  exact ⟨H.1, H.2.1, fun σ => ⟨fun ⟨_, s, hs, h1⟩ => ⟨s, hs, (H.2.2 s).1 h1⟩,
    fun ⟨s, hs, h1⟩ => ⟨h, s, hs, (H.2.2 s).2 h1⟩⟩⟩

open ComplementaryLemmas.MonopoleReference in
/-- **The weighted paths orient points as weighted square integrable paths do.**  Let `E` be the
smooth elements of `exp (-ε t) L²` over the cylinder.  For small `ε > 0` a border frames the
operator that orients the point `c` on the official paths if and only if it does so on `E`, and two
borders have the same relative sign on both. -/
theorem isFraming_endOperator_iff_of_square [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : BlownUp Y}
    (hc : IsConfiguration e c) {f g : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hf : ∀ j, f.ψ j ∈ weightedPaths Y) (hg : ∀ j, g.ψ j ∈ weightedPaths Y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let P := endOperator he u q c
      let W := weightedPaths Y
      let E : Set (ExtendedPath Y) := {v |
        (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => (v p.1).1 p.2) ∧
          IsSmoothFamily fun t => (v t).2) ∧
        MemLp (fun p : ℝ × Y => Real.exp (ε * p.1) •
          ((v p.1).1 p.2, (v p.1).2.1 p.2, (v p.1).2.2 p.2)) 2 (volume.prod (frameVolume e))}
      (f.IsFraming P E E (evalForms Y) ↔ f.IsFraming P W W (evalForms Y)) ∧
        relSign P E E (evalForms Y) f g = relSign P W W (evalForms Y) f g := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  filter_upwards [eventually_isFraming_endOperator_iff
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hc hf hg] with ε h
  rwa [Set.ext fun v => mem_squarePaths_iff] at h

/-- **Along a trajectory the weights do not matter**: a border whose vectors decay at both ends
frames the linearised operator on the weighted paths if and only if it does so on the paths that
decay at both ends. -/
theorem isFraming_iff_of_decaying [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hN : IsAdmissiblePerturbation he u q) {x y : CriticalClass he u q}
    (hγ : IsTrajectory he u q x y γ) :
    let E : Set (ExtendedPath Y) := {v | v ∈ weightedPaths Y ∧ (fun t => v (-t)) ∈ weightedPaths Y}
    (∀ j, b.ψ j ∈ E) → (b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) ↔
      b.IsFraming (pathOperator he u q γ fun _ => 0) E E (evalForms Y)) := by
  intro E hE
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  obtain ⟨-, -, -, ⟨c, ⟨hc, -⟩, h0⟩, c', ⟨hc', -⟩, h1⟩ := id hγ
  exact FurtherProofs.MonopoleKnot.SliceDatum.isFraming_decayingPaths_iff
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hN hγ (x := ⟨c, hc⟩)
    (y := ⟨c', hc'⟩) h0 h1 hE

end Trajectories

section Hessian

open FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The extended Hessian linearises the flow**: along every trajectory `d/dt + K` takes the
velocity to zero. -/
theorem extendedHessian_velocity {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ) (t : ℝ) :
    extendedTimeDeriv (velocity γ) t + extendedHessian he u q (γ t) (velocity γ t) = 0 := by
  have h : pathOperator he u q γ (fun _ => 0) (velocity γ) t = 0 :=
    congrFun (pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1) t
  simpa only [pathOperator, deformedHessian_zero] using h

/-- **It is gauge equivariant.** -/
theorem extendedHessian_turn {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y}
    (hc : IsConfiguration e c) {x : Extended Y} (hx : IsSmoothField x.2) :
    let turn (x : Extended Y) : Extended Y :=
      (x.1, x.2.1, fun y => spinorSMul (direction he u y) (g y) (x.2.2 y))
    extendedHessian he u q (c.gauge (e := e) he u g) (turn x) = turn (extendedHessian he u q c x) :=
  extendedHessian_gauge hu hu0 hq hg hc hx

variable {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (hr : c.radius ≠ 0) {x : Extended Y}
  (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ x.1) (hx' : IsSmoothField x.2)

include hr hx hx'

/-- **At a non-degenerate irreducible critical point it is injective.** -/
theorem eq_zero_of_extendedHessian_eq_zero [ConnectedSpace Y] (hc : IsNondegenerate he u q c)
    (h : extendedHessian he u q c x = 0) : x = 0 :=
  (eq_zero_of_extendedHessian hu hu0 hq hc.1 hr hc (μ := 0) ⟨hx, hx'⟩ ⟨hx, hx'⟩
    (by rw [h, neg_zero, zero_smul]) (by rw [h, zero_smul])).1

include hc

/-- **Off the boundary it lies over the extended Hessian of the configuration space**: at a critical
point `(a, r, φ)` the blow-down carries its second part to the derivative of the gradient at the
monopole `(a, r φ)` plus the infinitesimal gauge action. -/
theorem extendedHessian_blowDown :
    let push (x : Field Y) : Field Y :=
      (x.1, (toTangent e c x).2.1 • c.spinor + c.radius • (toTangent e c x).2.2)
    push (extendedHessian he u q c x).2 =
      fieldDerivative (gradient he u q) ![push x.2] c.blowDown +
        (fun y k => -2 * frameDeriv e k x.1 y, fun y =>
          x.1 y • spinorSMul (direction he u y) Complex.I (c.blowDown.2 y)) :=
  (congrArg Prod.snd (spread_extendedHessian (contMDiff_direction he u hu hu0) hq.smooth hc hr
    ⟨hx, hx'⟩)).trans (add_zero _)

/-- Its first part is the adjoint of that gauge action, and a term of rank one: `|φ|²` times the
integral of `Re ⟨i φ, Φ⟩`. -/
theorem extendedHessian_adjoint {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ y, f y * (extendedHessian he u q c x).1 y ∂frameVolume e =
      fieldInner e (fun y k => -2 * frameDeriv e k f y, fun y =>
          f y • spinorSMul (direction he u y) Complex.I (c.blowDown.2 y))
        (x.2.1, (toTangent e c x.2).2.1 • c.spinor + c.radius • (toTangent e c x.2).2.2) +
      (∫ y, f y * ‖c.spinor y‖ ^ 2 ∂frameVolume e) *
        ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), x.2.2 y⟫ ∂frameVolume e := by
  have hn := contMDiff_direction he u hu hu0
  have hb := isSmoothField_blowDown hc.1.1
  have hp := isSmoothField_pushTangent hc.1.1 (isTangent_toTangent he hc.1 hx').1
  have h1 (y : Y) := congrFun (congrArg Prod.fst (spread_extendedHessian hn hq.smooth hc hr
    ⟨hx, hx'⟩)) y
  simp only [spread, pairHessian, Prod.fst_add, Pi.add_apply] at h1
  have i1 : Integrable (fun y => f y * ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.mul (hc.1.1.2.continuous.norm.pow 2))
  have i2 : Integrable (fun y => f y * orbitAdjoint he u c.blowDown
      (pushTangent c (toTangent e c x.2)) y) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.mul (isSmoothExtended_pairHessian (he := he) hn
      hq.smooth hb (w := (0, pushTangent c (toTangent e c x.2))) ⟨contMDiff_const, hp⟩).1.continuous)
  refine Eq.trans ?_ (congrArg (· + _) (fieldInner_orbitDirection (he := he) hn hb hp hf).symm)
  rw [← integral_mul_const, ← integral_add i2 (i1.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h1]
  ring

end Hessian

section Sphere

open Metric

/-- **A trajectory on the three-sphere.**  For some tame perturbation a trajectory leads from one
critical class to another.  It and its ends have orientations, and exactly one sign for these. -/
theorem exists_isTrajectorySign_sphere :
    ∃ (e : Fin 3 → (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (q : Field (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → Field _), IsTame he u q ∧
      ∃ x y : CriticalClass he u q, x ≠ y ∧ ∃ γ b fα fβ, IsTrajectory he u q x y γ ∧
        ∃! σ, IsTrajectorySign he u q γ b fα fβ σ := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨q, a, h⟩ := exists_hasOneZero_sphere
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  have hs : (Finsupp.single 0 1 + Finsupp.single 1 1 : ℤ →₀ ℂ).support = {0, 1} := by
    ext n
    by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp_all [eq_comm]
  have hγ : IsTrajectory _ _ q (N 1) (N 0) (F.path (.single 0 1 + .single 1 1)) :=
    (h.isTrajectory_iff F fun t => ⟨rfl, rfl⟩).2
      ⟨_, by simp [hs], rfl, by simpa [hs] using hN 1, by simpa [hs] using hN 0⟩
  have hn (c) (hc : IsCriticalPoint _ _ q c) := h.isNondegenerate hc
  obtain ⟨b, f, g, ho⟩ :=
    exists_orientsTrajectory h.isTame h.contMDiff_field h.field_ne_zero hn hγ
  exact ⟨_, _, _, q, h.isTame, N 1, N 0, N.injective.ne one_ne_zero, _, b, f, g, hγ,
    existsUnique_isTrajectorySign h.isTame hn ho⟩

end Sphere

section Weights

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A constant extended variation times a function of time. -/
def scaledConst (h : ℝ → ℝ) : ExtendedPath Y := fun t => (fun _ => h t, 0)

/-- Paths that decay at plus infinity may grow at minus infinity slower than every exponential:
a function that is one at early times and zero at late times is a weighted path. -/
theorem step_mem_weightedPaths :
    scaledConst (fun t => Real.smoothTransition (-t)) ∈ weightedPaths Y := by
  refine ⟨?_, ⟨contMDiff_const, contMDiff_const⟩, ⟨1, one_pos, 1, fun t ht y => ?_⟩,
    fun η hη => ⟨1, fun t ht y => ?_⟩⟩
  · exact ((Real.smoothTransition.contDiff.comp contDiff_neg).contMDiff).comp contMDiff_fst
  · simp [scaledConst, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]
    positivity
  · simp only [scaledConst, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, norm_zero, add_zero,
      one_mul]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans
      (Real.one_le_exp (by nlinarith))

/-- A path that does not decay at plus infinity is not weighted. -/
theorem const_notMem_weightedPaths [Nonempty Y] :
    scaledConst (fun _ => 1) ∉ weightedPaths Y := by
  rintro ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 : Filter.Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) Filter.atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)))
      |>.const_mul C
  rw [mul_zero] at h1
  obtain ⟨t, ht, ht'⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
    (h1.eventually_lt_const zero_lt_one)).exists
  have := hC t ht y
  simp [scaledConst] at this
  rw [neg_mul] at ht'
  linarith

end Weights

section Torus

/-- The examples on the flat torus `ℝ³ / ℤ³` use the coordinate directions as a frame, a constant
spinor `p` as a point on the boundary of the blow-up and a perturbation that multiplies spinors by
the first imaginary unit on both sides. -/
theorem torus_objects (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (p : ℍ[ℝ]) (μ : ℝ)
    (c : Field (FlatTorus 3)) :
    (proj x = proj y ↔ ∀ i, ∃ n : ℤ, y i - x i = n) ∧
      torusFrame i (proj x) = EuclideanSpace.single i (1 : ℝ) ∧
      constantPoint p = ⟨0, 0, fun _ => p⟩ ∧ unitI = imQ (Pi.single 0 1) ∧ torusPerturbation μ c =
        (fun _ k => Real.sin ((∫ y, c.1 y k ∂frameVolume torusFrame) / 2),
          fun y => μ • (unitI * c.2 y * unitI)) :=
  ⟨proj_eq_proj_iff, rfl, rfl, rfl, rfl⟩

/-- On the torus a function that is one early and zero late is a weighted path. -/
theorem step_mem_weightedPaths_torus :
    scaledConst (fun t => Real.smoothTransition (-t)) ∈ weightedPaths (FlatTorus 3) :=
  step_mem_weightedPaths

/-- On the torus a path that stays away from zero at late times is not weighted. -/
theorem const_notMem_weightedPaths_torus :
    scaledConst (fun _ => 1) ∉ weightedPaths (FlatTorus 3) :=
  const_notMem_weightedPaths

/-- On the torus a trajectory bordered by a path that does not decay has no sign, whatever borders
orient its ends: such a border frames no operator. -/
theorem not_isTrajectorySign_torus [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (q : Field (FlatTorus 3) → Field (FlatTorus 3))
    (γ : ℝ → BlownUp (FlatTorus 3))
    (fα fβ : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) (σ : ℤ) :
    ¬ IsTrajectorySign (isLocalFrameOn_torusFrame (d := 3)) u q γ
      (⟨1, 0, fun _ => scaledConst fun _ => 1, fun _ => Fin.elim0, 0⟩ :
        Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) fα fβ σ :=
  fun h => const_notMem_weightedPaths_torus (h.1.2.2.2.1.1 0)

/-- A path that decays exponentially at both ends is weighted: at late times some positive rate
suffices. -/
theorem sech_mem_weightedPaths_torus :
    scaledConst (fun t => (Real.exp t + Real.exp (-t))⁻¹) ∈ weightedPaths (FlatTorus 3) := by
  have hpos : ∀ t : ℝ, 0 < Real.exp t + Real.exp (-t) := fun t => by positivity
  have hs : ContDiff ℝ ∞ fun t : ℝ => (Real.exp t + Real.exp (-t))⁻¹ :=
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).inv fun t => (hpos t).ne'
  refine ⟨hs.contMDiff.comp contMDiff_fst, ⟨contMDiff_const, contMDiff_const⟩,
    ⟨1, one_pos, 1, fun t ht y => ?_⟩, fun η hη => ⟨1, fun t ht y => ?_⟩⟩
  · simp [scaledConst, abs_of_pos (hpos t)]
    rw [inv_le_comm₀ (hpos t) (Real.exp_pos _), ← Real.exp_neg, neg_neg]
    linarith [Real.exp_pos (-t)]
  · simp [scaledConst, abs_of_pos (hpos t)]
    refine (inv_le_one_of_one_le₀ ?_).trans (Real.one_le_exp (by nlinarith))
    linarith [Real.exp_pos t, Real.one_le_exp (neg_nonneg.2 ht)]

/-- The gauge fixing of a one-form is half its divergence: at the sine of the first coordinate,
along that coordinate, it is `π`. -/
theorem gaugeFixing_sine :
    gaugeFixing isLocalFrameOn_torusFrame (torusFrame 0) (⟨0, 0, 0⟩ : BlownUp (FlatTorus 3))
      ((fun z => Pi.single 0 (torusPhase (Pi.single 0 1) z).im), 0)
      (proj (0 : EuclideanSpace ℝ (Fin 3))) = Real.pi := by
  have hd : frameDeriv torusFrame 0 (fun z : FlatTorus 3 => (torusPhase (Pi.single 0 1) z).im)
      (proj 0) = 2 * Real.pi := by
    rw [show (fun z : FlatTorus 3 => (torusPhase (Pi.single 0 1) z).im) =
      fun z => Complex.imCLM (torusPhase (Pi.single 0 1) z) from rfl,
      frameDeriv_torusFrame_clm_comp _ ((contDiff_torusPhase _).of_le (by exact_mod_cast le_top)),
      frameDeriv_torusPhase,
      torusPhase_proj]
    simp
  simp [gaugeFixing, Fin.sum_univ_three, hd, frameDivergence_torusFrame, frameDeriv_fun_const]

/-- The complex linear part halves the gauge component of the orbit, on which `J` exchanges it
with the normal to the boundary. -/
theorem pathOperator_orbit :
    (pathOperator isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
      (fun _ => ⟨0, 0, fun _ => 1⟩) (fun _ => 1)
      (fun _ => (0, (0, fun _ => -imQ (Pi.single 0 1)))) 0).1 0 = 1 / 2 := by
  have hu : ∀ x : FlatTorus 3, direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) x =
      Pi.single 0 1 := direction_torus
  simp [pathOperator, deformedHessian, extendedTimeDeriv, extendedHessian, extendedI, toTangent,
    gaugeFixing, hessian, blownGradient, gradient, BlownUp.move, BlownUp.blowDown, gaugeDirection,
    quadratic, spinorInner, clifford, spinorSMul, hu, frameDeriv_fun_const,
    frameVolume_torusFrame_eq_haar, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Pi.zero_def]
  have hz : ∀ s : ℝ,
      ((fun _ _ => 0 : FlatTorus 3 → Fin 3 → ℝ) + s • fun _ => ![(0 : ℝ), 0, 0]) = 0 := fun s => by
    funext z i
    fin_cases i <;> simp
  have hn : ‖imQ (Pi.single 0 1)‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imQ]
  simp only [hz, hn, deriv_const_sub]
  simp [← sq]
  norm_num

/-- At the end `r = 1` of the family, for `T = 1`, the point of the path at the time `2` is met
at the time `1`. -/
theorem switchFamily_orbit :
    (switchFamily isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
      (fun t => ⟨0, 0, fun _ => t • 1⟩) 1 1
      (fun _ => (0, (0, fun _ => -imQ (Pi.single 0 1)))) 1).1 0 = 8 := by
  have hu : ∀ x : FlatTorus 3, direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) x =
      Pi.single 0 1 := direction_torus
  simp [switchFamily, pathOperator, deformedHessian, extendedTimeDeriv, extendedHessian,
    gaugeFixing, spinorSMul, hu, frameDeriv_fun_const, frameVolume_torusFrame_eq_haar,
    Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_mul, Pi.zero_def]
  norm_num

/-- The first imaginary unit has norm one. -/
theorem norm_imQ : ‖imQ (Pi.single 0 1)‖ = 1 := by
  have h := congrArg (fun z : ℍ[ℝ] => ‖z‖) unitI_mul_unitI
  simp only [norm_mul, norm_neg, norm_one] at h
  change ‖unitI‖ = 1
  nlinarith [norm_nonneg unitI, h]

/-- After the time zero the operator of a critical point is the linearised one, whose gauge fixing
is one on the orbit. -/
theorem endOperator_orbit :
    (endOperator isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
      ⟨0, 0, fun _ => 1⟩ (fun _ => (0, (0, fun _ => -imQ (Pi.single 0 1)))) 1).1 0 = 1 := by
  have hu : ∀ x : FlatTorus 3, direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) x =
      Pi.single 0 1 := direction_torus
  have hs : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [endOperator, pathOperator, deformedHessian, extendedTimeDeriv, extendedHessian, hs,
    gaugeFixing, spinorSMul, hu, frameDeriv_fun_const, frameVolume_torusFrame_eq_haar,
    Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_mul, Pi.zero_def,
    norm_imQ]

/-- At the start `r = 0` of the family, for `T = 1`, the operator at the time zero is still the
linearised one, at the point of the path at the time `-1`. -/
theorem switchFamily_orbit_start :
    (switchFamily isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
      (fun t => ⟨0, 0, fun _ => t • 1⟩) 1 0
      (fun _ => (0, (0, fun _ => -imQ (Pi.single 0 1)))) 0).1 0 = -1 := by
  have hu : ∀ x : FlatTorus 3, direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) x =
      Pi.single 0 1 := direction_torus
  have hs : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [switchFamily, pathOperator, deformedHessian, extendedTimeDeriv, extendedHessian, hs,
    gaugeFixing, spinorSMul, hu, frameDeriv_fun_const, frameVolume_torusFrame_eq_haar,
    Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_mul, Pi.zero_def,
    norm_imQ]

/-- The extended operator at a constant spinor takes a constant one-form orthogonal to `u` to a
spinor. -/
theorem extendedHessian_constForm {b : Fin 3 → ℝ} (hb : b 0 = 0) :
    extendedHessian isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
        ⟨0, 0, fun _ => 1⟩ (0, (fun _ => b, 0)) =
      (0, (0, fun _ => (1 / 2 : ℝ) • (imQ b * imQ (Pi.single 0 1)))) := by
  change extendedHessian isLocalFrameOn_torus (torusFrame 0) (0 : Field (FlatTorus 3) → Field _)
        ⟨0, 0, fun _ => 1⟩ (0, (fun _ => b, 0)) = (0, (0, fun _ => (1 / 2 : ℝ) • (imQ b * unitI)))
  have hm : ∀ s : ℝ, BlownUp.move (⟨0, 0, fun _ => 1⟩ : BlownUp (FlatTorus 3)) s
      ((fun _ => b, 0, 0) : Tangent (FlatTorus 3)) = ⟨fun _ => s • b, 0, fun _ => 1⟩ := fun s => by
    simp [BlownUp.move]
    rfl
  have hX : ∀ s : ℝ, spinorGradient isLocalFrameOn_torus (torusFrame 0) 0
      (⟨fun _ => s • b, 0, fun _ => 1⟩ : BlownUp (FlatTorus 3)) =
        fun _ => s • (1 / 2 : ℝ) • (imQ b * unitI) := fun s => by
    funext y
    have h : imQ (s • b) = s • imQ b := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp [spinorGradient, blownPerturbation, diracOperator_torus, frameDeriv_fun_const, h,
      smul_comm s]
  have hr : ∀ s : ℝ, rate isLocalFrameOn_torus (torusFrame 0) 0
      (⟨fun _ => s • b, 0, fun _ => 1⟩ : BlownUp (FlatTorus 3)) = 0 := fun s => by
    simp [rate, hX, Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hb,
      Quaternion.re_mul]
  have ht : toTangent (torusFrame (d := 3)) (⟨0, 0, fun _ => 1⟩ : BlownUp (FlatTorus 3))
      ((fun _ => b : FlatTorus 3 → Fin 3 → ℝ), 0) = (fun _ => b, 0, 0) := by
    simp [toTangent]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y
    simp [extendedHessian, gaugeFixing, frameDeriv_fun_const, frameDivergence_torusFrame]
  · funext y k
    have hG : ∀ s : ℝ, (gradient isLocalFrameOn_torus (torusFrame 0) 0 (BlownUp.blowDown
        (⟨fun _ => s • b, 0, fun _ => 1⟩ : BlownUp (FlatTorus 3)))).1 y k = 0 := fun s => by
      simp [gradient, starCurvature_torus, BlownUp.blowDown, quadratic, spinorInner, spinorSMul,
        clifford, frameDeriv_fun_const]
    have h0 : frameDeriv (torusFrame (d := 3)) k (0 : FlatTorus 3 → ℝ) y = 0 :=
      frameDeriv_fun_const _ _ _ _
    simp only [extendedHessian, ht, hessian, hm, blownGradient]
    simp only [gaugeDirection, Prod.fst_add, Pi.add_apply, h0, mul_zero, add_zero]
    exact (congrArg (fun f : ℝ → ℝ => deriv f 0) (funext hG)).trans (deriv_const 0 0)
  · funext y
    simp only [extendedHessian, ht, hessian, hm, blownGradient, hr, hX]
    simpa [gaugeDirection] using
      ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / 2 : ℝ) • (imQ b * unitI))).deriv

/-- The part of the extended operator that takes one-forms to spinors is complex antilinear, so the
complex linear operator takes a constant one-form orthogonal to `u` to a one-form. -/
theorem deformedHessian_constForm {b : Fin 3 → ℝ} (hb : b 0 = 0) :
    deformedHessian isLocalFrameOn_torusFrame (torusFrame 0) (0 : Field (FlatTorus 3) → Field _) 1
        ⟨0, 0, fun _ => 1⟩ (0, (fun _ => b, 0)) = (0, (fun _ => ![0, b 2, -b 1], 0)) := by
  have hu : ∀ x : FlatTorus 3, direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) x =
      Pi.single 0 1 := direction_torus
  have hJ : extendedI isLocalFrameOn_torusFrame (torusFrame 0)
      (0, ((fun _ => b : FlatTorus 3 → Fin 3 → ℝ), 0)) = (0, (fun _ => ![0, b 2, -b 1], 0)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext y <;> simp [extendedI, hb, spinorSMul]
  rw [deformedHessian, hJ, extendedHessian_constForm hb, extendedHessian_constForm (by simp)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y
    simp [extendedI]
  · funext y k
    fin_cases k <;> simp [extendedI]
  · funext y
    ext <;> simp [extendedI, spinorSMul, hu, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hb] <;> ring

/-- On the torus the complex structure turns the quaternion of a form on the right. -/
theorem formQuaternion_extendedI_torus (x : Extended (FlatTorus 3)) (y : FlatTorus 3) :
    formQuaternion (extendedI isLocalFrameOn_torusFrame (torusFrame 0) x) y =
      formQuaternion x y * imQ (Pi.single 0 1) :=
  formQuaternion_extendedI _ _ x y

/-- The spinor of the orbit tangent at a constant spinor. -/
theorem gaugeFixing_orbit {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (y : FlatTorus 3) :
    gaugeFixing isLocalFrameOn_torusFrame (torusFrame 0)
      (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3))
      (0, fun _ => -(p * imQ (Pi.single 0 1))) y = 1 := by
  change gaugeFixing isLocalFrameOn_torus (torusFrame 0) (constantPoint p)
      (0, fun _ => -(p * unitI)) y = 1
  have hI : ‖unitI‖ = 1 := by
    have h := congrArg (fun z : ℍ[ℝ] => ‖z‖) unitI_mul_unitI
    simp only [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg unitI, h]
  simp [gaugeFixing, constantPoint, spinorSMul_I_torus, frameDeriv_fun_const, hp, hI, norm_mul,
    frameVolume_torusFrame_eq_haar]

/-- At radius `r` the orbit has gauge fixing `r² + 1`. -/
theorem gaugeFixing_orbit_radius (r : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (y : FlatTorus 3) :
    gaugeFixing isLocalFrameOn_torusFrame (torusFrame 0)
      (⟨0, r, fun _ => p⟩ : BlownUp (FlatTorus 3))
      (0, fun _ => -(p * imQ (Pi.single 0 1))) y = r ^ 2 + 1 := by
  change gaugeFixing isLocalFrameOn_torus (torusFrame 0)
      (⟨0, r, fun _ => p⟩ : BlownUp (FlatTorus 3)) (0, fun _ => -(p * unitI)) y = r ^ 2 + 1
  have hI : ‖unitI‖ = 1 := by
    have h := congrArg (fun z : ℍ[ℝ] => ‖z‖) unitI_mul_unitI
    simp only [norm_mul, norm_neg, norm_one] at h
    nlinarith [norm_nonneg unitI, h]
  simp [gaugeFixing, spinorSMul_I_torus, frameDeriv_fun_const, hp, hI, norm_mul,
    frameVolume_torusFrame_eq_haar]

/-- A smooth spinor orthogonal to the point keeps its normal component zero; the spinor of the
point has normal component one. -/
theorem toTangent_spinor {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    toTangent (torusFrame (d := 3)) (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3))
      (0, fun _ => p) = (0, 1, 0) := by
  simp [toTangent, frameVolume_torusFrame_eq_haar, hp]
  rfl

/-- At a reducible critical point with `i p i = s p` the normal to the boundary is an eigenvector
of the extended operator with eigenvalue `Λ = μ s`, so stable classes have it positive. -/
theorem extendedHessian_normal (μ s : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p)
        (0, (0, fun _ => p)) = (0, (0, fun _ => (μ * s) • p)) := by
  have hv : IsSmoothField ((0 : FlatTorus 3 → Fin 3 → ℝ), (0 : FlatTorus 3 → ℍ[ℝ])) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have h1 := lineDerivative_fst (v := ((0, 1, 0) : Tangent (FlatTorus 3))) hv μ p
  have h2 := lineDerivative_radius (v := ((0, 1, 0) : Tangent (FlatTorus 3))) hv μ s hp hs
    (by simp)
  have h3 := lineDerivative_spinor (v := ((0, 1, 0) : Tangent (FlatTorus 3))) hv μ s hp hs
    (by simp)
  rw [← hessian_constantPoint] at h1 h2 h3
  have hX : (blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint p)).2.2 = 0 := by
    rw [(isCriticalPoint_constantPoint μ s hp hs).2]
    rfl
  have h0 : imQ (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have ht : toTangent (torusFrame (d := 3)) (constantPoint p) (0, fun _ => p) = (0, 1, 0) :=
    toTangent_spinor hp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y
    simp [extendedHessian, gaugeFixing, constantPoint, spinorSMul_I_torus, frameDeriv_fun_const,
      Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Quaternion.re_mul]
    ring_nf
    simp
  · funext y k
    simp only [extendedHessian, ht, Prod.fst_add, Pi.add_apply, h1]
    simp [gaugeDirection, frameDeriv_fun_const, Pi.zero_def]
  · funext y
    simp only [extendedHessian, ht, hX, Prod.fst_add, Prod.snd_add, Pi.add_apply, h2, h3]
    simp [gaugeDirection, spinorLinearisation, frameDeriv_fun_const, h0, constantPoint,
      Pi.zero_def]

/-- So at a degenerate critical point the extended operator has a kernel. -/
theorem extendedHessian_degenerate :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) (constantPoint 1) ∧
      extendedHessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) (constantPoint 1)
        (0, (0, fun _ => 1)) = 0 := by
  have h : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by
    rw [mul_one, unitI_mul_unitI, neg_one_smul]
  refine ⟨isCriticalPoint_constantPoint 0 _ norm_one h,
    (extendedHessian_normal 0 _ norm_one h).trans ?_⟩
  simp
  rfl

/-- So the linearised operator along the constant path is `d/dt + Λ` on the normal. -/
theorem pathOperator_normal (μ s : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) (t : ℝ) :
    pathOperator isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (fun _ => constantPoint p) (fun _ => 0)
        (fun t => (0, (0, fun _ => Real.exp (-(μ * s) * t) • p))) t = 0 := by
  have hlin : ∀ r : ℝ, extendedHessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (constantPoint p) (0, (0, fun _ => r • p)) = (0, (0, fun _ => (r * (μ * s)) • p)) := by
    intro r
    have hv : IsSmoothField ((0 : FlatTorus 3 → Fin 3 → ℝ), (0 : FlatTorus 3 → ℍ[ℝ])) :=
      ⟨contMDiff_const, contMDiff_const⟩
    have ht : toTangent (torusFrame (d := 3)) (constantPoint p) (0, fun _ => r • p) =
        (0, r, 0) := by
      simp [toTangent, constantPoint, frameVolume_torusFrame_eq_haar, hp, inner_smul_right]
      rfl
    have h1 := lineDerivative_fst (v := ((0, r, 0) : Tangent (FlatTorus 3))) hv μ p
    have h2 := lineDerivative_radius (v := ((0, r, 0) : Tangent (FlatTorus 3))) hv μ s hp
      hs (by simp)
    have h3 := lineDerivative_spinor (v := ((0, r, 0) : Tangent (FlatTorus 3))) hv μ s hp
      hs (by simp)
    rw [← hessian_constantPoint] at h1 h2 h3
    have hX : (blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (constantPoint p)).2.2 = 0 := by
      rw [(isCriticalPoint_constantPoint μ s hp hs).2]
      rfl
    have h0 : imQ (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext y
      simp [extendedHessian, gaugeFixing, constantPoint, spinorSMul_I_torus, frameDeriv_fun_const,
        Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Quaternion.re_mul]
      ring_nf
      simp
    · funext y k
      simp only [extendedHessian, ht, Prod.fst_add, Pi.add_apply, h1]
      simp [gaugeDirection, frameDeriv_fun_const, Pi.zero_def]
    · funext y
      simp only [extendedHessian, ht, hX, Prod.fst_add, Prod.snd_add, Pi.add_apply, h2, h3]
      simp [gaugeDirection, spinorLinearisation, frameDeriv_fun_const, h0, constantPoint,
        Pi.zero_def, mul_comm r]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y
    simp [pathOperator, deformedHessian_zero, hlin, extendedTimeDeriv]
  · funext y k
    simp [pathOperator, deformedHessian_zero, hlin, extendedTimeDeriv]
  · funext y
    simp [pathOperator, deformedHessian_zero, hlin, extendedTimeDeriv]
    have hd : HasDerivAt (fun z => Real.exp (-(μ * s * z)) • p)
        ((Real.exp (-(μ * s * t)) * -(μ * s * 1)) • p) t :=
      ((((hasDerivAt_id t).const_mul (μ * s)).neg.exp).smul_const p)
    rw [hd.deriv]
    simp only [mul_one, ← add_smul]
    ring_nf
    simp

/-- On functions and one-forms of mean zero the extended operator at the constant point is the
Dirac operator of quaternions, left multiplication by the units. -/
theorem extendedHessian_forms (μ : ℝ) (p : ℍ[ℝ]) {ξ : FlatTorus 3 → ℝ}
    {b : FlatTorus 3 → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hm : ∀ k, ∫ z, b z k ∂haar 3 = 0) (y : FlatTorus 3) :
    formQuaternion (extendedHessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (constantPoint p) (ξ, (b, 0))) y =
      ∑ i, imQ (Pi.single i 1) * quaternionOf (-2 * frameDeriv torusFrame i ξ y)
        (fun k => frameDeriv torusFrame i (fun z => b z k) y) := by
  have hv : IsSmoothField (b, (0 : FlatTorus 3 → ℍ[ℝ])) := ⟨hb, contMDiff_const⟩
  have ht : toTangent (torusFrame (d := 3)) (constantPoint p) (b, 0) = (b, 0, 0) := by
    simp [toTangent]
    rfl
  have h1 := lineDerivative_fst (v := ((b, 0, 0) : Tangent (FlatTorus 3))) hv μ p y
  rw [← hessian_constantPoint] at h1
  simp only [hm, zero_div, add_zero] at h1
  simp only [formQuaternion, extendedHessian, ht, Prod.fst_add, Pi.add_apply]
  ext <;>
    simp [quaternionOf_components, h1, gaugeFixing, gaugeDirection,
      FlatTorus.frameDivergence_torusFrame, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- A positive obstructing vector points out of the blow-up: its normal component is never
positive, and is negative at some time. -/
theorem isObstructingVector_normal {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {ψ : ExtendedPath (FlatTorus 3)}
    (h : IsObstructingVector (fun _ => (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3))) ψ) :
    (∀ t, (toTangent (torusFrame (d := 3)) (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3))
        (ψ t).2).2.1 ≤ 0) ∧
      ∃ t, (toTangent (torusFrame (d := 3)) (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3))
        (ψ t).2).2.1 < 0 := by
  change IsObstructingVector (fun _ => constantPoint p) ψ at h
  change (∀ t, (toTangent (torusFrame (d := 3)) (constantPoint p) (ψ t).2).2.1 ≤ 0) ∧
      ∃ t, (toTangent (torusFrame (d := 3)) (constantPoint p) (ψ t).2).2.1 < 0
  obtain ⟨χ, -, -, hχ, hne, rfl⟩ := h
  have key : ∀ t, (toTangent (torusFrame (d := 3)) (constantPoint p)
      ((0 : FlatTorus 3 → Fin 3 → ℝ), fun _ => -χ t • p)).2.1 = -χ t := fun t => by
    simp [toTangent, constantPoint, frameVolume_torusFrame_eq_haar, inner_smul_right, hp]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
  exact ⟨fun t => (key t).trans_le (neg_nonpos.2 (hχ t)),
    t, (key t).trans_lt (neg_lt_zero.2 (lt_of_le_of_ne (hχ t) (Ne.symm ht)))⟩

/-- The outward normal itself is no obstructing vector, as it does not vanish at large times. -/
theorem not_isObstructingVector_const {p : ℍ[ℝ]} (hp : p ≠ 0) :
    ¬ IsObstructingVector (fun _ => (⟨0, 0, fun _ => p⟩ : BlownUp (FlatTorus 3)))
      (fun _ => (0, (0, fun _ => -p))) := by
  rintro ⟨χ, -, hs, -, -, h⟩
  have hχ (t : ℝ) : χ t ≠ 0 := fun h0 => hp (by
    simpa [h0] using congrFun (congrArg (fun x : Extended (FlatTorus 3) => x.2.2) (congrFun h t)) 0)
  exact noncompact_univ ℝ (eq_univ_of_forall (fun t => subset_tsupport χ (hχ t)) ▸ hs)

open FurtherTheory.RadialCube FurtherTheory.TorusCube in
/-- **A rigid trajectory has exactly one sign.**  On the flat three-torus some perturbation has an
irreducible trajectory from an unstable class to an irreducible one.  It and its ends have
orientations, where the direction of time orients the trajectory, and for these it has exactly one
sign. -/
theorem existsUnique_isTrajectorySign_torus :
    ∃ q : Field (FlatTorus 3) → Field (FlatTorus 3),
    ∃ a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) q,
    ∃ c ∈ irreducibleClasses isLocalFrameOn_torus (torusFrame 0) q,
    ∃ (γ : ℝ → BlownUp (FlatTorus 3))
      (b fα fβ : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))),
      IsTrajectory isLocalFrameOn_torus (torusFrame 0) q a c γ ∧
      IsRigidBorder isLocalFrameOn_torus (torusFrame 0) q γ b ∧
      ∃! σ, IsTrajectorySign isLocalFrameOn_torus (torusFrame 0) q γ b fα fβ σ := by
  obtain ⟨θ, hθ, h1⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 64 := ⟨1 / 64, by norm_num, le_rfl⟩
  have hs : unitI * 1 * unitI = -(1 : ℍ[ℝ]) := by rw [mul_one, unitI_mul_unitI]
  have hs' := hs.trans (neg_one_smul ℝ (1 : ℍ[ℝ])).symm
  have hm : ∀ k : Fin 3, (1 : Fin 3 → ℝ) k ^ 2 = 1 := fun _ => one_pow 2
  have hm0 : ∀ k : Fin 3, (1 : Fin 3 → ℝ) k ≠ 0 := fun _ => one_ne_zero
  have hR := finalRadius_pos hθ
  have hκ := coupling_mul_finalRadius_sq hθ
  have hb := radius_bound hθ h1
  have hR2 : finalRadius θ ^ 2 = 8 * θ * (1 + 2 * θ) := Real.sq_sqrt (by positivity)
  have hc (r : ℝ) (hr : 0 ≤ r) (h : (-1 + offset θ + coupling θ * r ^ 2) * r = 0) :=
    isCriticalPoint_radialCube_iff.2
      ⟨1, r, -1, 1, fun _ => one_pow 2, hr, norm_one, hs', h, rfl⟩
  have h0 := hc 0 le_rfl (mul_zero _)
  have h2 := hc (finalRadius θ) hR.le (by
    rw [hκ, offset]
    ring)
  obtain ⟨fα, hα⟩ := exists_isFraming_endOperator (β := offset θ) (κ := coupling θ) hm0 le_rfl
    norm_one hs' (by rw [offset]; intro h; linarith) (by nlinarith [Real.pi_gt_three])
  obtain ⟨fβ, hβ⟩ := exists_isFraming_endOperator (β := offset θ) (κ := coupling θ) hm0 hR.le
    norm_one hs' (by rw [mul_assoc, hκ, offset]; intro h; linarith) (by
      rw [hR2]; linarith [Real.pi_pos])
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign hθ h1 hm norm_one hs hα hβ
  have hr := isRigidBorder_radialPath hθ norm_one hs h1 hm
  have h3 := hε 0 (b := cubeBorder ![] (fun _ => 1) ![(0, 1)])
  simp only [add_zero] at h3
  obtain ⟨h4, h5⟩ := tendsto_radius hθ
  have hγ := isTrajectory_radialPath hθ norm_one hs hm ⟨h0, rfl⟩ ⟨h2, rfl⟩
  have ho : Supplements.OrientsTrajectory isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) (radialPath θ 1 1)
      (cubeBorder ![] (fun _ => 1) ![(0, 1)]) fα fβ :=
    ⟨datum.contMDiff_field, datum.field_ne_zero, ⟨_, _, hγ⟩, hr.1,
      ⟨_, h0, tendsToPoint_cubePoint tendsto_const_nhds h4 tendsto_const_nhds, hα⟩,
      _, h2, tendsToPoint_cubePoint tendsto_const_nhds h5 tendsto_const_nhds, hβ⟩
  exact ⟨_, Quot.mk _ ⟨_, h0⟩,
    (mem_unstableClasses_and_notMem_stableClasses hθ norm_one hs ⟨h0, rfl⟩).1,
    Quot.mk _ ⟨_, h2⟩,
    (mem_irreducibleClasses_and_notMem_unstableClasses hθ norm_one ⟨h2, rfl⟩).1,
    radialPath θ 1 1, _, fα, fβ, hγ, hr,
    ε, ⟨ho, ε, by rw [spareSign_of_m_eq_zero rfl, one_mul], (h3 hr rfl ε).2 rfl⟩,
    fun σ ⟨_, τ, hσ, hτ⟩ => by
      rw [hσ, spareSign_of_m_eq_zero rfl, one_mul, (h3 hr rfl τ).1 hτ]⟩

end Torus

end MonopoleFloer.OrientationSanity

end
