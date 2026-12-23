/-
The quadratic refinement that a spin structure gives on the flat two-torus.
-/
import Canon.Lemmas.Links2.SpinSign.RigidSign
import Canon.Lemmas.Manifold.FlatTorusTwoLoops
import Canon.Lemmas.SpinTQFT.Rigid.HomotopicCircleLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The quadratic refinement of a spin structure of the flat two-torus

The closed lines of the flat two-torus have the directions of the integral vectors.  The transport
of a spin structure in rigid form along the frames of such a line, its unit velocity and the normal,
is multiplicative in the vector, because the frames have a constant matrix and the line lifts to a
segment of the plane.  A line with coprime coordinates is a simple closed curve, so minus this value
is the value of Johnson's function on its class, and the function is a quadratic refinement of the
intersection form modulo two.  Every refinement comes from one spin structure: the loops of the
torus lift to paths between integral points, so two values determine the class of a structure, and
a framing that turns along the coordinate lines gives any two values.

## Main definitions and results

* `Manifold.FlatTorus.velocityCircle v`: the unit velocity frames along the closed line of the
  integral vector `v`.
* `Manifold.FlatTorus.exists_johnson`: the spin structures are the quadratic refinements.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold.FlatTorus

/-- The frames of the plane, carried to the torus, with constant matrix `A`. -/
def planeFrames (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    C(EuclideanSpace ℝ (Fin 2), OrientedFrameBundle (FlatTorus.orientation 2)) :=
  frameAt.comp ⟨fun x => (proj x, A), continuous_proj.prodMk continuous_const⟩

/-- The point of the plane with the integral coordinates `v`. -/
def integralPoint (v : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(v.1 : ℝ), (v.2 : ℝ)]

/-- The coordinates add. -/
theorem integralPoint_add (v w : ℤ × ℤ) :
    integralPoint (v + w) = integralPoint v + integralPoint w := by
  ext i
  fin_cases i <;> simp [integralPoint]

/-- Integral points lie over the origin. -/
theorem proj_integralPoint_add (v : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    proj (integralPoint v + x) = proj x := by
  have h : proj (integralPoint v) = 0 := by
    funext i
    fin_cases i
    · exact (AddCircle.coe_eq_zero_iff _).2 ⟨v.1, by simp [integralPoint]⟩
    · exact (AddCircle.coe_eq_zero_iff _).2 ⟨v.2, by simp [integralPoint]⟩
  rw [proj_add, h, zero_add]

/-- The segment from the origin to `x`. -/
def ray (x : EuclideanSpace ℝ (Fin 2)) : Path 0 x where
  toFun t := (t : ℝ) • x
  continuous_toFun := continuous_subtype_val.smul continuous_const
  source' := by simp
  target' := by simp

/-- The transport of frames with constant matrix is multiplicative on the integral points. -/
theorem toFun_ray_add (τ : PathTransport (OrientedFrameBundle (FlatTorus.orientation 2)) ℤˣ)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) (v w : ℤ × ℤ) :
    τ.toFun ((ray (integralPoint (v + w))).map (planeFrames A).continuous) =
      τ.toFun ((ray (integralPoint v)).map (planeFrames A).continuous) *
        τ.toFun ((ray (integralPoint w)).map (planeFrames A).continuous) := by
  let T : Path (integralPoint v) (integralPoint (v + w)) :=
    ((ray (integralPoint w)).map (f := fun x => integralPoint v + x)
      (continuous_const.add continuous_id)).cast (add_zero _).symm (integralPoint_add v w)
  have h : (ray (integralPoint (v + w))).Homotopic ((ray (integralPoint v)).trans T) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rw [τ.map_homotopic (h.map (planeFrames A)), Path.map_trans, τ.map_trans]
  refine congrArg _ (τ.toFun_congr _ _ fun t => ?_)
  show frameAt (proj (integralPoint v + _), A) = frameAt (proj _, A)
  rw [proj_integralPoint_add]

/-- The frames along the closed line of the integral vector `v`, with constant matrix `A`. -/
def lineCircle (v : ℤ × ℤ) (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) :=
  frameAt.comp ⟨fun z => ((fun i => (![v.1, v.2] i : ℤ) •
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z : FlatTorus 2), A),
    Continuous.prodMk (continuous_pi fun _ => (Homeomorph.continuous _).zsmul _) continuous_const⟩

/-- It is covered by a segment of the plane. -/
theorem lineCircle_apply (v : ℤ × ℤ)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) (t : ℝ) :
    lineCircle v A (Circle.exp (2 * Real.pi * t)) = planeFrames A (t • integralPoint v) := by
  have h : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  refine congrArg (fun x : FlatTorus 2 => frameAt (x, A)) (funext fun i => ?_)
  show (![v.1, v.2] i : ℤ) • _ = ((t • integralPoint v) i : AddCircle (1 : ℝ))
  rw [h]
  fin_cases i
  · simp [integralPoint, mul_comm, ← AddCircle.coe_zsmul]
  · simp [integralPoint, mul_comm, ← AddCircle.coe_zsmul]

/-- The transport along a closed line is that along the frames of a segment. -/
theorem toFun_lineCircle (τ : PathTransport (OrientedFrameBundle (FlatTorus.orientation 2)) ℤˣ)
    (v : ℤ × ℤ) (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    τ.toFun (FundamentalGroup.circleLoop (lineCircle v A)) =
      τ.toFun ((ray (integralPoint v)).map (planeFrames A).continuous) :=
  τ.toFun_congr _ _ fun t => lineCircle_apply v A t

/-- The transport along a closed line does not depend on the constant matrix of the frames. -/
theorem toFun_lineCircle_eq
    (τ : PathTransport (OrientedFrameBundle (FlatTorus.orientation 2)) ℤˣ)
    (v : ℤ × ℤ) (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    τ.toFun (FundamentalGroup.circleLoop (lineCircle v A)) =
      τ.toFun (FundamentalGroup.circleLoop (lineCircle v 1)) := by
  obtain ⟨δ⟩ := (Matrix.joinedIn_detPos_one A.2).joined_subtype
  refine τ.toFun_circleLoop_eq_of_homotopic
    { toContinuousMap := frameAt.comp ⟨fun x => ((fun i => (![v.1, v.2] i : ℤ) •
          (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm x.2 : FlatTorus 2), δ x.1),
        Continuous.prodMk (continuous_pi fun i =>
          ((Homeomorph.continuous _).comp continuous_snd).zsmul _)
          (δ.continuous.comp continuous_fst)⟩
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }
  · show frameAt (_, δ 0) = _
    rw [δ.source]
    rfl
  · show frameAt (_, δ 1) = _
    rw [δ.target]
    rfl

/-- The transport along the closed line of an integral vector is the product of the powers of those
along the two coordinate lines. -/
theorem toFun_lineCircle_eq_zpow
    (τ : PathTransport (OrientedFrameBundle (FlatTorus.orientation 2)) ℤˣ) (v : ℤ × ℤ)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    τ.toFun (FundamentalGroup.circleLoop (lineCircle v A)) =
      τ.toFun (FundamentalGroup.circleLoop (lineCircle (1, 0) 1)) ^ v.1 *
        τ.toFun (FundamentalGroup.circleLoop (lineCircle (0, 1) 1)) ^ v.2 := by
  let φ : ℤ × ℤ →+ Additive ℤˣ := AddMonoidHom.mk' (fun v => Additive.ofMul
    (τ.toFun (FundamentalGroup.circleLoop (lineCircle v 1)))) fun v w => by
      rw [toFun_lineCircle, toFun_lineCircle, toFun_lineCircle, toFun_ray_add]
      rfl
  have h : φ v = v.1 • φ (1, 0) + v.2 • φ (0, 1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    simp
  exact (toFun_lineCircle_eq τ v A).trans h

/-- A loop at the origin of the torus lifts to a path from the origin to an integral point. -/
theorem exists_lift_loop (γ : Path (0 : FlatTorus 2) 0) :
    ∃ (v : ℤ × ℤ) (δ : Path (0 : EuclideanSpace ℝ (Fin 2)) (integralPoint v)),
      ∀ t, proj (δ t) = γ t := by
  let c : Fin 2 → C(unitInterval, AddCircle (1 : ℝ)) := fun i =>
    ⟨fun t => γ t i, (continuous_apply i).comp γ.continuous⟩
  have h0 : ∀ i, c i 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := fun i => congrFun γ.source i
  have h1 : ∀ i, c i 1 = 0 := fun i => congrFun γ.target i
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let Γ : Fin 2 → C(unitInterval, ℝ) := fun i => cov.liftPath (c i) 0 (h0 i)
  have hΓ : ∀ i t, ((Γ i t : ℝ) : AddCircle (1 : ℝ)) = γ t i := fun i t =>
    congrFun (cov.liftPath_lifts (c i) 0 (h0 i)) t
  have hend : ∀ i, ∃ n : ℤ, (n : ℝ) = Γ i 1 := fun i => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 ((hΓ i 1).trans (h1 i))
    exact ⟨n, by simpa using hn⟩
  choose n hn using hend
  refine ⟨(n 0, n 1), ⟨⟨fun t => !₂[Γ 0 t, Γ 1 t], ?_⟩, ?_, ?_⟩, fun t => funext fun i => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Γ 0).continuous
    · exact (Γ 1).continuous
  · ext i
    fin_cases i
    · exact cov.liftPath_zero (c 0) 0 (h0 0)
    · exact cov.liftPath_zero (c 1) 0 (h0 1)
  · ext i
    fin_cases i
    · exact (hn 0).symm
    · exact (hn 1).symm
  · fin_cases i
    · exact hΓ 0 t
    · exact hΓ 1 t

/-- Structures with the same transport along the two coordinate lines give the same spin
structure. -/
theorem spinStructure_eq_of_lineCircle [ConnectedSpace (FlatTorus 2)]
    {q q' : RigidSpinStructure (FlatTorus.orientation 2)}
    (h₁ : q.toFun (FundamentalGroup.circleLoop (lineCircle (1, 0) 1)) =
      q'.toFun (FundamentalGroup.circleLoop (lineCircle (1, 0) 1)))
    (h₂ : q.toFun (FundamentalGroup.circleLoop (lineCircle (0, 1) 1)) =
      q'.toFun (FundamentalGroup.circleLoop (lineCircle (0, 1) 1))) :
    q.spinStructure (frameAt (0, 1)) = q'.spinStructure (frameAt (0, 1)) := by
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq (q.spinStructure (frameAt (0, 1)))
    (q'.spinStructure (frameAt (0, 1)))
  have key : α = 1 := by
    ext g
    induction g using Quotient.inductionOn with
    | h γ =>
      obtain ⟨v, δ, hδ⟩ := exists_lift_loop γ
      let s : C(FlatTorus 2, OrientedFrameBundle (FlatTorus.orientation 2)) :=
        frameAt.comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
      have hs : ∀ r : RigidSpinStructure (FlatTorus.orientation 2),
          r.toFun (γ.map s.continuous) =
            r.toFun (FundamentalGroup.circleLoop (lineCircle v 1)) := fun r => by
        refine Eq.trans ?_ (toFun_lineCircle r.transport v 1).symm
        refine (r.transport.toFun_congr (γ.map s.continuous)
          (δ.map (planeFrames 1).continuous) fun t => ?_).trans
            (r.transport.map_homotopic
              (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic _ _) (planeFrames 1)))
        exact congrArg (fun x : FlatTorus 2 => frameAt (x, 1)) (hδ t).symm
      have e := congrArg (fun σ : SpinStructureB (FlatTorus.orientation 2) (frameAt (0, 1)) =>
        σ.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map s.continuous)))) hα
      have e' : q.toFun (γ.map s.continuous) * α ⟦γ⟧ = q'.toFun (γ.map s.continuous) := e
      have h3 : q.toFun (γ.map s.continuous) = q'.toFun (γ.map s.continuous) := by
        rw [hs, hs]
        have a := toFun_lineCircle_eq_zpow q.transport v 1
        have b := toFun_lineCircle_eq_zpow q'.transport v 1
        simp only [RigidSpinStructure.transport_toFun] at a b
        rw [a, b, h₁, h₂]
      rw [h3, mul_eq_left] at e'
      exact congrArg Units.val e'
  rw [← hα, key]
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  exact (mul_one _).symm

/-- Along the two coordinate lines the transports of a structure can be any signs. -/
theorem exists_lineCircle_eq (a b : ℤˣ) :
    ∃ q : RigidSpinStructure (FlatTorus.orientation 2),
      q.toFun (FundamentalGroup.circleLoop (lineCircle (1, 0) 1)) = a ∧
        q.toFun (FundamentalGroup.circleLoop (lineCircle (0, 1) 1)) = b := by
  obtain ⟨τ, hτr, hτl⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  let k : ℤˣ → ℕ := fun u => if u = 1 then 0 else 1
  let c : C(FlatTorus 2, Circle) :=
    ⟨fun x => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x 0) ^ k a *
        AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x 1) ^ k b,
      (((Homeomorph.continuous _).comp (continuous_apply 0)).pow _).mul
        (((Homeomorph.continuous _).comp (continuous_apply 1)).pow _)⟩
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let R : C(OrientedFrameBundle (FlatTorus.orientation 2), ↥(Matrix.DetPos (Fin 3))) :=
    ((Matrix.rotationLoop (1 : Fin 3) 2 h12).comp c).comp OrientedFrameBundle.proj
  let q : RigidSpinStructure (FlatTorus.orientation 2) :=
    .ofTransport (τ.comap (R * frameMatrix)) fun p i j h =>
      (τ.toFun_congr _ _ fun t => by
        show R _ * frameMatrix (OrientedFrameBundle.rotationLoop p i j h _) = _
        rw [frameMatrix_rotationLoop, ← mul_assoc]
        rfl).trans (hτr (R p * frameMatrix p) (blockIndex i).succ (blockIndex j).succ
          fun e => h (blockIndex.injective (Fin.succ_injective _ e)))
  have hP : ∀ v z, frameMatrix (lineCircle v 1 z) = 1 := fun v z => Subtype.ext <| by
    show Matrix.succBlock ((vectorsMatrix (frameAt (_, 1))).submatrix
      blockIndex.symm blockIndex.symm) = 1
    erw [vectorsMatrix_frameAt]
    show Matrix.succBlock ((1 : Matrix _ _ ℝ).submatrix blockIndex.symm blockIndex.symm) = 1
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
      simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero]
  have hval : ∀ (v : ℤ × ℤ) (u : ℤˣ),
      (∀ z, c (OrientedFrameBundle.proj (lineCircle v 1 z)) = z ^ k u) →
        q.toFun (FundamentalGroup.circleLoop (lineCircle v 1)) = u := fun v u hc => by
    have hR : ∀ z, R (lineCircle v 1 z) * frameMatrix (lineCircle v 1 z) =
        Matrix.rotationLoop (1 : Fin 3) 2 h12 (z ^ k u) := fun z => by
      rw [hP, mul_one]
      exact congrArg (Matrix.rotationLoop (1 : Fin 3) 2 h12) (hc z)
    rcases Int.units_eq_one_or u with rfl | rfl
    · refine (τ.toFun_congr _ (Path.refl 1) fun t => (hR _).trans ?_).trans (τ.map_refl 1)
      simp [k, Matrix.rotationLoop_one]
    · refine (τ.toFun_congr _ _ fun t => (hR _).trans ?_).trans (hτl 1 1 2 h12)
      rw [show k (-1) = 1 from if_neg (by decide), pow_one]
      exact (mul_one _).symm
  have hc : ∀ (v : ℤ × ℤ) z, c (OrientedFrameBundle.proj (lineCircle v 1 z)) =
      AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (v.1 • (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) ^ k a *
        AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
          (v.2 • (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) ^ k b :=
    fun _ _ => rfl
  refine ⟨q, hval _ _ fun z => ?_, hval _ _ fun z => ?_⟩
  · rw [hc, one_zsmul, zero_zsmul, Homeomorph.apply_symm_apply]
    simp [AddCircle.homeomorphCircle_apply]
  · rw [hc, one_zsmul, zero_zsmul, Homeomorph.apply_symm_apply]
    simp [AddCircle.homeomorphCircle_apply]

/-- The unit velocity frames along the closed line of the integral vector `v`: the unit vector in
the direction of `v` and the normal to its left. -/
def velocityCircle (v : ℤ × ℤ) : C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) :=
  lineCircle v (Matrix.rotationLoop firstIndex secondIndex firstIndex_ne_secondIndex
    (Circle.exp (Complex.arg ⟨v.1, v.2⟩)))

/-- The frame at the time `t` is at the image of `t v`, and `v` is its first vector times the length
of `v`. -/
theorem velocityCircle_apply (v : ℤ × ℤ) (t : ℝ) :
    (velocityCircle v (Circle.exp (2 * Real.pi * t))).1.1 = proj (t • integralPoint v) ∧
      ‖integralPoint v‖ • (((velocityCircle v (Circle.exp (2 * Real.pi * t))).1.2 firstIndex).2 :
        EuclideanSpace ℝ (Fin 2)) = integralPoint v := by
  refine ⟨congrArg (fun p => p.1.1) (lineCircle_apply v _ t), ?_⟩
  set w : ℂ := ⟨v.1, v.2⟩ with hw
  show ‖integralPoint v‖ • ∑ j, Matrix.planeRotation firstIndex secondIndex
    ((Circle.exp (Complex.arg w) : Circle) : ℂ) j firstIndex • frameBasis (d := 2) j = _
  have h0 : frameBasis (d := 2) (blockIndex.symm 0) = EuclideanSpace.single 0 1 := by
    simp [frameBasis, blockIndex]
  have h1 : frameBasis (d := 2) (blockIndex.symm 1) = EuclideanSpace.single 1 1 := by
    simp [frameBasis, blockIndex]
  have hn : ‖integralPoint v‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two]
    simp [integralPoint, hw]
  rw [← blockIndex.symm.sum_comp, Fin.sum_univ_two, h0, h1, hn]
  ext i
  fin_cases i
  · simp [Matrix.planeRotation_apply, firstIndex, secondIndex, integralPoint]
    rfl
  · simp [Matrix.planeRotation_apply, firstIndex, secondIndex, integralPoint]
    rfl

/-- **Johnson's theorem** on the flat two-torus.  Minus the value on the velocity frames of the
simple closed lines is a quadratic refinement of the intersection form modulo two, and this is a
bijection between spin structures and refinements. -/
theorem exists_johnson [ConnectedSpace (FlatTorus 2)] :
    ∃ J : RigidSpinStructure (FlatTorus.orientation 2) → ZMod 2 × ZMod 2 → ℤˣ,
      (∀ (q : RigidSpinStructure (FlatTorus.orientation 2)) (v : ℤ × ℤ), IsCoprime v.1 v.2 →
        q.toFun (FundamentalGroup.circleLoop (velocityCircle v)) = -J q (v.1, v.2)) ∧
      Set.range J =
        {Q | ∀ x y, Q (x + y) = Q x * Q y * (-1) ^ (x.1 * y.2 + x.2 * y.1 : ZMod 2).val} ∧
      ∀ q q', J q = J q' ↔
        q.spinStructure (frameAt (0, 1)) = q'.spinStructure (frameAt (0, 1)) := by
  let F : ℤˣ → ℤˣ → ZMod 2 × ZMod 2 → ℤˣ := fun a b x =>
    a ^ x.1.val * b ^ x.2.val * (-1) ^ (x.1 * x.2 + x.1 + x.2 : ZMod 2).val
  have hF : ∀ a b x y, F a b (x + y) =
      F a b x * F a b y * (-1) ^ (x.1 * y.2 + x.2 * y.1 : ZMod 2).val := by decide
  have hneg : ∀ a b x, x ≠ 0 → a ^ x.1.val * b ^ x.2.val = -F a b x := by decide
  have hpow : ∀ (a : ℤˣ) (m : ℤ), a ^ m = a ^ (m : ZMod 2).val := fun a m => by
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · have h : ((2 * k : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [h, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow]
      exact (pow_zero a).symm
    · have h : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rw [h, zpow_add_one, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow, one_mul]
      exact (pow_one a).symm
  refine ⟨fun q => F (q.toFun (FundamentalGroup.circleLoop (lineCircle (1, 0) 1)))
    (q.toFun (FundamentalGroup.circleLoop (lineCircle (0, 1) 1))), fun q v hv => ?_, ?_,
    fun q q' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (toFun_lineCircle_eq_zpow q.transport v _).trans ?_
    rw [hpow, hpow _ v.2]
    refine hneg _ _ ((v.1 : ZMod 2), (v.2 : ZMod 2)) fun h0 => ?_
    have h1 : (2 : ℤ) ∣ v.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd v.1 2).1 (congrArg Prod.fst h0)
    have h2 : (2 : ℤ) ∣ v.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd v.2 2).1 (congrArg Prod.snd h0)
    exact absurd (hv.isUnit_of_dvd' h1 h2) (by decide)
  · refine Set.Subset.antisymm ?_ fun Q hQ => ?_
    · rintro _ ⟨q, rfl⟩
      exact hF _ _
    · obtain ⟨q, h1, h2⟩ := exists_lineCircle_eq (-Q (1, 0)) (-Q (0, 1))
      refine ⟨q, ?_⟩
      simp only [h1, h2]
      have key : ∀ Q : ZMod 2 × ZMod 2 → ℤˣ, (∀ x y, Q (x + y) =
          Q x * Q y * (-1) ^ (x.1 * y.2 + x.2 * y.1 : ZMod 2).val) →
            F (-Q (1, 0)) (-Q (0, 1)) = Q := by
        decide
      exact key Q hQ
  · have key : ∀ a b a' b', F a b (1, 0) = F a' b' (1, 0) → F a b (0, 1) = F a' b' (0, 1) →
        a = a' ∧ b = b' := by decide
    obtain ⟨h1, h2⟩ := key _ _ _ _ (congrFun h (1, 0)) (congrFun h (0, 1))
    exact spinStructure_eq_of_lineCircle h1 h2
  · have key : ∀ v, q.toFun (FundamentalGroup.circleLoop (lineCircle v 1)) =
        q'.toFun (FundamentalGroup.circleLoop (lineCircle v 1)) := fun v => by
      obtain ⟨δ⟩ := OrientedFrameBundle.joined (frameAt (0, 1)) (lineCircle v 1 1)
      have hg : FundamentalGroup.RepresentsLoop
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
            (FundamentalGroup.circleClass (lineCircle v 1))) (lineCircle v 1) :=
        ⟨δ, MulEquiv.apply_symm_apply _ _⟩
      rw [← RigidSpinStructure.spinStructure_apply_of_representsLoop (σ := q) hg,
        ← RigidSpinStructure.spinStructure_apply_of_representsLoop (σ := q') hg, h]
    simp only [key]

end Manifold.FlatTorus

end
