import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.QuaternionLoops
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceSpace
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity

/-!
# The turning of the frames along the attaching circles of the trace

Space is carried to the unit sphere of `ℍ`, and a framed knot to the closed curve of triples made
of the inward radius, the velocity and the framing; it turns oddly exactly when the framing number
is even. So the differential of attaching a handle of even framing extends over the handle.

## Main results

* `Canon.RokhlinTrace.hasOddTurn_sphereTriple_iff`
* `Canon.RokhlinTrace.exists_handleData`
-/

noncomputable section

open Set Metric Function Topology Module Quaternion
open scoped Quaternion Real Manifold ContDiff

namespace Canon

namespace SpinBall

/-- Deformations of closed curves of independent triples keep and reflect oddness. -/
theorem hasOddTurn_iff_of_homotopy {F : ℝ × ℝ → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (hc : Continuous F)
    (hi : ∀ p, LinearIndependent ℝ ![(F p).1, (F p).2.1, (F p).2.2])
    (hper : ∀ s, Periodic (fun t => F (s, t)) 1) :
    HasOddTurn (fun t => F (0, t)) ↔ HasOddTurn fun t => F (1, t) := by
  refine ⟨fun h => h.of_homotopy hc hi hper, fun h => ?_⟩
  have := HasOddTurn.of_homotopy (F := fun p => F (1 - p.1, p.2))
    (hc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)) (fun p => hi _)
    (fun s t => hper (1 - s) t) (by simpa using h)
  simpa using this

theorem linearIndependent_triple_iff {u v w : ℍ[ℝ]} :
    LinearIndependent ℝ ![u, v, w] ↔
      ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b c e
    have := h ![a, b, c] (by simpa [Fin.sum_univ_three] using e)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g e i
    obtain ⟨h0, h1, h2⟩ := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using e)
    fin_cases i <;> assumption

variable {u v w : ℝ → ℍ[ℝ]}

/-- A turn in the plane of the first and last vectors keeps oddness. -/
theorem hasOddTurn_outerTurn (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hu1 : Periodic u 1) (hv1 : Periodic v 1) (hw1 : Periodic w 1)
    (hi : ∀ t, LinearIndependent ℝ ![u t, v t, w t]) (θ : ℝ) :
    HasOddTurn (fun t => (u t, v t, w t)) ↔ HasOddTurn fun t =>
      (Real.cos θ • u t + Real.sin θ • w t, v t, -Real.sin θ • u t + Real.cos θ • w t) := by
  have h := hasOddTurn_iff_of_homotopy (F := fun p : ℝ × ℝ =>
    (Real.cos (p.1 * θ) • u p.2 + Real.sin (p.1 * θ) • w p.2, v p.2,
      -Real.sin (p.1 * θ) • u p.2 + Real.cos (p.1 * θ) • w p.2)) (by fun_prop) (fun p => ?_)
    fun s t => by simp only [hu1 t, hv1 t, hw1 t]
  · simpa using h
  refine linearIndependent_triple_iff.2 fun a b c e => ?_
  obtain ⟨h1, hb, h3⟩ := linearIndependent_triple_iff.1 (hi p.2)
    (a * Real.cos (p.1 * θ) - c * Real.sin (p.1 * θ)) b
    (a * Real.sin (p.1 * θ) + c * Real.cos (p.1 * θ)) (by linear_combination (norm := module) e)
  have := Real.cos_sq_add_sin_sq (p.1 * θ)
  exact ⟨by linear_combination Real.cos (p.1 * θ) * h1 + Real.sin (p.1 * θ) * h3 - a * this, hb,
    by linear_combination Real.cos (p.1 * θ) * h3 - Real.sin (p.1 * θ) * h1 - c * this⟩

/-- A turn in the plane of the last two vectors keeps oddness. -/
theorem hasOddTurn_tailTurn (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hu1 : Periodic u 1) (hv1 : Periodic v 1) (hw1 : Periodic w 1)
    (hi : ∀ t, LinearIndependent ℝ ![u t, v t, w t]) (θ : ℝ) :
    HasOddTurn (fun t => (u t, v t, w t)) ↔ HasOddTurn fun t =>
      (u t, Real.cos θ • v t + Real.sin θ • w t, -Real.sin θ • v t + Real.cos θ • w t) := by
  have h := hasOddTurn_iff_of_homotopy (F := fun p : ℝ × ℝ =>
    (u p.2, Real.cos (p.1 * θ) • v p.2 + Real.sin (p.1 * θ) • w p.2,
      -Real.sin (p.1 * θ) • v p.2 + Real.cos (p.1 * θ) • w p.2)) (by fun_prop) (fun p => ?_)
    fun s t => by simp only [hu1 t, hv1 t, hw1 t]
  · simpa using h
  refine linearIndependent_triple_iff.2 fun a b c e => ?_
  obtain ⟨ha, h1, h3⟩ := linearIndependent_triple_iff.1 (hi p.2) a
    (b * Real.cos (p.1 * θ) - c * Real.sin (p.1 * θ))
    (b * Real.sin (p.1 * θ) + c * Real.cos (p.1 * θ)) (by linear_combination (norm := module) e)
  have := Real.cos_sq_add_sin_sq (p.1 * θ)
  exact ⟨ha, by linear_combination Real.cos (p.1 * θ) * h1 + Real.sin (p.1 * θ) * h3 - b * this,
    by linear_combination Real.cos (p.1 * θ) * h3 - Real.sin (p.1 * θ) * h1 - c * this⟩

/-- Positive factors keep oddness. -/
theorem hasOddTurn_scale (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hu1 : Periodic u 1) (hv1 : Periodic v 1) (hw1 : Periodic w 1)
    (hi : ∀ t, LinearIndependent ℝ ![u t, v t, w t]) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    HasOddTurn (fun t => (u t, v t, w t)) ↔
      HasOddTurn fun t => (a • u t, b • v t, c • w t) := by
  have h := hasOddTurn_iff_of_homotopy (F := fun p : ℝ × ℝ =>
    (Real.exp (p.1 * Real.log a) • u p.2, Real.exp (p.1 * Real.log b) • v p.2,
      Real.exp (p.1 * Real.log c) • w p.2)) (by fun_prop) (fun p => ?_)
    fun s t => by simp only [hu1 t, hv1 t, hw1 t]
  · simpa [Real.exp_log ha, Real.exp_log hb, Real.exp_log hc] using h
  refine linearIndependent_triple_iff.2 fun x y z e => ?_
  have := linearIndependent_triple_iff.1 (hi p.2) (x * Real.exp (p.1 * Real.log a))
    (y * Real.exp (p.1 * Real.log b)) (z * Real.exp (p.1 * Real.log c))
    (by simpa [smul_smul] using e)
  simpa [(Real.exp_pos _).ne'] using this

end SpinBall

namespace RokhlinTrace

open SpinBall

/-- Four-space as the quaternions, the south pole being `1` and the sphere there space. -/
def southEquiv : V ≃L[ℝ] ℍ[ℝ] :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (0 : ℍ[ℝ]) + (-v 3) • 1 + (v 0 / 2) • qI + (v 1 / 2) • qJ +
        (v 2 / 2) • (qI * qJ)
      invFun := fun q => !₂[2 * q.imI, 2 * q.imJ, 2 * q.imK, -q.re]
      map_add' := fun x y => by simp only [PiLp.add_apply]; module
      map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module
      left_inv := fun v => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun q => by ext <;> simp }

theorem southEquiv_apply (v : V) : southEquiv v = (0 : ℍ[ℝ]) + (-v 3) • 1 + (v 0 / 2) • qI +
    (v 1 / 2) • qJ + (v 2 / 2) • (qI * qJ) :=
  rfl

/-- A point of space on the unit sphere of four-space. -/
def spherePoint (x : EuclideanSpace ℝ (Fin 3)) : V :=
  (toSphereThree x : V)

theorem contDiff_spherePoint : ContDiff ℝ ∞ spherePoint :=
  contDiff_coe_toSphereThree

theorem norm_spherePoint (x : EuclideanSpace ℝ (Fin 3)) : ‖spherePoint x‖ = 1 :=
  norm_eq_of_mem_sphere _

theorem injective_fderiv_spherePoint (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ spherePoint x) := by
  have hgd := differentiableAt_stereographicExtension (coe_toSphereThree_three_ne_one x)
  have hgf : (stereographicExtension ∘ spherePoint) = id := funext ofSphereThree_toSphereThree
  have hid := (hgd.hasFDerivAt.comp x
    ((contDiff_spherePoint.differentiable (by simp)) x).hasFDerivAt
    ).unique ((hasFDerivAt_id x).congr_of_eventuallyEq (.of_forall (congrFun hgf)))
  exact fun a b hab => by
    simpa using (DFunLike.congr_fun hid a).symm.trans
      ((congrArg _ hab).trans (DFunLike.congr_fun hid b))

/-- The radius is orthogonal to the sphere. -/
theorem inner_spherePoint_fderiv (x a : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (spherePoint x) (fderiv ℝ spherePoint x a) = 0 := by
  have hd := ((contDiff_spherePoint.differentiable (by simp)) x).hasFDerivAt
  have h1 : HasFDerivAt (fun y => ‖spherePoint y‖ ^ 2)
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := by
    simpa [norm_spherePoint] using hasFDerivAt_const (1 : ℝ) x
  simpa using DFunLike.congr_fun (hd.norm_sq.unique h1) a

/-- The inward radius and two vectors of the sphere. -/
def sphereTriple (x a b : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] :=
  (southEquiv (-spherePoint x), southEquiv (fderiv ℝ spherePoint x a),
    southEquiv (fderiv ℝ spherePoint x b))

theorem linearIndependent_sphereTriple {x a b : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ
      ![(sphereTriple x a b).1, (sphereTriple x a b).2.1, (sphereTriple x a b).2.2] := by
  refine linearIndependent_triple_iff.2 fun p q r e => ?_
  simp only [sphereTriple, ← map_smul, ← map_add, EmbeddingLike.map_eq_zero_iff] at e
  have hp : p = 0 := by
    have := congrArg (inner ℝ (spherePoint x)) e
    simpa [inner_add_right, inner_smul_right, inner_spherePoint_fderiv, inner_neg_right,
      norm_spherePoint] using this
  rw [hp, zero_smul, zero_add] at e
  replace e : fderiv ℝ spherePoint x (q • a + r • b) = fderiv ℝ spherePoint x 0 := by simpa using e
  exact ⟨hp, LinearIndependent.pair_iff.1 h q r (injective_fderiv_spherePoint x e)⟩

/-- At the origin the triple is that of space. -/
theorem sphereTriple_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    sphereTriple 0 a b = (-1, spaceQuaternion a, spaceQuaternion b) := by
  have hd : fderiv ℝ spherePoint 0 = doubleInclusion :=
    hasFDerivAt_coe_toSphereThree_zero.fderiv
  simp only [sphereTriple, hd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [southEquiv_apply, spherePoint, toSphereThree, SphereThree.mk', sqLength]
  all_goals
    simp only
    ext <;> simp [southEquiv_apply, doubleInclusion_apply, spaceQuaternion_re, spaceQuaternion_imI,
      spaceQuaternion_imJ, spaceQuaternion_imK]

theorem continuous_sphereTriple {X : Type*} [TopologicalSpace X]
    {x a b : X → EuclideanSpace ℝ (Fin 3)} (hx : Continuous x) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun p => sphereTriple (x p) (a p) (b p) := by
  have hD := (contDiff_spherePoint.continuous_fderiv (by simp)).comp hx
  exact (southEquiv.continuous.comp (contDiff_spherePoint.continuous.comp hx).neg).prodMk
    ((southEquiv.continuous.comp (hD.clm_apply ha)).prodMk
      (southEquiv.continuous.comp (hD.clm_apply hb)))

/-- The triples of a framed knot on the sphere turn oddly exactly for even framing. -/
theorem hasOddTurn_sphereTriple_iff (K : SpatialFramedLink) (i : Fin K.numComponents) :
    HasOddTurn (fun t => sphereTriple (K.curve i t) (deriv (K.curve i) t) (K.framing i t)) ↔
      Even (K.framingNumber i) := by
  have hx : Continuous (K.curve i) := (K.smooth i).continuous
  have hT : Continuous (deriv (K.curve i)) := (K.smooth i).continuous_deriv (by simp)
  have hν : Continuous (K.framing i) := (K.isFraming i).smooth.continuous
  have hT1 : Periodic (deriv (K.curve i)) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext (K.periodic i))
  have hν1 : Periodic (K.framing i) 1 := (K.isFraming i).periodic
  have hind := K.linearIndependent_deriv_framing i
  have h₀ := hasOddTurn_iff_of_homotopy (F := fun p : ℝ × ℝ =>
      sphereTriple (p.1 • K.curve i p.2) (deriv (K.curve i) p.2) (K.framing i p.2))
    (continuous_sphereTriple (continuous_fst.smul (hx.comp continuous_snd)) (hT.comp continuous_snd)
      (hν.comp continuous_snd)) (fun p => linearIndependent_sphereTriple (hind p.2))
    fun s t => by
      show sphereTriple (s • K.curve i (t + 1)) (deriv (K.curve i) (t + 1))
        (K.framing i (t + 1)) = sphereTriple (s • K.curve i t) _ _
      rw [K.periodic i t, hT1 t, hν1 t]
  simp only [zero_smul, one_smul, sphereTriple_zero] at h₀
  rw [← h₀]
  set A := fun t => spaceQuaternion (deriv (K.curve i) t)
  set B := fun t => spaceQuaternion (K.framing i t)
  have hA : Continuous A := spaceQuaternion.continuous.comp hT
  have hB : Continuous B := spaceQuaternion.continuous.comp hν
  have hA1 : Periodic A 1 := fun t => congrArg (fun v => spaceQuaternion v) (hT1 t)
  have hB1 : Periodic B 1 := fun t => congrArg (fun v => spaceQuaternion v) (hν1 t)
  have hneg : ∀ t, LinearIndependent ℝ ![(-1 : ℍ[ℝ]), A t, B t] := fun t => by
    refine linearIndependent_triple_iff.2 fun a b c e => ?_
    have := linearIndependent_triple_iff.1
      (linearIndependent_one_spaceQuaternion (hind t)) (-a) b c (by simpa using e)
    simpa using this
  have h₁ : HasOddTurn (fun t => ((-1 : ℍ[ℝ]), A t, B t)) ↔
      HasOddTurn fun t => ((-1 : ℍ[ℝ]), B t, -A t) := by
    simpa using hasOddTurn_tailTurn continuous_const hA hB (fun _ => rfl) hA1 hB1 hneg (π / 2)
  have h₂ : HasOddTurn (fun t => ((-1 : ℍ[ℝ]), B t, -A t)) ↔
      HasOddTurn fun t => ((1 : ℍ[ℝ]), B t, A t) := by
    simpa using hasOddTurn_outerTurn (u := fun _ => (-1 : ℍ[ℝ])) continuous_const hB hA.neg
      (fun _ => rfl) hB1
      (fun t => congrArg Neg.neg (hA1 t)) (fun t => linearIndependent_triple_iff.2 fun a b c e => by
        have := linearIndependent_triple_iff.1 (hneg t) a (-c) b (by
          simp only [Pi.neg_apply] at e ⊢
          linear_combination (norm := module) e)
        exact ⟨this.1, this.2.2, neg_eq_zero.1 this.2.1⟩) π
  rw [h₁, h₂]
  -- the parity of the frame of the knot
  let G : SpatialFramedLink :=
    ⟨⟨1, fun _ => K.curve i, fun _ => K.smooth i, fun _ => K.periodic i, fun _ => K.deriv_ne_zero i,
      fun a b s t e => ⟨Subsingleton.elim a b, (K.eq_imp i i s t e).2⟩⟩,
      fun _ => K.framing i, fun _ => K.isFraming i⟩
  obtain ⟨a, ha⟩ := exists_continuousMap_circle (S := Unit)
    ⟨fun y => K.framing i y.2, hν.comp continuous_snd⟩ fun _ => hν1
  obtain ⟨b, hb⟩ := exists_continuousMap_circle (S := Unit)
    ⟨fun y => deriv (K.curve i) y.2, hT.comp continuous_snd⟩ fun _ => hT1
  let a' := a.comp ⟨fun z => ((), z), by fun_prop⟩
  let b' := b.comp ⟨fun z => ((), z), by fun_prop⟩
  have hab : ∀ z, LinearIndependent ℝ ![a' z, b' z] := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [show s = 2 * π * (s / (2 * π)) by field_simp]
    show LinearIndependent ℝ ![a ((), _), b ((), _)]
    rw [ha, hb]
    exact LinearIndependent.pair_symm_iff.1 (hind _)
  have hp := G.parity_frame_eq rfl ⟨0, Nat.one_pos⟩ a' b' hab (fun t => ha () t) fun t => hb () t
  have hcl : loopHomologyClass (spacePairMap a' b' hab) =
      closedCurveClass (spacePairMap a' b' hab) := by
    rw [loopHomologyClass, hurewiczHom_eq_toHomology]
    rfl
  rw [hcl] at hp
  have hfp : ∀ t, (spacePairMap a' b' hab (Circle.exp (2 * π * t))).1 =
      framePair 1 (B t) (A t) := fun t => by
    show framePair 1 (spaceQuaternion (a ((), _))) (spaceQuaternion (b ((), _))) = _
    rw [ha, hb]
    rfl
  have hG : G.framingNumber ⟨0, Nat.one_pos⟩ = K.framingNumber i := rfl
  rw [hG] at hp
  constructor
  · rintro ⟨δ, hδ, h⟩
    have e : δ = spacePairMap a' b' hab := ContinuousMap.ext fun z => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [show s = 2 * π * (s / (2 * π)) by field_simp]
      exact Subtype.ext ((hδ _).trans (hfp _).symm)
    rw [e, hp] at h
    simpa using (ZMod.intCast_eq_zero_iff_even).1 (add_left_cancel (h.trans (add_zero _).symm))
  · intro h
    exact ⟨_, hfp, by rw [hp, ZMod.intCast_eq_zero_iff_even.2 h, add_zero]⟩

/-! ### The attaching differential -/

/-- The quaternions as the coordinates of a handle. -/
def handleEquiv : ℍ[ℝ] ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩)
      invFun := fun p => (0 : ℍ[ℝ]) + p.1.re • 1 + p.1.im • qI + p.2.re • qJ + p.2.im • (qI * qJ)
      map_add' := fun x y => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
      map_smul' := fun c x => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
      left_inv := fun q => by ext <;> simp
      right_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp }

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- In the coordinates of a handle attaching is a local diffeomorphism off the cocore. -/
theorem contDiffAt_attach_handlePoint (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (attach τ ∘ handlePoint i) p ∧
      Bijective (fderiv ℝ (attach τ ∘ handlePoint i) p) := by
  have hb : handlePoint i p ∈ handleDomain L.numComponents := by
    show (handleCoord _).1 ≠ 0
    rwa [handleCoord_handlePoint]
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (handlePoint i) p := by
    refine (isLocalDiffeomorph_handleCoord (handlePoint i p)).of_comp
      (contMDiff_handlePoint i).continuous.continuousAt ?_
    refine ((Diffeomorph.refl 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
      (.of_forall fun q => handleCoord_handlePoint i q)
  have h₂ := h₁.comp _ _ (isLocalDiffeomorphAt_attach h hb)
  refine ⟨contMDiffAt_iff_contDiffAt.1 h₂.contMDiffAt, ?_⟩
  have := bijective_differential h₂ (by simp)
  rwa [differential, mfderiv_eq_fderiv] at this

/-- Attaching at a point of the tube, in the coordinates of the handle. -/
theorem attach_handlePoint_tube (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ)
    {s : ℝ} (hs : 0 < s) (w : ℂ) :
    attach τ (handlePoint i ((s : ℂ) * unitPoint t, w)) =
      Real.exp (‖w‖ ^ 2 - s ^ 2) • spherePoint (τ i (t, (s : ℂ) * w)) := by
  have hn : ‖(s : ℂ) * unitPoint t‖ = s := by
    simp [unitPoint, abs_of_pos hs, -Circle.coe_exp, Circle.norm_coe]
  have hd : circleDir ((s : ℂ) * unitPoint t) = Circle.exp (2 * π * t) := circleDir_mul hs _
  simp only [attach, slot_handlePoint, handleCoord_handlePoint, handleTube, hn, hd]
  show Real.exp _ • (toSphereThree
    (Link.onSolidTorus (τ i) (Link.tubeCover (t, (s : ℂ) * w))) : V) = _
  rw [Link.onSolidTorus_tubeCover (h.periodic i)]
  rfl

/-- Along an attaching circle of even framing the differential of attaching extends over the
handle by isomorphisms. -/
theorem exists_handleData {f : Fin L.numComponents → ℤ} (hτ : L.HasTubeFramings τ f)
    (i : Fin L.numComponents) (hf : Even (f i)) :
    ∃ Q : ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ]), Continuous Q ∧ (∀ p, Bijective (Q p)) ∧
      ∀ p, 1 ≤ ‖p.1‖ →
        Q p = (southEquiv : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ (attach τ ∘ handlePoint i) p) := by
  set A := attach τ ∘ handlePoint i
  have h := hτ.1
  set K := h.framedKnot i with hKdef
  let j : Fin K.numComponents := ⟨0, Nat.one_pos⟩
  have hKf : K.framingNumber j = f i :=
    K.framingNumber_eq_of_hasPushOffLinking j (hτ.hasPushOffLinking i)
  have hne : ∀ t, (unitPoint t : ℂ) ≠ 0 := fun t => Circle.coe_ne_zero _
  have hcd : ∀ {p : ℂ × ℂ}, p.1 ≠ 0 → ContDiffAt ℝ ∞ A p ∧ Bijective (fderiv ℝ A p) := fun hp =>
    contDiffAt_attach_handlePoint h i hp
  have hPc : ContinuousOn
      (fun p => (southEquiv : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ A p)) {p : ℂ × ℂ | p.1 ≠ 0} := by
    refine continuousOn_const.clm_comp ?_
    exact (ContDiffOn.continuousOn_fderiv_of_isOpen (fun p hp => (hcd hp).1.contDiffWithinAt)
      (isOpen_ne.preimage continuous_fst) (by simp))
  set u0 : ℝ → ℂ × ℂ := fun t => ((unitPoint t : ℂ), 0) with hu0
  have hu0c : Continuous u0 := contDiff_unitPoint.continuous.prodMk continuous_const
  let G : ℝ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun t =>
    ((southEquiv : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ A (u0 t))).comp (handleEquiv : ℍ[ℝ] →L[ℝ] ℂ × ℂ)
  have hGc : Continuous G :=
    (hPc.comp_continuous hu0c fun t => hne t).clm_comp continuous_const
  have hG1 : Periodic G 1 := fun t => by simp [G, hu0, unitPoint_add_one]
  have hGb : ∀ t, Bijective (G t) := fun t =>
    (southEquiv.bijective.comp (hcd (hne t)).2).comp handleEquiv.bijective
  have hS : ∀ x, HasFDerivAt spherePoint (fderiv ℝ spherePoint x) x := fun x =>
    ((contDiff_spherePoint.differentiable (by simp)) x).hasFDerivAt
  have hcore : ∀ t, τ i (t, 0) = K.curve j t := fun t => h.core i t
  have hDA : ∀ t, HasFDerivAt A (fderiv ℝ A (u0 t)) (u0 t) := fun t =>
    ((hcd (hne t)).1.differentiableAt (by simp)).hasFDerivAt
  have hrad : ∀ t, fderiv ℝ A (u0 t) ((unitPoint t : ℂ), 0) =
      (2 * Real.exp (-1)) • -spherePoint (K.curve j t) := fun t => by
    have hc : HasDerivAt (fun s : ℝ => ((s : ℂ) * unitPoint t, (0 : ℂ)))
        ((unitPoint t : ℂ), 0) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const (unitPoint t : ℂ)).prodMk
        (hasDerivAt_const (1 : ℝ) (0 : ℂ))
    have h1 := (hDA t).comp_hasDerivAt_of_eq 1 hc (by simp [hu0])
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2)) • spherePoint (K.curve j t))
        ((-2 * Real.exp (-1)) • spherePoint (K.curve j t)) 1 := by
      have h' := ((hasDerivAt_pow 2 (1 : ℝ)).neg).exp
      exact (h'.congr_deriv (by norm_num; ring)).smul_const _
    have := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with s hs
      show A ((s : ℂ) * unitPoint t, 0) = _
      rw [show A ((s : ℂ) * unitPoint t, 0) = _ from attach_handlePoint_tube h i t hs 0]
      simp [hcore]))
    rw [this, smul_neg, neg_mul, neg_smul]
  have htan : ∀ t, fderiv ℝ A (u0 t) ((2 * π : ℝ) * Complex.I * unitPoint t, 0) =
      Real.exp (-1) • fderiv ℝ spherePoint (K.curve j t) (deriv (K.curve j) t) := fun t => by
    have hc : HasDerivAt (fun s => ((unitPoint s : ℂ), (0 : ℂ)))
        (((2 * π : ℝ) : ℂ) * Complex.I * unitPoint t, 0) t := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const t _)
      have h' := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const
        Complex.I).cexp
      have e : unitPoint = fun s : ℝ => Complex.exp (2 * π * s * Complex.I) :=
        funext fun s => by simp [unitPoint, Circle.coe_exp]
      rw [e]
      simpa [mul_comm, mul_left_comm, mul_assoc] using h'
    have h1 := (hDA t).comp_hasDerivAt t hc
    have h2 := ((hS (K.curve j t)).comp_hasDerivAt t
      ((K.smooth j).differentiable (by simp) t).hasDerivAt).const_smul (Real.exp (-1))
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
    show A ((unitPoint s : ℂ), 0) = _
    rw [show ((unitPoint s : ℂ), (0 : ℂ)) = (((1 : ℝ) : ℂ) * unitPoint s, 0) by simp]
    rw [show A _ = _ from attach_handlePoint_tube h i s one_pos 0]
    simp [hcore]
  have hfr : ∀ t, fderiv ℝ A (u0 t) (0, 1) =
      Real.exp (-1) • fderiv ℝ spherePoint (K.curve j t) (K.framing j t) := fun t => by
    have hc : HasDerivAt (fun s : ℝ => ((unitPoint t : ℂ), (s : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (unitPoint t : ℂ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp)
    have h1 := (hDA t).comp_hasDerivAt_of_eq 0 hc (by simp [hu0])
    have hτ' : HasDerivAt (fun s : ℝ => τ i (t, (s : ℂ))) (K.framing j t) 0 :=
      ((h.smooth i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_id (0 : ℝ)).ofReal_comp)) (by simp)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 - 1) • spherePoint (τ i (t, (s : ℂ))))
        (Real.exp (-1) • fderiv ℝ spherePoint (K.curve j t) (K.framing j t)) 0 := by
      have he := (((hasDerivAt_pow 2 (0 : ℝ)).sub_const 1).exp).smul
        ((hS (K.curve j t)).comp_hasDerivAt_of_eq 0 hτ' (by simp [hcore]))
      refine HasDerivAt.congr_deriv (f := fun s : ℝ =>
        Real.exp (s ^ 2 - 1) • spherePoint (τ i (t, (s : ℂ)))) he ?_
      simp
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
    show A ((unitPoint t : ℂ), (s : ℂ)) = _
    rw [show ((unitPoint t : ℂ), (s : ℂ)) = (((1 : ℝ) : ℂ) * unitPoint t, (s : ℂ)) by simp,
      show A _ = _ from attach_handlePoint_tube h i t one_pos (s : ℂ)]
    simp
  -- the turned triple
  have hturn : ∀ t, ((G t) (halfTurn t * halfTurn t), (G t) (halfTurn t * qI * halfTurn t),
      (G t) qJ) = ((2 * Real.exp (-1)) • (sphereTriple (K.curve j t) (deriv (K.curve j) t)
        (K.framing j t)).1, ((2 * π)⁻¹ * Real.exp (-1)) • (sphereTriple (K.curve j t)
        (deriv (K.curve j) t) (K.framing j t)).2.1, Real.exp (-1) • (sphereTriple (K.curve j t)
        (deriv (K.curve j) t) (K.framing j t)).2.2) := fun t => by
    have hu : unitPoint t = (⟨Real.cos (2 * π * t), Real.sin (2 * π * t)⟩ : ℂ) := by
      rw [unitPoint, Circle.coe_exp]
      apply Complex.ext <;>
        simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have e1 : handleEquiv (halfTurn t * halfTurn t) = ((unitPoint t : ℂ), 0) := by
      rw [halfTurn_mul_self, hu]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [handleEquiv]
    have e2 : handleEquiv (halfTurn t * qI * halfTurn t) =
        (2 * π)⁻¹ • ((((2 * π : ℝ) : ℂ) * Complex.I * unitPoint t), (0 : ℂ)) := by
      rw [halfTurn_mul_qI, hu]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [handleEquiv] <;>
        field_simp
    have e3 : handleEquiv qJ = ((0 : ℂ), (1 : ℂ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [handleEquiv]
    simp only [G, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e1, e2, e3,
      map_smul, hrad t, htan t, hfr t, smul_smul, sphereTriple]
  have hodd : HasOddTurn fun t => (G t (halfTurn t * halfTurn t),
      G t (halfTurn t * qI * halfTurn t), G t qJ) := by
    simp only [hturn]
    have hx : Continuous (K.curve j) := (K.smooth j).continuous
    have hT : Continuous (deriv (K.curve j)) := (K.smooth j).continuous_deriv (by simp)
    have hS3 := continuous_sphereTriple hx hT ((K.isFraming j).smooth.continuous)
    have hT1 : Periodic (deriv (K.curve j)) 1 := fun t => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext (K.periodic j))
    have hper : Periodic (fun t => sphereTriple (K.curve j t) (deriv (K.curve j) t)
        (K.framing j t)) 1 := fun t => by
      simp only [K.periodic j t, hT1 t, (K.isFraming j).periodic t]
    refine (hasOddTurn_scale hS3.fst hS3.snd.fst hS3.snd.snd (fun t => congrArg Prod.fst (hper t))
      (fun t => congrArg (fun p => p.2.1) (hper t)) (fun t => congrArg (fun p => p.2.2) (hper t))
      (fun t => linearIndependent_sphereTriple (K.linearIndependent_deriv_framing j t))
      (by positivity) (by positivity) (Real.exp_pos _)).1 ?_
    exact (hasOddTurn_sphereTriple_iff K j).2 (hKf ▸ hf)
  obtain ⟨N, hNc, hNb, hN⟩ := exists_disc_extension G hGc hG1 hGb hodd
  -- from the loop to the handle
  let c : ℂ × ℂ → ℂ × ℂ := fun p =>
    ((((1 - innerWeight ‖p.1‖) + innerWeight ‖p.1‖ * ‖p.1‖⁻¹ : ℝ) : ℂ) * p.1,
      ((1 - innerWeight ‖p.1‖ : ℝ) : ℂ) * p.2)
  have hc0 : ∀ {p : ℂ × ℂ}, p.1 ≠ 0 → (c p).1 ≠ 0 := fun {p} hp => by
    have := innerWeight_mem ‖p.1‖
    have hn := norm_pos_iff.2 hp
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) hp
    rcases this.2.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (mul_nonneg this.1 (inv_nonneg.2 hn.le))
    · rw [h1]; simpa using inv_pos.2 hn
  let Q : ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := fun p => if ‖p.1‖ ≤ 1 / 2
    then (N (2 * p.1)).comp (handleEquiv.symm : ℂ × ℂ →L[ℝ] ℍ[ℝ])
    else (southEquiv : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ A (c p))
  refine ⟨Q, ?_, fun p => ?_, fun p hp => ?_⟩
  · refine continuous_if_le (continuous_norm.comp continuous_fst) continuous_const
      ((hNc.comp (continuous_const.mul continuous_fst)).clm_comp continuous_const).continuousOn
      ?_ fun p hp => ?_
    · have hsub : {p : ℂ × ℂ | 1 / 2 ≤ ‖p.1‖} ⊆ {p | p.1 ≠ 0} := fun p hp h0 => by
        simp [h0] at hp
        linarith
      refine hPc.comp ?_ fun p hp => hc0 (hsub hp)
      have hw : Continuous fun p : ℂ × ℂ => innerWeight ‖p.1‖ :=
        continuous_innerWeight.comp (continuous_norm.comp continuous_fst)
      refine ((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_const.sub hw).continuousOn.add (hw.continuousOn.mul
          ((continuous_norm.comp continuous_fst).continuousOn.inv₀ fun p hp =>
            norm_ne_zero_iff.2 (hsub hp))))).mul continuous_fst.continuousOn).prodMk ?_
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub hw)).mul
        continuous_snd).continuousOn
    · have hz : p.1 ≠ 0 := fun h0 => by simp [h0] at hp
      obtain ⟨a, ha⟩ := Circle.exp_surjective (circleDir p.1)
      obtain ⟨t, rfl⟩ : ∃ t, a = 2 * π * t := ⟨a / (2 * π), by field_simp⟩
      have hu : (unitPoint t : ℂ) = circleDir p.1 := congrArg Subtype.val ha
      have h2 : 2 * p.1 = ((1 : ℝ) : ℂ) * unitPoint t := by
        rw [hu]
        conv_lhs => rw [← norm_mul_circleDir p.1, hp]
        push_cast
        ring
      have hcp : c p = u0 t := by
        simp only [c, hp, innerWeight_of_le_half le_rfl, hu0, hu]
        refine Prod.ext ?_ (by simp)
        show _ * p.1 = _
        conv_lhs => rw [← norm_mul_circleDir p.1, hp]
        push_cast
        ring
      rw [h2, hN 1 le_rfl t, hcp]
      refine ContinuousLinearMap.ext fun x => ?_
      simp [G]
  · simp only [Q]
    split_ifs with h0
    · exact (hNb _).comp handleEquiv.symm.bijective
    · exact southEquiv.bijective.comp (hcd (hc0 fun e => h0 (by simp [e]))).2
  · simp only [Q]
    rw [if_neg (by linarith)]
    congr 2
    simp [c, innerWeight_of_one_le hp]

end RokhlinTrace

end Canon

end
