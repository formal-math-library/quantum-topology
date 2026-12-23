/-
The twisted frame of the half-turn manifold: a global orthonormal frame with constant structure
functions.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.HalfTurn
import Canon.Manifold.FrameCalculus

/-!
# The twisted frame of the half-turn manifold

The half-turn manifold is the quotient of `ℝ³` by the translations by `ℤ³` and the screw motion
`(x, y, z) ↦ (x + 1/2, -y, -z)`.  The vector fields of `ℝ³` obtained by turning the standard basis
by the angle `2 π x` about the first axis are invariant under these motions, so they descend to
a global frame of the half-turn manifold, orthonormal for the flat metric.  Its first field is
the direction of the screw motion; the two others commute with each other and turn into each
other along the first.  The first Betti number of the half-turn manifold is one, and this frame
makes it a model on which Seiberg-Witten theory in a frame can be computed.

## Main definitions

* `Manifold.HalfTurn.twistMatrix t`: the rotation by the angle `2 π t` about the first axis.
* `Manifold.HalfTurn.twist i`: the `i`-th field of the twisted frame of `ℝ³`.
* `Manifold.HalfTurn.frame i`: the `i`-th field of the twisted frame of the half-turn manifold.
* `Manifold.HalfTurn.structureConst i j k`: the constants `c i j k` with
  `[e i, e j] = ∑ k, c i j k • e k`.

## Main results

* `Manifold.HalfTurn.isLocalFrameOn_frame`: the twisted frame is a smooth global frame.
* `Manifold.HalfTurn.inner_frame`: it is orthonormal for the flat metric.
* `Manifold.HalfTurn.frameDeriv_frame_proj`: the derivative of a function along a field of the
  frame is computed on `ℝ³`.
* `Manifold.HalfTurn.contMDiff_iff_contDiff_comp_proj`: a function on the half-turn manifold is
  smooth exactly when its composite with the projection from `ℝ³` is.
* `Manifold.HalfTurn.structureFunction_frame`, `Manifold.HalfTurn.frameDivergence_frame`: the
  structure functions of the frame are the constants `structureConst`, and its fields are
  divergence free.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

/-- The half-turn manifold carries the σ-algebra of its Borel sets. -/
instance : MeasurableSpace HalfTurn := borel HalfTurn

/-- The σ-algebra of the half-turn manifold is the Borel σ-algebra. -/
instance : BorelSpace HalfTurn := ⟨rfl⟩

/-- The matrix of the rotation by the angle `2 π t` about the first axis of `ℝ³`: its rows are
the vectors `(1, 0, 0)`, `(0, cos 2πt, sin 2πt)` and `(0, -sin 2πt, cos 2πt)`. -/
def twistMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t);
     0, -Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t)]

/-- The rotation matrix has period one. -/
theorem twistMatrix_add_intCast (t : ℝ) (n : ℤ) : twistMatrix (t + n) = twistMatrix t := by
  have h : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
  simp only [twistMatrix, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Half a period multiplies the last two columns of the rotation matrix by `-1`. -/
theorem twistMatrix_add_half (t : ℝ) (i j : Fin 3) :
    twistMatrix (t + 1 / 2) i j = if j = 0 then twistMatrix t i j else -twistMatrix t i j := by
  have h : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
  have hc : Real.cos (2 * Real.pi * (t + 1 / 2)) = -Real.cos (2 * Real.pi * t) := by
    rw [h, Real.cos_add_pi]
  have hs : Real.sin (2 * Real.pi * (t + 1 / 2)) = -Real.sin (2 * Real.pi * t) := by
    rw [h, Real.sin_add_pi]
  simp only [twistMatrix, hc, hs]
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of the derivative of the rotation with respect to the angle, in the rotating
frame: the derivative of the second row is the third row and that of the third row is minus the
second, both times `2 π`. -/
def twistDeriv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, 0, 1;
     0, -1, 0]

/-- The derivative of the rotation matrix with respect to the parameter. -/
theorem hasDerivAt_twistMatrix (t : ℝ) (j l : Fin 3) :
    HasDerivAt (fun s => twistMatrix s j l)
      (2 * Real.pi * ∑ k, twistDeriv j k * twistMatrix t k l) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
    have h := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
    have e : -Real.sin (2 * Real.pi * t) * (2 * Real.pi) =
        -(2 * Real.pi * Real.sin (2 * Real.pi * t)) := by ring
    rw [e] at h
    exact h
  have hs : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    have h := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
    have e : Real.cos (2 * Real.pi * t) * (2 * Real.pi) =
        2 * Real.pi * Real.cos (2 * Real.pi * t) := by ring
    rw [e] at h
    exact h
  fin_cases j <;> fin_cases l <;>
    simp only [twistMatrix, twistDeriv, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const, zero_mul, add_zero, zero_add, mul_zero, one_mul,
      neg_mul, mul_one, mul_neg, neg_zero] <;>
    first
    | exact hasDerivAt_const t _
    | exact hc
    | exact hs
    | exact hs.neg

/-- The `i`-th field of the twisted frame of `ℝ³`: the `i`-th vector of the standard basis
turned by the angle `2 π z₀` about the first axis, `z₀` being the first coordinate of the
point. -/
def twist (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (twistMatrix (z 0) i)

/-- The coordinates of the fields of the twisted frame. -/
theorem twist_apply (i j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    twist i z j = twistMatrix (z 0) i j :=
  rfl

/-- The twisted frame of `ℝ³` is invariant under the translations by vectors with integer
coordinates. -/
theorem twist_eq_of_proj_eq (i : Fin 3) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : FlatTorus.proj x = FlatTorus.proj y) : twist i y = twist i x := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
  have h0 : y 0 = x 0 + n := by linarith
  rw [twist, twist, h0, twistMatrix_add_intCast]

/-- The screw motion carries the twisted frame of `ℝ³` to itself: the frame at the image of a
point is the frame at the point turned by a half turn. -/
theorem twist_screw (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    twist i (screw z) = rot (twist i z) := by
  ext j
  rw [twist_apply, rot_apply, twist_apply, screw_apply, if_pos rfl, twistMatrix_add_half]

/-- The twisted frame of the half-turn manifold: the `i`-th field is the image under the
covering projection from `ℝ³` of the `i`-th vector of the standard basis turned by the angle
`2 π z₀` about the first axis.  The first field is the direction of the screw motion, and the
two others turn by a full turn along it. -/
def frame (i : Fin 3) (Q : HalfTurn) : TangentSpace (𝓡 3) Q :=
  mfderiv (𝓡 3) (𝓡 3) proj (lift Q) (twist i (lift Q))

/-- The twisted frame of the half-turn manifold is the image of the twisted frame of `ℝ³` under
the covering projection, at every point of `ℝ³`. -/
theorem mfderiv_proj_twist (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) proj z (twist i z) = frame i (proj z) := by
  rw [frame]
  rcases proj_eq_proj_iff.1 (proj_lift (proj z)).symm with h | h
  · rw [mfderiv_proj_eq_of_proj_eq h, twist_eq_of_proj_eq i h]
    rfl
  · rw [mfderiv_proj_eq_of_proj_eq h, ← twist_eq_of_proj_eq i h, twist_screw,
      ← mfderiv_proj_screw z]
    rfl

/-- The twisted frame of `ℝ³` is orthonormal. -/
theorem inner_twist (i j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (twist i z) (twist j z) = if i = j then (1 : ℝ) else 0 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * z 0)
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [twist_apply, twistMatrix]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- The twisted frame of the half-turn manifold is orthonormal for the flat metric. -/
theorem inner_frame (i j : Fin 3) (Q : HalfTurn) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (frame i Q) (frame j Q) =
      if i = j then (1 : ℝ) else 0 := by
  rw [← inner_twist i j (lift Q)]
  exact (isDeckLinear_mfderiv_proj (lift Q)).inner_map_map _ _

/-- The fields of the twisted frame of `ℝ³` are smooth. -/
theorem contDiff_twist (i : Fin 3) : ContDiff ℝ ∞ (twist i) := by
  have h00 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => 2 * Real.pi * z 0 :=
    contDiff_const.mul h00
  refine (contDiff_piLp 2).2 (fun j => ?_)
  change ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => twistMatrix (z 0) i j
  fin_cases i <;> fin_cases j <;> simp only [twistMatrix] <;>
    first
    | exact contDiff_const
    | exact Real.contDiff_cos.comp h0
    | exact Real.contDiff_sin.comp h0
    | exact (Real.contDiff_sin.comp h0).neg

/-- The derivative of a field of the twisted frame of `ℝ³`: the fields only depend on the
first coordinate, and turn with it. -/
theorem fderiv_twist (j : Fin 3) (z v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (twist j) z v = (2 * Real.pi * v 0) • ∑ k, twistDeriv j k • twist k z := by
  have hd : DifferentiableAt ℝ (twist j) z := (contDiff_twist j).differentiable (by simp) z
  ext l
  have h1 : fderiv ℝ (fun w => twist j w l) z =
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ (twist j) z) :=
    ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp z
      hd.hasFDerivAt).fderiv
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => w 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((hasDerivAt_twistMatrix (z 0) j l).comp_hasFDerivAt z h0).fderiv
  have h3 : (fderiv ℝ (twist j) z v) l = fderiv ℝ (fun w => twist j w l) z v := by
    rw [h1]
    rfl
  rw [h3]
  change fderiv ℝ ((fun s => twistMatrix s j l) ∘ fun w : EuclideanSpace ℝ (Fin 3) => w 0) z v = _
  rw [h2]
  have hv : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v 0 := rfl
  simp only [FunLike.coe_smul, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twist_apply, hv]
  ring

/-- The first coordinate of the fields of the twisted frame of `ℝ³` is constant. -/
theorem twist_apply_zero (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    twist i z 0 = if i = 0 then 1 else 0 := by
  rw [twist_apply]
  fin_cases i <;> simp [twistMatrix]

/-- The structure constants of the twisted frame: `[e 0, e 1] = 2π e 2` and
`[e 0, e 2] = -2π e 1`, while `e 1` and `e 2` commute. -/
def structureConst (i j k : Fin 3) : ℝ :=
  2 * Real.pi * ((if i = 0 then 1 else 0) * twistDeriv j k - (if j = 0 then 1 else 0) *
    twistDeriv i k)

/-- The Lie brackets of the fields of the twisted frame of `ℝ³`. -/
theorem lieBracket_twist (i j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (twist i) (twist j) z = ∑ k, structureConst i j k • twist k z := by
  rw [VectorField.lieBracket_eq]
  change fderiv ℝ (twist j) z (twist i z) - fderiv ℝ (twist i) z (twist j z) = _
  rw [fderiv_twist, fderiv_twist, twist_apply_zero, twist_apply_zero]
  simp only [structureConst, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

/-- The fields of the twisted frame of the half-turn manifold are smooth: near every point they
are the images of the twisted frame of `ℝ³` under the differential of the covering projection,
read through a chart. -/
theorem contMDiff_frame (i : Fin 3) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q : HalfTurn => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) Q
        (frame i Q) : TangentBundle (𝓡 3) HalfTurn)) := by
  intro Q₀
  have hsec : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun z : EuclideanSpace ℝ (Fin 3) => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) z
        (twist i z) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_twist i)
  have htan : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (tangentMap (𝓡 3) (𝓡 3) proj) :=
    (contMDiff_proj ∞).contMDiff_tangentMap le_rfl
  have hchart : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) Q₀)
      (chartAt (EuclideanSpace ℝ (Fin 3)) Q₀).source := contMDiffOn_extChartAt
  have hcomp := htan.comp_contMDiffOn (hsec.comp_contMDiffOn hchart)
  have hmem : (chartAt (EuclideanSpace ℝ (Fin 3)) Q₀).source ∈ 𝓝 Q₀ :=
    (chartAt (EuclideanSpace ℝ (Fin 3)) Q₀).open_source.mem_nhds (mem_chart_source _ Q₀)
  refine (hcomp.contMDiffAt hmem).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with Q hQ
  have hp : proj (extChartAt (𝓡 3) Q₀ Q) = Q := proj_extChartAt Q₀ (by simpa using hQ)
  have h1 := mfderiv_proj_twist i (extChartAt (𝓡 3) Q₀ Q)
  change _ = (⟨proj (extChartAt (𝓡 3) Q₀ Q),
    mfderiv (𝓡 3) (𝓡 3) proj (extChartAt (𝓡 3) Q₀ Q) (twist i (extChartAt (𝓡 3) Q₀ Q))⟩ :
      TangentBundle (𝓡 3) HalfTurn)
  rw [h1, hp]

/-- The twisted frame is a smooth global frame of the half-turn manifold. -/
theorem isLocalFrameOn_frame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ where
  linearIndependent {Q} _ := by
    have h : @Orthonormal ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ (Fin 3) (fun i => frame i Q) :=
      orthonormal_iff_ite.2 fun i j => inner_frame i j Q
    exact h.linearIndependent
  generating {Q} _ := by
    have h : @Orthonormal ℝ (EuclideanSpace ℝ (Fin 3)) _ _ _ (Fin 3) (fun i => frame i Q) :=
      orthonormal_iff_ite.2 fun i j => inner_frame i j Q
    exact (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  contMDiffOn i := (contMDiff_frame i).contMDiffOn

section Functions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The covering projection of `ℝ³` onto the half-turn manifold is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap proj :=
  ⟨proj_surjective, continuous_proj, isLocalHomeomorph_proj.isOpenMap⟩

/-- The preferred chart at a point of the half-turn manifold takes the point to its chosen
representative. -/
theorem extChartAt_self (Q : HalfTurn) : extChartAt (𝓡 3) Q Q = lift Q := by
  have h : extChartAt (𝓡 3) Q Q = isLocalHomeomorph_proj.localInverseAt (lift Q) Q := by
    simp only [extChartAt, chartAt_eq, mfld_simps]
  rw [h]
  have h2 := isLocalHomeomorph_proj.localInverseAt_apply_self (x := lift Q)
  rwa [proj_lift] at h2

/-- In every preferred chart a function on the half-turn manifold reads as its composite with
the covering projection. -/
theorem writtenInExtChartAt_eq (Q : HalfTurn) (f : HalfTurn → V) :
    writtenInExtChartAt (𝓡 3) 𝓘(ℝ, V) Q f = f ∘ proj := by
  funext z
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
    PartialEquiv.refl_coe, id_eq]
  rw [extChartAt_symm_apply]

/-- The composite of a function on the half-turn manifold with the covering projection is
differentiable at all the points of a fibre as soon as it is at one of them. -/
theorem differentiableAt_comp_proj_of_proj_eq (f : HalfTurn → V)
    {x y : EuclideanSpace ℝ (Fin 3)} (h : proj x = proj y)
    (hx : DifferentiableAt ℝ (f ∘ proj) x) : DifferentiableAt ℝ (f ∘ proj) y := by
  obtain ⟨L, -, hL⟩ := exists_deck h.symm
  have hfun : f ∘ proj = (f ∘ proj) ∘ fun w => x + L (w - y) := by
    funext w
    simp only [Function.comp_apply, hL w]
  rw [hfun]
  have hφ : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => x + L (w - y)) y :=
    (L.differentiableAt.comp y (differentiableAt_id.sub_const y)).const_add x
  refine DifferentiableAt.comp y ?_ hφ
  simpa using hx

/-- A function on the half-turn manifold is differentiable at a point exactly when its
composite with the covering projection is differentiable at a point, any point, above it. -/
theorem mdifferentiableAt_proj_iff (f : HalfTurn → V) (z : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (proj z) ↔ DifferentiableAt ℝ (f ∘ proj) z := by
  have hl : proj (lift (proj z)) = proj z := proj_lift (proj z)
  rw [mdifferentiableAt_iff, writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id,
    differentiableWithinAt_univ, extChartAt_self]
  constructor
  · exact fun h => differentiableAt_comp_proj_of_proj_eq f hl h.2
  · intro h
    exact ⟨isOpenQuotientMap_proj.continuousAt_comp_iff.1 h.continuousAt,
      differentiableAt_comp_proj_of_proj_eq f hl.symm h⟩

/-- The chain rule along the covering projection: the differential of a function on the
half-turn manifold, composed with the differential of the projection, is the derivative of the
composite function on `ℝ³`. -/
theorem mfderiv_comp_proj (f : HalfTurn → V) (z v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, V) f (proj z) (mfderiv (𝓡 3) (𝓡 3) proj z v) =
      fderiv ℝ (f ∘ proj) z v := by
  by_cases h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (proj z)
  · have hp : MDifferentiableAt (𝓡 3) (𝓡 3) proj z :=
      (contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
    have h1 := mfderiv_comp z h hp
    rw [mfderiv_eq_fderiv] at h1
    rw [h1]
    rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      fderiv_zero_of_not_differentiableAt (fun h' => h ((mdifferentiableAt_proj_iff f z).2 h'))]
    rfl

/-- The derivative of a function on the half-turn manifold along a field of the twisted frame
is the derivative of its composite with the covering projection along the corresponding field
of the twisted frame of `ℝ³`. -/
theorem frameDeriv_frame_proj (i : Fin 3) (f : HalfTurn → V) (z : EuclideanSpace ℝ (Fin 3)) :
    frameDeriv frame i f (proj z) = fderiv ℝ (f ∘ proj) z (twist i z) := by
  rw [frameDeriv, ← mfderiv_proj_twist, mfderiv_comp_proj]

/-- A function on the half-turn manifold is of class `Cⁿ` exactly when its composite with the
covering projection is a function of class `Cⁿ` on `ℝ³`. -/
theorem contMDiff_iff_contDiff_comp_proj {n : WithTop ℕ∞} (f : HalfTurn → V) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) n f ↔ ContDiff ℝ n (f ∘ proj) := by
  constructor
  · intro h
    exact contMDiff_iff_contDiff.1 (h.comp (contMDiff_proj n))
  · intro h Q
    rw [contMDiffAt_iff]
    change ContinuousAt f Q ∧ ContDiffWithinAt ℝ n (writtenInExtChartAt (𝓡 3) 𝓘(ℝ, V) Q f)
      (range (𝓡 3)) (extChartAt (𝓡 3) Q Q)
    rw [writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    refine ⟨?_, h.contDiffAt⟩
    obtain ⟨x, rfl⟩ := proj_surjective Q
    exact isOpenQuotientMap_proj.continuousAt_comp_iff.1 h.continuous.continuousAt

end Functions

/-- The identity and the rotation by a half turn are their own inverses. -/
theorem IsDeckLinear.inverse_apply {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : IsDeckLinear L) (v : EuclideanSpace ℝ (Fin 3)) : L.inverse v = L v := by
  rcases hL with rfl | rfl
  · rw [ContinuousLinearMap.inverse_id]
  · rw [ContinuousLinearMap.inverse_equiv]
    change rot.symm v = rot v
    rw [LinearIsometryEquiv.symm_apply_eq, rot_rot]

/-- The pull-back to `ℝ³` of a field of the twisted frame of the half-turn manifold is the
corresponding field of the twisted frame of `ℝ³`. -/
theorem mpullback_proj_frame (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mpullback (𝓡 3) (𝓡 3) proj (frame i) z = twist i z := by
  have hL := isDeckLinear_mfderiv_proj z
  have h1 : (mfderiv (𝓡 3) (𝓡 3) proj z :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).inverse
        (mfderiv (𝓡 3) (𝓡 3) proj z (twist i z)) = twist i z :=
    (hL.inverse_apply _).trans (hL.apply_apply _)
  rw [VectorField.mpullback_apply, ← mfderiv_proj_twist]
  exact h1

/-- The Lie brackets of the fields of the twisted frame of the half-turn manifold:
`[e 0, e 1] = 2π e 2` and `[e 0, e 2] = -2π e 1`, while `e 1` and `e 2` commute. -/
theorem mlieBracket_frame (i j : Fin 3) (Q : HalfTurn) :
    VectorField.mlieBracket (𝓡 3) (frame i) (frame j) Q =
      ∑ k, structureConst i j k • frame k Q := by
  obtain ⟨z, rfl⟩ := proj_surjective Q
  have hV : ∀ k, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun Q : HalfTurn => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) Q
        (frame k Q) : TangentBundle (𝓡 3) HalfTurn)) (proj z) :=
    fun k => (contMDiff_frame k (proj z)).mdifferentiableAt (by simp)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have h := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓡 3) (n := ∞)
    (f := proj) (V := frame i) (W := frame j) (x₀ := z) (hV i) (hV j) (contMDiff_proj ∞ z) h2
  have hpull : ∀ k, VectorField.mpullback (𝓡 3) (𝓡 3) proj (frame k) = twist k :=
    fun k => funext (mpullback_proj_frame k)
  have key : VectorField.lieBracketWithin ℝ (twist i) (twist j) univ z =
      ∑ k, structureConst i j k • twist k z := by
    rw [VectorField.lieBracketWithin_univ]
    exact lieBracket_twist i j z
  have hb' : ∀ V' W' : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x,
      V' = twist i → W' = twist j →
        VectorField.mlieBracket (𝓡 3) V' W' z = ∑ k, structureConst i j k • twist k z := by
    intro V' W' hV' hW'
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    subst hV' hW'
    exact key
  have hb := hb' _ _ (hpull i) (hpull j)
  obtain ⟨L, hLeq⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      L = mfderiv (𝓡 3) (𝓡 3) proj z := ⟨_, rfl⟩
  have hL : IsDeckLinear L := hLeq ▸ isDeckLinear_mfderiv_proj z
  have hLt : ∀ k, L (twist k z) = frame k (proj z) := fun k => by
    rw [hLeq]
    exact mfderiv_proj_twist k z
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
      w = VectorField.mlieBracket (𝓡 3) (frame i) (frame j) (proj z) := ⟨_, rfl⟩
  have h5 : L w = ∑ k, structureConst i j k • twist k z := by
    rw [← hL.inverse_apply, hLeq, hw]
    exact h.trans hb
  have h6 : w = ∑ k, structureConst i j k • frame k (proj z) := by
    have h7 := congrArg L h5
    rw [hL.apply_apply, map_sum] at h7
    rw [h7]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hLt]
    rfl
  rw [← hw]
  exact h6

/-- The structure functions of the twisted frame of the half-turn manifold are constant. -/
theorem structureFunction_frame (i j k : Fin 3) (Q : HalfTurn) :
    structureFunction isLocalFrameOn_frame i j k Q = structureConst i j k := by
  rw [structureFunction, mlieBracket_frame]
  exact isLocalFrameOn_frame.coeff_sum_smul (mem_univ Q) _ k

/-- The fields of the twisted frame of the half-turn manifold are divergence free. -/
theorem frameDivergence_frame (i : Fin 3) (Q : HalfTurn) :
    frameDivergence isLocalFrameOn_frame i Q = 0 := by
  simp only [frameDivergence, structureFunction_frame, Fin.sum_univ_three, structureConst,
    twistDeriv]
  fin_cases i <;> simp

end HalfTurn

end Manifold
