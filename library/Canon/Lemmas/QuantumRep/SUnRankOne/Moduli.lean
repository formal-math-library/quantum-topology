/-
The moduli space for the group SU(1).
-/
import Canon.QuantumRep.SUn.Prequantum

/-!
# The moduli space for `n = 1`

For `n = 1` the moduli space is one irreducible point and its prequantum bundle is the unit
circle.

## Main definitions

* `QuantumRep.SUn.RankOne.quantumModuli`: the prequantised moduli space for `(g, n) = (2, 1)`.
-/

noncomputable section

namespace QuantumRep.SUn.RankOne

open FlatConnection Matrix
open scoped Manifold ContDiff MatrixGroups

attribute [local instance] finrank_real_complex_fact'

variable {g : ℕ} {d : ZMod 1}

instance : Subsingleton (specialUnitaryGroup (Fin 1) ℂ) :=
  ⟨fun a b => Subtype.ext (Matrix.ext fun i j => by
    have key : ∀ c : specialUnitaryGroup (Fin 1) ℂ, c.1 0 0 = 1 := fun c => by
      rw [← Matrix.det_fin_one c.1]
      exact (mem_specialUnitaryGroup_iff.1 c.2).2
    rw [Fin.eq_zero i, Fin.eq_zero j, key a, key b])⟩

instance : Subsingleton (SpecialUnitaryModuli g 1 d) :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg _ (Subsingleton.elim a b)⟩

/-- For `n = 1` every point of the moduli space is irreducible. -/
theorem mem_irreducibleModuli (m : SpecialUnitaryModuli g 1 d) :
    m ∈ irreducibleModuli g 1 d := by
  induction m using Quotient.inductionOn' with
  | h ρ =>
  refine ⟨ρ, ⟨one_pos, fun W _ => (eq_or_ne W ⊥).imp_right fun hW => ?_⟩, rfl⟩
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) ?_)
  rw [Module.finrank_fin_fun]
  exact Nat.one_le_iff_ne_zero.2 fun h0 => hW (Submodule.finrank_eq_zero.1 h0)

/-- The tangent model of the point is zero. -/
theorem subsingleton_tangent (g : ℕ) : Subsingleton (EuclideanSpace ℝ (Fin (moduliDim g 1))) := by
  have h : moduliDim g 1 = 0 := by simp [moduliDim]
  rw [h]
  infer_instance

/-! ### The model in genus two -/

/-- The trivial representation in `SU(1)`, with its central holonomy. -/
def trivialRep : centralHolonomyVariety 2 (specialUnitaryGroup (Fin 1) ℂ)
    (specialUnitaryCentre 1 (0 : ZMod 1)) :=
  ⟨fun _ => 1, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The one projection of the circle. -/
def project (_z : Circle) : SpecialUnitaryModuli 2 1 (0 : ZMod 1) :=
  Quotient.mk'' trivialRep

/-- The circle over the irreducible locus, which is all of it. -/
def overIrreducible : TopologicalSpace.Opens Circle :=
  ⟨{z | project z ∈ irreducibleModuli 2 1 (0 : ZMod 1)}, by
    rw [show {z | project z ∈ irreducibleModuli 2 1 (0 : ZMod 1)} = Set.univ from
      Set.eq_univ_of_forall fun z => mem_irreducibleModuli (project z)]
    exact isOpen_univ⟩

/-- Every point of the circle is over the irreducible locus. -/
theorem mem_overIrreducible (z : Circle) : z ∈ overIrreducible :=
  mem_irreducibleModuli (project z)

/-- The inclusion in the complex numbers. -/
def coordinate (q : overIrreducible) : ℂ :=
  (q.1 : ℂ)

/-- The inclusion in the complex numbers is smooth. -/
theorem contMDiff_coordinate : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ coordinate :=
  contMDiff_coe_sphere.comp contMDiff_subtype_val

/-- The points of the circle have norm one. -/
theorem conj_mul_coordinate (q : overIrreducible) :
    (starRingEnd ℂ) (coordinate q) * coordinate q = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, coordinate, Circle.normSq_coe, Complex.ofReal_one]

/-- The differential of the inclusion. -/
def dCoordinate (q : overIrreducible) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) coordinate q

/-- The connection form `d arg`, on the model space. -/
def angleForm (q : overIrreducible) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  Complex.imCLM.comp
    ((ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (coordinate q))).comp (dCoordinate q))

/-- The connection form `d arg`. -/
def angle (q : overIrreducible) : TangentSpace (𝓡 1) q →L[ℝ] ℝ :=
  angleForm q

/-- The rotation of the bundle. -/
def turn (x : ℝ × overIrreducible) : overIrreducible :=
  ⟨Circle.exp x.1 • x.2.1, mem_overIrreducible _⟩

/-- The rotation by zero is the identity. -/
theorem turn_zero (q : overIrreducible) : turn (0, q) = q :=
  Subtype.ext (by simp [turn])

/-- The rotation is jointly smooth. -/
theorem contMDiff_turn : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ turn := by
  have hι : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => (⟨z, mem_overIrreducible z⟩ :
      overIrreducible) :=
    fun z => (contMDiffAt_subtype_iff (x := (⟨z, mem_overIrreducible z⟩ : overIrreducible))
      (f := fun z : Circle => (⟨z, mem_overIrreducible z⟩ : overIrreducible))).1 contMDiffAt_id
  exact hι.comp ((contMDiff_circleExp.comp contMDiff_fst).mul
    (contMDiff_subtype_val.comp contMDiff_snd))

/-- The rotation of a point is smooth in the angle. -/
theorem contMDiff_turn_left (q : overIrreducible) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => turn (t, q) :=
  contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)

/-- The velocity of the rotation. -/
def vertical (q : overIrreducible) : EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => turn (t, q)) 0 (1 : ℝ)

/-- The inclusion takes the velocity of the rotation to `i` times the point. -/
theorem mfderiv_coordinate_vertical (q : overIrreducible) :
    dCoordinate q (vertical q) = Complex.I * coordinate q := by
  have hc := mfderiv_comp (I' := 𝓡 1) (0 : ℝ)
    (contMDiff_coordinate.mdifferentiableAt (by simp) (x := turn (0, q)))
    ((contMDiff_turn_left q).mdifferentiableAt (by simp) (x := (0 : ℝ)))
  have he : (coordinate ∘ fun t : ℝ => turn (t, q)) =
      fun t : ℝ => Complex.exp (t * Complex.I) * coordinate q := by
    funext t
    simp [turn, coordinate, Circle.coe_exp]
  rw [he] at hc
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * coordinate q)
      (Complex.I * coordinate q) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const
      (coordinate q)
  rw [← congrArg (fun z => dCoordinate z (vertical q)) (turn_zero q)]
  refine Eq.trans ?_ hd.deriv
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, hc]
  rfl

/-- The connection form in terms of the inclusion. -/
theorem angleForm_apply (q : overIrreducible) (v : EuclideanSpace ℝ (Fin 1)) :
    angleForm q v = ((starRingEnd ℂ) (coordinate q) * dCoordinate q v).im :=
  rfl

/-- The connection form is one on the velocity of the rotation. -/
theorem angle_vertical (q : overIrreducible) : angleForm q (vertical q) = 1 := by
  rw [angleForm_apply, mfderiv_coordinate_vertical, mul_left_comm, conj_mul_coordinate]
  simp

/-- Every tangent vector is a multiple of the velocity of the rotation. -/
theorem eq_angle_smul_vertical (q : overIrreducible) (v : EuclideanSpace ℝ (Fin 1)) :
    v = angleForm q v • vertical q := by
  have hne : vertical q ≠ 0 := fun h => by
    have e := angle_vertical q
    rw [h] at e
    exact zero_ne_one ((map_zero (angleForm q)).symm.trans e)
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) (by simp) hne v
  rw [map_smul, angle_vertical, smul_eq_mul, mul_one]

/-- The velocity of the rotation is a smooth vector field. -/
theorem contMDiff_vertical : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
    fun q => (⟨q, vertical q⟩ : TangentBundle (𝓡 1) overIrreducible) := by
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ).tangent ∞
      fun _ : overIrreducible => (⟨0, 1⟩ : TangentBundle 𝓘(ℝ) ℝ) := contMDiff_const
  have h2 := Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : overIrreducible → Type _)
    (n := ∞) (IB := 𝓡 1) (F := EuclideanSpace ℝ (Fin 1))
  have h := (contMDiff_turn.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2))
  refine h.congr fun q => ?_
  have hd : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 1)) (fun t : ℝ => (t, q)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const q (0 : ℝ))
  have hm := ((contMDiff_turn.mdifferentiableAt (by simp) (x := (0, q))).hasMFDerivAt.comp
    (0 : ℝ) hd).mfderiv
  have key : (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) turn (0, q) ((1 : ℝ), (0 : EuclideanSpace ℝ
      (Fin 1))) :
      EuclideanSpace ℝ (Fin 1)) = vertical q :=
    (DFunLike.congr_fun hm (1 : ℝ)).symm
  refine (congrArg (fun z => (⟨z, vertical q⟩ : TangentBundle (𝓡 1) overIrreducible))
    (turn_zero q)).symm.trans ?_
  exact congrArg (fun w => (⟨turn (0, q), w⟩ : TangentBundle (𝓡 1) overIrreducible)) key.symm

/-- The connection form of a smooth vector field is smooth. -/
theorem contMDiff_angle (X : Π q : overIrreducible, TangentSpace (𝓡 1) q)
    (hX : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      fun q => (⟨q, X q⟩ : TangentBundle (𝓡 1) overIrreducible)) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun q => angle q (X q) :=
  Complex.imCLM.contMDiff.comp (contDiff_mul.contMDiff.comp
    ((Complex.conjCLE.toContinuousLinearMap.contMDiff.comp contMDiff_coordinate).prodMk_space
      ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp
        ((contMDiff_coordinate.contMDiff_tangentMap le_rfl).comp hX))))

/-- The connection is flat. -/
theorem hasCurvatureForm_angle : HasCurvatureForm (𝓡 1) angle fun _ _ _ => 0 := by
  intro X Y hX hY q
  have hV := (contMDiff_vertical q).mdifferentiableAt (by simp)
  have ha := (contMDiff_angle X hX q).mdifferentiableAt (by simp)
  have hb := (contMDiff_angle Y hY q).mdifferentiableAt (by simp)
  let V : Π r : overIrreducible, TangentSpace (𝓡 1) r := fun r => vertical r
  let a : overIrreducible → ℝ := fun r => angle r (X r)
  let b : overIrreducible → ℝ := fun r => angle r (Y r)
  have eX : X = a • V := funext fun r => eq_angle_smul_vertical r (X r)
  have eY : Y = b • V := funext fun r => eq_angle_smul_vertical r (Y r)
  have h1 := VectorField.mlieBracket_smul_left (V := V) (W := b • V) (f := a) ha hV
  have h2 := VectorField.mlieBracket_smul_right (V := V) (W := V) (f := b) hb hV
  rw [h2, VectorField.mlieBracket_self] at h1
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) a q
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ) b q
  show B (X q) - A (Y q) - angleForm q (VectorField.mlieBracket (𝓡 1) X Y q) = -(2 * Real.pi) * 0
  have hbr : (VectorField.mlieBracket (𝓡 1) X Y q : EuclideanSpace ℝ (Fin 1)) =
      -(A (b q • vertical q)) • vertical q +
        a q • (B (vertical q) • vertical q + b q • (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [eX, eY]
    exact h1
  rw [hbr, show (X q : EuclideanSpace ℝ (Fin 1)) = a q • vertical q from congrFun eX q,
    show (Y q : EuclideanSpace ℝ (Fin 1)) = b q • vertical q from congrFun eY q]
  simp only [map_add, map_smul, angle_vertical, smul_eq_mul, smul_zero, add_zero]
  ring

/-- A curve that stays at `1` near a time is horizontal there. -/
theorem isHorizontalAt_of_eventually {q : ℝ → overIrreducible} {t : ℝ}
    (h : ∀ᶠ s in nhds t, (q s).1 = 1) : IsHorizontalAt (𝓡 1) angle q t := by
  have e : q =ᶠ[nhds t] fun _ => (⟨1, mem_overIrreducible 1⟩ : overIrreducible) :=
    h.mono fun s hs => Subtype.ext hs
  have hd := (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡 1)
    (⟨1, mem_overIrreducible 1⟩ : overIrreducible) t).congr_of_eventuallyEq e
  exact ⟨hd.mdifferentiableAt, by rw [hd.mfderiv]; exact map_zero (angle (q t))⟩

/-- The conjugate coordinate is parallel: it is the unit section of the trivial bundle. -/
theorem covDeriv_conjCoordinate (r : overIrreducible) (x : EuclideanSpace ℝ (Fin 1)) :
    covDeriv (𝓡 1) angle 1 (fun r => (starRingEnd ℂ) (coordinate r)) r x = 0 := by
  have hd : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun r => (starRingEnd ℂ) (coordinate r)) r x : ℂ) =
      (starRingEnd ℂ) (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) coordinate r x : ℂ) := by
    have := (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp r
      (contMDiff_coordinate.mdifferentiableAt (by simp) (x := r)).hasMFDerivAt).mfderiv
    rw [show (fun r => (starRingEnd ℂ) (coordinate r)) =
      Complex.conjCLE.toContinuousLinearMap ∘ coordinate from rfl]
    exact DFunLike.congr_fun this x
  show (id (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun r => (starRingEnd ℂ) (coordinate r)) r x) : ℂ) +
    ((((1 : ℕ) : ℝ) * angleForm r x : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ) (coordinate r) = 0
  refine (congrArg (fun z : ℂ => z +
    ((((1 : ℕ) : ℝ) * angleForm r x : ℝ) : ℂ) * Complex.I *
      (starRingEnd ℂ) (coordinate r)) hd).trans ?_
  change (starRingEnd ℂ) (dCoordinate r x) + _ = 0
  have e := congrArg (dCoordinate r) (eq_angle_smul_vertical r x)
  rw [map_smul, mfderiv_coordinate_vertical] at e
  simp only [e, Nat.cast_one, one_mul, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Every point has a holomorphic frame. -/
theorem hasHolomorphicFrameAt {W : Type*} (dproj : overIrreducible → EuclideanSpace ℝ (Fin 1) → W)
    (J : overIrreducible → W → W) (q : overIrreducible) :
    HasHolomorphicFrameAt (𝓡 1) (fun r : overIrreducible => r.1) angle dproj J q := by
  refine ⟨Set.univ, fun r => (starRingEnd ℂ) (coordinate r), isOpen_univ, trivial,
    (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp contMDiff_coordinate).contMDiffOn,
    fun c r r' _ h => ⟨trivial, ?_⟩, fun r _ => ⟨?_, fun v w _ => ?_⟩⟩
  · have e : coordinate r' = c * coordinate r := (congrArg Subtype.val h).symm
    show (starRingEnd ℂ) (coordinate r') * (c : ℂ) = (starRingEnd ℂ) (coordinate r)
    rw [e, map_mul, mul_right_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one, one_mul]
  · exact (map_ne_zero _).2 (Circle.coe_ne_zero r.1)
  · rw [covDeriv_conjCoordinate, covDeriv_conjCoordinate, mul_zero]

/-- A multiple of a bilinear form on the tangent space of the point is zero. -/
theorem mul_apply_eq_zero (a : ℝ) (B : EuclideanSpace ℝ (Fin (moduliDim 2 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim 2 1)) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin (moduliDim 2 1))) :
    a * B v w = 0 := by
  have := subsingleton_tangent 2
  rw [Subsingleton.elim v 0]
  simp

instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim 2 1 + 1)))
    {p : Circle // project p ∈ irreducibleModuli 2 1 (0 : ZMod 1)} :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) overIrreducible)

instance : IsManifold (𝓡 (moduliDim 2 1 + 1)) ∞
    {p : Circle // project p ∈ irreducibleModuli 2 1 (0 : ZMod 1)} :=
  inferInstanceAs (IsManifold (𝓡 1) ∞ overIrreducible)

/-- The prequantised moduli space for `SU(1)` in genus two: a point, with the circle as its
bundle. -/
def quantumModuli : QuantumModuli 2 1 (0 : ZMod 1) where
  out := one_ne_zero
  two_le_genus := le_rfl
  Total := Circle
  action := Monoid.toMulAction Circle
  proj := project
  isQuotientMap_proj := by
    refine ⟨⟨?_⟩, fun m => ⟨1, Subsingleton.elim _ _⟩⟩
    exact Subsingleton.elim _ _
  proj_eq_iff p q := ⟨fun _ => ⟨q * p⁻¹, inv_mul_cancel_right q p⟩, fun _ => rfl⟩
  free c p h := mul_eq_right.1 h
  contMDiff_proj :=
    letI := (moduliAtlas (g := 2) le_rfl 1 0).1
    contMDiff_const (c := (⟨project 1, mem_irreducibleModuli _⟩ :
      irreducibleModuli 2 1 (0 : ZMod 1)))
  surjective_mfderiv_proj _ v := ⟨0, (subsingleton_tangent 2).elim _ v⟩
  contMDiff_rotation := contMDiff_turn
  θ := angle
  contMDiff_θ := contMDiff_angle
  θ_vertical := angle_vertical
  θ_invariant := by
    intro t (q : overIrreducible) (v : EuclideanSpace ℝ (Fin 1))
    have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ fun r : overIrreducible => turn (t, r) :=
      contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
    have hc := mfderiv_comp (I' := 𝓡 1) (0 : ℝ)
      (hr.mdifferentiableAt (by simp) (x := turn (0, q)))
      ((contMDiff_turn_left q).mdifferentiableAt (by simp) (x := (0 : ℝ)))
    have he : ((fun r => turn (t, r)) ∘ fun s : ℝ => turn (s, q)) =
        fun s : ℝ => turn (s, turn (t, q)) :=
      funext fun s => Subtype.ext (smul_comm (Circle.exp t) (Circle.exp s) q.1)
    have hV : vertical (turn (t, q)) =
        mfderiv (𝓡 1) (𝓡 1) (fun r => turn (t, r)) q (vertical q) := by
      rw [← congrArg (fun z => (mfderiv (𝓡 1) (𝓡 1) (fun r => turn (t, r)) z (vertical q) :
        EuclideanSpace ℝ (Fin 1))) (turn_zero q), vertical, ← he, hc]
      rfl
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡 1) (𝓡 1) (fun r => turn (t, r)) q
    have hL : L (vertical q) = vertical (turn (t, q)) := hV.symm
    show angleForm (turn (t, q)) (L v) = angleForm q v
    conv_lhs => rw [eq_angle_smul_vertical q v, map_smul, map_smul, hL, angle_vertical]
    simp
  exists_horizontal_lift γ _ := ⟨fun _ => 1, continuous_const, fun _ => Subsingleton.elim _ _,
    fun _ _ h => isHorizontalAt_of_eventually h⟩
  isAmpleGenerator := Supplements.isAmpleGenerator_of_hasChernForm fun X Y hX hY q =>
    (hasCurvatureForm_angle X Y hX hY q).trans
      (congrArg (-(2 * Real.pi) * ·) (mul_apply_eq_zero _ _ _ _).symm)
  exists_holomorphic_frame _ _ p := hasHolomorphicFrameAt _ _ p

end QuantumRep.SUn.RankOne

end
