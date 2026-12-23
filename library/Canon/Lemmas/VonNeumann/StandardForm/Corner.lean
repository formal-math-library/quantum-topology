import Canon.Lemmas.VonNeumann.StandardForm.Support
import Canon.Lemmas.VonNeumann.StandardForm.ConeConjugation

/-!
# Corners of standard forms

For a projection `p` of `M` the operators `p x p` form a von Neumann algebra on the range of `p`.
It acts faithfully on the range of `p J p J` in a standard form of `M`, and is in standard position
there when a vector of the cone has support `p`; two such corners are unitarily equivalent.

## Main results

* `VonNeumannAlgebra.cornerAlgebra`: the corner of a projection.
* `VonNeumannAlgebra.StandardForm.exists_corner_intertwiner`: the unitary between two corners.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector separating for the commutant is cyclic. -/
theorem dense_apply_of_commutant_separating (N : VonNeumannAlgebra H) {Ω : H}
    (h : ∀ b ∈ N.commutant, b Ω = 0 → b = 0) :
    Dense ((fun a : H →L[ℂ] H => a Ω) '' (N : Set (H →L[ℂ] H))) := by
  set S := N.toStarSubalgebra
  set P := (Bicommutant.orbitClosure S Ω).starProjection with hP
  have hmem : P ∈ N.commutant :=
    mem_commutant_iff.2 fun g hg =>
      Bicommutant.starProjection_orbitClosure_mem_centralizer S Ω g hg
  have h1 : (1 : H →L[ℂ] H) - P = 0 := h _ (sub_mem (one_mem _) hmem) <| by
    rw [sub_apply, one_apply_eq_self, hP,
      Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure S Ω), sub_self]
  intro v
  have hv : v ∈ Bicommutant.orbitClosure S Ω := Submodule.starProjection_eq_self_iff.1
    (sub_eq_zero.1 (congrArg (fun T : H →L[ℂ] H => T v) h1)).symm
  exact hv

/-- An operator on the range of a projection of `N` that commutes with every operator there whose
extension by zero lies in `N` is the restriction of an element of the commutant. -/
theorem exists_commutant_eq_of_commute (N : VonNeumannAlgebra H) (W : Submodule ℂ H)
    [CompleteSpace W] (hW : W.starProjection ∈ N) (Z : W →L[ℂ] W)
    (hZ : ∀ Y : W →L[ℂ] W, W.subtypeL ∘L Y ∘L W.orthogonalProjectionOnto ∈ N →
      ∀ v, Y (Z v) = Z (Y v)) :
    ∃ b ∈ N.commutant, ∀ w : W, b (w : H) = (Z w : H) := by
  have hW' : W.starProjection ∈ N.commutant.commutant :=
    (congrArg (fun L : VonNeumannAlgebra H => W.starProjection ∈ L) (commutant_commutant N)).mpr hW
  set N₁ := IsNormalMap.range (reduceRep W hW') (isNormalMap_reduceRep _ _)
  have hZ₁ : Z ∈ N₁.commutant.commutant := mem_commutant_iff.2 fun Y hY => by
    refine ContinuousLinearMap.ext (hZ Y ?_)
    suffices h : W.subtypeL ∘L Y ∘L W.orthogonalProjectionOnto ∈ N.commutant.commutant from
      (congrArg (fun L : VonNeumannAlgebra H => _ ∈ L) (commutant_commutant N)).mp h
    rw [mem_commutant_iff]
    intro b hb
    refine ContinuousLinearMap.ext fun v => ?_
    have hcomm := congrArg (fun C : W →L[ℂ] W => ((C (W.orthogonalProjectionOnto v) : W) : H))
      (mem_commutant_iff.1 hY _ (IsNormalMap.mem_range.2 ⟨⟨b, hb⟩, rfl⟩))
    simp only [mul_apply_eq_comp, coe_reduceRep_apply] at hcomm
    have hbp : W.orthogonalProjectionOnto (b v) =
        reduceRep W hW' ⟨b, hb⟩ (W.orthogonalProjectionOnto v) := Subtype.ext (by
      rw [coe_reduceRep_apply, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact congrArg (fun C : H →L[ℂ] H => C v) (mem_commutant_iff.1 hb _ hW))
    show b ((Y (W.orthogonalProjectionOnto v) : W) : H) =
      ((Y (W.orthogonalProjectionOnto (b v)) : W) : H)
    rw [hbp, hcomm]
  rw [commutant_commutant] at hZ₁
  obtain ⟨b, hb⟩ := IsNormalMap.mem_range.1 hZ₁
  exact ⟨b, b.2, fun w => by rw [← hb, coe_reduceRep_apply]⟩

variable {M : VonNeumannAlgebra H}

/-- The range of a projection of `M`. -/
abbrev cornerSpace (p : M.toStarSubalgebra) : Submodule ℂ H :=
  LinearMap.range (p : H →L[ℂ] H).toLinearMap

/-- The range of a projection has an orthogonal projection. -/
theorem exists_starProjection_cornerSpace {p : M.toStarSubalgebra} (hp : IsStarProjection p) :
    ∃ _ : (cornerSpace p).HasOrthogonalProjection,
      (p : H →L[ℂ] H) = (cornerSpace p).starProjection :=
  isStarProjection_iff_eq_starProjection_range.1 (hp.map M.toStarSubalgebra.subtype)

variable (p : M.toStarSubalgebra) [CompleteSpace (cornerSpace p)]
  (hp : (cornerSpace p).starProjection = (p : H →L[ℂ] H))

include hp in
/-- The range projection lies in the bicommutant. -/
theorem starProjection_mem_commutant_commutant :
    (cornerSpace p).starProjection ∈ M.commutant.commutant := by
  rw [hp, commutant_commutant]
  exact p.2

/-- The corner of a projection, acting on its range. -/
def cornerAlgebra : VonNeumannAlgebra (cornerSpace p) :=
  (IsNormalMap.range (reduceRep (cornerSpace p) (starProjection_mem_commutant_commutant p hp))
    (isNormalMap_reduceRep _ _)).commutant

/-- The extension by zero of an operator of the corner space. -/
def extendOp (T : cornerSpace p →L[ℂ] cornerSpace p) : H →L[ℂ] H :=
  (cornerSpace p).subtypeL ∘L T ∘L (cornerSpace p).subtypeL.adjoint

include hp in
/-- The extension by zero, at a vector. -/
theorem extendOp_apply (T : cornerSpace p →L[ℂ] cornerSpace p) (v : H) (w : cornerSpace p)
    (hw : (w : H) = (p : H →L[ℂ] H) v) : extendOp p T v = T w := by
  have : (cornerSpace p).subtypeL.adjoint v = w := Subtype.ext (by
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply, hw, hp])
  show ((T ((cornerSpace p).subtypeL.adjoint v) : cornerSpace p) : H) = _
  rw [this]

include hp in
/-- The extension by zero of an element of the corner lies in the algebra. -/
theorem extendOp_mem {T : cornerSpace p →L[ℂ] cornerSpace p} (hT : T ∈ cornerAlgebra p hp) :
    extendOp p T ∈ M := by
  suffices h : extendOp p T ∈ M.commutant.commutant from
    (congrArg (fun N : VonNeumannAlgebra H => extendOp p T ∈ N) (commutant_commutant M)).mp h
  rw [mem_commutant_iff]
  intro b hb
  refine ContinuousLinearMap.ext fun v => ?_
  let w : cornerSpace p := ⟨(p : H →L[ℂ] H) v, ⟨v, rfl⟩⟩
  have hW := starProjection_mem_commutant_commutant p hp
  set R := reduceRep (cornerSpace p) hW ⟨b, hb⟩ with hRdef
  have hR : ∀ u, (R u : H) = b u := coe_reduceRep_apply _ _ _
  have hmem : R ∈ IsNormalMap.range (reduceRep (cornerSpace p) hW) (isNormalMap_reduceRep _ _) :=
    IsNormalMap.mem_range.2 ⟨⟨b, hb⟩, hRdef.symm⟩
  have hT' : T ∈ (IsNormalMap.range (reduceRep (cornerSpace p) hW)
      (isNormalMap_reduceRep _ _)).commutant := hT
  have hcomm : R (T w) = T (R w) := by
    have := mem_commutant_iff.1 hT' R hmem
    exact congrArg (fun A : cornerSpace p →L[ℂ] cornerSpace p => A w) this
  have hbp : (R w : H) = (p : H →L[ℂ] H) (b v) := by
    rw [hR]
    exact (congrArg (fun A : H →L[ℂ] H => A v) (mem_commutant_iff.1 hb _ p.2)).symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, extendOp_apply p hp T v w rfl,
    extendOp_apply p hp T (b v) (R w) hbp, ← hcomm, hR]

/-- The element of `M` given by an element of the corner. -/
def cornerLift (T : (cornerAlgebra p hp).toStarSubalgebra) : M.toStarSubalgebra :=
  ⟨extendOp p T, extendOp_mem p hp T.2⟩

/-- The lift is multiplicative. -/
theorem cornerLift_mul (T T' : (cornerAlgebra p hp).toStarSubalgebra) :
    cornerLift p hp (T * T') = cornerLift p hp T * cornerLift p hp T' := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  show extendOp p ((T : cornerSpace p →L[ℂ] cornerSpace p) * (T' : cornerSpace p →L[ℂ] cornerSpace p))
    v = extendOp p T (extendOp p T' v)
  let w : cornerSpace p := ⟨(p : H →L[ℂ] H) v, ⟨v, rfl⟩⟩
  rw [extendOp_apply p hp _ v w rfl, extendOp_apply p hp _ v w rfl,
    extendOp_apply p hp _ _ ((T' : cornerSpace p →L[ℂ] cornerSpace p) w) (by
      rw [← hp, Submodule.starProjection_eq_self_iff.2 (Submodule.coe_mem _)]), mul_apply_eq_comp]

/-- The lift commutes with the adjoint. -/
theorem cornerLift_star (T : (cornerAlgebra p hp).toStarSubalgebra) :
    cornerLift p hp (star T) = star (cornerLift p hp T) := by
  refine Subtype.ext ?_
  show extendOp p (star (T : cornerSpace p →L[ℂ] cornerSpace p)) = star (extendOp p T)
  rw [extendOp, extendOp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- The lift of the unit is the projection. -/
theorem cornerLift_one : cornerLift p hp 1 = p := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  exact extendOp_apply p hp 1 v ⟨(p : H →L[ℂ] H) v, ⟨v, rfl⟩⟩ rfl

/-- The lift is additive. -/
theorem cornerLift_add (T T' : (cornerAlgebra p hp).toStarSubalgebra) :
    cornerLift p hp (T + T') = cornerLift p hp T + cornerLift p hp T' := by
  refine Subtype.ext ?_
  show extendOp p ((T : cornerSpace p →L[ℂ] cornerSpace p) +
    (T' : cornerSpace p →L[ℂ] cornerSpace p)) = extendOp p T + extendOp p T'
  simp [extendOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- The lift is homogeneous. -/
theorem cornerLift_smul (c : ℂ) (T : (cornerAlgebra p hp).toStarSubalgebra) :
    cornerLift p hp (c • T) = c • cornerLift p hp T := by
  refine Subtype.ext ?_
  show extendOp p (c • (T : cornerSpace p →L[ℂ] cornerSpace p)) = c • extendOp p T
  simp [extendOp, ContinuousLinearMap.smul_comp]

/-- A lift is unchanged by the projection on the right. -/
theorem cornerLift_mul_self (T : (cornerAlgebra p hp).toStarSubalgebra) :
    cornerLift p hp T * p = cornerLift p hp T :=
  (congrArg (cornerLift p hp T * ·) (cornerLift_one p hp).symm).trans
    (by rw [← cornerLift_mul, mul_one])

/-- A lift is unchanged by the projection on the left. -/
theorem self_mul_cornerLift (T : (cornerAlgebra p hp).toStarSubalgebra) :
    p * cornerLift p hp T = cornerLift p hp T :=
  (congrArg (· * cornerLift p hp T) (cornerLift_one p hp).symm).trans
    (by rw [← cornerLift_mul, one_mul])

/-- The lift is injective. -/
theorem cornerLift_injective : Function.Injective (cornerLift p hp) := fun T T' h => by
  refine Subtype.ext (ContinuousLinearMap.ext fun w => Subtype.ext ?_)
  have hw : (w : H) = (p : H →L[ℂ] H) w := by
    rw [← hp, Submodule.starProjection_eq_self_iff.2 w.2]
  rw [← extendOp_apply p hp (T : cornerSpace p →L[ℂ] cornerSpace p) w w hw,
    ← extendOp_apply p hp (T' : cornerSpace p →L[ℂ] cornerSpace p) w w hw]
  exact congrArg (fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) w) h

/-- Every element of `p M p` is a lift. -/
theorem exists_cornerLift_eq (x : M.toStarSubalgebra) :
    ∃ T, cornerLift p hp T = p * x * p := by
  let T : cornerSpace p →L[ℂ] cornerSpace p :=
    (cornerSpace p).subtypeL.adjoint ∘L (x : H →L[ℂ] H) ∘L (cornerSpace p).subtypeL
  have hTv : ∀ u : cornerSpace p, (T u : H) = (p : H →L[ℂ] H) ((x : H →L[ℂ] H) u) := fun u => by
    show (((cornerSpace p).subtypeL.adjoint _ : cornerSpace p) : H) = _
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply, hp]
    rfl
  have hT : T ∈ cornerAlgebra p hp := by
    refine mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun u => Subtype.ext ?_
    obtain ⟨b, rfl⟩ := IsNormalMap.mem_range.1 hg
    have e1 := congrArg (fun A : H →L[ℂ] H => A u) (mem_commutant_iff.1 b.2 _ x.2)
    simp only [mul_apply_eq_comp] at e1
    have e2 := congrArg (fun A : H →L[ℂ] H => A ((x : H →L[ℂ] H) u))
      (mem_commutant_iff.1 b.2 _ p.2)
    simp only [mul_apply_eq_comp] at e2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_reduceRep_apply, hTv, hTv, coe_reduceRep_apply,
      e1, e2]
  refine ⟨⟨T, hT⟩, Subtype.ext (ContinuousLinearMap.ext fun v => ?_)⟩
  exact (extendOp_apply p hp T v ⟨_, v, rfl⟩ rfl).trans (hTv _)

include hp in
/-- The projection is a star projection. -/
theorem isStarProjection_of_eq : IsStarProjection p :=
  ⟨Subtype.ext (by rw [MulMemClass.coe_mul, ← hp]
                   exact isStarProjection_starProjection.isIdempotentElem),
    Subtype.ext (by rw [StarMemClass.coe_star, ← hp]
                    exact isStarProjection_starProjection.isSelfAdjoint)⟩

namespace StandardForm

variable (S : StandardForm M)

/-- The space of the corner in a standard form: the range of `p J p J`. -/
abbrev cornerRange (p : M.toStarSubalgebra) : Submodule ℂ S.space :=
  LinearMap.eqLocus (S.rep p * (S.right p).unop).toLinearMap LinearMap.id

/-- The space of the corner is complete. -/
instance instCompleteSpaceCornerRange (p : M.toStarSubalgebra) :
    CompleteSpace (S.cornerRange p) :=
  (isClosed_eq (S.rep p * (S.right p).unop).continuous continuous_id).completeSpace_coe

omit [CompleteSpace (cornerSpace p)] in
/-- Membership in the space of the corner. -/
theorem mem_cornerRange {v : S.space} :
    v ∈ S.cornerRange p ↔ S.rep p ((S.right p).unop v) = v := Iff.rfl

omit [CompleteSpace (cornerSpace p)] in
/-- Both projections fix the space of the corner. -/
theorem rep_apply_of_mem_cornerRange (hps : IsStarProjection p) {v : S.space}
    (hv : v ∈ S.cornerRange p) : S.rep p v = v ∧ (S.right p).unop v = v := by
  constructor
  · rw [← (S.mem_cornerRange p).1 hv, ← S.rep_mul_apply, hps.isIdempotentElem.eq]
  · conv_lhs => rw [← (S.mem_cornerRange p).1 hv, ← S.rep_right_comm, ← mul_apply_eq_comp (S.right p).unop,
      ← MulOpposite.unop_mul, ← map_mul, hps.isIdempotentElem.eq]
    exact (S.mem_cornerRange p).1 hv

omit [CompleteSpace (cornerSpace p)] in
/-- The orthogonal projection on the space of the corner. -/
theorem starProjection_cornerRange (hps : IsStarProjection p) (v : S.space) :
    (S.cornerRange p).starProjection v = S.rep p ((S.right p).unop v) := by
  have hq : IsStarProjection (S.right p).unop := by
    refine ⟨?_, ?_⟩
    · show (S.right p).unop * (S.right p).unop = _
      rw [← MulOpposite.unop_mul, ← map_mul, hps.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, ← MulOpposite.unop_star, ← map_star, hps.isSelfAdjoint.star_eq]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [S.mem_cornerRange, ← S.rep_right_comm, ← mul_apply_eq_comp (S.right p).unop,
      ← MulOpposite.unop_mul, ← map_mul, ← S.rep_mul_apply, hps.isIdempotentElem.eq]
  · have hr := hps.map S.rep
    have h1 := (S.rep_apply_of_mem_cornerRange p hps hw)
    rw [inner_sub_left, sub_eq_zero]
    conv_rhs => rw [← hr.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, h1.1, ← hq.isSelfAdjoint.star_eq,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, h1.2]

/-- The representation of the corner. -/
def cornerRep : (cornerAlgebra p hp).toStarSubalgebra →⋆ₐ[ℂ]
    (S.cornerRange p →L[ℂ] S.cornerRange p) where
  toFun T := ((S.rep (cornerLift p hp T)) ∘L (S.cornerRange p).subtypeL).codRestrict
    (S.cornerRange p) fun w => by
      show S.rep p ((S.right p).unop (S.rep (cornerLift p hp T) w)) = _
      rw [← S.rep_right_comm (cornerLift p hp T) p,
        (S.rep_apply_of_mem_cornerRange p (isStarProjection_of_eq p hp) w.2).2,
        ← S.rep_mul_apply, self_mul_cornerLift]
      rfl
  map_one' := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    show S.rep (cornerLift p hp 1) w = w
    rw [cornerLift_one, (S.rep_apply_of_mem_cornerRange p (isStarProjection_of_eq p hp) w.2).1]
  map_mul' T T' := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    show S.rep (cornerLift p hp (T * T')) w =
      S.rep (cornerLift p hp T) (S.rep (cornerLift p hp T') w)
    rw [cornerLift_mul, S.rep_mul_apply]
  map_zero' := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    show S.rep (cornerLift p hp 0) w = 0
    rw [← zero_smul ℂ (0 : (cornerAlgebra p hp).toStarSubalgebra), cornerLift_smul, zero_smul,
      map_zero, zero_apply]
  map_add' T T' := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    show S.rep (cornerLift p hp (T + T')) w =
      S.rep (cornerLift p hp T) w + S.rep (cornerLift p hp T') w
    rw [cornerLift_add, map_add, add_apply]
  commutes' c := by
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    show S.rep (cornerLift p hp (algebraMap ℂ (cornerAlgebra p hp).toStarSubalgebra c)) w =
      c • (w : S.space)
    rw [Algebra.algebraMap_eq_smul_one, cornerLift_smul, cornerLift_one, map_smul, smul_apply,
      (S.rep_apply_of_mem_cornerRange p (isStarProjection_of_eq p hp) w.2).1]
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
    show ⟪S.rep (cornerLift p hp (star T)) v, (w : S.space)⟫_ℂ =
      ⟪(v : S.space), S.rep (cornerLift p hp T) w⟫_ℂ
    rw [cornerLift_star, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

/-- The value of the representation of the corner. -/
theorem coe_cornerRep_apply (T : (cornerAlgebra p hp).toStarSubalgebra) (w : S.cornerRange p) :
    (S.cornerRep p hp T w : S.space) = S.rep (cornerLift p hp T) w := rfl

/-- The representation of the corner is faithful. -/
theorem cornerRep_injective : Function.Injective (S.cornerRep p hp) := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  have hps := isStarProjection_of_eq p hp
  refine cornerLift_injective p hp ?_
  have h0 : cornerLift p hp T * p = 0 :=
    S.mul_eq_zero_of_rep_mul_right hps.isSelfAdjoint fun v => by
      have hmem : S.rep p ((S.right p).unop v) ∈ S.cornerRange p := by
        rw [← S.starProjection_cornerRange p hps]
        exact Submodule.starProjection_apply_mem _ _
      have h := S.coe_cornerRep_apply p hp T ⟨_, hmem⟩
      rw [hT, zero_apply, ← S.rep_mul_apply, cornerLift_mul_self] at h
      exact h.symm
  rw [cornerLift_mul_self] at h0
  rw [h0, ← zero_smul ℂ (0 : (cornerAlgebra p hp).toStarSubalgebra), cornerLift_smul, zero_smul]

/-- The representation of the corner is normal. -/
theorem isNormalMap_cornerRep : IsNormalMap fun T => S.cornerRep p hp T := by
  refine ⟨fun x => norm_starAlgHom_le _ x, fun T hT => ?_⟩
  have hnorm : ∀ T : (cornerAlgebra p hp).toStarSubalgebra,
      ‖(T : cornerSpace p →L[ℂ] cornerSpace p)‖ ≤ 1 →
        ‖(cornerLift p hp T : H →L[ℂ] H)‖ ≤ 1 := fun T hT => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    show ‖(cornerSpace p).subtypeL ((T : cornerSpace p →L[ℂ] cornerSpace p)
      ((cornerSpace p).subtypeL.adjoint v))‖ ≤ 1 * ‖v‖
    rw [one_mul, Submodule.adjoint_subtypeL]
    show ‖(T : cornerSpace p →L[ℂ] cornerSpace p) ((cornerSpace p).orthogonalProjectionOnto v)‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hT).trans ?_
    exact ((cornerSpace p).orthogonalProjectionOnto.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjectionOnto_norm_le _))
  have hlift : Tendsto (cornerLift p hp)
      (comap toWOT (𝓝 (toWOT T)) ⊓ 𝓟 {y | ‖(y : cornerSpace p →L[ℂ] cornerSpace p)‖ ≤ 1})
      (comap toWOT (𝓝 (toWOT (cornerLift p hp T))) ⊓ 𝓟 {y | ‖(y : H →L[ℂ] H)‖ ≤ 1}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 <| mem_inf_of_right <|
      mem_principal.2 fun y hy => hnorm y hy⟩
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      ((isNormalMap_subtype (cornerAlgebra p hp)).2 T hT) ((cornerSpace p).subtypeL.adjoint v)
      ((cornerSpace p).subtypeL.adjoint w)
    have e : ∀ y : (cornerAlgebra p hp).toStarSubalgebra,
        ⟪(cornerSpace p).subtypeL.adjoint w,
          (y : cornerSpace p →L[ℂ] cornerSpace p) ((cornerSpace p).subtypeL.adjoint v)⟫_ℂ =
        ⟪w, (cornerLift p hp y : H →L[ℂ] H) v⟫_ℂ :=
      fun y => ContinuousLinearMap.adjoint_inner_left _ _ _
    exact (h.congr fun y => e y).trans (le_of_eq (congrArg 𝓝 (e T)))
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  exact ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (S.rep_normal.2 _ (hnorm T hT)) v w).comp hlift)

/-- The algebra of the corner on its space. -/
def cornerImage : VonNeumannAlgebra (S.cornerRange p) :=
  IsNormalMap.range (S.cornerRep p hp) (S.isNormalMap_cornerRep p hp)

/-- **The commutant of the corner is the corner of the right action.** -/
theorem exists_right_eq_of_mem_commutant {a : S.cornerRange p →L[ℂ] S.cornerRange p}
    (ha : a ∈ (S.cornerImage p hp).commutant) :
    ∃ y, ∀ w, (a w : S.space) = (S.right y).unop w := by
  have hps := isStarProjection_of_eq p hp
  obtain ⟨_, hW⟩ := isStarProjection_iff_eq_starProjection_range.1 (hps.map S.rep)
  set W₁ := (S.rep p).range
  have hcl : IsClosed (W₁ : Set S.space) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range (hps.map S.rep).isIdempotentElem
  have : CompleteSpace W₁ := hcl.completeSpace_coe
  let P := (S.cornerRange p).orthogonalProjectionOnto
  have hP : ∀ v, (P v : S.space) = S.rep p ((S.right p).unop v) := fun v =>
    (Submodule.coe_orthogonalProjectionOnto_apply _ v).trans (S.starProjection_cornerRange p hps v)
  have hAW : ∀ v : W₁, (a (P v) : S.space) ∈ W₁ := fun v =>
    ⟨_, (S.rep_apply_of_mem_cornerRange p hps (a _).2).1⟩
  let Z : W₁ →L[ℂ] W₁ :=
    (((S.cornerRange p).subtypeL ∘L a ∘L P) ∘L W₁.subtypeL).codRestrict W₁ hAW
  obtain ⟨b, hb, hbZ⟩ := exists_commutant_eq_of_commute S.algebra W₁
    (by rw [← hW]; exact S.rep_mem_algebra p) Z fun Y hY v => by
    obtain ⟨z, hz⟩ := IsNormalMap.mem_range.1 hY
    obtain ⟨T, hT⟩ := exists_cornerLift_eq p hp z
    have hfix : ∀ u : W₁, S.rep p (u : S.space) = u := fun u => by
      rw [hW]
      exact Submodule.starProjection_eq_self_iff.2 u.2
    have hzT : ∀ u : W₁, S.rep (cornerLift p hp T) u = (Y u : S.space) := fun u => by
      rw [hT, S.rep_mul_apply, S.rep_mul_apply, hfix, hz]
      show S.rep p ((Y (W₁.orthogonalProjectionOnto (u : S.space)) : W₁) : S.space) = _
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hfix]
    refine Subtype.ext ?_
    show ((Y (Z v) : W₁) : S.space) = (a (P (Y v)) : S.space)
    rw [← hzT (Z v)]
    show S.rep (cornerLift p hp T) (a (P v) : S.space) = _
    have e : P (Y v : S.space) = S.cornerRep p hp T (P v) := Subtype.ext (by
      rw [S.coe_cornerRep_apply p hp T (P v), hP, hP, ← hzT v,
        ← S.rep_right_comm (cornerLift p hp T) p, ← S.rep_mul_apply, ← S.rep_mul_apply,
        cornerLift_mul_self, self_mul_cornerLift])
    rw [e, ← S.coe_cornerRep_apply p hp T (a (P v))]
    exact congrArg Subtype.val
      (congrArg (fun C : S.cornerRange p →L[ℂ] S.cornerRange p => C (P v))
        (mem_commutant_iff.1 ha _ (IsNormalMap.mem_range.2 ⟨T, rfl⟩)))
  obtain ⟨y, hy⟩ := S.mem_algebra_commutant.1 hb
  refine ⟨y, fun w => ?_⟩
  have hwW : (w : S.space) ∈ W₁ := ⟨_, (S.rep_apply_of_mem_cornerRange p hps w.2).1⟩
  have hPw : P (w : S.space) = w :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
  calc (a w : S.space) = (Z ⟨_, hwW⟩ : S.space) := by
        show _ = (a (P (w : S.space)) : S.space)
        rw [hPw]
    _ = _ := by rw [← hbZ, hy]

/-- The conjugation of the corner. -/
def cornerConj (hps : IsStarProjection p) : S.cornerRange p ≃ₗᵢ⋆[ℂ] S.cornerRange p where
  toFun w := ⟨S.J w, by
    rw [S.mem_cornerRange, ← S.J_rep_right hps.isSelfAdjoint, (S.mem_cornerRange p).1 w.2]⟩
  invFun w := ⟨S.J w, by
    rw [S.mem_cornerRange, ← S.J_rep_right hps.isSelfAdjoint, (S.mem_cornerRange p).1 w.2]⟩
  left_inv w := Subtype.ext (S.J_J w)
  right_inv w := Subtype.ext (S.J_J w)
  map_add' u w := Subtype.ext (map_add S.J (u : S.space) w)
  map_smul' c w := Subtype.ext (map_smulₛₗ S.J c (w : S.space))
  norm_map' w := S.J.norm_map w

variable {p} in
omit [CompleteSpace (cornerSpace p)] in
/-- The conjugation of the corner is the restricted one. -/
theorem coe_cornerConj (hps : IsStarProjection p) (w : S.cornerRange p) :
    (S.cornerConj p hps w : S.space) = S.J w := rfl

variable {ξ : S.space} (hξ : S.IsCarried p ξ)

/-- The vector, in the space of the corner. -/
def cornerVec : S.cornerRange p :=
  ⟨ξ, by rw [S.mem_cornerRange, hξ.right_apply, hξ.rep_apply]⟩

/-- **The corner is in standard position.** -/
theorem isConeConjugation_corner :
    TomitaTakesaki.IsConeConjugation (S.cornerImage p hp) (S.cornerVec p hξ)
      (S.cornerConj p hξ.isStarProjection) (Subtype.val ⁻¹' S.cone) where
  involutive w := Subtype.ext (S.J_J w)
  mem_commutant a ha := by
    obtain ⟨T, rfl⟩ := IsNormalMap.mem_range.1 ha
    refine mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun w => Subtype.ext ?_
    obtain ⟨T', rfl⟩ := IsNormalMap.mem_range.1 hg
    simp only [mul_apply_eq_comp, TomitaTakesaki.antiConj_apply, coe_cornerConj,
      coe_cornerRep_apply]
    rw [← star_star (cornerLift p hp T), ← S.right_apply, ← S.right_apply, S.rep_right_comm]
  mem b hb := by
    obtain ⟨y, hy⟩ := S.exists_right_eq_of_mem_commutant p hp hb
    obtain ⟨T, hT⟩ := exists_cornerLift_eq p hp (star y)
    refine IsNormalMap.mem_range.2 ⟨T, ContinuousLinearMap.ext fun w => Subtype.ext ?_⟩
    have e : S.rep (star y) w =
        (TomitaTakesaki.antiConj (S.cornerConj p hξ.isStarProjection) b w : S.space) := by
      rw [TomitaTakesaki.antiConj_apply, coe_cornerConj, hy, coe_cornerConj, S.right_apply,
        S.J_J, S.J_J]
    rw [coe_cornerRep_apply, hT, S.rep_mul_apply, S.rep_mul_apply,
      (S.rep_apply_of_mem_cornerRange p hξ.isStarProjection w.2).1, e,
      (S.rep_apply_of_mem_cornerRange p hξ.isStarProjection (Submodule.coe_mem _)).1]
  selfDual := by
    refine Set.ext fun w => ⟨fun hw η hη => ?_, fun hw => ?_⟩
    · have h : (w : S.space) ∈ S.cone := hw
      rw [S.cone_eq] at h
      exact h _ hη
    · show (w : S.space) ∈ S.cone
      rw [S.cone_eq]
      intro η hη
      have e : ⟪(w : S.space), η⟫_ℂ = ⟪(w : S.space), (S.cornerRange p).starProjection η⟫_ℂ := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 w.2]
      rw [e]
      refine hw ⟨_, Submodule.starProjection_apply_mem _ η⟩ ?_
      show (S.cornerRange p).starProjection η ∈ S.cone
      rw [S.starProjection_cornerRange p hξ.isStarProjection]
      exact S.rep_right_mem_cone hξ.isStarProjection.isSelfAdjoint hη
  fixed w hw := Subtype.ext (S.J_of_mem_cone _ hw)
  self_mem := hξ.mem_cone
  mul_mem a ha w hw := by
    obtain ⟨T, rfl⟩ := IsNormalMap.mem_range.1 ha
    show S.rep (cornerLift p hp T) (S.J (S.rep (cornerLift p hp T) (S.J w))) ∈ S.cone
    have h := S.mul_right_mem_cone (cornerLift p hp T) w hw
    rwa [S.right_apply, star_star] at h

/-- **The vector is cyclic and separating for the corner.** -/
theorem isCyclicSeparating_corner :
    TomitaTakesaki.IsCyclicSeparating (S.cornerImage p hp) (S.cornerVec p hξ) := by
  have hsep : ∀ a ∈ S.cornerImage p hp, a (S.cornerVec p hξ) = 0 → a = 0 := by
    intro a ha h0
    obtain ⟨T, rfl⟩ := IsNormalMap.mem_range.1 ha
    have h1 := hξ.mul_eq_zero _ (congrArg Subtype.val h0)
    rw [cornerLift_mul_self] at h1
    refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    rw [coe_cornerRep_apply, h1, map_zero]
    rfl
  refine TomitaTakesaki.IsCyclicSeparating.of_separating
    (dense_apply_of_commutant_separating _ fun b hb h0 => ?_) hsep
  set j := S.cornerConj p hξ.isStarProjection
  have h1 : TomitaTakesaki.antiConj j b = 0 :=
    hsep _ ((S.isConeConjugation_corner p hp hξ).mem b hb) <| by
      rw [TomitaTakesaki.antiConj_apply,
        (S.isConeConjugation_corner p hp hξ).fixed (S.cornerVec p hξ) hξ.mem_cone, h0, map_zero]
  refine ContinuousLinearMap.ext fun w => j.injective ?_
  have h2 := congrArg (fun C : S.cornerRange p →L[ℂ] S.cornerRange p => C (j w)) h1
  rw [TomitaTakesaki.antiConj_apply, (S.isConeConjugation_corner p hp hξ).involutive] at h2
  rw [h2, zero_apply, zero_apply, map_zero]

include hξ in
/-- **Corners with the same support in two standard forms are unitarily equivalent**, compatibly
with the algebra and the cones. -/
theorem exists_corner_intertwiner (S' : StandardForm M) {η : S'.space}
    (hη : S'.IsCarried p η) :
    ∃ U : S.cornerRange p ≃ₗᵢ[ℂ] S'.cornerRange p,
      (∀ T w, U (S.cornerRep p hp T w) = S'.cornerRep p hp T (U w)) ∧
      ∀ w : S.cornerRange p, (w : S.space) ∈ S.cone ↔ (U w : S'.space) ∈ S'.cone := by
  have hinj := S.cornerRep_injective p hp
  obtain ⟨σ, hσ, hσ'⟩ := (IsNormalMap.toRange (S.cornerRep p hp)
    (S.isNormalMap_cornerRep p hp)).exists_inverse
      ⟨fun x y h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective _ _⟩
  let π := (S'.cornerRep p hp).comp σ.toStarAlgHom
  have hπ : IsNormalMap fun x => π x :=
    IsNormalMap.comp (S'.isNormalMap_cornerRep p hp) σ
  have hπinj : Function.Injective π :=
    (S'.cornerRep_injective p hp).comp fun x y h => by
      have hx := congrArg (fun ρ : NormalStarAlgHom _ _ => ρ x) hσ'
      have hy := congrArg (fun ρ : NormalStarAlgHom _ _ => ρ y) hσ'
      exact hx.symm.trans
        ((congrArg (IsNormalMap.toRange (S.cornerRep p hp) _).toStarAlgHom h).trans hy)
  have hrange : IsNormalMap.range π hπ = S'.cornerImage p hp := by
    refine SetLike.ext fun z => ?_
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
      exact IsNormalMap.mem_range.2 ⟨_, rfl⟩
    · obtain ⟨T, rfl⟩ := IsNormalMap.mem_range.1 hz
      refine IsNormalMap.mem_range.2 ⟨IsNormalMap.toRange (S.cornerRep p hp) _ T, ?_⟩
      exact congrArg (S'.cornerRep p hp) (congrArg (fun ρ : NormalStarAlgHom _ _ => ρ T) hσ)
  have h' := S'.isConeConjugation_corner p hp hη
  have hΩ' := S'.isCyclicSeparating_corner p hp hη
  rw [← hrange] at h' hΩ'
  obtain ⟨U, hU, -, hC⟩ := (S.isConeConjugation_corner p hp hξ).exists_unitary
    (S.isCyclicSeparating_corner p hp hξ) π hπ hπinj h' hΩ'
  refine ⟨U, fun T w => ?_, fun w => hC w⟩
  have h := hU (IsNormalMap.toRange (S.cornerRep p hp) (S.isNormalMap_cornerRep p hp) T) w
  refine h.trans ?_
  show S'.cornerRep p hp (σ (IsNormalMap.toRange (S.cornerRep p hp) _ T)) (U w) = _
  exact congrArg (fun T' => S'.cornerRep p hp T' (U w))
    (congrArg (fun ρ : NormalStarAlgHom _ _ => ρ T) hσ)

end StandardForm

end VonNeumannAlgebra
