import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Lemmas.VonNeumann.Elements

/-!
# The standard form of a central corner

A representation of a von Neumann algebra restricts, on the fixed space of the image of a central
projection `z`, to a representation of the corner at `z`; applied to a standard form this gives a
standard form of the corner.

## Main results

* `VonNeumannAlgebra.cornerRep`, `VonNeumannAlgebra.cornerRepOp`: the induced representations.
* `VonNeumannAlgebra.StandardForm.centralCorner`: the standard form of the corner.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] elementsAddCommMonoid elementsModule

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The restriction of an operator to the fixed space of an operator commuting with it. -/
def fixedRestrict (P T : K →L[ℂ] K) (h : Commute P T) : fixedSpace P →L[ℂ] fixedSpace P :=
  (T ∘L (fixedSpace P).subtypeL).codRestrict _ fun v =>
    apply_mem_fixedSpace_of_commute h.eq v.2

omit [CompleteSpace K] in
/-- The value of a restricted operator. -/
@[simp]
theorem coe_fixedRestrict_apply (P T : K →L[ℂ] K) (h : Commute P T) (v : fixedSpace P) :
    (fixedRestrict P T h v : K) = T v :=
  rfl

/-- The adjoint of a restriction is the restriction of the adjoint. -/
theorem star_fixedRestrict {P T : K →L[ℂ] K} (h : Commute P T)
    (h' : Commute P (star T)) : star (fixedRestrict P T h) = fixedRestrict P (star T) h' := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
  show ⟪(star T) (v : K), (w : K)⟫_ℂ = ⟪(v : K), T (w : K)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

variable {M : VonNeumannAlgebra H} {z : H →L[ℂ] H} (hz : z ∈ centreAlgebra M)
  (hp : IsStarProjection z)

variable (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
  (g : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ) {P : K →L[ℂ] K}
  (hfP : f (centralElement hz) = P)
  (hgP : (g (centralElement hz)).unop = P)

include hfP in
/-- The image of the projection commutes with the representation. -/
theorem commute_map_centralElement (x : M.toStarSubalgebra) : Commute P (f x) :=
  hfP ▸ ((commute_centralElement hz x).symm.map f)

include hgP in
/-- The image of the projection commutes with the antirepresentation. -/
theorem commute_unop_map_centralElement (x : M.toStarSubalgebra) : Commute P (g x).unop :=
  hgP ▸ (((commute_centralElement hz x).symm.map g).unop)

/-- The representation of the corner on the fixed space of the image of the projection. -/
def cornerRep : (centralCorner hz).toStarSubalgebra →⋆ₐ[ℂ] (fixedSpace P →L[ℂ] fixedSpace P) where
  toFun y := fixedRestrict P (f (cornerExtend hz hp y))
    (commute_map_centralElement hz f hfP _)
  map_one' := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [coe_fixedRestrict_apply,
      cornerExtend_one,
      hfP, (mem_fixedSpace P).1 v.2]
    rfl
  map_mul' x y := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    simp only [coe_fixedRestrict_apply, cornerExtend_map_mul, map_mul, mul_apply_eq_comp]
  map_zero' := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    simp
  map_add' x y := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    simp
  commutes' c := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [coe_fixedRestrict_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, smul_apply,
      cornerExtend_one,
      hfP, (mem_fixedSpace P).1 v.2]
    rfl
  map_star' y := by
    rw [star_fixedRestrict _ (by
      rw [← map_star f]; exact commute_map_centralElement hz f hfP _)]
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    simp only [coe_fixedRestrict_apply]
    rw [cornerExtend_star, map_star f]

/-- The antirepresentation of the corner. -/
def cornerRepOp :
    (centralCorner hz).toStarSubalgebra →⋆ₐ[ℂ] (fixedSpace P →L[ℂ] fixedSpace P)ᵐᵒᵖ where
  toFun y := MulOpposite.op (fixedRestrict P (g (cornerExtend hz hp y)).unop
    (commute_unop_map_centralElement hz g hgP _))
  map_one' := by
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    rw [MulOpposite.unop_op, coe_fixedRestrict_apply,
      cornerExtend_one,
      hgP, (mem_fixedSpace P).1 v.2]
    rfl
  map_mul' x y := by
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, coe_fixedRestrict_apply,
      cornerExtend_map_mul, map_mul, mul_apply_eq_comp]
  map_zero' := by
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    simp
  map_add' x y := by
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    simp
  commutes' c := by
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    rw [MulOpposite.unop_op, coe_fixedRestrict_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, MulOpposite.unop_smul, smul_apply,
      cornerExtend_one,
      hgP, (mem_fixedSpace P).1 v.2]
    rfl
  map_star' y := by
    rw [← MulOpposite.op_star, star_fixedRestrict _ (by
      rw [← MulOpposite.unop_star, ← map_star g]
      exact commute_unop_map_centralElement hz g hgP _)]
    refine MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    simp only [MulOpposite.unop_op, coe_fixedRestrict_apply]
    rw [cornerExtend_star, map_star g, MulOpposite.unop_star]

/-- The value of the representation of the corner. -/
@[simp]
theorem coe_cornerRep_apply (y : (centralCorner hz).toStarSubalgebra) (v : fixedSpace P) :
    (cornerRep hz hp f hfP y v : K) = f (cornerExtend hz hp y) v :=
  rfl

/-- The value of the antirepresentation of the corner. -/
@[simp]
theorem coe_cornerRepOp_apply (y : (centralCorner hz).toStarSubalgebra) (v : fixedSpace P) :
    (((cornerRepOp hz hp g hgP y).unop v : fixedSpace P) : K) =
      (g (cornerExtend hz hp y)).unop v :=
  rfl

/-- A compression to a closed subspace of a normal map is normal. -/
theorem isNormalMap_compress_fixed {N : VonNeumannAlgebra H} (F : N.toStarSubalgebra → (K →L[ℂ] K))
    (hF : IsNormalMap F)
    (F' : N.toStarSubalgebra → (fixedSpace P →L[ℂ] fixedSpace P))
    (h : ∀ y v, (F' y v : K) = F y v) : IsNormalMap F' := by
  have hF' : F' = fun y => (fixedSpace P).subtypeL.adjoint ∘L F y ∘L (fixedSpace P).subtypeL := by
    refine funext fun y => ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply, h,
      Submodule.coe_subtypeL, Submodule.subtype_apply, Submodule.starProjection_eq_self_iff.2
        (show F y v ∈ fixedSpace P from h y v ▸ (F' y v).2)]
  rw [hF']
  exact hF.compress _ (Submodule.norm_subtypeL_le _)

/-- A representation of the corner from a normal one is normal. -/
theorem isNormalMap_cornerRep (hf : IsNormalMap fun x => f x) :
    IsNormalMap fun y => cornerRep hz hp f hfP y :=
  isNormalMap_compress_fixed _ (hf.comp_map (isNormalMap_cornerExtend hz hp)) _ fun _ _ => rfl

namespace StandardForm

/-- The modular conjugation commutes with the image of a central projection. -/
theorem rep_J_eq (hp : IsStarProjection z) (S : StandardForm M) (v : S.space) :
    S.rep (centralElement hz) (S.J v) = S.J (S.rep (centralElement hz) v) := by
  have hstar : star (centralElement hz) = centralElement hz :=
    Subtype.ext hp.isSelfAdjoint.star_eq
  have h : S.rep (centralElement hz) v = S.J (S.rep (centralElement hz) (S.J v)) := by
    have h1 := S.right_apply (centralElement hz) v
    rwa [hstar, S.right_of_mem_center (centralElement hz) ((mem_centreAlgebra M).1 hz).2] at h1
  rw [h, S.J_J]

/-- The image of a central projection fixes the range of `J` on its fixed space. -/
theorem J_mem_fixedSpace (S : StandardForm M) {v : S.space}
    (hv : v ∈ fixedSpace (S.rep (centralElement hz))) (hp : IsStarProjection z) :
    S.J v ∈ fixedSpace (S.rep (centralElement hz)) := by
  rw [mem_fixedSpace] at hv ⊢
  rw [rep_J_eq hz hp, hv]

variable (S : StandardForm M)

include hp in
/-- The image of the projection is a projection. -/
theorem isStarProjection_rep_centralElement :
    IsStarProjection (S.rep (centralElement hz)) :=
  IsStarProjection.map (show IsStarProjection (centralElement hz) from
    ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩) S.rep

/-- The right action of the projection is its left action. -/
theorem right_centralElement :
    (S.right (centralElement hz)).unop = S.rep (centralElement hz) :=
  S.right_of_mem_center _ ((mem_centreAlgebra M).1 hz).2

/-- A vector of the range of the projection is fixed. -/
theorem rep_apply_mem_fixedSpace (hp : IsStarProjection z) (v : S.space) :
    S.rep (centralElement hz) v ∈ fixedSpace (S.rep (centralElement hz)) := by
  rw [mem_fixedSpace, ← mul_apply_eq_comp,
    (S.isStarProjection_rep_centralElement hz hp).isIdempotentElem.eq]

/-- On the range of the projection the left action factors through the corner. -/
theorem rep_cornerExtend_cornerMap_apply (x : M.toStarSubalgebra)
    (v : fixedSpace (S.rep (centralElement hz))) :
    S.rep (cornerExtend hz hp (cornerMap hz x)) v = S.rep x v := by
  rw [show cornerExtend hz hp (cornerMap hz x) = x * centralElement hz from
    Subtype.ext (cornerExtend_cornerMap hz hp x), map_mul, mul_apply_eq_comp,
    (mem_fixedSpace (S.rep (centralElement hz))).1 v.2]

/-- On the range of the projection the right action factors through the corner. -/
theorem right_cornerExtend_cornerMap_apply (x : M.toStarSubalgebra)
    (v : fixedSpace (S.rep (centralElement hz))) :
    (S.right (cornerExtend hz hp (cornerMap hz x))).unop v = (S.right x).unop v := by
  rw [show cornerExtend hz hp (cornerMap hz x) = centralElement hz * x from Subtype.ext <|
    (cornerExtend_cornerMap hz hp x).trans
      (congrArg Subtype.val (commute_centralElement hz x).eq), map_mul, MulOpposite.unop_mul,
    mul_apply_eq_comp, S.right_centralElement hz,
    (mem_fixedSpace (S.rep (centralElement hz))).1 v.2]

/-- The representation of the corner is faithful. -/
theorem centralCornerRep_injective : Function.Injective (cornerRep hz hp S.rep rfl) := fun a b hab => by
  have h : cornerExtend hz hp a = cornerExtend hz hp b := by
    refine S.rep_injective (ContinuousLinearMap.ext fun v => ?_)
    have h1 := congrArg
      (fun T : fixedSpace (S.rep (centralElement hz)) →L[ℂ] fixedSpace (S.rep (centralElement hz))
        =>
        (T ⟨_, S.rep_apply_mem_fixedSpace hz hp v⟩ : S.space)) hab
    simp only [coe_cornerRep_apply] at h1
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp (S.rep _), ← map_mul, ← map_mul,
      cornerExtend_mul_centralElement, cornerExtend_mul_centralElement] at h1
  rw [← cornerMap_cornerExtend hz hp a, h, cornerMap_cornerExtend]

/-- An operator on the range of the projection, extended by zero, commutes with an operator
whose restriction commutes with it. -/
theorem commute_extend {P u : K →L[ℂ] K} (hP : IsStarProjection P) (hu : Commute P u)
    {w : fixedSpace P →L[ℂ] fixedSpace P}
    (h : fixedRestrict P u hu * w = w * fixedRestrict P u hu) :
    u * ((fixedSpace P).subtypeL ∘L w ∘L (fixedSpace P).orthogonalProjectionOnto) =
      ((fixedSpace P).subtypeL ∘L w ∘L (fixedSpace P).orthogonalProjectionOnto) * u := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hq : (fixedSpace P).orthogonalProjectionOnto (u v) =
      fixedRestrict P u hu ((fixedSpace P).orthogonalProjectionOnto v) := by
    refine Subtype.ext ?_
    rw [coe_fixedRestrict_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fixedSpace hP]
    exact congrArg (fun T : K →L[ℂ] K => T v) hu.eq
  show u (w ((fixedSpace P).orthogonalProjectionOnto v) : K) =
    (w ((fixedSpace P).orthogonalProjectionOnto (u v)) : K)
  rw [hq, ← mul_apply_eq_comp w, ← h]
  rfl

/-- The image of the corner is its own bicommutant. -/
theorem mem_range_cornerRep
    (w : fixedSpace (S.rep (centralElement hz)) →L[ℂ] fixedSpace (S.rep (centralElement hz)))
    (hw : w ∈ Set.centralizer (Set.centralizer (Set.range (cornerRep hz hp S.rep rfl)))) :
    w ∈ Set.range (cornerRep hz hp S.rep rfl) := by
  obtain ⟨a, ha⟩ := S.mem_range_rep ((fixedSpace (S.rep (centralElement hz))).subtypeL ∘L w ∘L
      (fixedSpace (S.rep (centralElement hz))).orthogonalProjectionOnto) <|
    Set.mem_centralizer_iff.2 fun u hu => by
      have huP : Commute (S.rep (centralElement hz)) u := hu _ ⟨_, rfl⟩
      refine commute_extend (S.isStarProjection_rep_centralElement hz hp) huP
        (hw _ (Set.mem_centralizer_iff.2 ?_))
      rintro _ ⟨y, rfl⟩
      refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
      exact congrArg (fun T : S.space →L[ℂ] S.space => T v)
        (hu (S.rep (cornerExtend hz hp y)) ⟨_, rfl⟩)
  refine ⟨cornerMap hz a, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
  rw [coe_cornerRep_apply, S.rep_cornerExtend_cornerMap_apply hz hp, ha]
  show (w (Submodule.orthogonalProjectionOnto _ (v : S.space)) : S.space) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The commutant of the corner is the image of its right action. -/
theorem mem_centralizer_cornerRep_iff
    (w : fixedSpace (S.rep (centralElement hz)) →L[ℂ] fixedSpace (S.rep (centralElement hz))) :
    w ∈ Set.centralizer (Set.range (cornerRep hz hp S.rep rfl)) ↔
      ∃ y, (cornerRepOp hz hp S.right (S.right_centralElement hz) y).unop = w := by
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (S.mem_commutant ((fixedSpace (S.rep (centralElement hz))).subtypeL ∘L w ∘L
        (fixedSpace (S.rep (centralElement hz))).orthogonalProjectionOnto)).1 <|
      Set.mem_centralizer_iff.2 <| by
        rintro _ ⟨x, rfl⟩
        have hx : fixedRestrict _ (S.rep x) (commute_map_centralElement hz S.rep rfl x) =
            cornerRep hz hp S.rep rfl (cornerMap hz x) :=
          ContinuousLinearMap.ext fun v => Subtype.ext
            (S.rep_cornerExtend_cornerMap_apply hz hp x v).symm
        exact commute_extend (S.isStarProjection_rep_centralElement hz hp) _
          (hx ▸ Set.mem_centralizer_iff.1 hw _ ⟨_, rfl⟩)
    refine ⟨cornerMap hz a, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
    rw [coe_cornerRepOp_apply, S.right_cornerExtend_cornerMap_apply hz hp, ha]
    show (w (Submodule.orthogonalProjectionOnto _ (v : S.space)) : S.space) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · rintro ⟨y, rfl⟩
    refine Set.mem_centralizer_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    exact congrArg (fun T : S.space →L[ℂ] S.space => T v)
      (Set.mem_centralizer_iff.1 ((S.mem_commutant _).2 ⟨cornerExtend hz hp y, rfl⟩)
        (S.rep (cornerExtend hz hp x)) ⟨_, rfl⟩)

/-- The cone of the corner is self-dual. -/
theorem cone_fixedSpace_eq (hp : IsStarProjection z) :
    {v : fixedSpace (S.rep (centralElement hz)) | (v : S.space) ∈ S.cone} =
      {v | ∀ w ∈ {v : fixedSpace (S.rep (centralElement hz)) | (v : S.space) ∈ S.cone},
        0 ≤ ⟪v, w⟫_ℂ} := by
  refine Set.ext fun v => ⟨fun hv w hw => ?_, fun hv => ?_⟩
  · exact (Set.ext_iff.1 S.cone_eq (v : S.space)).1 hv (w : S.space) hw
  · show (v : S.space) ∈ S.cone
    rw [S.cone_eq]
    intro η hη
    have hP := S.isStarProjection_rep_centralElement hz hp
    have hPη : S.rep (centralElement hz) η ∈ S.cone := by
      have h := S.mul_right_mem_cone (centralElement hz) η hη
      rw [show star (centralElement hz) = centralElement hz from
        Subtype.ext hp.isSelfAdjoint.star_eq, S.right_centralElement hz, ← mul_apply_eq_comp,
        hP.isIdempotentElem.eq] at h
      exact h
    have h := hv ⟨_, S.rep_apply_mem_fixedSpace hz hp η⟩ hPη
    rwa [Submodule.coe_inner, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq,
      (mem_fixedSpace (S.rep (centralElement hz))).1 v.2] at h

/-- The modular conjugation on the range of the projection. -/
def restrictJ (hp : IsStarProjection z) :
    fixedSpace (S.rep (centralElement hz)) ≃ₗᵢ⋆[ℂ] fixedSpace (S.rep (centralElement hz)) where
  toFun v := ⟨S.J v, S.J_mem_fixedSpace hz v.2 hp⟩
  map_add' v w := Subtype.ext (map_add S.J (v : S.space) w)
  map_smul' c v := Subtype.ext (map_smulₛₗ S.J c (v : S.space))
  invFun v := ⟨S.J v, S.J_mem_fixedSpace hz v.2 hp⟩
  left_inv v := Subtype.ext (S.J_J v)
  right_inv v := Subtype.ext (S.J_J v)
  norm_map' v := S.J.norm_map (v : S.space)

/-- The value of the modular conjugation on the range of the projection. -/
@[simp]
theorem coe_restrictJ_apply (v : fixedSpace (S.rep (centralElement hz))) :
    (S.restrictJ hz hp v : S.space) = S.J v :=
  rfl

/-- The right action of the corner is the left one conjugated by `J`. -/
theorem cornerRepOp_eq_restrictJ (y : (VonNeumannAlgebra.centralCorner hz).toStarSubalgebra)
    (v : fixedSpace (S.rep (centralElement hz))) :
    (cornerRepOp hz hp S.right (S.right_centralElement hz) y).unop v =
      S.restrictJ hz hp (cornerRep hz hp S.rep rfl (star y) (S.restrictJ hz hp v)) := by
  refine Subtype.ext ?_
  rw [coe_cornerRepOp_apply, coe_restrictJ_apply, coe_cornerRep_apply, coe_restrictJ_apply,
    cornerExtend_star, S.right_apply]

/-- **The standard form of a central corner.** -/
def centralCorner : StandardForm (VonNeumannAlgebra.centralCorner hz) where
  space := fixedSpace (S.rep (centralElement hz))
  rep := cornerRep hz hp S.rep rfl
  rep_injective := S.centralCornerRep_injective hz hp
  rep_normal := isNormalMap_cornerRep hz hp S.rep rfl S.rep_normal
  mem_range_rep := S.mem_range_cornerRep hz hp
  J := S.restrictJ hz hp
  J_J v := Subtype.ext (S.J_J v)
  cone := {v | (v : S.space) ∈ S.cone}
  cone_eq := S.cone_fixedSpace_eq hz hp
  right := cornerRepOp hz hp S.right (S.right_centralElement hz)
  right_apply := S.cornerRepOp_eq_restrictJ hz hp
  right_normal := isNormalMap_compress_fixed _
    (S.right_normal.comp_map (isNormalMap_cornerExtend hz hp)) _ fun _ _ => rfl
  mem_commutant := S.mem_centralizer_cornerRep_iff hz hp
  right_of_mem_center c hc := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [coe_cornerRepOp_apply, coe_cornerRep_apply,
      S.right_of_mem_center _ (cornerExtend_mem_commutant hz hp hc)]
  J_of_mem_cone v hv := Subtype.ext (S.J_of_mem_cone v hv)
  mul_right_mem_cone a v hv := by
    show ((cornerRep hz hp S.rep rfl a _ :) : S.space) ∈ S.cone
    rw [coe_cornerRep_apply, coe_cornerRepOp_apply, cornerExtend_star]
    exact S.mul_right_mem_cone (cornerExtend hz hp a) v hv

end StandardForm

end VonNeumannAlgebra
