import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Canon.Lemmas.VonNeumann.Elements
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra

/-!
# Spatial tensor products of central corners

For central projections `z` of `M` and `w` of `N` the spatial tensor product of the corners sits
in `M ⊗̄ N` as the corner at `z ⊗ w`. Hence a normal homomorphism out of `M ⊗̄ N` that sends both
projections to a central projection `r` of the target induces one between the corners.

## Main results

* `VonNeumannAlgebra.tensorExtend`: the extension by zero from the tensor product of two corners.
* `VonNeumannAlgebra.exists_normalStarAlgHom_centralCorner`: the induced homomorphism.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] elementsAddCommMonoid elementsModule

open HilbertTensor

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The tensor product of the ranges of two projections in the tensor product. -/
def tensorInclusion (z : H →L[ℂ] H) (w : K →L[ℂ] K) :
    HilbertTensor (fixedSpace z) (fixedSpace w) →L[ℂ] HilbertTensor H K :=
  map (fixedSpace z).subtypeL (fixedSpace w).subtypeL

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {z : H →L[ℂ] H} {w : K →L[ℂ] K}
  (hz : z ∈ centreAlgebra M) (hp : IsStarProjection z) (hw : w ∈ centreAlgebra N)
  (hq : IsStarProjection w)

/-- The inclusion is an isometry. -/
theorem adjoint_tensorInclusion_comp :
    (tensorInclusion z w).adjoint ∘L tensorInclusion z w = 1 := by
  rw [tensorInclusion, adjoint_map, ← HilbertTensor.map_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_subtypeL]
  refine HilbertTensor.ext fun u v => ?_
  simp

include hp hq in
/-- The inclusion followed by its adjoint is the product projection. -/
theorem tensorInclusion_comp_adjoint :
    tensorInclusion z w ∘L (tensorInclusion z w).adjoint = map z w := by
  rw [tensorInclusion, adjoint_map, ← HilbertTensor.map_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_subtypeL]
  congr 1
  · exact starProjection_fixedSpace hp
  · exact starProjection_fixedSpace hq

omit [CompleteSpace K] in
include hp in
/-- The inclusion intertwines a first factor with its extension by zero. -/
theorem tensorInclusion_comp_leftAmp (x : (centralCorner hz).toStarSubalgebra) :
    tensorInclusion z w ∘L leftAmp (x : fixedSpace z →L[ℂ] fixedSpace z) =
      leftAmp (cornerExtend hz hp x : H →L[ℂ] H) ∘L tensorInclusion z w := by
  refine HilbertTensor.ext fun u v => ?_
  simp only [tensorInclusion, ContinuousLinearMap.comp_apply, leftAmp_tensorVector,
    map_tensorVector, coe_cornerExtend_apply, Submodule.adjoint_subtypeL, Submodule.coe_subtypeL,
    Submodule.subtype_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

omit [CompleteSpace H] in
include hq in
/-- The inclusion intertwines a second factor with its extension by zero. -/
theorem tensorInclusion_comp_rightAmp (y : (centralCorner hw).toStarSubalgebra) :
    tensorInclusion z w ∘L rightAmp (y : fixedSpace w →L[ℂ] fixedSpace w) =
      rightAmp (cornerExtend hw hq y : K →L[ℂ] K) ∘L tensorInclusion z w := by
  refine HilbertTensor.ext fun u v => ?_
  simp only [tensorInclusion, ContinuousLinearMap.comp_apply, rightAmp_tensorVector,
    map_tensorVector, coe_cornerExtend_apply, Submodule.adjoint_subtypeL, Submodule.coe_subtypeL,
    Submodule.subtype_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- An operator intertwined with two self-adjointly closed families commutes after compression. -/
theorem compress_comm {W : L →L[ℂ] H} {a : L →L[ℂ] L} {A g : H →L[ℂ] H}
    (h : W ∘L a = A ∘L W) (h' : W ∘L star a = star A ∘L W) (hg : A * g = g * A) :
    a * (W.adjoint ∘L g ∘L W) = (W.adjoint ∘L g ∘L W) * a := by
  have h'' : a ∘L W.adjoint = W.adjoint ∘L A := by
    have := congrArg ContinuousLinearMap.adjoint h'
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint] using this
  refine ContinuousLinearMap.ext fun v => ?_
  have e₁ := congrArg (fun T : H →L[ℂ] L => T (g (W v))) h''
  have e₂ := congrArg (fun T : H →L[ℂ] H => T (W v)) hg
  have e₃ := congrArg (fun T : L →L[ℂ] H => T v) h
  simp only [ContinuousLinearMap.comp_apply] at e₁ e₃
  simp only [mul_apply_eq_comp] at e₂
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, e₁, e₂, e₃]

include hp hq in
/-- The compression of an operator of the commutant commutes with the tensor product of the
corners. -/
theorem compress_mem_commutant {g : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hg : g ∈ (spatialTensor M N).commutant) :
    (tensorInclusion z w).adjoint ∘L g ∘L tensorInclusion z w ∈
      (spatialTensor (centralCorner hz) (centralCorner hw)).commutant := by
  obtain ⟨hl, hr⟩ := mem_commutant_spatialTensor_iff.1 hg
  refine mem_commutant_spatialTensor_iff.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · refine compress_comm (tensorInclusion_comp_leftAmp hz hp ⟨x, hx⟩) ?_
      (hl _ (cornerExtend hz hp ⟨x, hx⟩).2)
    have := tensorInclusion_comp_leftAmp (w := w) hz hp (star ⟨x, hx⟩)
    rw [cornerExtend_star] at this
    simpa only [leftAmp_eq_map, star_map, star_one, StarMemClass.coe_star] using this
  · refine compress_comm (tensorInclusion_comp_rightAmp hw hq ⟨y, hy⟩) ?_
      (hr _ (cornerExtend hw hq ⟨y, hy⟩).2)
    have := tensorInclusion_comp_rightAmp (z := z) hw hq (star ⟨y, hy⟩)
    rw [cornerExtend_star] at this
    simpa only [rightAmp_eq_map, star_map, star_one, StarMemClass.coe_star] using this

include hp hq in
/-- The extension by zero carries the tensor product of the corners into `M ⊗̄ N`. -/
theorem tensorExtend_mem {T : HilbertTensor (fixedSpace z) (fixedSpace w) →L[ℂ]
      HilbertTensor (fixedSpace z) (fixedSpace w)}
    (hT : T ∈ spatialTensor (centralCorner hz) (centralCorner hw)) :
    tensorInclusion z w ∘L T ∘L (tensorInclusion z w).adjoint ∈ spatialTensor M N := by
  rw [← commutant_commutant (spatialTensor M N)]
  refine mem_commutant_iff.2 fun g hg => ?_
  set W := tensorInclusion z w
  have hh := mem_commutant_iff.1 (compress_mem_commutant hz hp hw hq hg) _ hT
  have hP : W ∘L W.adjoint = map z w := tensorInclusion_comp_adjoint hp hq
  have hgP : map z w * g = g * map z w := mem_commutant_iff.1 hg _
    (map_mem_spatialTensor ((mem_centreAlgebra M).1 hz).1 ((mem_centreAlgebra N).1 hw).1)
  have hW : ∀ u, W (W.adjoint u) = map z w u := fun u => congrArg (fun S => S u) hP
  have hW' : ∀ u, W.adjoint (W u) = u := fun u =>
    congrArg (fun S => S u) (adjoint_tensorInclusion_comp (z := z) (w := w))
  refine ContinuousLinearMap.ext fun u => ?_
  have e₁ : g (map z w (W (T (W.adjoint u)))) = map z w (g (W (T (W.adjoint u)))) :=
    congrArg (fun S : HilbertTensor H K →L[ℂ] HilbertTensor H K => S (W (T (W.adjoint u))))
      hgP.symm
  have e₂ : T (W.adjoint (g (W (W.adjoint u)))) = W.adjoint (g (W (T (W.adjoint u)))) := by
    simpa [mul_apply_eq_comp] using congrArg (fun S => S (W.adjoint u)) hh
  have e₃ : W.adjoint (g u) = W.adjoint (g (W (W.adjoint u))) := by
    rw [hW, ← mul_apply_eq_comp g, ← hgP, mul_apply_eq_comp, ← hW, hW']
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
  rw [e₃, e₂, hW, ← e₁, ← hW, hW']

/-- The extension by zero from the tensor product of two corners into the tensor product. -/
def tensorExtend (T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    (spatialTensor M N).toStarSubalgebra :=
  ⟨tensorInclusion z w ∘L T.1 ∘L (tensorInclusion z w).adjoint,
    tensorExtend_mem hz hp hw hq T.2⟩

/-- The extension is additive. -/
theorem tensorExtend_map_add
    (S T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    tensorExtend hz hp hw hq (S + T) =
      tensorExtend hz hp hw hq S + tensorExtend hz hp hw hq T :=
  Subtype.ext (ContinuousLinearMap.ext fun _ => map_add (tensorInclusion z w) _ _)

/-- The extension is homogeneous. -/
theorem tensorExtend_map_smul (c : ℂ)
    (T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    tensorExtend hz hp hw hq (c • T) = c • tensorExtend hz hp hw hq T :=
  Subtype.ext (ContinuousLinearMap.ext fun _ => map_smul (tensorInclusion z w) _ _)

/-- The value of the extension. -/
theorem coe_tensorExtend
    (T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    (tensorExtend hz hp hw hq T).1 =
      tensorInclusion z w ∘L T.1 ∘L (tensorInclusion z w).adjoint :=
  rfl

/-- The extension is multiplicative. -/
theorem tensorExtend_map_mul
    (S T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    tensorExtend hz hp hw hq (S * T) = tensorExtend hz hp hw hq S * tensorExtend hz hp hw hq T := by
  refine Subtype.ext (ContinuousLinearMap.ext fun u => ?_)
  have hW' : ∀ v, (tensorInclusion z w).adjoint (tensorInclusion z w v) = v := fun v =>
    congrArg (fun S => S v) (adjoint_tensorInclusion_comp (z := z) (w := w))
  simp only [coe_tensorExtend, MulMemClass.coe_mul, mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply, hW']

/-- The extension commutes with the adjoint. -/
theorem tensorExtend_star
    (T : (spatialTensor (centralCorner hz) (centralCorner hw)).toStarSubalgebra) :
    tensorExtend hz hp hw hq (star T) = star (tensorExtend hz hp hw hq T) := by
  refine Subtype.ext ?_
  have h : ∀ (W : HilbertTensor (fixedSpace z) (fixedSpace w) →L[ℂ] HilbertTensor H K)
      (A : HilbertTensor (fixedSpace z) (fixedSpace w) →L[ℂ]
        HilbertTensor (fixedSpace z) (fixedSpace w)),
      W ∘L star A ∘L W.adjoint = star (W ∘L A ∘L W.adjoint) := fun W A => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  exact h (tensorInclusion z w) T.1

/-- The extension is normal. -/
theorem isNormalMap_tensorExtend :
    IsNormalMap fun T => (tensorExtend hz hp hw hq T).1 := by
  have hT : ‖(tensorInclusion z w).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_map_le _ _).trans (mul_le_one₀ (Submodule.norm_subtypeL_le _) (norm_nonneg _)
      (Submodule.norm_subtypeL_le _))
  simpa [coe_tensorExtend] using
    (isNormalMap_subtype (spatialTensor (centralCorner hz) (centralCorner hw))).compress _ hT

/-- The extension of a first factor. -/
theorem tensorExtend_leftFactor (x : M.toStarSubalgebra) :
    tensorExtend hz hp hw hq (leftFactor _ (cornerMap hz x)) =
      leftFactor N x * (leftFactor N (centralElement hz) * rightFactor M (centralElement hw)) := by
  refine Subtype.ext ?_
  rw [coe_tensorExtend, MulMemClass.coe_mul, MulMemClass.coe_mul]
  show tensorInclusion z w ∘L leftAmp _ ∘L _ = leftAmp (x : H →L[ℂ] H) * (leftAmp z * rightAmp w)
  rw [← ContinuousLinearMap.comp_assoc, tensorInclusion_comp_leftAmp hz hp,
    ContinuousLinearMap.comp_assoc, tensorInclusion_comp_adjoint hp hq, cornerExtend_cornerMap,
    leftAmp_eq_map, ← map_eq_mul, leftAmp_eq_map, ← ContinuousLinearMap.mul_def,
    ← HilbertTensor.map_mul,
    ← HilbertTensor.map_mul, mul_assoc, hp.isIdempotentElem.eq]

/-- The extension of a second factor. -/
theorem tensorExtend_rightFactor (y : N.toStarSubalgebra) :
    tensorExtend hz hp hw hq (rightFactor _ (cornerMap hw y)) =
      rightFactor M y * (leftFactor N (centralElement hz) * rightFactor M (centralElement hw)) := by
  refine Subtype.ext ?_
  rw [coe_tensorExtend, MulMemClass.coe_mul, MulMemClass.coe_mul]
  show tensorInclusion z w ∘L rightAmp _ ∘L _ = rightAmp (y : K →L[ℂ] K) * (leftAmp z * rightAmp w)
  rw [← ContinuousLinearMap.comp_assoc, tensorInclusion_comp_rightAmp hw hq,
    ContinuousLinearMap.comp_assoc, tensorInclusion_comp_adjoint hp hq, cornerExtend_cornerMap,
    rightAmp_eq_map, ← map_eq_mul, rightAmp_eq_map, ← ContinuousLinearMap.mul_def,
    ← HilbertTensor.map_mul,
    ← HilbertTensor.map_mul, mul_assoc, hq.isIdempotentElem.eq]

/-- The extension of the identity is the product of the two projections. -/
theorem tensorExtend_one : tensorExtend hz hp hw hq 1 =
    leftFactor N (centralElement hz) * rightFactor M (centralElement hw) := by
  refine Subtype.ext ?_
  rw [coe_tensorExtend, OneMemClass.coe_one, MulMemClass.coe_mul]
  show tensorInclusion z w ∘L 1 ∘L _ = leftAmp z * rightAmp w
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ← map_eq_mul,
    tensorInclusion_comp_adjoint hp hq]

section compExtend

variable {A B C : Type*} [Semiring A] [Algebra ℂ A] [StarRing A] [Semiring B] [Algebra ℂ B]
  [StarRing B] [Semiring C] [Algebra ℂ C] [StarRing C]

/-- A homomorphism of `*`-algebras after a nonunital section whose image of the identity it sends
to the identity. -/
def compExtend (f : A →⋆ₐ[ℂ] B) (e : C → A) (hadd : ∀ x y, e (x + y) = e x + e y)
    (hsmul : ∀ (c : ℂ) x, e (c • x) = c • e x) (hmul : ∀ x y, e (x * y) = e x * e y)
    (hstar : ∀ x, e (star x) = star (e x)) (hone : f (e 1) = 1) : C →⋆ₐ[ℂ] B where
  toFun x := f (e x)
  map_one' := hone
  map_mul' x y := by rw [hmul, map_mul]
  map_zero' := by rw [← zero_smul ℂ (0 : C), hsmul, zero_smul, map_zero]
  map_add' x y := by rw [hadd, map_add]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, hsmul, map_smul, hone,
    Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [hstar, map_star]

/-- The value of the composite. -/
@[simp]
theorem compExtend_apply (f : A →⋆ₐ[ℂ] B) (e : C → A) (hadd hsmul hmul hstar hone) (x : C) :
    compExtend f e hadd hsmul hmul hstar hone x = f (e x) :=
  rfl

end compExtend

include hp hq in
/-- A normal homomorphism of `M ⊗̄ N` sending both central projections to the central projection
`r` induces one of the corners. -/
theorem exists_normalStarAlgHom_centralCorner {R : VonNeumannAlgebra L} {r : L →L[ℂ] L}
    (hr : r ∈ centreAlgebra R) (hs : IsStarProjection r)
    (Φ : NormalStarAlgHom (spatialTensor M N) R)
    (hΦz : Φ (leftFactor N (centralElement hz)) = centralElement hr)
    (hΦw : Φ (rightFactor M (centralElement hw)) = centralElement hr) :
    ∃ Ψ : NormalStarAlgHom (spatialTensor (centralCorner hz) (centralCorner hw))
        (centralCorner hr),
      (∀ x, Ψ (leftFactor _ (cornerMap hz x)) = cornerMap hr (Φ (leftFactor N x))) ∧
        ∀ y, Ψ (rightFactor _ (cornerMap hw y)) = cornerMap hr (Φ (rightFactor M y)) := by
  have hone : ((cornerMap hr).comp Φ.toStarAlgHom)
      (leftFactor N (centralElement hz) * rightFactor M (centralElement hw)) = 1 := by
    rw [StarAlgHom.comp_apply, map_mul, map_mul, hΦz, hΦw, cornerMap_centralElement hr hs,
      one_mul]
  let Ψ := compExtend ((cornerMap hr).comp Φ.toStarAlgHom) (tensorExtend hz hp hw hq)
    (tensorExtend_map_add hz hp hw hq) (tensorExtend_map_smul hz hp hw hq)
    (tensorExtend_map_mul hz hp hw hq) (tensorExtend_star hz hp hw hq)
    (by rw [tensorExtend_one]; exact hone)
  refine ⟨⟨Ψ, (isNormalMap_cornerMap hr).comp_map
    (Φ.isNormal.comp_map (isNormalMap_tensorExtend hz hp hw hq))⟩, fun x => ?_, fun y => ?_⟩
  · show ((cornerMap hr).comp Φ.toStarAlgHom) (tensorExtend hz hp hw hq _) = _
    rw [tensorExtend_leftFactor, map_mul, hone, mul_one]
    rfl
  · show ((cornerMap hr).comp Φ.toStarAlgHom) (tensorExtend hz hp hw hq _) = _
    rw [tensorExtend_rightFactor, map_mul, hone, mul_one]
    rfl

end VonNeumannAlgebra
