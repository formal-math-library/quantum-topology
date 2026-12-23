import Canon.Lemmas.VonNeumann.CentralDecomposition
import Canon.Lemmas.VonNeumann.Elements
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.VonNeumann.Generated

/-!
# The corner at a central projection as a summand

For a central projection `z` of a von Neumann algebra `M` the restriction to the range of `z` has
a linear, isometric, normal section: the extension by zero, onto `M z`.

## Main results

* `VonNeumannAlgebra.IsNormalMap.comp_map`: composition of normal maps.
* `VonNeumannAlgebra.cornerMap`: the restriction, as a normal homomorphism onto the corner.
* `VonNeumannAlgebra.cornerExtend`: the extension by zero.
* `VonNeumannAlgebra.centralElement`: the central projection as an element of the algebra.
* `VonNeumannAlgebra.isGeneratedBy_centralCorner`: generators restrict to generators.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] elementsAddCommMonoid elementsModule

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- A normal map after a normal map is normal. -/
theorem IsNormalMap.comp_map {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {f : N.toStarSubalgebra → (L →L[ℂ] L)} (hf : IsNormalMap f)
    {φ : M.toStarSubalgebra → N.toStarSubalgebra}
    (hφ : IsNormalMap fun x => (φ x : K →L[ℂ] K)) : IsNormalMap fun x => f (φ x) :=
  ⟨fun x => (hf.1 _).trans (hφ.1 x),
    fun x hx => (hf.2 (φ x) ((hφ.1 x).trans hx)).comp <| tendsto_inf.2
      ⟨tendsto_comap_iff.2 (hφ.2 x hx), tendsto_principal.2 <| mem_inf_of_right <|
        mem_principal.2 fun y hy => (hφ.1 y).trans hy⟩⟩

variable {M : VonNeumannAlgebra H} {z : H →L[ℂ] H}

/-- The orthogonal projection onto the fixed vectors of a projection is that projection. -/
theorem starProjection_fixedSpace (hp : IsStarProjection z) :
    (fixedSpace z).starProjection = z := by
  refine ContinuousLinearMap.ext fun v => Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_fixedSpace, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  · intro w hw
    rw [inner_sub_left, ← ((mem_fixedSpace z).1 hw)]
    conv_rhs => rw [← sub_self ⟪v, z w⟫_ℂ]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]

/-- The restriction is compression by the inclusion of the range. -/
theorem cornerHom_eq (hz : z ∈ centreAlgebra M) (x : M.toStarSubalgebra) :
    cornerHom hz x =
      (fixedSpace z).subtypeL.adjoint ∘L (x : H →L[ℂ] H) ∘L (fixedSpace z).subtypeL := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL]
  refine Subtype.ext ?_
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply, Submodule.starProjection_eq_self_iff.2
    (apply_mem_fixedSpace_of_commute
      (mem_commutant_iff.mp ((mem_centreAlgebra M).mp hz).2 x x.2).symm v.2)]
  rfl

/-- The restriction to the range of a central projection, onto the corner. -/
def cornerMap (hz : z ∈ centreAlgebra M) :
    M.toStarSubalgebra →⋆ₐ[ℂ] (centralCorner hz).toStarSubalgebra :=
  (cornerHom hz).codRestrict _ (cornerHom_mem hz)

/-- The action of a restricted element. -/
@[simp]
theorem coe_cornerMap_apply (hz : z ∈ centreAlgebra M) (x : M.toStarSubalgebra)
    (v : fixedSpace z) :
    (((cornerMap hz x : (centralCorner hz).toStarSubalgebra) :
      fixedSpace z →L[ℂ] fixedSpace z) v : H) = (x : H →L[ℂ] H) v :=
  rfl

/-- The restriction is normal. -/
theorem isNormalMap_cornerMap (hz : z ∈ centreAlgebra M) :
    IsNormalMap fun x : M.toStarSubalgebra =>
      ((cornerMap hz x : (centralCorner hz).toStarSubalgebra) :
        fixedSpace z →L[ℂ] fixedSpace z) := by
  have h := (isNormalMap_subtype M).compress (fixedSpace z).subtypeL
    (Submodule.norm_subtypeL_le (fixedSpace z))
  simpa [cornerMap, cornerHom_eq] using h

variable (hz : z ∈ centreAlgebra M) (hp : IsStarProjection z)

/-- Extension by zero carries the corner into `M`. -/
theorem extend_mem {y : fixedSpace z →L[ℂ] fixedSpace z} (hy : y ∈ centralCorner hz)
    (hp : IsStarProjection z) :
    (fixedSpace z).subtypeL ∘L y ∘L (fixedSpace z).subtypeL.adjoint ∈ M := by
  obtain ⟨x, hxy, hxz, -⟩ := exists_extension hz hp hy
  refine (congrArg (· ∈ M) (ContinuousLinearMap.ext fun v => ?_)).mpr x.2
  rw [← hxy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL]
  show (x : H →L[ℂ] H) ((fixedSpace z).orthogonalProjectionOnto v : H) = (x : H →L[ℂ] H) v
  rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fixedSpace hp,
    ← mul_apply_eq_comp, hxz]

/-- The extension by zero of an element of the corner. -/
def cornerExtend : (centralCorner hz).toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra where
  toFun y := ⟨(fixedSpace z).subtypeL ∘L (y : fixedSpace z →L[ℂ] fixedSpace z) ∘L
    (fixedSpace z).subtypeL.adjoint, extend_mem hz y.2 hp⟩
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

/-- The extension is that of `y` composed with the projection onto the range. -/
theorem coe_cornerExtend_apply (y : (centralCorner hz).toStarSubalgebra) :
    (cornerExtend hz hp y : H →L[ℂ] H) = (fixedSpace z).subtypeL ∘L
      (y : fixedSpace z →L[ℂ] fixedSpace z) ∘L (fixedSpace z).subtypeL.adjoint :=
  rfl

/-- The extension of the restriction is the product with `z`. -/
theorem cornerExtend_cornerMap (x : M.toStarSubalgebra) :
    (cornerExtend hz hp (cornerMap hz x) : H →L[ℂ] H) = (x : H →L[ℂ] H) * z := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [coe_cornerExtend_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_subtypeL]
  show ((x : H →L[ℂ] H) ((fixedSpace z).orthogonalProjectionOnto v : H)) = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fixedSpace hp]
  rfl

/-- The restriction of the extension is the element. -/
@[simp]
theorem cornerMap_cornerExtend (y : (centralCorner hz).toStarSubalgebra) :
    cornerMap hz (cornerExtend hz hp y) = y := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
  rw [coe_cornerMap_apply, coe_cornerExtend_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.adjoint_subtypeL,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

/-- Extensions live under `z`. -/
theorem cornerExtend_mul (y : (centralCorner hz).toStarSubalgebra) :
    (cornerExtend hz hp y : H →L[ℂ] H) * z = cornerExtend hz hp y := by
  rw [← cornerExtend_cornerMap hz hp, cornerMap_cornerExtend]

/-- The extension is multiplicative. -/
theorem cornerExtend_map_mul (x y : (centralCorner hz).toStarSubalgebra) :
    cornerExtend hz hp (x * y) = cornerExtend hz hp x * cornerExtend hz hp y := by
  refine Subtype.ext ?_
  have h : x * y = cornerMap hz (cornerExtend hz hp x * cornerExtend hz hp y) := by
    rw [map_mul, cornerMap_cornerExtend, cornerMap_cornerExtend]
  rw [h, cornerExtend_cornerMap, MulMemClass.coe_mul, mul_assoc, cornerExtend_mul]

/-- The extension commutes with the adjoint. -/
theorem cornerExtend_star (y : (centralCorner hz).toStarSubalgebra) :
    cornerExtend hz hp (star y) = star (cornerExtend hz hp y) := by
  refine Subtype.ext ?_
  rw [StarMemClass.coe_star, coe_cornerExtend_apply, coe_cornerExtend_apply, StarMemClass.coe_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- The extension of the identity is `z`. -/
theorem coe_cornerExtend_one : (cornerExtend hz hp 1 : H →L[ℂ] H) = z := by
  rw [← map_one (cornerMap hz), cornerExtend_cornerMap, OneMemClass.coe_one, one_mul]

/-- The central projection as an element of the algebra. -/
def centralElement : M.toStarSubalgebra := ⟨z, ((mem_centreAlgebra M).1 hz).1⟩

/-- The central projection commutes with the algebra. -/
theorem commute_centralElement (x : M.toStarSubalgebra) : Commute x (centralElement hz) :=
  Subtype.ext (mem_commutant_iff.1 ((mem_centreAlgebra M).1 hz).2 _ x.2)

/-- An extension by zero times the projection. -/
theorem cornerExtend_mul_centralElement (y : (centralCorner hz).toStarSubalgebra) :
    cornerExtend hz hp y * centralElement hz = cornerExtend hz hp y :=
  Subtype.ext (cornerExtend_mul hz hp y)

/-- The extension of the identity is the central projection. -/
@[simp]
theorem cornerExtend_one : cornerExtend hz hp 1 = centralElement hz :=
  Subtype.ext (coe_cornerExtend_one hz hp)

include hp in
/-- The central projection restricts to the identity. -/
theorem cornerMap_centralElement : cornerMap hz (centralElement hz) = 1 := by
  rw [← cornerExtend_one hz hp, cornerMap_cornerExtend]

/-- The extension does not increase the norm. -/
theorem norm_cornerExtend_le (y : (centralCorner hz).toStarSubalgebra) :
    ‖(cornerExtend hz hp y : H →L[ℂ] H)‖ ≤ ‖(y : fixedSpace z →L[ℂ] fixedSpace z)‖ := by
  rw [coe_cornerExtend_apply]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_subtypeL_le _)).trans
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [LinearIsometryEquiv.norm_map]
  exact Submodule.norm_subtypeL_le _

/-- The extension is normal. -/
theorem isNormalMap_cornerExtend :
    IsNormalMap fun y : (centralCorner hz).toStarSubalgebra =>
      (cornerExtend hz hp y : H →L[ℂ] H) := by
  have hT : ‖(fixedSpace z).subtypeL.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact Submodule.norm_subtypeL_le _
  simpa [coe_cornerExtend_apply] using (isNormalMap_subtype (centralCorner hz)).compress _ hT

/-- The extension of a central element of the corner is central. -/
theorem cornerExtend_mem_commutant {c : (centralCorner hz).toStarSubalgebra}
    (hc : (c : fixedSpace z →L[ℂ] fixedSpace z) ∈ (centralCorner hz).commutant) :
    (cornerExtend hz hp c : H →L[ℂ] H) ∈ M.commutant := by
  refine mem_commutant_iff.2 fun m hm => ?_
  have h : cornerMap hz ⟨m, hm⟩ * c = c * cornerMap hz ⟨m, hm⟩ :=
    Subtype.ext (mem_commutant_iff.1 hc _ (cornerMap hz ⟨m, hm⟩).2)
  have h2 : (cornerExtend hz hp (cornerMap hz ⟨m, hm⟩ * c) : H →L[ℂ] H) =
      cornerExtend hz hp (c * cornerMap hz ⟨m, hm⟩) := by rw [h]
  have hzc : ∀ n : H →L[ℂ] H, n ∈ M → n * z = z * n := fun n hn =>
    mem_commutant_iff.1 ((mem_centreAlgebra M).1 hz).2 n hn
  rw [cornerExtend_map_mul, cornerExtend_map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
    cornerExtend_cornerMap, mul_assoc, ← hzc _ (cornerExtend hz hp c).2, cornerExtend_mul] at h2
  calc m * (cornerExtend hz hp c : H →L[ℂ] H) = (cornerExtend hz hp c : H →L[ℂ] H) * (m * z) := h2
    _ = (cornerExtend hz hp c : H →L[ℂ] H) * (z * m) := by rw [hzc m hm]
    _ = (cornerExtend hz hp c : H →L[ℂ] H) * m := by rw [← mul_assoc, cornerExtend_mul]

include hp in
/-- Generators restrict to generators of the corner. -/
theorem isGeneratedBy_centralCorner {S : Set (H →L[ℂ] H)} (hS : M.IsGeneratedBy S) :
    (centralCorner hz).IsGeneratedBy
      ((fun x : M.toStarSubalgebra => cornerHom hz x) '' {x | (x : H →L[ℂ] H) ∈ S}) := by
  refine ⟨fun _ ⟨x, _, hx⟩ => hx ▸ cornerHom_mem hz x, fun Q hQ y hy => ?_⟩
  obtain ⟨x, hxy⟩ := (mem_centralCorner_iff hz hp).1 hy
  rw [← Q.commutant_commutant]
  refine mem_commutant_iff.2 fun g hg => ?_
  -- the extension by zero of `g` commutes with the generators
  set G := (fixedSpace z).subtypeL ∘L g ∘L (fixedSpace z).subtypeL.adjoint
  have hGv : ∀ w, G w = (g ((fixedSpace z).orthogonalProjectionOnto w) : H) := fun w => by
    rw [show G w = _ from rfl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.adjoint_subtypeL]
    rfl
  have hcomm : ∀ m : M.toStarSubalgebra, g * cornerHom hz m = cornerHom hz m * g →
      G * (m : H →L[ℂ] H) = (m : H →L[ℂ] H) * G := by
    intro m hm
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hGv, hGv]
    have hproj : (fixedSpace z).orthogonalProjectionOnto ((m : H →L[ℂ] H) v) =
        cornerHom hz m ((fixedSpace z).orthogonalProjectionOnto v) := by
      refine Subtype.ext ?_
      show ((fixedSpace z).orthogonalProjectionOnto ((m : H →L[ℂ] H) v) : H) =
        (m : H →L[ℂ] H) ((fixedSpace z).orthogonalProjectionOnto v : H)
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fixedSpace hp]
      exact (congrArg (fun T : H →L[ℂ] H => T v)
        (mem_commutant_iff.mp ((mem_centreAlgebra M).mp hz).2 m m.2)).symm
    rw [hproj, ← mul_apply_eq_comp g, hm]
    rfl
  have hGC : G ∈ M.commutant := by
    have hle : M ≤ ofCommutant {G} := by
      refine hS.2 fun s hs => mem_ofCommutant.2 ?_
      rintro _ rfl
      have hm : ∀ g' ∈ Q.commutant, g' * cornerHom hz ⟨s, hS.1 hs⟩ =
          cornerHom hz ⟨s, hS.1 hs⟩ * g' := fun g' hg' =>
        (mem_commutant_iff.1 hg' _ (hQ ⟨⟨s, hS.1 hs⟩, hs, rfl⟩)).symm
      refine ⟨hcomm ⟨s, hS.1 hs⟩ (hm g hg), ?_⟩
      have h := hcomm (star ⟨s, hS.1 hs⟩) ?_
      · have h2 := congrArg star h
        simpa [star_mul] using h2.symm
      · rw [map_star]
        have h3 := congrArg star (hm _ (star_mem hg))
        simpa [star_mul] using h3.symm
    exact mem_commutant_iff.2 fun m hm => ((mem_ofCommutant.1 (hle hm)) G rfl).1.symm
  rw [← hxy]
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  have h := congrArg (fun T : H →L[ℂ] H => T v) (mem_commutant_iff.1 hGC x x.2)
  simp only [mul_apply_eq_comp, hGv] at h
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
  show (g (cornerHom hz x v) : H) = (x : H →L[ℂ] H) (g v : H)
  rw [h]
  refine congrArg (fun w => (g w : H)) (Subtype.ext ?_)
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact (Submodule.starProjection_eq_self_iff.2 (cornerHom hz x v).2).symm

end VonNeumannAlgebra
