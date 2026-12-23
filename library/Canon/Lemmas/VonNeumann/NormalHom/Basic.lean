import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Lemmas.VonNeumann.NormalMap

/-!
# Normal homomorphisms of von Neumann algebras

Constructions on normal maps: composition, compression by a contraction, spatial homomorphisms,
corestriction, and the action of normal homomorphisms on bimodules.

## Main results

* `VonNeumannAlgebra.IsNormalMap.comp`: precomposition with a normal homomorphism.
* `VonNeumannAlgebra.IsNormalMap.compress`: compression by a contraction preserves normality.
* `VonNeumannAlgebra.isNormalMap_subtype`: the defining representation is normal.
* `VonNeumannAlgebra.NormalStarAlgHom.ofRep`: corestriction of a normal representation.
* `VonNeumannAlgebra.isNormalMap_conjRep`: spatial isomorphisms are normal.
* `VonNeumannAlgebra.isNormalMap_reduceRep`: reductions by projections of the commutant are normal.
* `VonNeumannAlgebra.Bimodule.restrict`: restriction of a bimodule along normal homomorphisms.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- Normal homomorphisms with the same values are equal. -/
theorem NormalStarAlgHom.ext {ρ σ : NormalStarAlgHom M N} (h : ∀ x, ρ x = σ x) : ρ = σ := by
  obtain ⟨f, _⟩ := ρ
  obtain ⟨g, _⟩ := σ
  obtain rfl : f = g := StarAlgHom.ext h
  rfl

/-- The defining representation of a von Neumann algebra is normal. -/
theorem isNormalMap_subtype (M : VonNeumannAlgebra H) :
    IsNormalMap fun x : M.toStarSubalgebra => (x : H →L[ℂ] H) :=
  (NormalStarAlgHom.id M).isNormal

omit [CompleteSpace L] in
/-- A normal map composed with a normal homomorphism is normal. -/
theorem IsNormalMap.comp {f : N.toStarSubalgebra → (L →L[ℂ] L)} (hf : IsNormalMap f)
    (ρ : NormalStarAlgHom M N) : IsNormalMap fun x => f (ρ x) :=
  ⟨fun x => (hf.1 _).trans (ρ.isNormal.1 x),
    fun x hx => (hf.2 (ρ x) ((ρ.isNormal.1 x).trans hx)).comp <| tendsto_inf.2
      ⟨tendsto_comap_iff.2 (ρ.isNormal.2 x hx), tendsto_principal.2 <| mem_inf_of_right <|
        mem_principal.2 fun y hy => (ρ.isNormal.1 y).trans hy⟩⟩

/-- Compression by a contraction preserves normality. -/
theorem IsNormalMap.compress {f : M.toStarSubalgebra → (K →L[ℂ] K)} (hf : IsNormalMap f)
    (T : L →L[ℂ] K) (hT : ‖T‖ ≤ 1) :
    IsNormalMap fun x => T.adjoint ∘L f x ∘L T := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · calc ‖T.adjoint ∘L f x ∘L T‖ ≤ ‖T.adjoint‖ * (‖f x‖ * ‖T‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖(x : H →L[ℂ] H)‖ * 1) := by
        gcongr
        · rw [LinearIsometryEquiv.norm_map]
          exact hT
        · exact hf.1 x
      _ = ‖(x : H →L[ℂ] H)‖ := by ring
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    simpa [ContinuousLinearMap.adjoint_inner_right] using
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hf.2 x hx) (T v) (T w)

namespace NormalStarAlgHom

/-- The normal homomorphism into `N` given by a normal representation with values in `N`. -/
def ofRep (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hf : IsNormalMap fun x => f x)
    (h : ∀ x, f x ∈ N) : NormalStarAlgHom M N :=
  ⟨f.codRestrict N.toStarSubalgebra h, hf⟩

/-- The corestriction of a representation has the same values. -/
@[simp]
theorem coe_ofRep_apply (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) (h : ∀ x, f x ∈ N) (x : M.toStarSubalgebra) :
    (ofRep f hf h x : K →L[ℂ] K) = f x :=
  rfl

/-- The representation on the space of the target given by a normal homomorphism. -/
def rep (ρ : NormalStarAlgHom M N) : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  N.toStarSubalgebra.subtype.comp ρ.toStarAlgHom

/-- The representation of a normal homomorphism is normal. -/
theorem isNormalMap_rep (ρ : NormalStarAlgHom M N) : IsNormalMap fun x => ρ.rep x :=
  ρ.isNormal

end NormalStarAlgHom

/-- The representation of `M` carried to `K` by a unitary. -/
def conjRep (M : VonNeumannAlgebra H) (e : H ≃ₗᵢ[ℂ] K) :
    M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  e.conjStarAlgEquiv.toStarAlgHom.comp M.toStarSubalgebra.subtype

/-- The value of a spatial representation. -/
@[simp]
theorem conjRep_apply (e : H ≃ₗᵢ[ℂ] K) (x : M.toStarSubalgebra) (v : K) :
    conjRep M e x v = e ((x : H →L[ℂ] H) (e.symm v)) :=
  rfl

/-- Spatial isomorphisms are normal. -/
theorem isNormalMap_conjRep (M : VonNeumannAlgebra H) (e : H ≃ₗᵢ[ℂ] K) :
    IsNormalMap fun x => conjRep M e x := by
  refine ⟨fun x => norm_starAlgHom_le _ x, fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    ((isNormalMap_subtype M).2 x hx) (e.symm v) (e.symm w)
  refine h.congr' (.of_forall fun y => ?_) |>.trans (le_of_eq ?_)
  · exact (e.inner_map_map _ _).symm.trans (by rw [e.apply_symm_apply]; rfl)
  · exact congrArg 𝓝 ((e.inner_map_map _ _).symm.trans (by rw [e.apply_symm_apply]; rfl))

section Reduce

/-- The reduction of `M` to a closed subspace that `M` leaves invariant, given by a projection of
the commutant. -/
def reduceRep (W : Submodule ℂ H) [CompleteSpace W]
    (hW : W.starProjection ∈ M.commutant) : M.toStarSubalgebra →⋆ₐ[ℂ] (W →L[ℂ] W) where
  toFun x := W.subtypeL.adjoint ∘L (x : H →L[ℂ] H) ∘L W.subtypeL
  map_one' := by
    ext v
    simp [Submodule.adjoint_subtypeL]
  map_mul' x y := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    have h := mem_commutant_iff.1 hW _ y.2
    simp only [Submodule.adjoint_subtypeL, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      MulMemClass.coe_mul, Submodule.coe_subtypeL, Submodule.subtype_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    have hy : W.starProjection ((y : H →L[ℂ] H) (v : H)) = (y : H →L[ℂ] H) (v : H) := by
      rw [← mul_apply_eq_comp W.starProjection, ← h, mul_apply_eq_comp,
        Submodule.starProjection_eq_self_iff.2 v.2]
    rw [hy]
  map_zero' := by ext v; simp
  map_add' x y := by ext v; simp
  commutes' c := by
    ext v
    simp [Submodule.adjoint_subtypeL, Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    simp only [ContinuousLinearMap.star_eq_adjoint, StarMemClass.coe_star,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [ContinuousLinearMap.comp_assoc]

/-- The reduction of an operator is its restriction. -/
theorem coe_reduceRep_apply (W : Submodule ℂ H) [CompleteSpace W]
    (hW : W.starProjection ∈ M.commutant) (x : M.toStarSubalgebra) (v : W) :
    (reduceRep W hW x v : H) = (x : H →L[ℂ] H) v := by
  have h := mem_commutant_iff.1 hW _ x.2
  show ((W.subtypeL.adjoint ((x : H →L[ℂ] H) v)) : H) = _
  rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
    ← mul_apply_eq_comp W.starProjection, ← h, mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.2 v.2]

/-- Reductions by projections of the commutant are normal. -/
theorem isNormalMap_reduceRep (W : Submodule ℂ H) [CompleteSpace W]
    (hW : W.starProjection ∈ M.commutant) : IsNormalMap fun x => reduceRep W hW x :=
  (isNormalMap_subtype M).compress W.subtypeL (Submodule.norm_subtypeL_le W)

end Reduce

namespace Bimodule

variable {H' K' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {M' : VonNeumannAlgebra H'} {N' : VonNeumannAlgebra K'}

/-- The restriction of a bimodule along normal homomorphisms. -/
def restrict (X : Bimodule M N) (ρ : NormalStarAlgHom M' M) (σ : NormalStarAlgHom N' N) :
    Bimodule M' N' where
  space := X.space
  left := X.left.comp ρ.toStarAlgHom
  right := X.right.comp σ.toStarAlgHom
  left_normal := X.left_normal.comp ρ
  right_normal := X.right_normal.comp σ
  left_right_comm x y := X.left_right_comm (ρ x) (σ y)

/-- An intertwiner remains one after restriction. -/
def Hom.restrict {X Y : Bimodule M N} (f : Hom X Y) (ρ : NormalStarAlgHom M' M)
    (σ : NormalStarAlgHom N' N) : Hom (X.restrict ρ σ) (Y.restrict ρ σ) :=
  ⟨f.toCLM, fun x => f.comp_left (ρ x), fun y => f.comp_right (σ y)⟩

end Bimodule

end VonNeumannAlgebra
