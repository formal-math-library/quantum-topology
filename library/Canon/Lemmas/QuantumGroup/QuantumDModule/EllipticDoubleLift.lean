/-
The universal property of the algebra of quantum differential operators by generators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.CrossedFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily

/-!
# Homomorphisms out of the elliptic double

Two natural families of matrices with fusion and the cross relation define a homomorphism of
`D_q(U)` that takes the canonical matrices to them (`EllipticDouble.exists_algHom`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type*} [Ring X] [Algebra k X]

section Push

variable {V W Y : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Ring Y]
  [Algebra k Y] (χ : Y →ₐ[k] X)

/-- An algebra map on coefficients commutes with the first leg. -/
theorem map_id_firstLeg (t : Module.End k V ⊗[k] Y) :
    Algebra.TensorProduct.map (AlgHom.id k _) χ (firstLeg k V W Y t) =
      firstLeg k V W X (Algebra.TensorProduct.map (AlgHom.id k _) χ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An algebra map on coefficients commutes with the second leg. -/
theorem map_id_secondLeg (t : Module.End k W ⊗[k] Y) :
    Algebra.TensorProduct.map (AlgHom.id k _) χ (secondLeg k V W Y t) =
      secondLeg k V W X (Algebra.TensorProduct.map (AlgHom.id k _) χ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An algebra map on coefficients fixes scalar matrices. -/
theorem map_id_tmul_one (T : Module.End k V) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k V)) χ (T ⊗ₜ[k] 1) = T ⊗ₜ[k] 1 := by
  simp

/-- On matrices an algebra map on coefficients is the map of its underlying linear map. -/
theorem map_id_eq_lTensor (t : Module.End k V ⊗[k] Y) :
    Algebra.TensorProduct.map (AlgHom.id k _) χ t = χ.toLinearMap.lTensor _ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

end Push

namespace EllipticDouble

/-- **Crossed fusion families are the images of the canonical matrices of `D_q(U)`.** -/
theorem exists_algHom {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}
    (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b) (hx : 𝓡.IsCrossed a b) :
    ∃ φ : 𝓡.EllipticDouble →ₐ[k] X, ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (matA 𝓡 W hW) = a W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (matB 𝓡 W hW) = b W hW := by
  obtain ⟨f, hf⟩ := exists_linearMap_of_natural a ha.natural
  obtain ⟨g, hg⟩ := exists_linearMap_of_natural b hb.natural
  let ψ : TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace) →ₐ[k] X :=
    TensorAlgebra.lift k (f.coprod g)
  -- the generators go to the two families
  have hgen : ∀ (c : Bool) (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k _) ψ (generatorMatrix 𝓡 c W hW) =
        cond c (b W hW) (a W hW) := by
    intro c W hW
    refine lid_rTensor_ext fun ω => ?_
    rw [map_id_eq_lTensor, generatorMatrix, ← LinearMap.lTensor_comp_apply,
      lid_rTensor_canonicalElement]
    cases c
    · exact (by simp [ψ, generator] : _ = f (𝓡.coefficient W hW ω)).trans (hf W hW ω)
    · exact (by simp [ψ, generator] : _ = g (𝓡.coefficient W hW ω)).trans (hg W hW ω)
  have he : ∀ {E : Type _} [AddCommGroup E] [Module k E] (ω : Module.Dual k (Module.End k E))
      (t : Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)),
      ψ (entry _ ω t) = entry X ω (Algebra.TensorProduct.map (AlgHom.id k _) ψ t) := fun ω t => by
    rw [map_id_eq_lTensor]
    exact (lid_rTensor_lTensor ω ψ.toLinearMap t).symm
  have hrel : ∀ ⦃x y⦄, Rel 𝓡 x y → ψ x = ψ y := by
    rintro x y (⟨c, ω, rfl, rfl⟩ | ⟨c, V, W, hV, hW, ω, rfl, rfl⟩ | ⟨V, W, hV, hW, ω, rfl, rfl⟩)
    · rw [he, he, map_one]
      refine congrArg (entry X ω) ((hgen c _ 𝓡.trivial_mem).trans ?_)
      cases c
      · exact ha.trivial
      · exact hb.trivial
    · rw [he, he]
      refine congrArg (entry X ω) ?_
      refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((map_id_firstLeg ψ _).trans (congrArg _ (hgen c V hV))) (map_id_tmul_one ψ _)))
          ((map_id_secondLeg ψ _).trans (congrArg _ (hgen c W hW))))).trans
        (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·) (map_id_tmul_one ψ _)
          (hgen c (V.tensor W) (𝓡.tensor_mem V W hV hW)))).symm)
      cases c
      · exact ha.fusion V W hV hW
      · exact hb.fusion V W hV hW
    · rw [he, he]
      refine congrArg (entry X ω) ?_
      simp only [map_mul, map_id_firstLeg, map_id_secondLeg, map_id_tmul_one, hgen, Bool.cond_true,
        Bool.cond_false]
      exact hx V W hV hW
  refine ⟨RingQuot.liftAlgHom k ⟨ψ, hrel⟩, fun W hW => ?_⟩
  have hψ : (RingQuot.liftAlgHom k ⟨ψ, hrel⟩ : 𝓡.EllipticDouble →ₐ[k] X).comp (proj 𝓡) = ψ :=
    AlgHom.ext fun t => RingQuot.liftAlgHom_mkAlgHom_apply k ψ hrel t
  have key : ∀ c, Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (RingQuot.liftAlgHom k ⟨ψ, hrel⟩ : 𝓡.EllipticDouble →ₐ[k] X)
        ((proj 𝓡).toLinearMap.lTensor _ (generatorMatrix 𝓡 c W hW)) =
      cond c (b W hW) (a W hW) := fun c => by
    refine (map_id_eq_lTensor _ _).trans ?_
    refine (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans ?_
    refine (congrArg (fun e : _ →ₐ[k] X => e.toLinearMap.lTensor (Module.End k W.V)
      (generatorMatrix 𝓡 c W hW)) hψ).trans ?_
    exact (map_id_eq_lTensor _ _).symm.trans (hgen c W hW)
  exact ⟨key false, key true⟩

end EllipticDouble

end Hopf.RibbonCompletion
