import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.EtaleLine
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.EtaleCoordinate

/-!
# The fibre product of the line with an étale coordinate

Let a functor be corepresented by an algebra with an étale coordinate.  The fibre product of its de
Rham prestack with the line over the de Rham prestack of the line has a strongly initial point, over
the algebra of the coordinate.

## Main results

* `SatakeTheory.HeckeUnit.comp_functorDeRhamToReduced_eq`: maps to the de Rham prestack of the line;
* `SatakeTheory.HeckeUnit.exists_isStronglyInitial_fibreProduct_line`: the strongly initial point.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.HeckeUnit

section

variable {k : Type u} [CommRing k] {A : (animatedAlgebras k) _⦋0⦌}

/-- A map to the de Rham prestack of the line is given by the value at the identity. -/
theorem comp_functorDeRhamToReduced_eq
    {t : Spec A ⟶ (functorDeRham k).obj (forget (CommAlgCat.{u} k))} {τ : ringAt A}
    (hA : Function.Injective (Ideal.Quotient.mk (nilradical (ringAt A))))
    (h : (functorDeRhamToReduced (forget (CommAlgCat.{u} k))).app (op ⦋0⦌)
        ((Hom.points t).app _ (Spec.identityPoint A)) =
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ forget (CommAlgCat.{u} k))
        (reduction.obj (ringAt A)) (Ideal.Quotient.mk _ τ))) :
    Hom.points t ≫ functorDeRhamToReduced _ =
      animatedAlgebras.underPiZero A ≫ nerveMap (reductionElements τ) := by
  obtain ⟨τ', hτ'⟩ := exists_reductionElements_eq
    (Hom.points t ≫ functorDeRhamToReduced (forget (CommAlgCat.{u} k)))
    (by rw [Category.assoc, (isPullback_functorDeRhamToReduced _).w, ← Category.assoc]
        exact congrArg (· ≫ toReduced k) (Hom.points_proj t))
  have h₁ : (animatedAlgebras.underPiZero A ≫ nerveMap (reductionElements τ')).app (op ⦋0⦌)
      (Spec.identityPoint A) = nerveEquiv.symm ((reductionElements τ').obj (Under.mk (𝟙 _))) :=
    (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg ((nerveMap (reductionElements τ')).app
      (op ⦋0⦌)) (underPiZero_identityPoint A)).trans (nerveMap_app_symm _ _))
  have h₂ : (Hom.points t ≫ functorDeRhamToReduced _).app (op ⦋0⦌) (Spec.identityPoint A) = _ :=
    (NatTrans.comp_app_apply _ _ _ _).trans h
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋0⦌)) (Spec.identityPoint A)
  have h₄ := h₁.symm.trans (h₃.symm.trans h₂)
  have h₅ := nerveEquiv.symm.injective h₄
  obtain rfl : τ' = τ := hA (eq_of_heq (Sigma.mk.inj h₅).2)
  exact hτ'

end

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {G : CommAlgCat.{u} k ⥤ Type u} {O : CommAlgCat.{u} k}
  {η₀ : G.obj O} (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀)
  (α : G ⟶ forget (CommAlgCat.{u} k))
  (hα : (Polynomial.aeval (α.app O η₀ : O) : k[X] →ₐ[k] O).toRingHom.Etale)
  {A B : (animatedAlgebras k) _⦋0⦌}

include hη hα hT in
/-- **The fibre product of the line with an étale coordinate has the universal point as strongly
initial point.** -/
theorem exists_isStronglyInitial_fibreProduct_line {e : SSet.Edge A B}
    (he : animatedAlgebras.IsEtale e.edge)
    {t : Spec A ⟶ (functorDeRham k).obj (forget (CommAlgCat.{u} k))} {τ : ringAt A}
    (ht : Hom.points t ≫ functorDeRhamToReduced _ =
      animatedAlgebras.underPiZero A ≫ nerveMap (reductionElements τ))
    (hτ : Function.Bijective (Polynomial.aeval τ : k[X] →ₐ[k] ringAt A)) (θ : O ≅ ringAt B)
    (h : (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom τ = θ.hom.hom (α.app O η₀)) :
    ∃ v : (fibreProduct t ((functorDeRham k).map α)).points _⦋0⦌, IsStronglyInitial v ∧
      (fibreProduct t ((functorDeRham k).map α)).proj.app _ v = B ∧
      (functorDeRhamToReduced G).app (op ⦋0⦌)
          ((Hom.points (fibreProduct.snd t ((functorDeRham k).map α))).app _ v) =
        nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) (reduction.obj (ringAt B))
          (G.map (θ.hom ≫ (CommAlgCat.toReduction k).app _) η₀)) := by
  have := animatedAlgebras.quasicategory k
  have hs : IsInitialOver (animatedAlgebras.underPiZero A) (Spec.edgePoint e) :=
    animatedAlgebras.isInitialOver_underPiZero A
      ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_symm_app_id e.edge)).mpr
        (animatedAlgebras.isCoCartesianEdge_of_isEtale hT he))
  obtain ⟨y, hy, hinit⟩ := exists_isInitial_elementsFibre_line hη α hα hτ
    (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) θ h
  -- the fibre product on points
  let γ := (functorDeRham k).map α
  have hd := fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_functorDeRham _) t γ
  have hel : IsPullback (functorDeRhamToReduced G) (Hom.points γ)
      (nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)))
      (functorDeRhamToReduced (forget (CommAlgCat.{u} k))) := by
    refine IsPullback.of_bot ?_ (points_functorDeRham α).symm
      (isPullback_functorDeRhamToReduced _)
    rw [Hom.points_proj]
    exact isPullback_functorDeRhamToReduced G
  have sq := ht ▸ hd.flip.paste_horiz hel
  obtain ⟨v, hv, hvs, hva⟩ := exists_isStronglyInitial_of_isPullback_elements sq hs hinit
    (underPiZero_edgePoint e)
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← Hom.points_proj (fibreProduct.fst t γ), NatTrans.comp_app_apply, hvs]
    exact SSet.yonedaEquiv_const _
  · exact ((NatTrans.comp_app_apply _ _ _ _).symm.trans hva).trans (congrArg (fun x =>
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) (reduction.obj _) x)) hy)

end

end SatakeTheory.HeckeUnit
