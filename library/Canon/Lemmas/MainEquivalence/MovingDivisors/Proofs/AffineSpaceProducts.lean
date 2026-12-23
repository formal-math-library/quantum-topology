import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwisePushforward

/-!
# Polynomial algebras as products with affine spaces

The spectrum of a polynomial algebra over `S` is the product of the spectrum of `S` with an affine
space, and so are the de Rham prestacks.

## Main results

* `BunUnipotent.IsFreeExtension.exists_isPullback_deRhamSpec`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open SatakeTheory.CoarseFunctor.Frame (isIso_proj_functorDeRham)
open SatakeTheory.MainEquivalence (affineBase)

namespace BunUnipotent

variable {k : Type u} [Field k] {S A : CommAlgCat.{u} k} {f : S ⟶ A} {n : ℕ} {x : Fin n → A}

/-- Points of a polynomial algebra are points of the coefficients with values of the variables. -/
theorem IsFreeExtension.isPullback_coyoneda (hx : IsFreeExtension f x)
    {K : CommAlgCat.{u} k ⥤ Type u} (hK : IsTerminal K) : IsPullback
      (coyoneda.map (CommAlgCat.ofHom (MvPolynomial.aeval x) :
        CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ A).op)
      (coyoneda.map f.op) (hK.from _) (hK.from _) := by
  refine IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app (hK.hom_ext
      (coyoneda.map (CommAlgCat.ofHom (MvPolynomial.aeval x)).op ≫ hK.from _)
      (coyoneda.map f.op ≫ hK.from _)) R, fun (g : A ⟶ R) (h : A ⟶ R) e => ?_,
      fun (p : CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ R) (i : S ⟶ R) _ => ?_⟩
  · have e₁ : CommAlgCat.ofHom (MvPolynomial.aeval x) ≫ g =
      CommAlgCat.ofHom (MvPolynomial.aeval x) ≫ h := e.1
    have e₂ : f ≫ g = f ≫ h := e.2
    refine (hx R (f ≫ h) fun t => h (x t)).unique ⟨e₂, fun t => ?_⟩ ⟨rfl, fun t => rfl⟩
    simpa using congrArg (fun u : CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ R => u.hom (.X t)) e₁
  · obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := hx R i fun t => p.hom (.X t)
    exact ⟨h, CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => by simpa using h₂ t), h₁⟩

/-- **The spectrum of a polynomial algebra is a product** with an affine space. -/
theorem IsFreeExtension.exists_isPullback_deRhamSpec (hx : IsFreeExtension f x) :
    ∃ a : (affineBase A).deRham ⟶
        (deRhamSpec k).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))),
      IsPullback (Hom.points a)
        (Hom.points (ClassicalPrestack.deRhamMap (ofFunctorMap (coyoneda.map f.op))))
        (Prestack.proj _) (affineBase S).deRham.proj := by
  let K : CommAlgCat.{u} k ⥤ Type u := (Functor.const _).obj PUnit.{u + 1}
  have hK : IsTerminal K := Functor.isTerminalConst _ Types.isTerminalPUnit
  have := isIso_proj_functorDeRham hK
  let P := CommAlgCat.of k (MvPolynomial (Fin n) k)
  let i := coyonedaIsoSchemePoints P
  have sq := (hx.isPullback_coyoneda hK).of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
    (fst' := coyoneda.map (CommAlgCat.ofHom (MvPolynomial.aeval x) : P ⟶ A).op ≫ i.hom)
    (snd' := coyoneda.map f.op) (f' := hK.from _) (g' := hK.from _) (by simp) (by simp)
      (hK.hom_ext _ _) (hK.hom_ext _ _)
  have h : IsPullback (Hom.points ((functorDeRham k).map
        (coyoneda.map (CommAlgCat.ofHom (MvPolynomial.aeval x) : P ⟶ A).op ≫ i.hom)))
      (Hom.points ((functorDeRham k).map (coyoneda.map f.op)))
      ((functorDeRham k).obj _).proj ((functorDeRham k).obj _).proj :=
    (isPullback_functorDeRham sq).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso ((functorDeRham k).obj K).proj) (by simp) (by simp) (by simp) (by simp)
  exact ⟨_, h⟩

end BunUnipotent

end
