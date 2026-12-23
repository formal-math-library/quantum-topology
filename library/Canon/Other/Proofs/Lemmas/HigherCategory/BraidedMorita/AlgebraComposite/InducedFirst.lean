import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Induced

/-!
# Composites as module categories induced from the first factor

A composite of `C` and `D` over `B` is, as a right module category over `D`, induced from `C`
along the image of `B`: acting on the images of `C` is the pairing of the composite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebraComposition

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {X : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D X)

/-- The images of the first factor are linear over the middle category. -/
@[instance_reducible]
noncomputable def firstLinear :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := MonoidalCategory.selRightfAction C.carrier
    letI := restrictRightAction (inclRight C.carrier D.carrier ⋙ γ.proj) X.carrier
    letI := restrictRightAction D.leftFunctor X.carrier
    letI := restrictRightAction C.rightFunctor C.carrier
    (inclLeft C.carrier D.carrier ⋙ γ.proj).RightLinear B.carrier :=
  letI := γ.middle_isMonoidal
  haveI : NatTrans.IsMonoidal γ.middle.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal γ.middle.inv)
  rightLinearOfMonoidal (h := D.leftFunctor) (g := inclRight C.carrier D.carrier ⋙ γ.proj)
    (L := C.rightFunctor) (inclLeft C.carrier D.carrier ⋙ γ.proj) γ.middle.symm

/-- As a right module category over `D`, a composite of `C` and `D` is induced from `C`. -/
theorem isBalancedDeligneKellyProduct_inducedLeft
    (h₁ : letI := MonoidalCategory.selRightfAction X.carrier
      letI := restrictRightAction (inclRight C.carrier D.carrier ⋙ γ.proj) X.carrier
      ∀ d : D.carrier, IsRightExactLinear k (MonoidalRightAction.actionRight X.carrier d))
    (h₂ : letI := MonoidalCategory.selRightfAction X.carrier
      letI := restrictRightAction (inclRight C.carrier D.carrier ⋙ γ.proj) X.carrier
      ∀ x : X.carrier, IsRightExactLinear k
        (MonoidalRightAction.actionLeft D.carrier x : D.carrier ⥤ X.carrier)) :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := MonoidalCategory.selRightfAction C.carrier
    letI := MonoidalCategory.selfLeftAction D.carrier
    letI := restrictRightAction (inclRight C.carrier D.carrier ⋙ γ.proj) X.carrier
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    (BalancedFunctor.inducedBalanced D.leftFunctor (inclLeft C.carrier D.carrier ⋙ γ.proj)
      γ.firstLinear h₁ h₂
      γ.isCocontinuousLinear_inclLeft.isRightExactLinear).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selRightfAction X.carrier
  let := MonoidalCategory.selRightfAction C.carrier
  let := MonoidalCategory.selfLeftAction D.carrier
  let := restrictRightAction (inclRight C.carrier D.carrier ⋙ γ.proj) X.carrier
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  let := γ.middle_isMonoidal
  let I := BalancedFunctor.inducedBalanced D.leftFunctor
    (inclLeft C.carrier D.carrier ⋙ γ.proj) γ.firstLinear h₁ h₂
    γ.isCocontinuousLinear_inclLeft.isRightExactLinear
  let ψ : γ.balancedProj.toFunctor ≅ I.toFunctor := NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents (fun d ↦ splitPair γ.proj c d) fun {d d'} g ↦
      (splitPair_hom_naturality (P := γ.proj) (𝟙 c) g).trans (congrArg (_ ≫ ·)
        ((congrArg (· ⊗ₘ _)
          (CategoryTheory.Functor.map_id (inclLeft C.carrier D.carrier ⋙ γ.proj) c)).trans
          (id_tensorHom _ _))))
    fun {c c'} f ↦ NatTrans.ext (funext fun d ↦
      (splitPair_hom_naturality (P := γ.proj) f (𝟙 d)).trans (congrArg (_ ≫ ·)
        ((congrArg (_ ⊗ₘ ·)
          (CategoryTheory.Functor.map_id (inclRight C.carrier D.carrier ⋙ γ.proj) d)).trans
          (tensorHom_id _ _))))
  have key : ∀ c b d, (γ.balancedProj.balance c b d).hom ≫ (ψ.hom.app c).app (b ⊙ₗ d) =
      (ψ.hom.app (c ⊙ᵣ b)).app d ≫ (I.balance c b d).hom := fun c b d ↦ by
    let S := inclLeft C.carrier D.carrier ⋙ γ.proj
    let R := inclRight C.carrier D.carrier ⋙ γ.proj
    change ((splitPair γ.proj _ d).hom ≫ (middleCore γ.middle c b d).hom ≫
        (splitPair γ.proj c _).inv) ≫ (splitPair γ.proj c _).hom =
      (splitPair γ.proj _ d).hom ≫ (I.balance c b d).hom
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine congrArg (_ ≫ ·) ?_
    change δ S c (C.rightFunctor.obj b) ▷ R.obj d ≫ (α_ _ _ _).hom ≫
        S.obj c ◁ (γ.middle.hom.app b ▷ R.obj d ≫ μ R (D.leftFunctor.obj b) d) =
      (δ S c (C.rightFunctor.obj b) ≫ S.obj c ◁ γ.middle.hom.app b) ▷ R.obj d ≫
        (α_ _ _ _).hom ≫ S.obj c ◁ μ R (D.leftFunctor.obj b) d
    simp [S, R]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (associator_naturality_middle_assoc _ _ _ _).symm
  have := X.toPresentableLinearCategory.isLocallyPresentable
  have hγ := γ.universal
  refine hγ.of_iso
    { hom := { toNatTrans := ψ.hom, comm := key }
      inv := { toNatTrans := ψ.inv
               comm := fun c b d ↦ (CommSq.horiz_inv (f := (ψ.app (c ⊙ᵣ b)).app d)
                 (i := (ψ.app c).app (b ⊙ₗ d)) ⟨(key c b d).symm⟩).w.symm }
      hom_inv_id := BalancedFunctor.hom_ext ψ.hom_inv_id
      inv_hom_id := BalancedFunctor.hom_ext ψ.inv_hom_id } ⟨fun c ↦ ?_, fun d ↦ ?_⟩
  · exact (hγ.isCocontinuousBilinear.cocontinuousLinear_left c).of_iso (ψ.app c)
  · exact (hγ.isCocontinuousBilinear.cocontinuousLinear_right d).of_iso
      ((flipFunctor _ _ _).mapIso ψ |>.app d)

end Canon.CentralAlgebraComposition
