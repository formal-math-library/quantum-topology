import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Associativity
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Absorption
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleExtension

/-!
# The balanced products underlying two composable composites

A central algebra is a bimodule category over its two braided categories, and the projections of
the composites of `C` and `D` and of `D` and `G` are compatible with the outer actions on `D`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}

/-- A central algebra as a bimodule category over its two braided categories, acting through the
central functors. -/
@[instance_reducible]
noncomputable def CentralAlgebra.bimoduleCategory (D : CentralAlgebra A B) :
    letI := restrictLeftAction D.leftFunctor D.carrier
    letI := restrictRightAction D.rightFunctor D.carrier
    BimoduleCategory k A.carrier B.carrier D.carrier :=
  letI := restrictLeftAction D.leftFunctor D.carrier
  letI := restrictRightAction D.rightFunctor D.carrier
  have hl : IsCocontinuousLinear k D.leftFunctor :=
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  have hr : IsCocontinuousLinear k D.rightFunctor :=
    ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
  { left_actionLeft := fun a ↦
      ((D.toTensorCat.isCocontinuousLinear_tensorLeft (D.leftFunctor.obj a)).of_iso
        (NatIso.ofComponents (fun d ↦ Iso.refl _) fun g ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)).isRightExactLinear
    left_actionRight := fun d ↦
      ((hl.comp (D.toTensorCat.isCocontinuousLinear_tensorRight d)).of_iso
        (NatIso.ofComponents (fun a ↦ Iso.refl _) fun g ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)).isRightExactLinear
    right_actionRight := fun b ↦
      ((D.toTensorCat.isCocontinuousLinear_tensorRight (D.rightFunctor.obj b)).of_iso
        (NatIso.ofComponents (fun d ↦ Iso.refl _) fun g ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)).isRightExactLinear
    right_actionLeft := fun d ↦
      ((hr.comp (D.toTensorCat.isCocontinuousLinear_tensorLeft d)).of_iso
        (NatIso.ofComponents (fun b ↦ Iso.refl _) fun g ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)).isRightExactLinear
    middle := fun a d b ↦ α_ (D.leftFunctor.obj a) d (D.rightFunctor.obj b)
    middle_naturality_left := fun f d b ↦ associator_naturality_left _ _ _
    middle_naturality := fun a _ _ g b ↦ associator_naturality_middle _ _ _
    middle_naturality_right := fun a d _ _ h ↦ associator_naturality_right _ _ _
    pentagon_left := fun a a' d b ↦ by
      change (α_ _ _ _).hom ≫ δ D.leftFunctor a a' ▷ _ ≫ (α_ _ _ _).hom =
        (δ D.leftFunctor a a' ▷ d ≫ (α_ _ _ _).hom) ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom
      simp
    pentagon_right := fun a d b b' ↦ by
      change (α_ _ _ _).hom ≫ _ ◁ (d ◁ δ D.rightFunctor b b' ≫ (α_ _ _ _).inv) =
        (_ ◁ δ D.rightFunctor b b' ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom
      simp
    triangle_left := fun d b ↦ by
      change (α_ _ _ _).hom ≫ η D.leftFunctor ▷ _ ≫ (λ_ _).hom =
        (η D.leftFunctor ▷ d ≫ (λ_ d).hom) ▷ _
      simp
    triangle_right := fun a d ↦ by
      change (α_ _ _ _).hom ≫ _ ◁ (d ◁ η D.rightFunctor ≫ (ρ_ d).hom) =
        _ ◁ η D.rightFunctor ≫ (ρ_ _).hom
      simp }

namespace CentralAlgebraComposition

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F}
  (γP : CentralAlgebraComposition C D P) (γQ : CentralAlgebraComposition D G Q)

/-- The balanced functor underlying a composite. -/
noncomputable abbrev balancedProj :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    BalancedFunctor k B.carrier C.carrier D.carrier P.carrier :=
  letI := γP.middle_isMonoidal
  middleBalancedFunctor γP.middle
    (fun c ↦ (γP.cocontinuousBilinear.cocontinuousLinear_left c).isRightExactLinear)
    (fun d ↦ (γP.cocontinuousBilinear.cocontinuousLinear_right d).isRightExactLinear)

/-- The projection of a composite is compatible with the action of the last braided category. -/
noncomputable def rightComparison :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    letI := restrictRightAction D.rightFunctor D.carrier
    letI := restrictRightAction P.rightFunctor P.carrier
    letI := D.bimoduleCategory
    γP.balancedProj.RightComparison (E := E.carrier) :=
  letI := restrictRightAction C.rightFunctor C.carrier
  letI := restrictLeftAction D.leftFunctor D.carrier
  letI := restrictRightAction D.rightFunctor D.carrier
  letI := restrictRightAction P.rightFunctor P.carrier
  letI := D.bimoduleCategory
  letI := γP.rightIso_isMonoidal
  { iso := fun c d e ↦ absorbRight γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e) c d e
    naturality_left := fun g d e ↦
      (absorbRight_naturality γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e) g (𝟙 d) e).trans
        (congrArg (fun t ↦ _ ≫ γP.proj.map (g ×ₘ t)) (id_whiskerRight _ _))
    naturality_middle := fun c _ _ h e ↦
      absorbRight_naturality γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e) (𝟙 c) h e
    naturality_right := fun c d _ _ f ↦
      absorbRight_naturality_right γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e)
        (fun f ↦ γP.rightIso.hom.naturality f) c d f
    assoc := fun c d e e' ↦
      absorbRight_assoc γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e) (fun e e' ↦
        (NatTrans.IsMonoidal.tensor (τ := γP.rightIso.hom) e e').trans
          (congrArg (_ ≫ ·) (comp_inclRight_μ γP.proj D.rightFunctor e e'))) c d e e'
    unit := fun c d ↦
      absorbRight_unit γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e)
        ((NatTrans.IsMonoidal.unit (τ := γP.rightIso.hom)).trans
          (comp_inclRight_ε γP.proj D.rightFunctor)) c d
    balance_comm := fun c b d e ↦
      absorbRight_middleBalance γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
        (fun e ↦ γP.rightIso.app e)
        (F := C.central.right) (K := D.central.left) (θ := γP.middle)
        (fun b y ↦ γP.middle_whiskerRight b y) c b d e }

/-- The projection of a composite is compatible with the action of the first braided category. -/
noncomputable def leftComparison :
    letI := restrictRightAction D.rightFunctor D.carrier
    letI := restrictLeftAction G.leftFunctor G.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    letI := restrictLeftAction Q.leftFunctor Q.carrier
    letI := D.bimoduleCategory
    γQ.balancedProj.LeftComparison (A := B.carrier) :=
  letI := restrictRightAction D.rightFunctor D.carrier
  letI := restrictLeftAction G.leftFunctor G.carrier
  letI := restrictLeftAction D.leftFunctor D.carrier
  letI := restrictLeftAction Q.leftFunctor Q.carrier
  letI := D.bimoduleCategory
  letI := γQ.leftIso_isMonoidal
  { iso := fun b d g ↦ absorbLeft γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b) b d g
    naturality_left := fun f d g ↦
      absorbLeft_naturality_left γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b)
        (fun f ↦ γQ.leftIso.hom.naturality f) f d g
    naturality_middle := fun b _ _ h g ↦
      absorbLeft_naturality γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b) b h (𝟙 g)
    naturality_right := fun b d _ _ h ↦
      (absorbLeft_naturality γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b) b (𝟙 d) h).trans
        (congrArg (fun t ↦ _ ≫ γQ.proj.map (t ×ₘ h)) (MonoidalCategory.whiskerLeft_id _ _))
    assoc := fun b b' d g ↦
      absorbLeft_assoc γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b) (fun b b' ↦
        (NatTrans.IsMonoidal.tensor (τ := γQ.leftIso.hom) b b').trans
          (congrArg (_ ≫ ·) (comp_inclLeft_μ γQ.proj D.leftFunctor b b'))) b b' d g
    unit := fun d g ↦
      absorbLeft_unit γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b)
        ((NatTrans.IsMonoidal.unit (τ := γQ.leftIso.hom)).trans
          (comp_inclLeft_ε γQ.proj D.leftFunctor)) d g
    balance_comm := fun b d e g ↦
      absorbLeft_middleBalance γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
        (fun b ↦ γQ.leftIso.app b)
        (K := D.central.right) (K' := G.central.left) (θ := γQ.middle)
        (fun e y ↦ γQ.middle_whiskerRight e y) b d e g }

end CentralAlgebraComposition

end Canon
