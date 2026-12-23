import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.DescentSlice
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GerbeMaps
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SignlessCrystals
import Canon.Lemmas.MainEquivalence.Kunneth.PairsOfRoots
import Canon.Lemmas.MainEquivalence.Kunneth.ProductRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.HalfTwistedLine
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# Crystals on pairs of roots

Let the exterior product of two lines be the pullback of a third one along an equivalence.  Crystals
on the gerbe of square roots of the third line are those crystals on pairs of square roots of the
first two on which the two signs together act trivially.  Exterior products of half-twisted crystals
are such.

## Main results

* `SatakeTheory.IsPointEquivalence.fiberProductSnd`: base change of equivalences.
* `SatakeTheory.MainEquivalence.bijective_map_exteriorRoots`: maps of crystals.
* `SatakeTheory.MainEquivalence.exists_iso_exteriorRoots`: descent of crystals.
* `SatakeTheory.MainEquivalence.hoCentre_prodCentre_app_eq_id`: exterior products descend.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.BunPicard Opposite TensorProduct
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

namespace SatakeTheory

/-- The fibre product with an equivalence is the other factor. -/
theorem IsPointEquivalence.fiberProductSnd {k : Type u} [CommRing k] {Q S T : ClassicalPrestack k}
    {F : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} (hF : IsPointEquivalence F)
    (p : T.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    IsPointEquivalence (ClassicalPrestack.fiberProductSnd F p) where
  bijective_map a b := by
    have h (m : a ⟶ b) : F.map (FiberProductPoint.Hom.fst m) = (FiberProductPoint.iso a).hom ≫
        p.map (FiberProductPoint.Hom.snd m) ≫ (FiberProductPoint.iso b).inv :=
      ((Iso.eq_comp_inv _).2 (FiberProductPoint.Hom.w m)).trans (Category.assoc _ _ _)
    refine ⟨fun m m' e => FiberProductPoint.Hom.ext ((hF.1 _ _).1 ((h m).trans (Eq.trans ?_
      (h m').symm))) e, fun f => ?_⟩
    · exact congrArg (fun z => (FiberProductPoint.iso a).hom ≫ p.map z ≫
        (FiberProductPoint.iso b).inv) e
    · obtain ⟨g, hg⟩ := (hF.1 _ _).2 ((FiberProductPoint.iso a).hom ≫ p.map f ≫
        (FiberProductPoint.iso b).inv)
      exact ⟨⟨g, f, (Iso.eq_comp_inv _).1 (hg.trans (Category.assoc _ _ _).symm)⟩, rfl⟩
  reachesPoints x := by
    obtain ⟨y, φ, hφ⟩ := hF.2 (p.obj x)
    have := isIso_of_isHomLift_id S φ (R := S.p.obj (p.obj x))
    have h : S.p.obj (p.obj x) = Q.p.obj y :=
      (IsHomLift.domain_eq S.p (𝟙 (S.p.obj (p.obj x))) φ).symm.trans (F.w_obj y)
    exact ⟨⟨y, x, asIso φ, h ▸ hφ⟩, 𝟙 x, IsHomLift.id rfl⟩

/-- Points over reduced algebras descend to algebras of finite type if their images do. -/
theorem IsPointEquivalence.exists_descended {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} (hF : IsPointEquivalence F)
    (hQ : ∀ x : Q.obj, IsReduced (Q.p.obj x) → ∃ w : Q.obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k (Q.p.obj w) ∧ IsReduced (Q.p.obj w))
    (x : P.obj) (hx : IsReduced (P.p.obj x)) : ∃ w : P.obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k (P.p.obj w) ∧ IsReduced (P.p.obj w) := by
  obtain ⟨w, ⟨φ⟩, h, h'⟩ := hQ (F.obj x) ((F.w_obj x).symm ▸ hx)
  obtain ⟨v, μ, hμ⟩ := hF.2 w
  obtain ⟨m, -⟩ := (hF.1 v x).2 (μ ≫ φ)
  have e : Q.p.obj w = P.p.obj v :=
    (IsHomLift.domain_eq Q.p (𝟙 (Q.p.obj w)) μ).symm.trans (F.w_obj v)
  exact ⟨v, ⟨m⟩, e ▸ h, e ▸ h'⟩

end SatakeTheory

namespace SatakeTheory.MainEquivalence

section Centre

variable {k : Type u} [CommRing k] {A B : ClassicalPrestack k}

/-- Elements of the centres of the points of two prestacks, on pairs. -/
def prodCentre (γ : A.baseCenter) (δ : B.baseCenter) : (A.prod B).baseCenter :=
  ⟨{ app := fun P => ⟨γ.1.app P.fst, δ.1.app P.snd, by
        have h₁ : A.toFinal.map (γ.1.app P.fst) = 𝟙 _ := γ.2 P.fst
        have h₂ : B.toFinal.map (δ.1.app P.snd) = 𝟙 _ := δ.2 P.snd
        exact (congrArg (· ≫ P.iso.hom) h₁).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (P.iso.hom ≫ ·) h₂.symm)))⟩
     naturality := fun P Q m => FiberProductPoint.Hom.ext (γ.1.naturality m.fst)
       (δ.1.naturality m.snd) }, fun P => γ.2 P.fst⟩

/-- Involutions give one on pairs. -/
theorem prodCentre_mul_self {γ : A.baseCenter} {δ : B.baseCenter} (hγ : γ * γ = 1)
    (hδ : δ * δ = 1) : prodCentre γ δ * prodCentre γ δ = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => FiberProductPoint.Hom.ext
    (congrArg (fun z : A.baseCenter => z.1.app P.fst) hγ)
    (congrArg (fun z : B.baseCenter => z.1.app P.snd) hδ)))

end Centre

variable {k : Type u} [Field k] {X Y W : ClassicalPrestack k}
  {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

section Signs

open Simplicial SSet InfinityCat
open DerivedGeometry.Prestack (QCoh sheafClass pullbackClass quasicategory_qcoh
  pullbackClass_sheafClass isStableCategory_qcoh)

variable [CharZero k] {A : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
  {B : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
  {N : (QCoh ((squareRootGerbe L).prod (squareRootGerbe M)).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The exterior product of half-twisted crystals** does not see the signs of both roots. -/
theorem hoCentre_prodCentre_app_eq_id (hA : A ∈ (halfTwisted L).obj (op ⦋0⦌))
    (hB : B ∈ (halfTwisted M).obj (op ⦋0⦌))
    (hN : sheafClass N = pullbackClass (deRhamMap (prodFst _ _)) (sheafClass A) *
      pullbackClass (deRhamMap (prodSnd _ _)) (sheafClass B)) :
    have := quasicategory_qcoh ((squareRootGerbe L).prod (squareRootGerbe M)).deRham
    (((squareRootGerbe L).prod (squareRootGerbe M)).hoCentre
      (prodCentre (gerbeCentre L) (gerbeCentre M))).app (hoObj N) = 𝟙 _ := by
  have hS := isStableCategory_qcoh ((squareRootGerbe L).prod (squareRootGerbe M)).deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at hN
  obtain ⟨s, π, θ, hπ, hθ⟩ := Tori.exists_tensorEdges hN
  have hβ := prodCentre_mul_self (gerbeCentre_mul_self L) (gerbeCentre_mul_self M)
  refine hoCentre_app_eq_id_of_tensor _ _ hβ even_two π hπ θ hθ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact (hoCentre_app_eq_neg_iff _ _ hβ _).2 ((vertex_mem_fullSubcomplex_iff _).1
      (range_dmodPullback_negatedSheaves_le (prodFst _ _) (fun _ he => automorphismLoops_image
        (ν := (prodCentre (gerbeCentre L) (gerbeCentre M)).1.app) (prodFst _ _) (fun _ => rfl) he)
          (op ⦋0⦌) ⟨⟨A, hA⟩, rfl⟩))
  · exact (hoCentre_app_eq_neg_iff _ _ hβ _).2 ((vertex_mem_fullSubcomplex_iff _).1
      (range_dmodPullback_negatedSheaves_le (prodSnd _ _) (fun _ he => automorphismLoops_image
        (ν := (prodCentre (gerbeCentre L) (gerbeCentre M)).1.app) (prodSnd _ _) (fun _ => rfl) he)
          (op ⦋0⦌) ⟨⟨B, hB⟩, rfl⟩))

end Signs

/-- **A pair of roots** is a root of the first line at a point with a root of the product. -/
theorem isPointEquivalence_toProductRoots :
    IsPointEquivalence ((toRootPairs L M).comp (toProductRoots φ)) := by
  exact .comp (.of_full_faithful reachesPoints_toRootPairs)
    (.of_full_faithful (reachesPoints_toProductRoots φ))

/-- Pullback to pairs of roots goes through the gerbe of roots of the first line. -/
theorem sheafPullback_exteriorRoots [CharZero k] : sheafPullback (deRhamMap (exteriorRoots φ)) =
    sheafPullback (deRhamMap (fiberProductSnd F (squareRootGerbeProj L₀))) ⋙
      sheafPullback (deRhamMap (squareRootGerbeProj ((L.pullback (prodFst X Y)).pullback
        (fiberProductFst F (squareRootGerbeProj L₀))))) ⋙
      sheafPullback (deRhamMap ((toRootPairs L M).comp (toProductRoots φ))) :=
  (Tori.sheafPullback_deRhamMap_comp (((toRootPairs L M).comp (toProductRoots φ)).comp
    (squareRootGerbeProj _)) (fiberProductSnd F (squareRootGerbeProj L₀))).trans
      (congrArg (_ ⋙ ·) (Tori.sheafPullback_deRhamMap_comp _ (squareRootGerbeProj _)))

/-- The product of two roots does not see the signs of both. -/
theorem exteriorRoots_map_neg (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    (exteriorRoots φ).map ((prodCentre (gerbeCentre L) (gerbeCentre M)).1.app P) = 𝟙 _ := by
  let Q := (toRootPairs L M).obj P
  let ψ : Q ⟶ Q := (toRootPairs L M).map ((prodCentre (gerbeCentre L) (gerbeCentre M)).1.app P)
  have h : (squareRootGerbeTensor _ _).map ψ = 𝟙 ((squareRootGerbeTensor _ _).obj Q) := by
    refine SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul x y =>
      let R := (X.prod Y).p.obj (rootPairs.fstRoot Q).point
      let N := transportModule (rootPairs.base_eq Q) (rootPairs.sndRoot Q).root
      let a : (rootPairs.fstRoot Q).root := x
      let b : N := y
      change (-a) ⊗ₜ[R] (-b) = a ⊗ₜ[R] b
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    | add u v hu hv =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ _ _).symm)
  exact (congrArg (squareRootGerbeMap F φ).map h).trans ((squareRootGerbeMap F φ).map_id _)

variable [CharZero k] (hF : IsPointEquivalence F)
  (hW : ∀ x : (squareRootGerbe L₀).obj, IsReduced ((squareRootGerbe L₀).p.obj x) →
    ∃ w : (squareRootGerbe L₀).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((squareRootGerbe L₀).p.obj w) ∧
        IsReduced ((squareRootGerbe L₀).p.obj w))

include hF hW

/-- **Crystals on the gerbe of a product of lines** have the same maps on pairs of roots. -/
theorem bijective_map_exteriorRoots (A B : qcohHo.obj (op (squareRootGerbe L₀).deRham)) :
    Function.Bijective ((sheafPullback (deRhamMap (exteriorRoots φ))).map : (A ⟶ B) → _) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hq := hF.fiberProductSnd (squareRootGerbeProj L₀)
  let q := fiberProductSnd F (squareRootGerbeProj L₀)
  let E := (toRootPairs L M).comp (toProductRoots φ)
  have h₁ : (sheafPullback (deRhamMap q)).IsEquivalence :=
    hq.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have h₂ : (sheafPullback (deRhamMap E)).IsEquivalence :=
    (isPointEquivalence_toProductRoots φ).isPointwiseEquivalence.isEquivalence_qcohHo_map
  rw [sheafPullback_exteriorRoots]
  exact (Functor.FullyFaithful.ofFullyFaithful (sheafPullback (deRhamMap E))).map_bijective _ _
    |>.comp ((bijective_map_squareRootGerbeProj (hq.exists_descended hW) _ _).comp
      ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback (deRhamMap q))).map_bijective _ _))

/-- **Crystals on pairs of roots** on which both signs together are trivial come from the gerbe of a
product. -/
theorem exists_iso_exteriorRoots {N : qcohHo.obj
      (op ((squareRootGerbe L).prod (squareRootGerbe M)).deRham)}
    [SSet.Quasicategory (Prestack.QCoh ((squareRootGerbe L).prod (squareRootGerbe M)).deRham :
      SSet.{u + 1})]
    (hN : (((squareRootGerbe L).prod (squareRootGerbe M)).hoCentre
      (prodCentre (gerbeCentre L) (gerbeCentre M))).app N = 𝟙 N) :
    ∃ N₀, Nonempty ((sheafPullback (deRhamMap (exteriorRoots φ))).obj N₀ ≅ N) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hq := hF.fiberProductSnd (squareRootGerbeProj L₀)
  let q := fiberProductSnd F (squareRootGerbeProj L₀)
  let E := (toRootPairs L M).comp (toProductRoots φ)
  let L' := (L.pullback (prodFst X Y)).pullback (fiberProductFst F (squareRootGerbeProj L₀))
  have := Prestack.quasicategory_qcoh (squareRootGerbe L').deRham
  have h₁ : (sheafPullback (deRhamMap q)).IsEquivalence :=
    hq.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have h₂ : (sheafPullback (deRhamMap E)).IsEquivalence :=
    (isPointEquivalence_toProductRoots φ).isPointwiseEquivalence.isEquivalence_qcohHo_map
  let i := (sheafPullback (deRhamMap E)).objObjPreimageIso N
  have hz (P) : E.map ((prodCentre (gerbeCentre L) (gerbeCentre M)).1.app P) =
      (gerbeCentre L').1.app (E.obj P) :=
    SquareRootPoint.Hom.ext (FiberProductPoint.Hom.ext rfl (exteriorRoots_map_neg φ P)) rfl
  have hc : ((squareRootGerbe L').hoCentre (gerbeCentre L')).app
      ((sheafPullback (deRhamMap E)).objPreimage N) = 𝟙 _ :=
    (sheafPullback (deRhamMap E)).map_injective <|
      (sheafPullback_map_hoCentre_app E _ (gerbeCentre L') hz _).trans
        ((catCenter_app_eq_id_of_iso i hN).trans ((sheafPullback (deRhamMap E)).map_id _).symm)
  obtain ⟨A, σ, hσ, -⟩ := (isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L'
    (hq.exists_descended hW)).exists_isKeptUniversal (isEquivalence_toAnimated k)
      ((sheafPullback (deRhamMap E)).objPreimage N)
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj (hq.exists_descended hW) hc hσ
  let j := (sheafPullback (deRhamMap q)).objObjPreimageIso A
  rw [sheafPullback_exteriorRoots]
  exact ⟨_, ⟨(sheafPullback (deRhamMap E)).mapIso
    ((sheafPullback (deRhamMap (squareRootGerbeProj L'))).mapIso j ≪≫ (asIso σ).symm) ≪≫ i⟩⟩

end SatakeTheory.MainEquivalence

end
