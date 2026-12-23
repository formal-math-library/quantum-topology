import Canon.Lemmas.MainEquivalence.Action.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedCrystals

/-!
# Functors with labels at a point of the curve

The exterior products with the skyscraper crystal at a point of the curve are a full subcategory of
the half-twisted crystals on the product of the stack of bundles with the curve.  On them a functor
with labels, followed by the restriction to the point, is the functor on bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.MainEquivalence.PointEmbedding.full_faithful`: the full subcategory.
* `SatakeTheory.MainEquivalence.PointEmbedding.nonempty_labelled_iso`: functors with labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Skyscrapers

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {D : Prestack k} {z : point k ⟶ D}
  (hz : IsUniversallyLeftAdjointable z) (hz' : leftFibrations (Hom.points z))

include hz hz'

/-- **Skyscraper sheaves** have the complex they come from as fibre. -/
theorem isIso_of_isUniversalArrowTo_point {M : ColoursQCoh hm (point k)} {N : ColoursQCoh hm D}
    {θ : M ⟶ (pullbackColourMap hm z).obj N} (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ) :
    IsIso θ := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have : Mono (Hom.points z) := by
    have : Mono (z.hom.left ≫ D.obj.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Mono (𝟙 _))
    exact mono_of_mono _ D.obj.hom
  have : (pullbackColourMap hm z).IsRightAdjoint := isRightAdjoint_colourPullback hm hz
  let adj := Adjunction.ofIsRightAdjoint (pullbackColourMap hm z)
  have := isIso_unit_of_mono hz hz' adj
  have := (adj.isUniversalArrowTo_iff _).1 hθ
  rw [← (adj.homEquiv _ _).apply_symm_apply θ, adj.homEquiv_unit]
  infer_instance

/-- **The fibre of a skyscraper sheaf** is the ground field. -/
theorem pullbackClass_eq_one_of_isUniversalArrowTo {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
    {θ : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj ((hoToColours hm D).obj (hoObj N))}
    (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ) :
    pullbackClass z (sheafClass N) = 1 :=
  have := isIso_of_isUniversalArrowTo_point hz hz' hθ
  (RK1.toSkeleton_pullbackColourMap hm z _).symm.trans
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(asIso θ).symm⟩)

end Skyscrapers

attribute [local instance] quasicategory_dgAlgebra

namespace PointEmbedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Crystals at a point** are a full subcategory. -/
theorem full_faithful {B : ClassicalPrestack k} {L : StackLine B}
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (E : PointEmbedding L z)
    {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    (hz : deRhamMap (withConstant p (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
      toPoint _ ≫ z) : E.functor.Full ∧ E.functor.Faithful := by
  obtain ⟨h, h', -⟩ := full_faithful_skyscraper L hz E.isTensorProduct E.isUniversalArrowTo_unit
    E.product_comp
  exact ⟨h, h'⟩

/-- **Functors with labels at a point** are the functors on bundles. -/
theorem nonempty_labelled_iso [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc : IsLabelledFunctor hS.1 hG c c₁)
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (E : PointEmbedding L z)
    {s : localSystems X BG ⟶ localSystemsWithTuples X BG (Labels.{u} 0)}
    (hs : s ≫ forgetTuple X BG _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z) :
    Nonempty (StableHomotopy.map _ (isStableCategory_qcoh _) c ≅
      E.functor ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ⋙ sheafPullback s) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 hG hL hA 0
  have hN := pullbackClass_eq_one_of_isUniversalArrowTo
    (hm := isCoCartesianFamily_moduleFamilyProj k) (isUniversallyLeftAdjointable_toTuples X z)
      (leftFibrations_toTuples X z) E.isUniversalArrowTo_unit
  obtain ⟨O₁, h₁⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  obtain ⟨a₁, ha₁⟩ := exists_isSheafAction hS.1 hG hL hA O₁
  obtain ⟨i₁⟩ := nonempty_action_iso_id hH
    (fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO) h₁ ha₁
  obtain ⟨i₂⟩ := hc.nonempty_action_tensor_iso hH hS.2.1 hb E.isTensorProduct E.product_comp ha₁
  rw [h₁, map_one] at i₂
  obtain ⟨i₃⟩ := Tori.nonempty_tensorClass_one_iso
    (Y := localSystemsWithTuples X BG (Labels.{u} 0))
  obtain ⟨i₄⟩ := Tori.nonempty_tensorClass_one_iso (Y := localSystems X BG)
  obtain ⟨i₅⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso s (pullbackClass
    (prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} 0))) (sheafClass E.crystal))
  have hs'' : pullbackClass s (pullbackClass (prod.snd (localSystems X BG)
      (tuplesDeRham X (Labels.{u} 0))) (sheafClass E.crystal)) = 1 :=
    (pullbackClass_pullbackClass _ _ _).trans ((congrArg (pullbackClass · _) hs').trans
      ((pullbackClass_pullbackClass _ _ _).symm.trans ((congrArg _ hN).trans (map_one _))))
  rw [hs''] at i₅
  let F := hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))
  let T := StableHomotopy.map hD hD E.product
  let C := StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c
  let C₁ := StableHomotopy.map hD (isStableCategory_qcoh _) c₁
  let q := sheafPullback (forgetTuple X BG (Labels.{u} 0))
  have hq : q ⋙ sheafPullback s = 𝟭 _ := by
    rw [← sheafPullback_comp, hs, sheafPullback_id]
  exact ⟨Iso.symm <|
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F i₁.symm) (T ⋙ C₁) ≪≫ i₂ ≪≫
        Functor.isoWhiskerLeft C (Functor.isoWhiskerRight (Functor.isoWhiskerLeft q i₃ ≪≫
          q.rightUnitor) _)) (sheafPullback s) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft C (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft q (i₅ ≪≫
      Functor.isoWhiskerLeft _ i₄ ≪≫ Functor.rightUnitor _) ≪≫ eqToIso hq) ≪≫
      C.rightUnitor⟩

end PointEmbedding

end SatakeTheory.MainEquivalence

end
