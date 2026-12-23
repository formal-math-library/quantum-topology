import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSections
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelShift
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.SheafInDegreeLocal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.SchemeStackFunctors
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeLineBundles.Proofs.AffineTrivial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Line bundles on a scheme and on its stack

Let `F` take schemes over `k` to derived stacks and let `Φ X` be equivalences, compatible with
pullback, from the derived categories of a family to the sheaves on the stacks.  An invertible
sheaf placed in degree zero then gives a class of sheaves on the stack: this is an injective
homomorphism, natural in the scheme, and every line bundle on the stack is in its image.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1; Lurie,
*Spectral algebraic geometry*, Section 2.9.

## Main results

* `DerivedGeometry.Prestack.exists_lineClassHom`: the homomorphisms.
* `DerivedGeometry.Prestack.isDualisable_of_isUnit_sheafClass`: invertible classes are dualisable.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack
open _root_.DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A sheaf with an invertible class is dualisable. -/
theorem isDualisable_of_isUnit_sheafClass {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsUnit (sheafClass x)) : InfinityCat.IsDualisable (qcohProj Y) x := by
  obtain ⟨c, hc⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨i⟩ := sheafClass_mul_eq_one_iff.1 hc
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso i.symm (β_ _ _ ≪≫ i)
  exact (isDualisable_iff_exactPairing
    (C := qcohTensorCategory Y (isSymmetricMonoidal_qcoh Y))).2 ⟨_, ⟨p⟩⟩

/-- The class of a value of the tensor product is the product of the classes. -/
theorem sheafClass_tensorProduct [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFamily (moduleFamilyProj k))
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hM Y).IsTensorProduct T) (x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sheafClass (T.app (op ⦋0⦌) (x, y)) = sheafClass x * sheafClass y := by
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso (C := qcohMonoidal hM Y) hT (fst _ _) (snd _ _)
    ((x, y) : ((QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})) _⦋0⦌)
  rw [lift_fst_snd, Category.id_comp] at i
  exact sheafClass_eq_mul_iff.2 ⟨i.symm⟩

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)] {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated
     (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated
     (AlgebraicGeometry.Spec (CommRingCat.of k)))}

/-- **Invertible sheaves in degree zero give the line bundles on the stack.**  Under equivalences
`Φ` of the derived categories with the sheaves on the stacks, the class of the image of an
invertible sheaf in degree zero is an injective homomorphism, natural in the scheme, whose image
contains every line bundle. -/
theorem exists_lineClassHom (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hspec : ∀ R : CommAlgCat.{u} k,
      ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
          (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
          F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
        InfinityCat.IsEquivalence θ.hom.left ∧
          θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
            (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
              (specOrdinaryPoint R))
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated
      (AlgebraicGeometry.Spec (CommRingCat.of k))) L q)
    (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (QCohTensor (F.obj X.obj) : SSet.{u + 1}))
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ pullback (F.map f.hom))) :
    ∃ ψ : ∀ X : (qcsSchemes k).FullSubcategory,
        X.obj.left.LineClass →* SheafClasses (F.obj X.obj),
      (∀ X, Function.Injective (ψ X)) ∧
      (∀ (X : (qcsSchemes k).FullSubcategory)
        (N : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌), IsLineBundle (F.obj X.obj) N →
        ∃ a, ψ X a = sheafClass N) ∧
      (∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X)
        (a : X.obj.left.LineClass),
        ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a)) ∧
      ∀ (X : (qcsSchemes k).FullSubcategory) (M : X.obj.left.Modules) (hM : M.IsInvertible)
        (c : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌)
        (v : (Scheme.schemeFibre q X : SSet.{u + 1}) _⦋0⦌)
        (K : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌),
        Scheme.IsPlacedSheaf q L M 0 c → v.1 = c.1 → K.1 = (Φ X).app _ v →
          sheafClass K = ψ X (Scheme.LineClass.mk M hM) := by
  have hD := h.quasicategory_derivedQCoh
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (qcohMonoidal hM Y).underlyingQCat.property
  have hsep : ∀ X : (Scheme.quasicompactSeparated
    (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory,
      X.obj.left.IsSeparated ∧ CompactSpace X.obj.left := fun X => by
    have := X.property.1
    have := X.property.2
    exact ⟨Scheme.isSeparated_left X.obj, QuasiCompact.compactSpace_of_compactSpace X.obj.hom⟩
  obtain ⟨u, hu, huv, hup, hut⟩ := exists_schemeStackEquivalences hM F h Φ hΦ hn
  obtain ⟨K₁, hK₁, hK₂⟩ := h.exists_kernelFunctors
  choose T hT using fun X : (Scheme.quasicompactSeparated
    (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory =>
      exists_tensorProduct (qcohMonoidal hM (F.obj X.obj))
  -- the classes of the images
  let cl : ∀ X, (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌ → SheafClasses (F.obj X.obj) :=
    fun X c => sheafClass ((u X).app _ c)
  have hcl : ∀ {X} {c d : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌},
      Nonempty (hoObj c ≅ hoObj d) → cl X c = cl X d := fun {X} {c d} ⟨i⟩ =>
    sheafClass_eq_iff.2 (Scheme.nonempty_hoObj_iso_map (u X) i)
  have hsame : ∀ {X M} {c d : (Scheme.familyValue q X : SSet.{u + 1}) _⦋0⦌},
      Scheme.IsPlacedSheaf q L M 0 c → Scheme.IsPlacedSheaf q L M 0 d →
        cl X c = cl X d := fun {X M c d} hc hd => by
    obtain ⟨_, _⟩ := hsep X
    obtain ⟨e, he⟩ := h.exists_edge_of_isSheafInDegree (Iso.refl M) hc hd
    rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he
    exact hcl ⟨asIso (Truncated.HomotopyCategory.homMk e.toTruncated)⟩
  have hmul : ∀ X c d, cl X ((K₁.tensor X).app _ (c, d)) = cl X c * cl X d := fun X c d => by
    obtain ⟨i⟩ := Scheme.nonempty_hoObj_iso_app (hut X _ _ d (hK₂ X).1 (hT X)) c
    have hv : ∀ {A B : SSet.{u + 1}} (a : A _⦋0⦌) (b : B _⦋0⦌),
        (lift (𝟙 A) (SSet.const b)).app _ a = (a, b) := fun a b =>
      Prod.ext rfl (SSet.const_app_vertex b a)
    simp only [NatTrans.comp_app_apply, hv] at i
    exact (sheafClass_eq_iff.2 ⟨i⟩).trans (sheafClass_tensorProduct hM (hT X) _ _)
  have hone : ∀ X, cl X (K₁.unit X) = 1 := fun X => by
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (1 : SheafClasses (F.obj X.obj))
    obtain ⟨a, e, he⟩ := (hu X).exists_edge_to_app x
    rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he
    have ha : cl X a = 1 := (sheafClass_eq_iff.2
      ⟨(asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm⟩).trans hx
    obtain ⟨i⟩ := Scheme.nonempty_hoObj_iso_app (K₁.leftUnit X) a
    have hv : (lift (SSet.const (K₁.unit X)) (𝟙 _)).app _ a = (K₁.unit X, a) :=
      Prod.ext (SSet.const_app_vertex (K₁.unit X) a) rfl
    simp only [NatTrans.comp_app_apply, hv] at i
    exact (((hmul X _ _).trans (by rw [ha, mul_one])).symm.trans (hcl ⟨i⟩)).trans ha
  -- the homomorphisms
  have hdef : ∀ X (a : X.obj.left.LineClass), ∃ s, ∀ M (hM : M.IsInvertible) c,
      Scheme.LineClass.mk M hM = a → Scheme.IsPlacedSheaf q L M 0 c → cl X c = s := fun X a => by
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    refine ⟨cl X _, fun N hN c e hc => hsame (M := M) ?_ (h.isSheafInDegree_single hM 0)⟩
    obtain ⟨K, hK, h₀, ⟨i⟩⟩ := hc
    exact ⟨K, hK, h₀, ⟨i ≪≫ (Scheme.LineClass.mk_eq_mk_iff.1 e).some⟩⟩
  choose ψ hψ using hdef
  have hψ' : ∀ {X M c} (hM : M.IsInvertible), Scheme.IsPlacedSheaf q L M 0 c →
      ψ X (Scheme.LineClass.mk M hM) = cl X c := fun hM hc => (hψ _ _ _ hM _ rfl hc).symm
  refine ⟨fun X => { toFun := ψ X, map_one' := ?_, map_mul' := fun a b => ?_ },
    fun X a b hab => ?_, fun X N hN => ?_, fun X Y f a => ?_, fun X M hM c v K hc hv hK => ?_⟩
  · exact (hψ' (Scheme.Modules.isInvertible_unit _)
      (h.isSheafInDegree_of_isTransportUnit (hK₂ X).2)).trans (hone X)
  · obtain ⟨_, _⟩ := hsep X
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective b
    rw [Scheme.LineClass.mk_mul_mk, hψ' hM (h.isSheafInDegree_single hM 0),
      hψ' hN (h.isSheafInDegree_single hN 0), ← hmul]
    exact hψ' _ ((hK₂ X).1.isSheafInDegree_of_isInvertible h hM hN
      (h.isSheafInDegree_single hM 0) (h.isSheafInDegree_single hN 0))
  · obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective b
    have hc := h.isSheafInDegree_single hM 0
    have hd := h.isSheafInDegree_single hN 0
    have e : cl X _ = cl X _ := (hψ' hM hc).symm.trans (hab.trans (hψ' hN hd))
    obtain ⟨i⟩ := sheafClass_eq_iff.1 e
    have := isEquivalence_hoFunctor_map (hu X)
    let i₀ : hoObj ((h.modelLocalization X).app (op ⦋0⦌)
        (nerveEquiv.symm ⟨_, Scheme.isKFlatQuasicoherent_single hM 0⟩)) ≅ hoObj _ :=
      (hoFunctor.map (u X)).toFunctor.preimageIso (X := hoObj _) (Y := hoObj _) i
    obtain ⟨g, hg⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i₀
    exact Scheme.LineClass.mk_eq_mk_iff.2
      (h.nonempty_iso_of_isSheafInDegree hc (h.isSheafInDegree_of_edge hg hd))
  · obtain ⟨c, e, he⟩ := (hu X).exists_edge_to_app N
    rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at he
    have hc : cl X c = sheafClass N := sheafClass_eq_iff.2
      ⟨(asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm⟩
    choose R j hj hp hR using fun p : X.obj.left =>
      exists_affine_iso_structureSheaf F η hspec hN p
    let U : X.obj.left → (Scheme.quasicompactSeparated
      (AlgebraicGeometry.Spec (CommRingCat.of k))).FullSubcategory :=
      fun p => ⟨(algSpec (CommRingCat.of k)).obj (op (R p)), quasicompactSeparated_algSpec _⟩
    let f : ∀ p, U p ⟶ X := fun p => ObjectProperty.homMk (j p)
    have : ∀ p, IsOpenImmersion (f p).hom.left := hj
    obtain ⟨M, hM, hMc⟩ := h.exists_isInvertible_of_cover f (fun p => ⟨p, hp p⟩)
      (fun p => (hK₁ (f p)).1) (n := 0) fun p => by
        refine ⟨_, Scheme.Modules.isInvertible_unit _, ?_⟩
        obtain ⟨i⟩ := Scheme.nonempty_hoObj_iso_app (hup (f p) _ (hK₁ (f p)).1) c
        have e₀ : cl (U p) ((K₁.pull (f p)).app _ c) = cl (U p) (K₁.unit (U p)) := by
          refine (sheafClass_eq_iff.2 ⟨i⟩).trans ?_
          rw [NatTrans.comp_app_apply, sheafClass_pullback_congr _ hc]
          refine (sheafClass_eq_iff.2 (hR p)).trans (Eq.trans ?_ (hone (U p)).symm)
          exact toSkeleton_eq_toSkeleton_iff.2 (nonempty_iso_unit_of_isTensorOf
            (C := qcohTensorCategory _ (isSymmetricMonoidal_qcoh _))
            ((congrArg (fun v => IsTensorOf (qcohProj _) v _) (funext fun i => i.elim0)).mp
              ((isUnitVertex_structureSheaf _).isTensorOf_const
                (isSymmetricMonoidal_qcoh _).isCoCartesianFibration 0))
            (underlyingColour (C := qcohTensorCategory _ (isSymmetricMonoidal_qcoh _))
              (structureSheaf _)).2)
        obtain ⟨i'⟩ := sheafClass_eq_iff.1 e₀
        have := isEquivalence_hoFunctor_map (hu (U p))
        let i₀ : hoObj ((K₁.pull (f p)).app (op ⦋0⦌) c) ≅ hoObj (K₁.unit (U p)) :=
          (hoFunctor.map (u (U p))).toFunctor.preimageIso (X := hoObj _) (Y := hoObj _) i'
        obtain ⟨g, hg⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i₀
        exact h.isSheafInDegree_of_edge hg (h.isSheafInDegree_of_isTransportUnit (hK₂ _).2)
    exact ⟨_, (hψ' hM hMc).trans hc⟩
  · obtain ⟨_, _⟩ := hsep X
    obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective a
    change ψ Y _ = pullbackClass _ (ψ X _)
    rw [hψ' hM (h.isSheafInDegree_single hM 0), pullbackClass_sheafClass]
    refine (hψ' _ ((hK₁ f).1.isSheafInDegree_of_isInvertible h hM
      (h.isSheafInDegree_single hM 0))).trans (sheafClass_eq_iff.2 ?_)
    exact Scheme.nonempty_hoObj_iso_app (hup f _ (hK₁ f).1) _
  · obtain ⟨v', hv', hK'⟩ := huv X c
    obtain rfl : v = v' := Subtype.ext (hv.trans hv'.symm)
    obtain rfl : K = (u X).app _ c := Subtype.ext (hK.trans hK'.symm)
    exact (hψ' hM hc).symm

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
