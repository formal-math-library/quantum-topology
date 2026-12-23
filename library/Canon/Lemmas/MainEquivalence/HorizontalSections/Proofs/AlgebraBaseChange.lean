import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelIdentity
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanTimes
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.HorizontalLifts
import Canon.Lemmas.MainEquivalence.HorizontalSections.UnderlyingArrows

/-!
# Base change of the homology of algebras over the Ran space

Let `X` be a proper connected curve, `B` an algebra of sheaves on `S × Ran X` which extends along
enlargements and `B ⟶ p^* C` its homology, the universal arrow to the pullback of an algebra on
`S`.  Its pullback along every map `T ⟶ S` is universal too.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `MainEquivalence.isUniversalArrow_algPullback_baseChange`: algebras of sheaves.
* `MainEquivalence.isUniversalArrow_restrictAlgebras_baseChange`: families of algebras.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- The sheaf of the image of an algebra is the image of its sheaf. -/
theorem algebraColour_algebrasMap {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    (A : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) :
    algebraColour ((algebrasMap hf).app _ A) = (colourMap hf).obj (algebraColour A) := by
  refine Subtype.ext ?_
  have h := congrArg Subtype.val (algebrasMap_forget_app hf A)
  exact congrArg (HomotopyCategory.mk (V := (truncation 2).obj D.total)) h

section

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {φ : Y ⟶ Z}

/-- The functor of underlying sheaves of a pullback. -/
abbrev sheafMap (φ : Y ⟶ Z) :
    (underlying (sheafTensor Z).proj : SSet.{u + 1}) ⟶ underlying (sheafTensor Y).proj :=
  underlyingMap (Prestack.pullback φ) (isSymmetricMonoidalFunctor_pullback φ).1

/-- The functor of algebras of a pullback. -/
abbrev algPullback (φ : Y ⟶ Z) :
    (commutativeAlgebras (sheafTensor Z).proj : SSet.{u + 1}) ⟶
      (commutativeAlgebras (sheafTensor Y).proj : SSet.{u + 1}) :=
  algebrasMap (isSymmetricMonoidalFunctor_pullback φ)

/-- Algebras of sheaves form a quasicategory. -/
theorem quasicategory_sheafAlgebras (Y : Prestack k) :
    Quasicategory (commutativeAlgebras (sheafTensor Y).proj) :=
  have : InnerFibration (sheafTensor Y).proj :=
    (sheafTensor Y).isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_commutativeAlgebras (q := (sheafTensor Y).proj)

/-- Families of algebras over the dg points. -/
abbrev algebraSections (Y : Prestack k) : SSet.{u + 1} :=
  MarkedPair.sectionsOver (algebraFamilyProj k) (dgPoints.algebra Y)

/-- Restriction of families of algebras. -/
abbrev restrictAlgebras (φ : Y ⟶ Z) : algebraSections Z ⟶ algebraSections Y :=
  MarkedPair.restriction (algebraFamilyProj k) (dgPointsMap φ) (dgPointsMap_algebra φ)

/-- Restriction of families is pullback of algebras. -/
theorem restrictAlgebras_comp_inv (φ : Y ⟶ Z) :
    restrictAlgebras φ ≫ (algebrasInSectionsIso (dgPoints.algebra Y)).inv =
      (algebrasInSectionsIso (dgPoints.algebra Z)).inv ≫ algPullback φ :=
  (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (algebrasMap_pullback_comp_iso φ)).trans (Iso.inv_hom_id_assoc _ _))).symm

/-- Universal arrows of algebras are universal arrows of families of algebras. -/
theorem isUniversalArrow_restrictAlgebras_iff {b : (algebraSections Y) _⦋0⦌}
    {C : (algebraSections Z) _⦋0⦌}
    {e : Edge b ((restrictAlgebras φ).app _ C)}
    (e' : Edge ((algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ b)
      ((algPullback φ).app _ ((algebrasInSectionsIso (dgPoints.algebra Z)).inv.app _ C)))
    (h : e'.edge = (algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ e.edge) :
    InfinityCat.IsUniversalArrow (algPullback φ) e' ↔
      InfinityCat.IsUniversalArrow (restrictAlgebras φ) e := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (algebrasInSections (dgPoints.algebra Y)) := quasicategory_sheafAlgebras Y
  have : Quasicategory (algebrasInSections (dgPoints.algebra Z)) := quasicategory_sheafAlgebras Z
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra Y)
  have := MarkedPair.quasicategory_sectionsOver hp.1 (dgPoints.algebra Z)
  let I := algebrasInSectionsIso (dgPoints.algebra Y)
  let J := algebrasInSectionsIso (dgPoints.algebra Z)
  refine ⟨fun he => ?_, fun he => he.of_isos J.symm I.symm (restrictAlgebras_comp_inv φ).symm e' h⟩
  have hI : ∀ {n} (x : (algebraSections Y).obj n), I.hom.app n (I.inv.app n x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app I.inv_hom_id _) x
  have hJ : J.hom.app _ (J.inv.app _ C) = C :=
    ConcreteCategory.congr_hom (NatTrans.congr_app J.inv_hom_id _) C
  refine (he.of_isos J I (algebrasMap_pullback_comp_iso φ).symm (Edge.mk e.edge
    (e.src_eq.trans (hI b).symm) (e.tgt_eq.trans (congrArg _ hJ.symm))) ?_).of_endpoints_eq
      (hI b) hJ e rfl
  exact (hI e.edge).symm.trans (congrArg _ h.symm)

/-- Families of algebras inherit universal arrows from algebras of sheaves. -/
theorem isUniversalArrow_restrictAlgebras_of_eq {b : (algebraSections Y) _⦋0⦌}
    {C : (algebraSections Z) _⦋0⦌}
    {e : Edge b ((restrictAlgebras φ).app _ C)}
    {a : (commutativeAlgebras (sheafTensor Y).proj : SSet.{u + 1}) _⦋0⦌}
    {c : (commutativeAlgebras (sheafTensor Z).proj : SSet.{u + 1}) _⦋0⦌}
    {e' : Edge a ((algPullback φ).app _ c)}
    (he : InfinityCat.IsUniversalArrow (algPullback φ) e')
    (ha : (algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ b = a)
    (hc : (algebrasInSectionsIso (dgPoints.algebra Z)).inv.app _ C = c)
    (h : e'.edge = (algebrasInSectionsIso (dgPoints.algebra Y)).inv.app _ e.edge) :
    InfinityCat.IsUniversalArrow (restrictAlgebras φ) e := by
  subst ha hc
  exact (isUniversalArrow_restrictAlgebras_iff e' h).1 he

end

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {T S : Prestack k}
  (τ : T ⟶ S)

/-- The projection of the finite subsets of the curve to the base. -/
abbrev ranBase (S : Prestack k) : Prestack.prod S (ranSpace X) ⟶ S :=
  Prestack.prod.fst S (ranSpace X)

/-- Change of the base of the finite subsets. -/
abbrev ranChange : Prestack.prod T (ranSpace X) ⟶ Prestack.prod S (ranSpace X) :=
  Prestack.prod.map τ (𝟙 (ranSpace X))

/-- Change of the base lies over the base. -/
theorem ranChange_fst : ranChange X τ ≫ ranBase X S = ranBase X T ≫ τ :=
  Prestack.prod.map_fst _ _

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {T S : Prestack k} (τ : T ⟶ S)

omit [CharZero k] in
/-- Restriction of families commutes with change of the base. -/
theorem restrictAlgebras_comp :
    restrictAlgebras (ranBase X S) ≫ restrictAlgebras (ranChange X τ) =
      restrictAlgebras τ ≫ restrictAlgebras (ranBase X T) := by
  rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
  congr 1
  rw [← dgPointsMap_comp, ← dgPointsMap_comp, ranChange_fst]

/-- The restriction of an arrow of families of algebras along a map of bases. -/
def restrictEdge {b : (algebraSections (Prestack.prod S (ranSpace X))) _⦋0⦌}
    {C : (algebraSections S) _⦋0⦌} (e : Edge b ((restrictAlgebras (ranBase X S)).app _ C)) :
    Edge ((restrictAlgebras (ranChange X τ)).app _ b)
      ((restrictAlgebras (ranBase X T)).app _ ((restrictAlgebras τ).app _ C)) :=
  Edge.mk (e.map (restrictAlgebras (ranChange X τ))).edge
    (e.map (restrictAlgebras (ranChange X τ))).src_eq
    ((e.map (restrictAlgebras (ranChange X τ))).tgt_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (restrictAlgebras_comp X τ) _) C))

/-- Sheaves which extend along enlargements do so after change of the base. -/
theorem isExtendableSheaf_colourPullback_prodMap {F : sheafColours (Prestack.prod S (ranSpace X))}
    (hF : IsExtendableSheaf (ranEnlargements S X) F) :
    IsExtendableSheaf (ranEnlargements T X)
      ((colourPullback (Prestack.prod.map τ (𝟙 (ranSpace X)))).obj F) := by
  let E := ranEnlargements S X
  let E' := ranEnlargements T X
  obtain ⟨a, _, ha⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b, _, hb⟩ := exists_colourPullback_id E.trivial_tgt
  obtain ⟨a', _, ha'⟩ := exists_colourPullback_id E'.trivial_src
  obtain ⟨b', _, hb'⟩ := exists_colourPullback_id E'.trivial_tgt
  obtain ⟨c, _, hc⟩ := exists_colourPullback_square
    (timesDeRham_map_comp_prodMap τ (subsetSrc (algebraPoints X)))
  obtain ⟨c', _, hc'⟩ := exists_colourPullback_square
    (timesDeRham_map_comp_prodMap τ (subsetTgt (algebraPoints X)))
  obtain ⟨d, _, hd⟩ := exists_colourPullback_square
    (timesDeRham_map_comp_prodMap τ (subsetTrivial (algebraPoints X)))
  refine (isExtendable_iff E' ha' hb' _).1 ?_
  exact IsExtendable.map_of_eqToHom (a := a) (b := b) c c' d (fun A => ⟨_, ha A⟩)
    (fun A => ⟨_, hb A⟩) (fun A => ⟨_, ha' A⟩) (fun A => ⟨_, hb' A⟩) (fun A => ⟨_, hc A⟩)
    (fun A => ⟨_, hc' A⟩) (fun A => ⟨_, hd A⟩) ((isExtendable_iff E ha hb F).2 hF)

variable [IsProper X.hom]

/-- **Base change of the homology of sheaves over finite subsets.** -/
theorem isUniversalArrowTo_edge_baseChange
    {M : (underlying (sheafTensor (Prestack.prod S (ranSpace X))).proj : SSet.{u + 1}) _⦋0⦌}
    {N : (underlying (sheafTensor S).proj : SSet.{u + 1}) _⦋0⦌}
    {a : Edge M ((sheafMap (ranBase X S)).app _ N)}
    (ha : (mapHomotopyCategory ((truncation 2).map (sheafMap (ranBase X S)))).IsUniversalArrowTo
      (M := HomotopyCategory.mk M) (N := HomotopyCategory.mk N)
        (HomotopyCategory.homMk a.toTruncated))
    (a' : Edge ((sheafMap (ranChange X τ)).app _ M)
      ((sheafMap (ranBase X T)).app _ ((sheafMap τ).app _ N)))
    (h : a'.edge = (sheafMap (ranChange X τ)).app _ a.edge) :
    (mapHomotopyCategory ((truncation 2).map (sheafMap (ranBase X T)))).IsUniversalArrowTo
      (M := HomotopyCategory.mk ((sheafMap (ranChange X τ)).app _ M))
      (N := HomotopyCategory.mk ((sheafMap τ).app _ N))
      (HomotopyCategory.homMk a'.toTruncated) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : Quasicategory (QCoh (Prestack.prod T (ranSpace X)) : SSet.{u + 1}) :=
    (isStableCategory_qcoh _).quasicategory
  have ha' : (sheafPullback (ranBase X S)).IsUniversalArrowTo (M := HomotopyCategory.mk M)
    (N := HomotopyCategory.mk N) (HomotopyCategory.homMk a.toTruncated) := ha
  have hk := ((isUniversallyLeftAdjointable_prodFst_ranSpace X S).isLeftAdjointableAt_field
    (𝟙 S)).isKeptUniversal_of_isPullback (MorphismProperty.pullback_fst
      (P := leftHornInclusions.rlp) S.proj (ranSpace X).proj (ranSpace X).property)
      (isPullback_prodMap τ (ranSpace X)).flip (ranChange_fst X τ) ha'
  have hk' : (sheafPullback (ranBase X T)).IsUniversalArrowTo _ := hk
  refine (congrArg (fun m => Functor.IsUniversalArrowTo (sheafPullback (ranBase X T))
    (N := HomotopyCategory.mk ((underlyingPullback τ).app _ N)) m) ?_).mpr hk'
  exact (DerivedGeometry.Prestack.homMk_eq_of_edge_eq (a.map (underlyingPullback (ranChange X τ)))
    a' h.symm).trans (Category.id_comp _)

variable [GeometricallyConnected X.hom]

/-- The homology of an extendable algebra of sheaves. -/
theorem exists_homology_extendable
    {A : (commutativeAlgebras (sheafTensor (Prestack.prod S (ranSpace X))).proj :
      SSet.{u + 1}) _⦋0⦌}
    (hA : IsExtendableSheaf (ranEnlargements S X) (algebraColour A)) :
    ∃ (B : (commutativeAlgebras (sheafTensor S).proj : SSet.{u + 1}) _⦋0⦌)
      (e : Edge A ((algPullback (ranBase X S)).app _ B)),
      InfinityCat.IsUniversalArrow (algPullback (ranBase X S)) e ∧
        (mapHomotopyCategory ((truncation 2).map (sheafMap (ranBase X S)))).IsUniversalArrowTo
          (N := HomotopyCategory.mk ((commutativeAlgebraForget (sheafTensor S).proj).app _ B))
          (HomotopyCategory.homMk (forgetEdge
            (isSymmetricMonoidalFunctor_pullback (ranBase X S)) e).toTruncated) := by
  have : Quasicategory (underlying (sheafTensor S).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheafTensor S)).property
  have : Quasicategory (underlying (sheafTensor (Prestack.prod S (ranSpace X))).proj :
    SSet.{u + 1}) := (underlyingQCat (sheafTensor (Prestack.prod S (ranSpace X)))).property
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X S
  obtain ⟨B, e, a, ha, hau, he⟩ := exists_isUniversalArrow_algebras_extendable _
    (isUniversallyLeftAdjointable_prodFst_ranSpace X S)
    (isUniversallyLeftAdjointable_ranEnlargements_fst X S)
    (isEquivalence_sheafPullback_lift_pairs X S) (full_sheafPullback_srcPair X S) A hA
  obtain rfl : a = forgetEdge (isSymmetricMonoidalFunctor_pullback (ranBase X S)) e := Edge.ext ha
  refine ⟨B, e, he, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  exact hau.bijective_homMk y

/-- **Base change of the homology of algebras of sheaves.** -/
theorem isUniversalArrow_algPullback_baseChange
    {A : (commutativeAlgebras (sheafTensor (Prestack.prod S (ranSpace X))).proj :
      SSet.{u + 1}) _⦋0⦌}
    (hA : IsExtendableSheaf (ranEnlargements S X) (algebraColour A))
    {B : (commutativeAlgebras (sheafTensor S).proj : SSet.{u + 1}) _⦋0⦌}
    {e : Edge A ((algPullback (ranBase X S)).app _ B)}
    (he : InfinityCat.IsUniversalArrow (algPullback (ranBase X S)) e)
    (e' : Edge ((algPullback (ranChange X τ)).app _ A)
      ((algPullback (ranBase X T)).app _ ((algPullback τ).app _ B)))
    (h : e'.edge = (algPullback (ranChange X τ)).app _ e.edge) :
    InfinityCat.IsUniversalArrow (algPullback (ranBase X T)) e' := by
  have := quasicategory_sheafAlgebras S
  have := quasicategory_sheafAlgebras T
  have := quasicategory_sheafAlgebras (Prestack.prod S (ranSpace X))
  have := quasicategory_sheafAlgebras (Prestack.prod T (ranSpace X))
  obtain ⟨B₁, e₁, he₁, ha₁⟩ := exists_homology_extendable X hA
  obtain ⟨B₂, e₂, he₂, ha₂⟩ := exists_homology_extendable (S := T) X
    (A := (algPullback (ranChange X τ)).app _ A) ((congrArg _ (algebraColour_algebrasMap _ A)).mpr
      (isExtendableSheaf_colourPullback_prodMap X τ hA))
  have hu := isUniversalArrowTo_forgetEdge _ he₁ he ha₁
  have hM := algebrasMap_forget_app (isSymmetricMonoidalFunctor_pullback (ranChange X τ)) A
  have hN := algebrasMap_forget_app (isSymmetricMonoidalFunctor_pullback τ) B
  let d := forgetEdge (isSymmetricMonoidalFunctor_pullback (ranBase X T)) e'
  refine isUniversalArrow_of_forgetEdge _ he₂ ha₂ (isUniversalArrowTo_of_edge_eq hM.symm hN.symm
    (a := Edge.mk d.edge (d.src_eq.trans hM) (d.tgt_eq.trans (congrArg _ hN))) rfl
    (isUniversalArrowTo_edge_baseChange X τ hu _ ?_))
  exact (congrArg _ h).trans (algebrasMap_forget_app_op _ e.edge)

/-- **Base change of the homology of families of algebras.** -/
theorem isUniversalArrow_restrictAlgebras_baseChange
    {b : (algebraSections (Prestack.prod S (ranSpace X))) _⦋0⦌}
    (hb : IsExtendableSheaf (ranEnlargements S X) (sectionColour b))
    {C : (algebraSections S) _⦋0⦌} {e : Edge b ((restrictAlgebras (ranBase X S)).app _ C)}
    (he : InfinityCat.IsUniversalArrow (restrictAlgebras (ranBase X S)) e)
    (e' : Edge ((restrictAlgebras (ranChange X τ)).app _ b)
      ((restrictAlgebras (ranBase X T)).app _ ((restrictAlgebras τ).app _ C)))
    (h : e'.edge = (restrictAlgebras (ranChange X τ)).app _ e.edge) :
    InfinityCat.IsUniversalArrow (restrictAlgebras (ranBase X T)) e' := by
  have hI : ∀ {Y Z : Prestack k} (φ : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
      (x : (algebraSections Z).obj n),
      (algebrasInSectionsIso (dgPoints.algebra Y)).inv.app n ((restrictAlgebras φ).app n x) =
        (algPullback φ).app n ((algebrasInSectionsIso (dgPoints.algebra Z)).inv.app n x) :=
    fun φ _ x => ConcreteCategory.congr_hom (NatTrans.congr_app (restrictAlgebras_comp_inv φ) _) x
  let e₀ := e.map (algebrasInSectionsIso (dgPoints.algebra (Prestack.prod S (ranSpace X)))).inv
  let d := e'.map (algebrasInSectionsIso (dgPoints.algebra (Prestack.prod T (ranSpace X)))).inv
  have hA : IsExtendableSheaf (ranEnlargements S X) (algebraColour
    ((algebrasInSectionsIso (dgPoints.algebra (Prestack.prod S (ranSpace X)))).inv.app _ b)) := hb
  have he₀ := (isUniversalArrow_restrictAlgebras_iff (φ := ranBase X S)
    (Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans (hI _ C))) rfl).2 he
  have hd := isUniversalArrow_algPullback_baseChange X τ hA he₀
    (Edge.mk d.edge (d.src_eq.trans (hI _ b))
      (d.tgt_eq.trans ((hI _ _).trans (congrArg _ (hI τ C)))))
    ((congrArg _ h).trans (hI _ e.edge))
  exact isUniversalArrow_restrictAlgebras_of_eq hd (hI _ b) (hI τ C) rfl

end MainEquivalence

end
