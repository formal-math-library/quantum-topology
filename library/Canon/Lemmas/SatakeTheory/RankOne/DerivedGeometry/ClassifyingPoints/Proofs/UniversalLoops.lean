import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.TorsorPairs

/-!
# Loops at the trivial torsor as universal arrows

For a family `F` of objects of a quasicategory over the trivial torsors of `G = Spec H`, the loops
at the trivial torsor over the ground ring are `G` when the image of each universal map is a
universal arrow to the ends of the arrows out of that trivial torsor.  This condition does not
change along equivalences of the target or natural equivalences of the family, and it gives the
initiality of the universal pairs.

## Main definitions and results

* `InfinityCat.LeftLocalization.isEquivalence_sliceMap`: slices along equivalences.
* `DerivedGeometry.HasUniversalLoops`: the condition.
* `DerivedGeometry.hasUniversalLoops_comp_iff`: invariance under equivalences.
* `DerivedGeometry.HasUniversalLoops.of_areNaturallyEquivalent`: under natural equivalences.
* `DerivedGeometry.isInitialOver_torsorArrows_of_hasUniversalLoops`: the universal pairs.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
  SatakeTheory.RankOne.InfinityCat.LeftLocalization InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- Universality is that of the functor. -/
theorem IsUniversalArrow.of_functor_eq {C D : SSet.{u}} {G G' : D ⟶ C} (h : G = G') {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : SSet.Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    (e' : SSet.Edge c (G'.app _ d)) (h' : e'.edge = e.edge) : IsUniversalArrow G' e' := by
  subst h
  rwa [SSet.Edge.ext h']

namespace LeftLocalization

variable {X B : SSet.{u}} [Quasicategory X]

/-- The identity of a point is strongly initial among the arrows out of it. -/
theorem isStronglyInitial_of_sliceEdge_eq_id {x : X _⦋0⦌} {a : (LeftLocalization.slice x) _⦋0⦌}
    (ha : (sliceEdge a).edge = (SSet.Edge.id x).edge) : IsStronglyInitial a := by
  have := isIso_altSliceOfSlice x
  rw [← isStronglyInitial_app_iff_of_isIso (altSliceOfSlice x), altSliceOfSlice_app,
    edgeVertex_congr (sliceEdge a) (SSet.Edge.id x) ha]
  refine (congrArg IsStronglyInitial ?_).mpr (HomInitial.isStronglyInitial_identity x)
  unfold altSlice.edgeVertex
  congr 1
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine (congrArg ((SSet.yonedaEquiv.symm (SSet.Edge.id x).edge).app d) rfl).trans ?_
  obtain ⟨θ, hθ⟩ := SSet.stdSimplex.objEquiv.symm.surjective z.2
  refine (congrArg ((SSet.yonedaEquiv.symm (SSet.Edge.id x).edge).app d) hθ.symm).trans ?_
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  change X.map θ.op (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply]
  exact congrArg (fun φ => X.map φ x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

variable [Quasicategory B]

/-- **Slices along an equivalence are equivalent.** -/
theorem isEquivalence_sliceMap {Φ : X ⟶ B} (hΦ : IsEquivalence Φ) (x : X _⦋0⦌) :
    IsEquivalence (sliceMap Φ x) := by
  obtain ⟨-, -, Φ', hΦ₁, hΦ₂⟩ := id hΦ
  obtain ⟨ht, -⟩ := IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    (leftFibrations_sliceEnd (Φ.app _ x)).isCoCartesianFibration
    (IsPullback.of_hasPullback _ Φ) hΦ hΦ₂.symm
  let m : LeftLocalization.slice x ⟶ pullback (sliceEnd (Φ.app _ x)) Φ :=
    pullback.lift (sliceMap Φ x) (sliceEnd x) (sliceMap_sliceEnd Φ x)
  have hm : m ≫ pullback.fst _ _ = sliceMap Φ x := pullback.lift_fst _ _ _
  obtain ⟨i, -, hi⟩ := exists_sliceEdge_eq (SSet.Edge.id x)
  have hi' : IsStronglyInitial ((sliceMap Φ x).app _ i) := by
    refine isStronglyInitial_of_sliceEdge_eq_id ?_
    rw [← map_sliceEdge_edge]
    exact (congrArg (Φ.app _) hi).trans (congrArg SSet.Edge.edge (SSet.Edge.map_id x Φ))
  rw [← hm] at hi' ⊢
  refine (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (leftFibrations_sliceEnd x)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ (leftFibrations_sliceEnd _))
    m (pullback.lift_snd _ _ _) (isStronglyInitial_of_sliceEdge_eq_id hi)
    (ht.isStronglyInitial_of_app hi')).comp ht

end LeftLocalization

namespace mappingFibration

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ C) {S S' : SSet.{u + 1}}
  (w : nerve C ⟶ S) {a : C} {L : P ⥤ P} (ι : (Functor.const P).obj a ⟶ L ⋙ p)

/-- The arrows given by a natural map, after a map. -/
theorem sliceOfNatTrans_comp (Φ : S ⟶ S') :
    sliceOfNatTrans p w ι ≫ sliceMap Φ (w.app _ (nerveEquiv.symm a)) =
      sliceOfNatTrans p (w ≫ Φ) ι := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
  refine ((pullback.lift_snd_assoc _ _ _ _).trans ?_).trans (pullback.lift_snd _ _ _).symm
  rw [toArrows, toArrows, ← MonoidalClosed.curry_natural_right, Category.assoc, Category.assoc]

/-- The edge of such an arrow is the image of the component. -/
theorem sliceEdge_sliceOfNatTrans_app (x : P) :
    (sliceEdge ((sliceOfNatTrans p w ι).app (op ⦋0⦌) (nerveEquiv.symm x))).edge =
      w.app (op ⦋1⦌) (ComposableArrows.mk₁ (ι.app x)) := by
  rw [← sliceOfNatTrans_sliceMap p w a ι]
  exact (map_sliceEdge_edge w (nerveEquiv.symm a) _).symm.trans
    (congrArg (w.app _) (sliceEdge_sliceOfNatTrans p a ι x))

end mappingFibration

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C C' : SSet.{u + 1}} (F : nerve (TrivialTorsors k H) ⟶ C)

/-- The image of the trivial torsor over the ground ring. -/
abbrev originVertex : C _⦋0⦌ :=
  F.app (op ⦋0⦌) (nerveEquiv.symm (Translation.torsor (CommAlgCat.of k k) : TrivialTorsors k H))

/-- The arrows out of it given by the points of `G`. -/
def originSlice : nerve (Translation k H) ⟶ LeftLocalization.slice (originVertex F) :=
  sliceOfNatTrans (Translation.forgetPoint k H) F (L := 𝟭 _) (Translation.originArrow H)

/-- They end at the trivial torsors of the points. -/
theorem originSlice_sliceEnd :
    originSlice F ≫ sliceEnd (originVertex F) = nerveMap (Translation.forgetPoint k H) ≫ F :=
  sliceOfNatTrans_end _ _ _

/-- The edge of such an arrow. -/
theorem sliceEdge_originSlice (b : Translation k H) :
    (sliceEdge ((originSlice F).app (op ⦋0⦌) (nerveEquiv.symm b))).edge =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Translation.originArrow H).app b)) :=
  mappingFibration.sliceEdge_sliceOfNatTrans_app _ _ _ b

/-- An arrow ends at the trivial torsor of its point. -/
theorem sliceEnd_originSlice (b : Translation k H) :
    (sliceEnd (originVertex F)).app _ ((originSlice F).app (op ⦋0⦌) (nerveEquiv.symm b)) =
      F.app (op ⦋0⦌) (nerveEquiv.symm ((Translation.forgetPoint k H).obj b)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (originSlice_sliceEnd F) (op ⦋0⦌)) _).trans
    (congrArg (F.app _) (ComposableArrows.ext₀ rfl))

/-- The image of the universal map out of a trivial torsor. -/
def universalUnitEdge (R : TrivialTorsors k H) :
    SSet.Edge (F.app (op ⦋0⦌) (nerveEquiv.symm R)) ((sliceEnd (originVertex F)).app _
      ((originSlice F).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R)))) :=
  ((nerve.edgeMk (Translation.unitHom R)).map F).ofEq rfl (sliceEnd_originSlice F _).symm

/-- **The loops are `G`**: each universal map gives a universal arrow to the ends of the arrows
out of the trivial torsor over the ground ring. -/
def HasUniversalLoops : Prop :=
  ∀ R : TrivialTorsors k H, IsUniversalArrow (sliceEnd (originVertex F)) (universalUnitEdge F R)

variable [Quasicategory C] [Quasicategory C']

/-- **Invariance under equivalences.** -/
theorem hasUniversalLoops_comp_iff {Φ : C ⟶ C'} (hΦ : IsEquivalence Φ) :
    HasUniversalLoops (F ≫ Φ) ↔ HasUniversalLoops F := by
  let v := originVertex F
  have hj := isEquivalence_sliceMap hΦ v
  have : Quasicategory (LeftLocalization.slice v) := hj.1
  have : Quasicategory (LeftLocalization.slice (Φ.app _ v)) := hj.2.1
  have : Quasicategory (LeftLocalization.slice (originVertex (F ≫ Φ))) := hj.2.1
  refine forall_congr' fun R => ?_
  let a := (originSlice F).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R))
  have ha : (sliceMap Φ v).app _ a =
      (originSlice (F ≫ Φ)).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (mappingFibration.sliceOfNatTrans_comp
      (Translation.forgetPoint k H) F (L := 𝟭 _) (Translation.originArrow H) Φ) (op ⦋0⦌)) _
  have hs : sliceMap Φ v ≫ sliceEnd (Φ.app _ v) = sliceEnd v ≫ Φ := sliceMap_sliceEnd Φ v
  have he : ((universalUnitEdge F R).map Φ).edge = (universalUnitEdge (F ≫ Φ) R).edge := rfl
  constructor
  · intro h
    have h₁ : IsUniversalArrow (sliceMap Φ v ≫ sliceEnd (Φ.app _ v)) (d := a)
        ((universalUnitEdge (F ≫ Φ) R).ofEq rfl
          (congrArg ((sliceEnd (Φ.app _ v)).app _) ha.symm)) :=
      (h.of_edge_eq ha rfl).comp_of_compStruct
        (isUniversalArrow_id_of_isHomotopyEquivalence _ fun y =>
          isFullyFaithful_iff.1 hj.isFullyFaithful_mapSpace a y)
        ((SSet.Edge.map_id _ _).symm ▸ SSet.Edge.CompStruct.compId _)
    exact IsUniversalArrow.of_comp
      (isUniversalArrow_id_of_isHomotopyEquivalence Φ fun y =>
        isFullyFaithful_iff.1 hΦ.isFullyFaithful_mapSpace _ y)
      (h₁.of_functor_eq hs ((universalUnitEdge F R).map Φ) he) (SSet.Edge.CompStruct.idComp _)
  · intro h
    have h₁ := (h.map_of_isEquivalence hΦ).of_functor_eq hs.symm
      ((universalUnitEdge (F ≫ Φ) R).ofEq rfl
        (congrArg ((sliceEnd (Φ.app _ v)).app _) ha.symm)) he.symm
    exact (IsUniversalArrow.of_isEquivalence_comp hj h₁).of_edge_eq ha.symm rfl

omit [Quasicategory C'] in
/-- **Invariance under natural equivalence.** -/
theorem HasUniversalLoops.of_areNaturallyEquivalent {F' : nerve (TrivialTorsors k H) ⟶ C}
    (hF : HasUniversalLoops F) (h : AreNaturallyEquivalent F F') : HasUniversalLoops F' := by
  obtain ⟨L, rfl, rfl, hL⟩ := h
  have : Quasicategory (InfinityCat.invertibleArrows C : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  have hev : ∀ i, IsEquivalence (InfinityCat.invertibleArrows.ev C i) := fun i =>
    isEquivalence_of_trivialFibration _ fun n =>
      InfinityCat.invertibleArrows.trivialFibrations_ev i _
      (MorphismProperty.monomorphisms.infer_property _)
  rw [← InfinityCat.invertibleArrows.ofCylinder_ev_zero L hL,
    hasUniversalLoops_comp_iff _ (hev 0)] at hF
  rwa [← InfinityCat.invertibleArrows.ofCylinder_ev_one L hL, hasUniversalLoops_comp_iff _ (hev 1)]

variable {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

/-- The maps out of a trivial torsor to the points, as a natural map. -/
def structuredArrowHom (R : TrivialTorsors k H) :
    (Functor.const (StructuredArrow R (Translation.forgetPoint k H))).obj R ⟶
      𝟭 _ ⋙ StructuredArrow.proj R (Translation.forgetPoint k H) ⋙ Translation.forgetPoint k H where
  app t := t.hom
  naturality _ _ f := (Category.id_comp _).trans (StructuredArrow.w f).symm

omit [Quasicategory C] [Quasicategory C'] in
/-- The universal pair, seen in the slice over the trivial torsor over the ground ring. -/
theorem snd_pullbackSymmetry_torsorPairs (R : TrivialTorsors k H) :
    (pullback.snd (sliceEnd (torsorImage η R)) (sliceEnd (torsorVertex H η))).app _
        ((pullbackSymmetry (sliceEnd (torsorVertex H η)) (sliceEnd (torsorImage η R))).hom.app _
          ((torsorPairs η R).app (op ⦋0⦌) (universalArrow R))) =
      (originSlice η.left).app (op ⦋0⦌) (nerveEquiv.symm (Translation.universalObj k H R)) := by
  let v := torsorVertex H η
  let r := torsorImage η R
  let q := (torsorPairs η R).app (op ⦋0⦌) (universalArrow R)
  have hfst : torsorPairs η R ≫ pullback.fst _ _ =
      nerveMap (StructuredArrow.proj R (Translation.forgetPoint k H)) ≫ originSlice η.left := by
    have e := congrArg (· ≫ pullback.fst _ _) (torsorPairs_pairsToArrows η R)
    simp only [pairsToArrows, torsorArrows, Category.assoc, pullback.lift_fst] at e
    refine e.trans ?_
    rfl
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullbackSymmetry_hom_comp_snd (sliceEnd v) (sliceEnd r)) _) q).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hfst _) (universalArrow R)).trans ?_
  exact congrArg ((originSlice η.left).app _) (ComposableArrows.ext₀ rfl)

omit [Quasicategory C] [Quasicategory C'] in
/-- The universal pair, seen in the slice over the trivial torsor, is the universal map. -/
theorem sliceEdge_fst_pullbackSymmetry_torsorPairs (R : TrivialTorsors k H) :
    (sliceEdge ((pullback.fst (sliceEnd (torsorImage η R)) (sliceEnd (torsorVertex H η))).app _
        ((pullbackSymmetry (sliceEnd (torsorVertex H η)) (sliceEnd (torsorImage η R))).hom.app _
          ((torsorPairs η R).app (op ⦋0⦌) (universalArrow R))))).edge =
      (universalUnitEdge η.left R).edge := by
  let v := torsorVertex H η
  let r := torsorImage η R
  let q := (torsorPairs η R).app (op ⦋0⦌) (universalArrow R)
  let q' := (pullbackSymmetry (sliceEnd v) (sliceEnd r)).hom.app _ q
  have hsnd : torsorPairs η R ≫ pullback.snd _ _ =
      sliceOfNatTrans (StructuredArrow.proj R (Translation.forgetPoint k H) ⋙
        Translation.forgetPoint k H) η.left (structuredArrowHom R) := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    have e := congrArg (· ≫ pullback.snd _ _) (torsorPairs_pairsToArrows η R)
    simp only [pairsToArrows, torsorArrows, Category.assoc, pullback.lift_snd] at e
    refine (Category.assoc _ _ _).trans (e.trans (toHomotopy_injective ?_))
    rw [toHomotopy_comp, torsorArrow, toHomotopy_toArrows, toHomotopy_toArrows]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.left)
      (whiskerRight_nerveMap_comp_nerveHomotopy (structuredToComma R)
        (Comma.natTrans (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H)))).trans rfl)
  have hσ₁ : (pullback.fst (sliceEnd r) (sliceEnd v)).app _ q' =
      (pullback.snd (sliceEnd v) (sliceEnd r)).app _ q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullbackSymmetry_hom_comp_fst (sliceEnd v) (sliceEnd r)) (op ⦋0⦌)) q
  refine (congrArg (fun z => (sliceEdge z).edge) (hσ₁.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd _) (universalArrow R)))).trans ?_
  exact mappingFibration.sliceEdge_sliceOfNatTrans_app _ _ _ _

omit [Quasicategory C] [Quasicategory C'] in
/-- **Universal loops give initial universal pairs.** -/
theorem isInitialOver_torsorArrows_of_hasUniversalLoops [Quasicategory S.left]
    (h : HasUniversalLoops (C := S.left) η.left) (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  rw [isInitialOver_torsorArrows_iff]
  let v := torsorVertex H η
  let r := torsorImage η R
  have hv : Quasicategory (LeftLocalization.slice v) := by
    have := (leftFibrations_sliceEnd v).innerFibration
    exact quasicategory_of_innerFibration (sliceEnd v)
  let q := (torsorPairs η R).app (op ⦋0⦌) (universalArrow R)
  let σ := pullbackSymmetry (sliceEnd v) (sliceEnd r)
  rw [← isStronglyInitial_app_iff_of_isIso σ.hom]
  let q' := σ.hom.app _ q
  have hσ₂ := snd_pullbackSymmetry_torsorPairs η R
  have hb := sliceEdge_fst_pullbackSymmetry_torsorPairs η R
  obtain ⟨i, hi₁, hi⟩ := exists_sliceEdge_eq (SSet.Edge.id r)
  have hinit := isStronglyInitial_of_sliceEdge_eq_id hi
  obtain ⟨f⟩ := IsStronglyInitial.nonempty_edge hinit
    ((pullback.fst (sliceEnd r) (sliceEnd v)).app _ q')
  have hend : (sliceEnd r).app _ ((pullback.fst (sliceEnd r) (sliceEnd v)).app _ q') =
      (sliceEnd v).app _ ((pullback.snd (sliceEnd r) (sliceEnd v)).app _ q') :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := sliceEnd r) (g := sliceEnd v)) (op ⦋0⦌)) q'
  refine isStronglyInitial_pullback_of_edge (leftFibrations_sliceEnd r) hinit q' f
    ((f.map (sliceEnd r)).ofEq rfl hend) rfl ?_
  -- its class is that of the universal map
  have hu : IsUniversalArrow (sliceEnd v) (d := (pullback.snd (sliceEnd r) (sliceEnd v)).app _ q')
      ((sliceEdge ((pullback.fst (sliceEnd r) (sliceEnd v)).app _ q')).ofEq rfl hend) :=
    IsUniversalArrow.of_edge_eq (h R) hσ₂ hb
  obtain ⟨s₁⟩ := nonempty_compStruct_upper f
  obtain ⟨s₂⟩ := nonempty_compStruct_lower f
  have key : ∀ {x t : S.left _⦋0⦌} (α : SSet.Edge r x) (β : SSet.Edge x t)
      (δ γ : SSet.Edge r t), x = r → α.edge = (SSet.Edge.id r).edge →
      SSet.Edge.CompStruct α β δ → SSet.Edge.CompStruct (SSet.Edge.id r) γ δ →
      ∀ {d : (LeftLocalization.slice v) _⦋0⦌} (hd : t = (sliceEnd v).app _ d),
        IsUniversalArrow (sliceEnd v) (γ.ofEq rfl hd) →
        IsUniversalArrow (sliceEnd v) (β.ofEq rfl hd) := by
    intro x t α β δ γ hx hα s s' d hd hγ
    subst hd hx
    obtain rfl : α = SSet.Edge.id r := SSet.Edge.ext hα
    refine IsUniversalArrow.congr_homMk hγ ?_
    have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
    have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s'⟩
    have hid : ∀ {t : S.left _⦋0⦌} (β : SSet.Edge r t),
        Truncated.HomotopyCategory.homMk (SSet.Edge.id r).toTruncated ≫
          Truncated.HomotopyCategory.homMk β.toTruncated =
            Truncated.HomotopyCategory.homMk β.toTruncated := fun β =>
      (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj S.left) r)).trans (Category.id_comp _)
    exact ((hid γ).symm.trans e₂).trans (e₁.symm.trans (hid β))
  exact key _ _ _ _ hi₁ hi s₁ s₂ hend hu

end SatakeTheory.RankOne.DerivedGeometry

end
