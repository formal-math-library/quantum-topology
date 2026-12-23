import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.OpenSubfunctor.Pairs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.SourcePairs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Sieves.Proofs.RelativeStacks

/-!
# Universal maps restrict to open subfunctors

Let the points of a functor `X` map universally to a derived stack `F`, let `L` be a subfunctor
into which every point has a universal map, étale on algebras, and let `P` be a derived stack of
points of `F` that contains the images of `L` and through whose universal map all arrows from the
image of a point into it factor on rings.  Then the points of `L` map universally to `P`.

## Main definitions and results

* `DerivedGeometry.OpenSubfunctor.restrictMap`: the restricted map.
* `DerivedGeometry.OpenSubfunctor.isUniversalMapTo_restrictMap`: it is universal.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
  SatakeTheory.RankOne.InfinityCat.LeftLocalization SSet.ArrowRetraction
open InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne

/-- The edge of an arrow out of a point that is a value of a family of arrows. -/
theorem InfinityCat.LeftLocalization.sliceEdge_edge_of_toArrows {M X : SSet.{u}}
    (G : M ⊗ Δ[1] ⟶ X) {x : X _⦋0⦌} (d : M _⦋0⦌) (w : (LeftLocalization.slice x) _⦋0⦌)
    (hw : (pullback.snd (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (arrowSource X)).app _ w =
      (toArrows G).app _ d) :
    (LeftLocalization.sliceEdge w).edge = G.app (op ⦋1⦌) (M.σ 0 d,
      InfinityCat.LeftLocalization.arrow) := by
  let p := pullback.snd (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (arrowSource X)
  have h : p.app _ ((LeftLocalization.slice x).σ 0 w) = (toArrows G).app _ (M.σ 0 d) :=
    (σ_naturality_apply p 0 w).trans ((congrArg _ hw).trans
      (σ_naturality_apply (toArrows G) 0 d).symm)
  have e : (Δ[1] ◁ toArrows G) ≫ (ihom.ev (Δ[1] : SSet.{u})).app X = (β_ _ _).hom ≫ G := by
    rw [← MonoidalClosed.uncurry_eq, toArrows, MonoidalClosed.uncurry_curry]
  change (sliceEval x).app _ (cyl InfinityCat.LeftLocalization.arrow
    ((LeftLocalization.slice x).σ 0 w)) = _
  rw [sliceEval, MonoidalClosed.uncurry_eq]
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
    ((InfinityCat.LeftLocalization.arrow, M.σ 0 d) : (Δ[1] ⊗ M : SSet.{u}) _⦋1⦌)).trans rfl)
  exact congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌)
    ((InfinityCat.LeftLocalization.arrow, z) : (Δ[1] ⊗ (ihom (Δ[1] : SSet.{u})).obj X : SSet.{u})
      _⦋1⦌)) h

/-- Triples as arrows into the values of their end. -/
abbrev SSet.ArrowRetraction.triplesToPairs {T S Z : SSet.{u}} (q : T ⟶ S) (z : Z ⟶ S) :
    arrowTriples q z ⟶ pullback z (InfinityCat.arrowTarget S) :=
  pullback.lift (tripleEnd q z) (tripleArrow q z) (tripleArrow_comp q z).symm

/-- Triples are the arrows into the values of their end, pulled back along their point. -/
theorem SSet.ArrowRetraction.isPullback_triplesToPairs {T S Z : SSet.{u}} (q : T ⟶ S) (z : Z ⟶ S) :
    IsPullback (triplesToPairs q z) (triplePoint q z)
      (pullback.snd z (InfinityCat.arrowTarget S) ≫
        InfinityCat.arrowSource S) q := by
  have sq : IsPullback (triplesToPairs q z) (pullback.fst _ _)
      (pullback.snd z (InfinityCat.arrowTarget S))
      (pullback.snd q (source S)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback z (InfinityCat.arrowTarget S))
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback (pullback.snd q (source S) ≫ target S) z).flip
  exact sq.paste_vert (IsPullback.of_hasPullback q (source S)).flip

/-- A universal map followed by an isomorphism is universal. -/
theorem SSet.IsUniversalMapTo.comp_isIso {B : SSet.{u}} [Quasicategory B]
    {P : ObjectProperty (Over B)} {T U U' : Over B} {η : T ⟶ U} (hη : IsUniversalMapTo P η)
    (φ : U ⟶ U') [IsIso φ] (hU : leftFibrations U'.hom) (hP : P U') :
    IsUniversalMapTo P (η ≫ φ) :=
  ⟨hU, hP, fun V hV hPV => (hη.2.2 V hV hPV).comp (isLocalAlong_of_isIso hV φ)⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry.OpenSubfunctor

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.OpenSubfunctor

variable {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} {L : Subfunctor X}
  {F : Over (animatedAlgebras k)} (η : (ClassicalPrestack.ofFunctor X).animatedPoints ⟶ F)
  {P : Set (F.left _⦋0⦌)}
  (hP : ∀ s : L.toFunctor.Elements,
    η.left.app (op ⦋0⦌) (nerveEquiv.symm ((points L).obj s)) ∈ P)

include hP in
/-- The images of the subfunctor lie in the set. -/
theorem app_mem (s : (nerve L.toFunctor.Elements : SSet.{u + 1}) _⦋0⦌) :
    (nerveMap (points L) ≫ η.left).app _ s ∈ P := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
  change η.left.app (op ⦋0⦌) ((nerveMap (points L)).app (op ⦋0⦌) (nerveEquiv.symm s)) ∈ _
  rw [show (nerveMap (points L)).app (op ⦋0⦌) (nerveEquiv.symm s) =
    nerveEquiv.symm ((points L).obj s) from ComposableArrows.ext₀ rfl]
  exact hP s

/-- The restricted map. -/
def restrictMap : (ClassicalPrestack.ofFunctor L.toFunctor).animatedPoints ⟶
    Over.mk ((InfinityCat.fullSubcomplex F.left P).ι ≫ F.hom) :=
  Over.homMk (SSet.Subcomplex.lift (nerveMap (points L) ≫ η.left)
      (InfinityCat.range_le_fullSubcomplex _ (app_mem η hP))) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.hom) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans rfl))))

/-- The restricted map into the points, on the nerve. -/
theorem restrictMap_ι :
    (restrictMap η hP).left ≫ (InfinityCat.fullSubcomplex F.left P).ι =
      nerveMap (points L) ≫ η.left :=
  Subcomplex.lift_ι (nerveMap (points L) ≫ η.left)
    (InfinityCat.range_le_fullSubcomplex _ (app_mem η hP))

variable (L) in
/-- The arrows of the maps of points into the subfunctor. -/
abbrev pairsHomotopy : nerve (Pairs L) ⊗ Δ[1] ⟶ F.left :=
  InfinityCat.nerveHomotopy (Comma.natTrans (𝟭 X.Elements) (points L)) ≫ η.left

/-- The arrows start at the image of the first point. -/
theorem toArrows_pairsHomotopy_source :
    toArrows (pairsHomotopy L η) ≫ source F.left =
      nerveMap (Comma.fst (𝟭 X.Elements) (points L)) ≫ η.left := by
  rw [comp_source, toHomotopy_toArrows]
  exact (ι₀_nerveHomotopy_assoc _ _).trans rfl

/-- The arrows end at the image of the second point. -/
theorem toArrows_pairsHomotopy_target :
    toArrows (pairsHomotopy L η) ≫ target F.left =
      (nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ (restrictMap η hP).left) ≫
        (InfinityCat.fullSubcomplex F.left P).ι := by
  rw [comp_target, toHomotopy_toArrows]
  refine (ι₁_nerveHomotopy_assoc _ _).trans ?_
  exact (congrArg (nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ ·)
    (restrictMap_ι η hP).symm).trans (Category.assoc _ _ _).symm

/-- The maps of points into the subfunctor, as triples. -/
def pairTriples : nerve (Pairs L) ⟶
    arrowTriples (η.left ≫ (𝟙 F : F ⟶ F).left) (InfinityCat.fullSubcomplex F.left P).ι :=
  triplesLift _ _ (nerveMap (Comma.fst (𝟭 X.Elements) (points L))) (toArrows (pairsHomotopy L η))
    (nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ (restrictMap η hP).left)
    ((congrArg (nerveMap (Comma.fst (𝟭 X.Elements) (points L)) ≫ ·)
      (Category.comp_id η.left)).trans (toArrows_pairsHomotopy_source η).symm)
    (toArrows_pairsHomotopy_target η hP)

/-- The point of such a triple. -/
theorem pairTriples_point :
    pairTriples η hP ≫ triplePoint _ _ = nerveMap (Comma.fst (𝟭 X.Elements) (points L)) :=
  triplesLift_point _ _ _ _ _ _ _

/-- The arrow of such a triple. -/
theorem pairTriples_arrow :
    pairTriples η hP ≫ tripleArrow _ _ = toArrows (pairsHomotopy L η) :=
  triplesLift_arrow _ _ _ _ _ _ _

/-- The end of such a triple. -/
theorem pairTriples_end :
    pairTriples η hP ≫ tripleEnd _ _ =
      nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ (restrictMap η hP).left :=
  triplesLift_end _ _ _ _ _ _ _

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (e : ∀ t : X.Elements,
    pointRing (animatedAlgebras.piZero k) F.hom (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)
  (he : ∀ {t t' : X.Elements} (f : t ⟶ t'),
    pointMap (animatedAlgebras.piZero k) F.hom ((nerve.edgeMk f).map η.left) ≫ (e t').hom =
      (e t).hom ≫ f.1)
  (hL : HasEtaleLocalisations L)
  (hfac : ∀ (t : X.Elements) (z : F.left _⦋0⦌)
    (h : SSet.Edge (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) z), z ∈ P →
      ∃ g, localisationMap hL t ≫ g = (e t).inv ≫ pointMap (animatedAlgebras.piZero k) F.hom h)

include hT he hfac in
/-- The triples of universal maps are initial over their points. -/
theorem isInitialOver_pairTriples_localise (hF : leftFibrations F.hom) (t : X.Elements) :
    IsInitialOver (triplePoint (η.left ≫ (𝟙 F : F ⟶ F).left)
        (InfinityCat.fullSubcomplex F.left P).ι)
      ((pairTriples η hP).app (op ⦋0⦌) (nerveEquiv.symm ((localise hL).obj t))) := by
  have := animatedAlgebras.quasicategory k
  let z := (InfinityCat.fullSubcomplex F.left P).ι
  refine isInitialOver_of_isPullback (SSet.ArrowRetraction.isPullback_triplesToPairs (η.left ≫
    (𝟙 F : F ⟶ F).left) z) ?_
  let x := η.left.app (op ⦋0⦌) (nerveEquiv.symm t)
  let δ : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Pairs L) :=
    SSet.const (nerveEquiv.symm ((localise hL).obj t))
  have hsrc : SSet.const x =
      (δ ≫ toArrows (pairsHomotopy L η)) ≫ InfinityCat.arrowSource F.left := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (δ ≫ ·) (toArrows_pairsHomotopy_source η))).symm
    refine ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)).symm
    exact congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let l : (Δ[0] : SSet.{u + 1}) ⟶ LeftLocalization.slice x :=
    pullback.lift (𝟙 _) (δ ≫ toArrows (pairsHomotopy L η)) ((Category.id_comp _).trans hsrc)
  let w₀ : (Δ[0] : SSet.{u + 1}) ⟶ pullback z (sliceEnd x) :=
    pullback.lift (δ ≫ nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ (restrictMap η hP).left) l
      (((Category.assoc _ _ _).trans ((congrArg (δ ≫ ·)
        (toArrows_pairsHomotopy_target η hP).symm).trans (Category.assoc _ _ _).symm)).trans
          (pullback.lift_snd_assoc _ _ _ _).symm)
  have hpairs : w₀ ≫ slicePairsTo z x =
      δ ≫ pairTriples η hP ≫ SSet.ArrowRetraction.triplesToPairs _ z := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, Category.assoc,
        pullback.lift_fst, pairTriples_end]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.assoc, Category.assoc, pullback.lift_snd, pairTriples_arrow]
  have hv : (slicePairsTo z x).app _ (SSet.yonedaEquiv w₀) =
      (SSet.ArrowRetraction.triplesToPairs _ z).app _ ((pairTriples η hP).app (op ⦋0⦌)
        (nerveEquiv.symm ((localise hL).obj t))) := by
    refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (hpairs.trans (SSet.const_comp _ _)))).trans ((SSet.yonedaEquiv_const _).trans ?_)
    rfl
  rw [← hv]
  have hw : (pullback.snd z (sliceEnd x)).app _ (SSet.yonedaEquiv w₀) = SSet.yonedaEquiv l := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hedge : (LeftLocalization.sliceEdge (SSet.yonedaEquiv l)).edge =
      ((nerve.edgeMk (localisePair hL t).hom).map η.left).edge := by
    refine (sliceEdge_edge_of_toArrows (pairsHomotopy L η)
      (nerveEquiv.symm ((localise hL).obj t)) _ ?_).trans ?_
    · exact ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((pullback.lift_snd _ _ _).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
    · exact congrArg (η.left.app (op ⦋1⦌))
        ((component_eq_app_σ (InfinityCat.nerveHomotopy (Comma.natTrans (𝟭 X.Elements) (points L)))
          (nerveEquiv.symm ((localise hL).obj t))).symm.trans
            (component_nerveHomotopy (Comma.natTrans (𝟭 X.Elements) (points L))
              ((localise hL).obj t)))
  let d₀ := (nerve.edgeMk (localisePair hL t).hom).map η.left
  have hd₀ : F.hom.app (op ⦋1⦌) d₀.edge = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (localisationMap hL t)) :=
    (congrArg (fun g : (ClassicalPrestack.ofFunctor X).animatedPoints.left ⟶ animatedAlgebras k =>
      g.app (op ⦋1⦌) (nerve.edgeMk (localisePair hL t).hom).edge) (Over.w η)).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  have hco : IsCoCartesianEdge (animatedAlgebras.piZero k) (F.hom.app (op ⦋1⦌) d₀.edge) :=
    animatedAlgebras.isCoCartesianEdge_of_isEtale hT (e := d₀.map F.hom)
      ((congrArg animatedAlgebras.IsEtale hd₀).mpr
        (isEtale_ofAlgebra _ (etale_localisationMap hL t)))
  have hmap : pointMap (animatedAlgebras.piZero k) F.hom d₀ ≫
      (e ((points L).obj (localisation hL t))).hom = (e t).hom ≫ localisationMap hL t :=
    he (localisePair hL t).hom
  have hepi : Epi (pointMap (animatedAlgebras.piZero k) F.hom d₀) := by
    have : Epi (localisationMap hL t) := ⟨fun _ _ w => localisationMap_ext hL w⟩
    rw [(Iso.eq_comp_inv _).2 hmap]
    have hi : ∀ {A B : CommAlgCat.{u} k} (i : A ≅ B), Epi i.hom := fun i => inferInstance
    exact epi_comp' (epi_comp' (hi (e t)) this) (hi (e _).symm)
  have main : ∀ (y : F.left _⦋0⦌) (d : SSet.Edge x y), d.edge = d₀.edge →
      IsCoCartesianEdge (animatedAlgebras.piZero k) (F.hom.app _ d.edge) ∧
        Epi (pointMap (animatedAlgebras.piZero k) F.hom d) ∧
          ∀ (y' : F.left _⦋0⦌) (h : SSet.Edge x y'), y' ∈ P →
            ∃ g, pointMap (animatedAlgebras.piZero k) F.hom d ≫ g =
              pointMap (animatedAlgebras.piZero k) F.hom h := fun y d hd => by
    obtain rfl : y = _ := d.tgt_eq.symm.trans ((congrArg _ hd).trans d₀.tgt_eq)
    obtain rfl := SSet.Edge.ext hd
    refine ⟨hco, hepi, fun y' h hy' => ?_⟩
    obtain ⟨g, hg⟩ := hfac t y' h hy'
    exact ⟨(e _).hom ≫ g, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hmap).trans
      ((Category.assoc _ _ _).trans ((congrArg ((e t).hom ≫ ·) hg).trans
        (Iso.hom_inv_id_assoc _ _))))⟩
  obtain ⟨h₁, h₂, h₃⟩ := main _
    (LeftLocalization.sliceEdge ((pullback.snd z (sliceEnd x)).app _ (SSet.yonedaEquiv w₀)))
    ((congrArg (fun w => (LeftLocalization.sliceEdge w).edge) hw).trans hedge)
  exact isInitialOver_slicePairsTo_of_factor hF P x (SSet.yonedaEquiv w₀) h₁ h₂ h₃

omit [Algebra ℚ k] in
/-- The constant pairs give the constant triples of the restricted map. -/
theorem constantPair_pairTriples :
    nerveMap (constantPair L) ≫ pairTriples η hP ≫
        arrowTriplesMap η.left rfl (InfinityCat.fullSubcomplex F.left P).ι =
      pullback.lift (f := (𝟙 F : F ⟶ F).left) (nerveMap (points L) ≫ η.left)
          (restrictMap η hP).left ((Category.comp_id _).trans (restrictMap_ι η hP).symm) ≫
        constTriple (𝟙 F : F ⟶ F).left _ := by
  apply triples_ext
  · simp only [Category.assoc]
    rw [arrowTriplesMap_point, ← Category.assoc (pairTriples η hP), pairTriples_point]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·)
      (show constTriple (𝟙 F : F ⟶ F).left _ ≫ triplePoint _ _ = pullback.fst _ _ by
        rw [constTriple, pullback.lift_fst_assoc, pullback.lift_fst])).symm
    exact Eq.trans rfl (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc]
    rw [arrowTriplesMap_arrow, pairTriples_arrow]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·)
      (show constTriple (𝟙 F : F ⟶ F).left _ ≫ tripleArrow _ _ =
          (pullback.fst _ _ ≫ (𝟙 F : F ⟶ F).left) ≫ ArrowRetraction.constArrow F.left by
        rw [constTriple, pullback.lift_fst_assoc, pullback.lift_snd, Category.assoc])).symm
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, ← Category.assoc, toHomotopy_comp_constArrow]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left)
      (whiskerRight_nerveMap_comp_nerveHomotopy (constantPair L)
        (Comma.natTrans (𝟭 X.Elements) (points L))))).trans ?_
    have he' : Functor.whiskerLeft (constantPair L)
        (Comma.natTrans (𝟭 X.Elements) (points L)) = eqToHom (rfl : points L = points L) := by
      ext s : 2
      rfl
    refine (congrArg (InfinityCat.nerveHomotopy · ≫ η.left) he').trans ?_
    refine (congrArg (· ≫ η.left) (nerveHomotopy_eqToHom_left _)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    refine (Category.comp_id _).symm.trans ?_
    exact (congrArg (· ≫ (𝟙 F : F ⟶ F).left) (pullback.lift_fst _ _ _).symm).trans
      (Category.assoc _ _ _)
  · simp only [Category.assoc]
    rw [arrowTriplesMap_end, pairTriples_end]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·)
      (show constTriple (𝟙 F : F ⟶ F).left _ ≫ tripleEnd _ _ = pullback.snd _ _ by
        rw [constTriple, pullback.lift_snd])).symm
    exact Eq.trans rfl (pullback.lift_snd _ _ _).symm

include hT he hfac in
/-- **The restricted map is universal.** -/
theorem isUniversalMapTo_restrictMap (hη : IsUniversalMapTo IsDerivedStack η)
    (hPmem : ∀ ⦃x y : F.left _⦋0⦌⦄, SSet.Edge x y → x ∈ P → y ∈ P)
    (hPd : IsDerivedStack (Over.mk ((InfinityCat.fullSubcomplex F.left P).ι ≫ F.hom))) :
    IsUniversalMapTo IsDerivedStack (restrictMap η hP) := by
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory F.left := quasicategory_of_innerFibration F.hom
  let z := (InfinityCat.fullSubcomplex F.left P).ι
  have hz : leftFibrations z :=
    InfinityCat.leftFibrations_fullSubcomplex_ι _ fun {_ _} d h => hPmem d h
  have hid : leftFibrations ((𝟙 F : F ⟶ F).left) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  let Q : Over F.left := Over.mk z
  let E := (ClassicalPrestack.ofFunctor L.toFunctor).animatedPoints
  let D : Over (animatedAlgebras k) :=
    Over.mk (nerveMap (Comma.snd (𝟭 X.Elements) (points L) ⋙
      CategoryOfElements.π L.toFunctor) ≫ animatedAlgebras.ofAlgebraFunctor k)
  let κ : D ⟶ Over.mk (arrowTriples.hom (η.left ≫ (𝟙 F : F ⟶ F).left) Q.hom ≫ F.hom) :=
    Over.homMk (pairTriples η hP) (by
      refine ((congrArg (pairTriples η hP ≫ ·) (Category.assoc _ _ _)).trans
        (triplesLift_end_assoc _ _ _ _ _ _ _ _)).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg
        (nerveMap (Comma.snd (𝟭 X.Elements) (points L)) ≫ ·)
        (Over.w (restrictMap η hP)))).trans rfl)
  let u : nerve X.Elements ⟶ D.left := nerveMap (localise hL)
  have hu : (u ≫ κ.left) ≫ triplePoint _ Q.hom = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) (pairTriples_point η hP))).trans
      ((congrArg nerveMap (localise_fst hL)).trans rfl)
  have hinit : ∀ v, IsInitialOver (triplePoint _ Q.hom) ((u ≫ κ.left).app _ v) := fun v => by
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective v
    refine (congrArg (IsInitialOver _) ?_).mpr
      (isInitialOver_pairTriples_localise η hP hT e he hL hfac hη.1 t)
    exact congrArg ((pairTriples η hP).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let c : E ⟶ D := Over.homMk (nerveMap (constantPair L)) rfl
  let e₀ : E ⟶ Over.mk (pullback.snd (𝟙 F : F ⟶ F).left z ≫ z ≫ F.hom) :=
    Over.homMk (pullback.lift (f := (𝟙 F : F ⟶ F).left) (nerveMap (points L) ≫ η.left)
      (restrictMap η hP).left ((Category.comp_id _).trans (restrictMap_ι η hP).symm))
      ((pullback.lift_snd_assoc _ _ _ _).trans (Over.w (restrictMap η hP)))
  have hM := fun (V : Over (animatedAlgebras k)) (hV : IsDerivedStack V) =>
    isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV (Q := Q) hz
  have hcl : ∀ V : Over (animatedAlgebras k), leftFibrations V.hom → IsLocalAlong c V := by
    intro V hV
    let ρ : D ⟶ E := Over.homMk (nerveMap (Comma.snd (𝟭 X.Elements) (points L))) rfl
    have hρ : IsLocalAlong ρ V :=
      isLocalAlong_nerveMap_of_adjunction (constantAdjunction L) E.hom hV
    refine IsLocalAlong.of_comp_right hρ ?_
    have hcr : c ≫ ρ = 𝟙 E := Over.OverMorphism.ext rfl
    rw [hcr]
    exact isLocalAlong_of_isIso hV _
  have huniv : IsUniversalMapTo IsDerivedStack e₀ :=
    isUniversalMapTo_pullback_of_triples (η := η) (Q := Q) (𝟙 F) hid hη.1 hz
      (hη.2.2 F hη.1 hη.2.1) (fun V _ hV => hη.2.2 _ (hM V hV).1 (hM V hV)) κ u hu hinit
      (fun V hV => isLocalAlong_nerveMap_of_adjunction (localiseAdjunction hL) D.hom hV) c hcl
      (isDerivedStack_pullback (𝟙 F) hid hη.2.1 hη.2.1 z hz hPd)
      e₀ (constantPair_pairTriples η hP)
  let Φ : Over.mk (pullback.snd (𝟙 F : F ⟶ F).left z ≫ z ≫ F.hom) ⟶ Over.mk (z ≫ F.hom) :=
    Over.homMk (pullback.snd _ _) rfl
  have hΦ : IsIso ((Over.forget (animatedAlgebras k)).map Φ) :=
    (inferInstance : IsIso (pullback.snd (𝟙 F.left) z))
  have : IsIso Φ := isIso_of_reflects_iso Φ (Over.forget _)
  have hloc : restrictMap η hP = e₀ ≫ Φ :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _).symm
  rw [hloc]
  exact huniv.comp_isIso Φ hPd.1 hPd

end SatakeTheory.RankOne.DerivedGeometry.OpenSubfunctor
