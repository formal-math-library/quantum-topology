import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.ClassicalReading
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeArtin
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.OpenSubfunctor.Proofs.Universal

/-!
# The stack of a separated quasi-compact scheme is a perfect Artin stack

Let the points of a separated quasi-compact scheme `X` map universally to a derived stack `W`, by
an equivalence on ordinary algebras.  The points of `W` over an affine open `U` of `X` form the
stack of the points in `U`, which is affine, so finitely many of them cover `W` by affines.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main results

* `DerivedGeometry.Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints`.
* `DerivedGeometry.Prestack.hasAffineDiagonal_of_schemeOnClassicalPoints`.
* `DerivedGeometry.Prestack.isPerfectArtinStack_of_schemeOnClassicalPoints`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W : Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  {η : (schemeOrdinaryPoints k).obj X ⟶ W.obj}
  (hη : IsUniversalMapTo IsDerivedStack η)
  (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))

include hη in
/-- **The points over an affine open are an affine subprestack.** -/
theorem isAffineSubprestack_pointLocus
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) W.proj x)) ⟶ X}
    (c : ∀ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      pointRing (animatedAlgebras.piZero k) W.proj
        (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)
    (hs : ∀ x y (d : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) W.proj d).op ≫ s x = s y)
    (hc : ∀ {t t' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (f : t ⟶ t'),
      pointMap (animatedAlgebras.piZero k) W.proj ((nerve.edgeMk f).map η.left) ≫ (c t').hom =
        (c t).hom ≫ f.1)
    (hst : ∀ t, s (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) =
      (algSpec _).map (c t).inv.op ≫ t.2)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsAffineSubprestack (pointLocus s (U : Set X.left)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  let L := Scheme.pointsIn X U
  let π := animatedAlgebras.piZero k
  let P := pointLocus s (U : Set X.left)
  have hP : ∀ a : L.toFunctor.Elements,
      η.left.app (op ⦋0⦌) (nerveEquiv.symm ((OpenSubfunctor.points L).obj a)) ∈ P := by
    intro a
    change Set.range (s _).left ⊆ (U : Set X.left)
    refine (congrArg (fun m => Set.range (CommaMorphism.left m) ⊆ (U : Set X.left))
      (hst ((OpenSubfunctor.points L).obj a))).mpr ?_
    exact L.map (c ((OpenSubfunctor.points L).obj a)).inv a.2.2
  have hL := Scheme.hasEtaleLocalisations_pointsIn X U hU
  have hfac : ∀ (t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
      (z : W.points _⦋0⦌) (h : SSet.Edge (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) z), z ∈ P →
      ∃ g, OpenSubfunctor.localisationMap hL t ≫ g =
        (c t).inv ≫ pointMap π W.proj h := by
    intro t z h hz
    refine (OpenSubfunctor.existsUnique_factor hL _ ?_).exists
    change Set.range ((algSpec (CommRingCat.of k)).map
      ((c t).inv ≫ pointMap π W.proj h).op ≫ t.2).left ⊆ (U : Set X.left)
    refine (congrArg (fun m : (algSpec (CommRingCat.of k)).obj (op (pointRing π W.proj z)) ⟶ X =>
      Set.range m.left ⊆ (U : Set X.left)) ?_).mpr hz
    refine ((congrArg (· ≫ t.2) ((congrArg ((algSpec (CommRingCat.of k)).map) op_comp).trans
      (Functor.map_comp _ _ _))).trans (Category.assoc _ _ _)).trans ?_
    exact (congrArg ((algSpec (CommRingCat.of k)).map (pointMap π W.proj h).op ≫ ·)
      (hst t).symm).trans (hs _ _ h)
  have huniv := OpenSubfunctor.isUniversalMapTo_restrictMap η hP hT c hc hL hfac hη
    (fun x y e hx => pointLocus_edge hs e hx) (isDerivedStack_pointLocus hη.2.1 hs _)
  obtain ⟨o, ⟨ho⟩⟩ := Scheme.exists_isInitial_pointsIn X U hU
  let N := ClassicalPrestack.ofFunctor L.toFunctor
  have hB := isDerivedStack_spec hT ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (N.p.obj o)))
  obtain ⟨ηB, hηB, hu⟩ := N.exists_isUniversalMapTo_spec ho IsDerivedStack hB
  obtain ⟨e, he, -⟩ := hu.exists_isEquivalenceOver huniv
  let V := Over.mk ((InfinityCat.fullSubcomplex W.points P).ι ≫ W.proj)
  have : InnerFibration V.hom := huniv.1.innerFibration
  have : Quasicategory V.left := quasicategory_of_innerFibration V.hom
  let Sp := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (N.p.obj o)))).obj
  have : InnerFibration Sp.hom := hu.1.innerFibration
  have : Quasicategory Sp.left := quasicategory_of_innerFibration Sp.hom
  exact ⟨_, he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _)⟩

include hη hcl in
/-- **The stack of a separated quasi-compact scheme is a quasi-compact derived scheme.** -/
theorem isQuasiCompactScheme_of_schemeOnClassicalPoints [CompactSpace X.left] :
    IsQuasiCompactScheme W := by
  obtain ⟨s, c, hs, hc, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.left.affineOpens => ((U : X.left.Opens) : Set X.left)) (fun U => U.1.isOpen)
    (fun q _ => TopologicalSpace.Opens.mem_iSup.1
      ((iSup_affineOpens_eq_top X.left).ge (TopologicalSpace.Opens.mem_top q)) |> Set.mem_iUnion.2)
  refine ⟨hη.2.1, T.card,
    fun i => pointLocus s (((T.equivFin.symm i).1.1 : X.left.Opens) : Set X.left),
    fun i => ⟨isZariskiOpen_pointLocus hs _,
      isAffineSubprestack_pointLocus hη c hs hc hst (T.equivFin.symm i).1.2⟩,
    fun x hx => ?_⟩
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) W.proj x) := ⟨hx.exists_pair_ne⟩
  let R := pointRing (animatedAlgebras.piZero k) W.proj x
  obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  have hbot : ∀ q : PrimeSpectrum R, q.asIdeal = ⊥ := fun q => by
    refine eq_bot_iff.2 fun a ha => by_contra fun ha0 => ?_
    obtain ⟨b, hb⟩ := hx.mul_inv_cancel (a := a) ha0
    exact q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (IsUnit.of_mul_eq_one b hb))
  have hone : ∀ q : PrimeSpectrum R, q = q₀ := fun q =>
    PrimeSpectrum.ext ((hbot q).trans (hbot q₀).symm)
  obtain ⟨U, hU, hqU⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ((s x).left q₀)))
  refine ⟨T.equivFin ⟨U, hU⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [Equiv.symm_apply_apply]
  exact Set.mem_of_eq_of_mem (congrArg (s x).left (hone q)) hqU

include hη hcl in
/-- **The stack of a separated quasi-compact scheme has affine diagonal.** -/
theorem hasAffineDiagonal_of_schemeOnClassicalPoints [CompactSpace X.left] :
    HasAffineDiagonal W.proj :=
  have ⟨_, he, _⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints η hcl
  hasAffineDiagonal_of_isSeparated (isQuasiCompactScheme_of_schemeOnClassicalPoints hη hcl) he

include hη hcl in
/-- **The stack of a separated quasi-compact scheme is a perfect Artin stack.** -/
theorem isPerfectArtinStack_of_schemeOnClassicalPoints [CompactSpace X.left] :
    IsPerfectArtinStack W :=
  isPerfectArtinStack_of_isQuasiCompactScheme
    (isQuasiCompactScheme_of_schemeOnClassicalPoints hη hcl)
    (hasAffineDiagonal_of_schemeOnClassicalPoints hη hcl)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
