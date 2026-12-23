import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdlePoints
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.OpenWindow.LabelledClass
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# Units on the chains over an open of the curve

A crystal on the chains of one step is the unit when it vanishes off the chains whose bundles agree
and is the structure sheaf at the trivial chains.  Over an affine open of the curve its maps are
determined on the trivial chains, which are the points of the open.  So it has only the scalars as
endomorphisms there, and these extend to the curve.

## Main definitions

* `SatakeTheory.LocalHecke.idleIn`: the chains over an open whose bundles agree.
* `SatakeTheory.LocalHecke.trivialIn`: the trivial chains over an open.

## Main results

* `SatakeTheory.LocalHecke.injective_hoPullback_trivialIn`: maps of crystals and trivial chains.
* `SatakeTheory.LocalHecke.exists_eq_sectionScalar_chainsIn`: endomorphisms of units over an open.
* `SatakeTheory.LocalHecke.bijective_hoPullback_chainsInι`: they extend to the curve.
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet
  LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack (sheafClass_eq_iff pullbackClass_sheafClass sheafClass_structureSheaf)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap restrictPoints restrictPointsι
  restrictPointsLift dmodPullback)
open LanglandsStatement.FactorisationOperation (identity colour)
open SatakeTheory.OpenWindow

noncomputable section

namespace SatakeTheory

section Scalars

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  [Algebra.Smooth k A]

omit [IsAlgClosed k] in
/-- The structure sheaf of a smooth affine scheme has no maps to its loops. -/
theorem hasContractibleMaps_of_isSuspension
    {a w : (Prestack.QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj a ≅ hoObj (Prestack.structureSheaf _)) (hw : InfinityCat.IsSuspension _ w a) :
    HasContractibleMaps a w :=
  hasContractibleMaps_of_pos i fun n hn => by
    have := (chartsVanish_iff_of_isSuspension (X := specOver (CommAlgCat.of k A)) hw (n + 1)).1
      (chartsVanish_of_iso_structureSheaf i (by omega))
    rwa [add_sub_cancel_right] at this

/-- **Endomorphisms of a crystal are scalars** if they are determined on a connected affine scheme
where it is the structure sheaf. -/
theorem exists_eq_sectionScalar_of_injective [ConnectedSpace (PrimeSpectrum A)]
    {S : ClassicalPrestack k}
    (T : (CrystalPoint.schemePrestack (specOver (CommAlgCat.of k A))).toBasedCategory ⥤ᵇ
      S.toBasedCategory) {M : HoCrystals S}
    (i : (hoPullback T).obj M ≅ hoObj (Prestack.structureSheaf _))
    (hT : Function.Injective ((hoPullback T).map : (M ⟶ M) → _)) (f : M ⟶ M) :
    ∃ c : k, f = sectionScalar M c := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap k A)
  have hA : smoothSeparatedFiniteType k (specOver (CommAlgCat.of k A)) :=
    ⟨HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  have : ConnectedSpace (specOver (CommAlgCat.of k A)).left := ‹ConnectedSpace (PrimeSpectrum A)›
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_iso ⟨_, hA⟩ i ((hoPullback T).map f)
  exact ⟨c, hT (hc.trans (map_underlyingPullback_sectionScalar _ M c).symm)⟩

end Scalars

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (U : X.left.Opens)

/-- The points of an open of the curve, as tuples of one label. -/
def tuplesIn : Subfunctor (colourTuples X (colour (identity (heckeColour.{u} 0)))) where
  obj _ := {x | ∀ i, ⊤ ≤ (x.1 i).left ⁻¹ᵁ U}
  map _ _ hx i := le_preimage_comp _ (hx i)

variable {U} in
/-- **A connected affine open of the curve** is the spectrum of a smooth algebra. -/
theorem exists_openAlgebra (hU : IsAffineOpen U) [Nonempty U] [IsAlgClosed k] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Smooth k A)
      (_ : ConnectedSpace (PrimeSpectrum A))
      (x : (tuplesIn U).toFunctor.obj (CommAlgCat.of k A)),
      ∀ {R : CommAlgCat.{u} k} (y : (tuplesIn U).toFunctor.obj R),
        ∃! s : CommAlgCat.of k A ⟶ R, (tuplesIn U).toFunctor.map s x = y := by
  have : IsAffine (openCurve U).left := hU
  obtain ⟨A, ⟨i⟩⟩ := UnitLocus.exists_iso_testScheme (openCurve U)
  have hi : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget _).map i.inv))
  have hsub : ∀ i j : (colour (identity (heckeColour.{u} 0))).Label, i = j := fun i j =>
    Subsingleton.elim (α := Fin 1) i j
  have : Smooth (openCurve U).hom := by
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
    exact inferInstanceAs (Smooth (U.ι ≫ X.hom))
  have : Smooth (testScheme A).hom := by
    rw [← Over.w i.inv]
    infer_instance
  have h : (algebraMap k A).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 this
  have : ConnectedSpace (PrimeSpectrum A) := by
    have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
    have : Nonempty (openCurve U).left := ‹Nonempty U›
    have : AlgebraicGeometry.IsIntegral (openCurve U).left := isIntegral_of_isOpenImmersion U.ι
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
    exact i.hom.left.surjective.connectedSpace i.hom.left.continuous
  let x₀ : testScheme A ⟶ X := i.inv ≫ openCurveι U
  refine ⟨A, inferInstance, inferInstance, RingHom.smooth_algebraMap.1 h, this,
    ⟨⟨fun _ => x₀, fun i j h => (h (hsub i j ▸ (colour _).cluster.refl i)).elim⟩,
      fun _ => le_preimage_openCurve i.inv⟩, fun {R} y => ?_⟩
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  refine ⟨(hf.preimage (liftOpen (y.2 0) ≫ i.hom)).unop, Subtype.ext (Subtype.ext (funext
    fun j => ?_)), fun s hs => ?_⟩
  · obtain rfl := hsub 0 j
    have e : testHom (hf.preimage (liftOpen (y.2 0) ≫ i.hom)).unop = liftOpen (y.2 0) ≫ i.hom :=
      hf.map_preimage _
    refine (congrArg (· ≫ x₀) e).trans (Eq.trans ?_ (liftOpen_comp (y.2 0)))
    simp [x₀]
  · have h₀ : testHom s ≫ x₀ = y.1.1 0 := congrArg (fun t => t.1.1 0) hs
    have h₁ : testHom s ≫ i.inv = liftOpen (y.2 0) := eq_of_comp_openCurveι
      ((Category.assoc _ _ _).trans (h₀.trans (liftOpen_comp (y.2 0)).symm))
    exact Quiver.Hom.op_inj (hf.map_injective (((Iso.comp_inv_eq i).1 h₁).trans
      (hf.map_preimage _).symm))

variable [IsAlgClosed k]

/-- The bundles of a chain over an open of the curve agree. -/
def agreesIn : ObjectProperty (chainsIn hL U).obj := fun a => a.obj ∈ agreeing hL Set.univ

/-- Pullbacks of chains whose bundles agree are of this kind. -/
theorem agreesIn_of_hom {a b : (chainsIn hL U).obj} (φ : a ⟶ b) (h : agreesIn hL U a) :
    agreesIn hL U b := mem_agreeing_of_hom hL φ.hom h

/-- The chains over an open of the curve whose bundles agree. -/
@[reducible] def idleIn : ClassicalPrestack k :=
  restrictPoints (chainsIn hL U) (agreesIn hL U) (agreesIn_of_hom hL U)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

/-- The trivial chains over an open. -/
def trivialIn : (ofFunctor (tuplesIn U).toFunctor).toBasedCategory ⥤ᵇ
    (idleIn hL U).toBasedCategory :=
  restrictPointsLift (restrictPointsLift (hP := liesIn_of_hom hL U)
    ((ofFunctorMap (tuplesIn U).ι).comp (trivialFibre hL hH (identity (heckeColour.{u} 0))))
      fun z i => z.2.2 i) fun z p _ => cutsExtend_trivialChain z.2.1.1 z.2.1.2 p.1 p.2

/-- The tuples of the chains over an open. -/
def tupleIn : (idleIn hL U).toBasedCategory ⥤ᵇ
    (ofFunctor (tuplesIn U).toFunctor).toBasedCategory where
  toFunctor :=
    { obj a := ⟨(idleIn hL U).p.obj a, ⟨((chainTuples hL _).obj a.obj.obj).2, fun _ =>
        a.obj.property _⟩⟩
      map φ := CategoryOfElements.homMk _ _ ((idleIn hL U).p.map φ)
        (Subtype.ext ((chainTuples hL _).map φ.hom.hom).2)
      map_id _ := CategoryOfElements.ext _ _ _ ((idleIn hL U).p.map_id _)
      map_comp _ _ := CategoryOfElements.ext _ _ _ ((idleIn hL U).p.map_comp _ _) }
  w := rfl

/-- The trivial chains over an open have the given tuples. -/
theorem trivialIn_comp_tupleIn : (trivialIn hL U hH).toFunctor ⋙ (tupleIn hL U).toFunctor =
    CategoryTheory.Functor.id _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => by rfl

/-- Every chain over an open whose bundles agree is trivial smooth locally. -/
theorem exists_hom_trivialIn (b : (idleIn hL U).obj) (p : PrimeSpectrum ((idleIn hL U).p.obj b)) :
    ∃ (y : (ofFunctor (tuplesIn U).toFunctor).obj) (m : b ⟶ (trivialIn hL U hH).obj y),
      ((idleIn hL U).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((idleIn hL U).p.map m).hom.toRingHom) := by
  let b' : (idleFibre hL (identity (heckeColour.{u} 0))).obj := ⟨b.obj.obj, b.property⟩
  obtain ⟨y, m, hm, hp⟩ := exists_hom_trivialIdle hL hH b' p
  exact ⟨⟨y.1, ⟨y.2, liesIn_of_hom hL U m.hom b.obj.property⟩⟩,
    ObjectProperty.homMk (ObjectProperty.homMk m.hom), hm, hp⟩

variable {hL U hH}

/-- **Maps of crystals on the chains over an affine open whose bundles agree** are determined on the
trivial chains. -/
theorem injective_hoPullback_trivialIn {A : Type u} [CommRing A] [Algebra k A]
    {x : (tuplesIn U).toFunctor.obj (CommAlgCat.of k A)}
    (hx : ∀ {R : CommAlgCat.{u} k} (y : (tuplesIn U).toFunctor.obj R),
      ∃! s : CommAlgCat.of k A ⟶ R, (tuplesIn U).toFunctor.map s x = y)
    {a b w : (Prestack.QCoh (idleIn hL U).deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : InfinityCat.IsSuspension _ w b)
    (hab : HasContractibleMaps
      ((dmodPullback ((specToFunctor x).comp (trivialIn hL U hH))).app _ a)
      ((dmodPullback ((specToFunctor x).comp (trivialIn hL U hH))).app _ w)) :
    Function.Injective ((hoPullback ((specToFunctor x).comp (trivialIn hL U hH))).map :
      (hoObj a ⟶ hoObj b) → _) := by
  obtain ⟨C, _, _, _, _, hC, α, hα, hα'⟩ := exists_idleAlgebra (hL := hL) (hH := hH) x.1
  have : Algebra.Smooth A A := ⟨inferInstance, inferInstance⟩
  let α' (z) (γ) : {g : (trivialIn hL U hH).obj ((pointChart x).obj z) ⟶
      (trivialIn hL U hH).obj ((pointChart x).obj z) // (idleIn hL U).p.map g = 𝟙 _} :=
    ⟨ObjectProperty.homMk (ObjectProperty.homMk (α z γ).1.hom), (α z γ).2⟩
  have hG := exists_hom_trivialIn hL U hH
  have hV := trivialIn_comp_tupleIn hL U hH
  obtain ⟨E, _, _, _, _, hE, κ, hκ, hκ'⟩ := exists_framedElements hV x (𝟙 (CommAlgCat.of k A))
    (fun _ => rfl) (fun {R} f g h => ⟨f, ⟨(hx _).unique h rfl, Category.id_comp f⟩,
      fun β hβ => (Category.id_comp β).symm.trans hβ.2⟩) hC α'
    (fun z => ⟨fun γ γ' h => (hα z).1 (Subtype.ext (ObjectProperty.hom_ext _
      (congrArg (fun t => t.1.hom.hom) h))), fun g =>
        ((hα z).2 ⟨ObjectProperty.homMk g.1.hom.hom, g.2⟩).imp fun γ h => Subtype.ext
          (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (congrArg (fun t => t.1.hom) h)))⟩)
    fun g γ δ h => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (congrArg (fun t => t.hom) (hα' g γ δ h)))
  exact injective_hoPullback_chartPoints (F := liftedFrames _ _ x) (fun b hb p => by
    obtain ⟨y, m, hm, hp⟩ := hG b p
    obtain ⟨d, n, ⟨f⟩, hn⟩ := exists_framedLift hV x (fun {R} y => ⟨R, 𝟙 R, (hx y).choose,
      RingHom.Smooth.id _, fun p => ⟨p, rfl⟩, (hx y).choose_spec.1.trans
        (Functor.map_id_apply (tuplesIn U).toFunctor R y).symm⟩) p m hm hp
    exact ⟨d, n, ⟨f.down⟩, hn⟩) hE (chartSection x hV) (chartSection_base x hV) κ hκ hκ' hw hab

variable {E : (Prestack.QCoh (localFibre hL (identity (heckeColour.{u} 0))).deRham :
  SSet.{u + 1}) _⦋0⦌} (hE : IsChainUnit hL hH E)

include hE

/-- Maps from a unit over an open are maps on the chains whose bundles agree. -/
theorem bijective_hoPullback_idleIn (N : HoCrystals (chainsIn hL U)) :
    Function.Bijective ((hoPullback (restrictPointsι (chainsIn hL U) (agreesIn hL U)
      (agreesIn_of_hom hL U))).map : ((hoPullback (chainsInι hL U)).obj (hoObj E) ⟶ N) → _) :=
  (coversLocus_restrictPointsι _).bijective_hoPullback_map
    (fun _ _ _ => ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    ((cutOut_agreeing hL Set.univ).preimage (chainsInι hL U))
    ((OneLabel.mem_zeroCrystals_iff (M := (hoPullback (chainsInι hL U)).obj (hoObj E))).2
      fun y hy n => (OneLabel.homologyVanishes_crystalPullback_iff (chainsInι hL U) _ y n).2
        (hE.zeroOver _ (by rwa [classicalPointAt_dgPointsMap]) n))

omit hE in
/-- The chart of the trivial chains over an open is one of all trivial chains. -/
theorem hoPullback_trivialIn {A : CommAlgCat.{u} k} (x : (tuplesIn U).toFunctor.obj A) :
    hoPullback (chainsInι hL U) ⋙ hoPullback (restrictPointsι (chainsIn hL U) (agreesIn hL U)
      (agreesIn_of_hom hL U)) ⋙ hoPullback ((specToFunctor x).comp (trivialIn hL U hH)) =
        hoPullback (trivialFibre hL hH (identity (heckeColour.{u} 0))) ⋙
          hoPullback (specToFunctor x.1) := by
  rw [hoPullback_comp, hoPullback_comp, hoPullback_comp]
  rfl

/-- A unit is the structure sheaf at the chart of the trivial chains over an open. -/
theorem nonempty_trivialIn_iso {A : Type u} [CommRing A] [Algebra k A]
    (x : (tuplesIn U).toFunctor.obj (CommAlgCat.of k A)) :
    Nonempty ((hoPullback ((specToFunctor x).comp (trivialIn hL U hH))).obj
      ((hoPullback (restrictPointsι (chainsIn hL U) (agreesIn hL U) (agreesIn_of_hom hL U))).obj
        ((hoPullback (chainsInι hL U)).obj (hoObj E))) ≅ hoObj (Prestack.structureSheaf _)) := by
  obtain ⟨i⟩ := hE.nonempty_chartCrystal_iso (x := x.1)
  exact ⟨eqToIso (CategoryTheory.Functor.congr_obj (hoPullback_trivialIn x) (hoObj E)) ≪≫ i⟩

/-- **Endomorphisms of a unit over an affine open** of the curve are scalars. -/
theorem exists_eq_sectionScalar_chainsIn (hU : IsAffineOpen U) [Nonempty U]
    (f : (hoPullback (chainsInι hL U)).obj (hoObj E) ⟶
      (hoPullback (chainsInι hL U)).obj (hoObj E)) : ∃ c : k, f = sectionScalar _ c := by
  obtain ⟨A, _, _, _, _, x, hx⟩ := exists_openAlgebra hU
  obtain ⟨i⟩ := nonempty_trivialIn_iso hE x
  let M := (hoPullback (restrictPointsι (chainsIn hL U) (agreesIn hL U)
    (agreesIn_of_hom hL U))).obj ((hoPullback (chainsInι hL U)).obj (hoObj E))
  obtain ⟨w, hw⟩ := exists_isSuspension_to (Prestack.isStableCategory_qcoh (idleIn hL U).deRham)
    M.as.as
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_injective _ i
    (injective_hoPullback_trivialIn hx hw (hasContractibleMaps_of_isSuspension i
      (isSuspension_underlyingPullback _ hw))) ((hoPullback (restrictPointsι (chainsIn hL U)
        (agreesIn hL U) (agreesIn_of_hom hL U))).map f)
  exact ⟨c, (bijective_hoPullback_idleIn hE _).1
    (hc.trans (map_underlyingPullback_sectionScalar _ _ c).symm)⟩

/-- **Endomorphisms of a unit are those over an affine open** of the curve. -/
theorem bijective_hoPullback_chainsInι (hU : IsAffineOpen U)
    {z : testScheme (CommAlgCat.of k k) ⟶ X} (hz : Set.range z.left ⊆ U) :
    Function.Bijective ((hoPullback (chainsInι hL U)).map : (hoObj E ⟶ hoObj E) → _) := by
  have hsub : ∀ i j : (colour (identity (heckeColour.{u} 0))).Label, i = j := fun i j =>
    Subsingleton.elim (α := Fin 1) i j
  let y : (tuplesIn U).toFunctor.obj (CommAlgCat.of k k) := ⟨⟨fun _ => z, fun i j h =>
    (h (hsub i j ▸ (colour _).cluster.refl i)).elim⟩, fun _ p _ => hz ⟨p, rfl⟩⟩
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
      (hE.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm))
    let i' : (hoPullback (trivialIdle hL (identity (heckeColour.{u} 0)) hH)).obj
        ((hoPullback (idleFibreι hL)).obj (hoObj E)) ≅ hoObj (Prestack.structureSheaf _) :=
      eqToIso (CategoryTheory.Functor.congr_obj (hoPullback_comp _ _) (hoObj E)) ≪≫ i
    refine (bijective_map_idleFibreι hE.zeroOver).1 (eq_of_trivialIdle y.1 i' i' ?_)
    refine (Tori.map_eq_iff_of_iso (eqToIso (hoPullback_comp _ _).symm) g g').1
      ((Tori.map_eq_iff_of_iso (eqToIso ((hoPullback_comp ((specToFunctor y).comp
        ((trivialIn hL U hH).comp (restrictPointsι (chainsIn hL U) (agreesIn hL U)
          (agreesIn_of_hom hL U)))) (chainsInι hL U)).symm)) g g').2 (congrArg _ h))
  · have : Nonempty U := ⟨⟨_, hz ⟨IsLocalRing.closedPoint k, rfl⟩⟩⟩
    obtain ⟨c, rfl⟩ := exists_eq_sectionScalar_chainsIn hE hU f
    exact ⟨sectionScalar _ c, map_underlyingPullback_sectionScalar _ _ c⟩

end LocalHecke

end SatakeTheory

end
