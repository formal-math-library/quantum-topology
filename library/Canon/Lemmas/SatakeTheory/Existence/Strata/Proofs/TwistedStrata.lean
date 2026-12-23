import Canon.Lemmas.SatakeTheory.Existence.Duals.AttachedColimits
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.FullStable
import Canon.Lemmas.SatakeTheory.Existence.Strata.FullStrata
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata

/-!
# Strata of half-twisted sheaves

Half-twisted sheaves on the local Hecke spaces of a connected reductive group contain the universal
images and the tuples of their objects.  Over a tuple of colours they are a triangulated subcategory
closed under small coproducts, and they are determined by the strata.

## Main definitions and results

* `SatakeTheory.halfTwisted`: the half-twisted sheaves, as a class of objects.
* `SatakeTheory.isTupleClass_halfTwisted`: universal images and tuples.
* `SatakeTheory.isTriangulated_halfTwisted`, `SatakeTheory.halfTwisted_of_isColimit_cofan`: triangles
  and coproducts.
* `SatakeTheory.isStrataClass_halfTwisted`: strata.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- Endomorphisms are determined by a functor when they are so by one isomorphic to it up to a full
functor before and a faithful functor after it. -/
theorem injective_map_of_iso {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {T : A ⥤ B} {E : B ⥤ D} {E' : A ⥤ C} {P : C ⥤ D} (i : T ⋙ E ≅ E' ⋙ P)
    [E.Faithful] [E'.Full] {a : A} (h : Function.Injective (T.map : (a ⟶ a) → _)) :
    Function.Injective (P.map : (E'.obj a ⟶ E'.obj a) → _) := fun φ ψ e => by
  obtain ⟨φ, rfl⟩ := E'.map_surjective φ
  obtain ⟨ψ, rfl⟩ := E'.map_surjective ψ
  refine congrArg E'.map (h (E.map_injective ((cancel_mono (i.hom.app a)).1 ?_)))
  exact (i.hom.naturality φ).trans ((congrArg (i.hom.app a ≫ ·) e).trans (i.hom.naturality ψ).symm)

/-- A crystal is negated by an involution when its pullback is and determines its endomorphisms. -/
theorem forall_isNegatedBy_of_injective {k : Type u} [Field k] [CharZero k]
    {A B : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {β : A.baseCenter}
    {γ : B.baseCenter} (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    {N : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : Function.Injective ((hoFunctor.map (dmodPullback F)).toFunctor.map :
      (SSet.hoObj N ⟶ SSet.hoObj N) → _))
    (hN : ∀ e ∈ automorphismLoops β.1.app,
      Prestack.IsNegatedBy A.deRham ((dmodPullback F).app _ N) e) :
    ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy B.deRham N e := by
  have hA := Prestack.isStableCategory_qcoh A.deRham
  have hB := Prestack.isStableCategory_qcoh B.deRham
  have := hA.quasicategory
  have := hB.quasicategory
  let _ := hoPreadditive hA
  let _ := hoPreadditive hB
  let Φ := (hoFunctor.map (dmodPullback F)).toFunctor
  have : Φ.Additive := additive_hoFunctor_map.{u} hB hA (Prestack.isCocomplete_qcoh B.deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have key := hoFunctor_map_edgeHoClass _ _ _ (underlyingPullback_actEdge F β γ h N)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
  have hN' := key.trans ((ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).2 hN)
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff B γ hγ N).1 (hF (hN'.trans (Eq.symm ?_)))
  exact (Φ.map_neg).trans (congrArg Neg.neg (Φ.map_id _))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable (k H X) in
/-- Half-twisted sheaves, as a class of objects of the homotopy category. -/
def halfTwisted : ObjectProperty
    (HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))) :=
  fun x => IsHalfTwisted x.as.as

variable (hH : HopfAlgebra.IsReductive k H)

include hH

/-- **Half-twisted sheaves** contain the universal images and the tuples of their objects. -/
theorem isTupleClass_halfTwisted : IsTupleClass (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
      (halfTwisted k H X) where
  image {_ _ _ x y φ} hφ hx := isHalfTwisted_of_isStronglyCocartesian hH (x := x.as.as)
    (y := y.as.as) hx φ (hφ := hφ)
  tuple {Y y z π} hy hπ hz := isHalfTwisted_of_strata hH (x := y.as.as) hy fun {W f} hf => by
    let P := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
    obtain ⟨c, hc, -⟩ := hf.isSeparateAt
    obtain ⟨a, R, C, hR, -, hC⟩ := hf.toIsUnaryMap.exists_restrictsTo hc
    obtain ⟨r, -, rfl⟩ := (restrictsTo_positionMap Y a).exists_factor hR bot_le hC
    have := hπ a
    obtain ⟨w, φ, hφ⟩ := (hasTuples_localHeckeSheaves (X := X) hH).hasImages r (z a)
      (IsHomLift.codomain_eq P (positionMap Y a) (π a))
    exact ⟨w.as.as, π a ≫ φ, isStronglyCocartesian_comp (hπ a) hφ rfl,
      isHalfTwisted_of_isStronglyCocartesian hH (x := (z a).as.as) (hz a) φ (hφ := hφ)⟩

variable (Y : FactorisationOperad.{u + 1})

/-- Half-twisted sheaves over a tuple are closed under small colimits. -/
theorem isClosedUnderSmallColimits_halfTwisted : IsClosedUnderSmallColimits.{u}
    (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1})
        {x | IsHalfTwisted x.1} := fun K hK p c h hc => by
  have hL := (leftFibrations_chains (X := X) hH).1
  refine (LocalHecke.isHalfTwisted_iff_colourCrystal hL hH Y _).2 fun r hr => ?_
  obtain ⟨c', hc', -, h'⟩ :=
    LocalHecke.preservesSmallColimits_colourCrystal hL hH Y r K hK p c hc
  rw [← hc']
  exact isClosedUnderSmallColimits_negatedSheaves _ (LocalHecke.colourCentre_mul_self hL hr) K hK _
    c' (fun x => (LocalHecke.isHalfTwisted_iff_colourCrystal hL hH Y _).1 (h x) r hr) h'

/-- Half-twisted sheaves over a tuple are stable. -/
theorem isStableCategory_fullSubcomplex_halfTwisted : IsStableCategory (InfinityCat.fullSubcomplex
    (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1})
        {x | IsHalfTwisted x.1} : SSet.{u + 1}) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  refine (congrArg (fun W : Set _ => IsStableCategory (InfinityCat.fullSubcomplex _ W :
    SSet.{u + 1})) (Set.ext fun x =>
      (LocalHecke.isHalfTwisted_iff_colourCrystal hL hH Y x).symm)).mp
    (isStableCategory_of_preimages (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)
      (fun r => Prestack.isStableCategory_qcoh _)
      (LocalHecke.preservesSmallColimits_colourCrystal hL hH Y)
      (P := fun r => {N | LocalHecke.IsTwistedColour hL Y r N})
      (fun r K hK p c h hc hr => isClosedUnderSmallColimits_negatedSheaves _
        (LocalHecke.colourCentre_mul_self hL hr) K hK p c (fun k => h k hr) hc)
      fun r s hs h hr =>
        isNegatedBy_of_suspension (LocalHecke.colourCentre_mul_self hL hr) hs (h hr))

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))]

/-- Half-twisted sheaves over a tuple, up to isomorphism. -/
theorem halfTwisted_fibreHo_iff (A : StableHomotopy (isStableCategory_fibreQCat
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y)) :
    (halfTwisted k H X).inverseImage (fibreHo (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Y) A ↔
        ∃ x ∈ {x | IsHalfTwisted x.1}, Nonempty (SSet.hoObj x ≅ A) := by
  refine ⟨fun h => ⟨A.as.as, h, ⟨Iso.refl _⟩⟩, fun ⟨x, hx, ⟨i⟩⟩ => ?_⟩
  exact (isHalfTwisted_iff_of_iso hH ((fibreHo (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Y).mapIso i)).1 hx

/-- **Half-twisted sheaves over a tuple** are a triangulated subcategory. -/
theorem isTriangulated_halfTwisted :
    ObjectProperty.IsTriangulated (C := StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y))
        ((halfTwisted k H X).inverseImage (fibreHo (sheafFamily.proj
          (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Y)) :=
  StableHomotopy.isTriangulated_of_isClosedUnderSmallColimits.{u} (isCocomplete_fibre_sheafFamily
    (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1) _)
      (isClosedUnderSmallColimits_halfTwisted hH Y) (halfTwisted_fibreHo_iff hH Y)
        (isStableCategory_fullSubcomplex_halfTwisted hH Y)

/-- **Small coproducts of half-twisted sheaves** over a tuple are half-twisted. -/
theorem halfTwisted_of_isColimit_cofan {J : Type u} {B : J → StableHomotopy
    (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)} {c : Cofan B} (hc : IsColimit c)
    (hB : ∀ j, halfTwisted k H X ((fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) Y).obj (B j))) :
    halfTwisted k H X ((fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) Y).obj c.pt) :=
  StableHomotopy.prop_of_isColimit_cofan.{u} (isCocomplete_fibre_sheafFamily
    (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1) _)
      (isClosedUnderSmallColimits_halfTwisted hH Y) (halfTwisted_fibreHo_iff hH Y) hc hB

variable {Y} (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X)))

/-- Sheaves over one colour are half-twisted when their restriction to a locus is half-twisted and
determines their endomorphisms. -/
theorem isHalfTwisted_of_injective {W : FactorisationOperad.{u + 1}}
    {a : Fin Y.index.card} (ha : ∀ a', a' = a) {R C : Setoid (Y.colour a).Label} {o : Y ⟶ W}
    (ho : RestrictsTo o a R C)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (h : IsHalfTwisted ((sheafTransport hq o).obj A).as.as.1)
    (hinj : Function.Injective ((sheafTransport hq o).map : (A ⟶ A) → _)) :
    IsHalfTwisted A.as.as.1 := by
  have hL := (leftFibrations_chains (X := X) hH).1
  refine (LocalHecke.isHalfTwisted_iff_colourCrystal hL hH Y A.as.as).2 fun r hr => ?_
  obtain rfl := ha r
  obtain ⟨s, hs, hsu, -, -⟩ := ho.exists_label
  have hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd o i = some s ↔ i = r :=
    fun i => ⟨fun _ => ha i, fun e => e ▸ hs⟩
  have hO := LocalHecke.isEquivalence_fiber_toOutputIdentity hL hH hf
  have e := LocalHecke.areNaturallyEquivalent_colourCrystal hL hH (fun s' => (hsu s').symm) hf
    (carries_chosenTransport hq o)
  have hs' := (ho.isHecke_eq r s hs).trans hr
  have h₁ := (LocalHecke.forall_isNegatedBy_dmodPullback_iff hL (ρ := ⟨Y, W, o, s⟩) hr hO hs' hs
    _).2 ((LocalHecke.isHalfTwisted_iff_colourCrystal hL hH W _).1 h s hs')
  refine forall_isNegatedBy_of_injective (LocalHecke.inputCentre_mul_self hL (ρ := ⟨Y, W, o, s⟩) hr)
    (LocalHecke.colourCentre_mul_self hL hr)
    (LocalHecke.localTransport_map_inputCentre hL hr (LocalHecke.toInputIdentity hs) hr rfl) ?_
      (LocalHecke.forall_isNegatedBy_of_isInvertibleEdge
        (LocalHecke.inputCentre_mul_self hL (ρ := ⟨Y, W, o, s⟩) hr) (e.exists_edge A.as.as) h₁)
  have hp : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily (k := k)
  have hE : InfinityCat.IsEquivalence (LocalHecke.colourCrystal hL hH W s ≫
      dmodPullback (LocalHecke.localTransport hL (LocalHecke.toOutputIdentity s o))) :=
    (LocalHecke.isEquivalence_colourCrystal hL hH hsu).comp
      (ClassicalPrestack.isEquivalence_pullback_deRhamMap _ hO)
  have h₂ := StableHomotopy.isEquivalence_map (hC := isStableCategory_fibreQCat _ _ W)
    (hD := Prestack.isStableCategory_qcoh _) hE
  have h₃ := StableHomotopy.isEquivalence_map (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _) (LocalHecke.isEquivalence_colourCrystal hL hH ha)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _) e
  exact injective_map_of_iso (eqToIso (StableHomotopy.map_comp (hD := isStableCategory_fibreQCat _ _
    W) _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp (hD := Prestack.isStableCategory_qcoh _)
      _ _)) hinj

/-- **Half-twisted sheaves** are closed under transport and determined by the strata. -/
theorem isStrataClass_halfTwisted : IsStrataClass (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z))
    fun Y => (halfTwisted k H X).inverseImage (fibreHo (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Y) where
  of_iso {Y _ _} i hA := (isHalfTwisted_iff_of_iso hH ((fibreHo (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) Y).mapIso i)).1 hA
  transport f A hA := (isTupleClass_halfTwisted hH).image
    ((chosenTransport hq f).isStronglyCocartesian_arrowAt A) hA
  of_strata {_ A} h := isHalfTwisted_of_strata hH ((congrArg nerveEquiv ((vertex_mem_fibre_iff _ _
    _).1 A.as.as.2)).trans (Equiv.apply_symm_apply _ _)) fun {_ f} hf =>
      ⟨_, (chosenTransport hq f).arrowAt A, (chosenTransport hq f).isStronglyCocartesian_arrowAt A,
        h f hf.toIsUnaryMap hf.isSeparateAt⟩
  of_injective ha _ ho _ h hinj := isHalfTwisted_of_injective hH hq ha ho h hinj

end SatakeTheory
