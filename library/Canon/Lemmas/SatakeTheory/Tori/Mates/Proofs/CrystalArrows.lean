import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CocontinuousColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalParts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.GeneratedModules
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.NaturalProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.WordCopowers
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.WordGenerators

/-!
# Crystals keep couniversal arrows

For the classifying stack of a torus let modules be sheaves on local systems with tuples of points,
such that crystals on these tuples act by exterior products.  Let the values of colours send
characters to their restrictions.  Then the action of crystals keeps the couniversal arrows from
values of colours to modules, among the arrows out of values of crystals.  This holds for exterior
products of crystals with the pushforwards of the structure sheaves of affine schemes, as these act
as copowers, and both sides preserve colimits.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.nonempty_orbit_unit_iso`: the value of the unit colour is the structure sheaf.
* `SatakeTheory.Tori.keepsCouniversal_of_pushforward`: couniversal arrows to generators.
* `SatakeTheory.Tori.keepsCouniversal_crystals`: couniversal arrows to all modules.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  LanglandsSpectral.RankOne SegalAction
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B : Prestack k} {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {colours : A ⟶ representationFamily X B}
  (hq : IsCoCartesianFibration (plainProj Q))
  (hR : IsCoCartesianFibration (representationFamily.proj X B))
  (hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X B = plainProj Q ≫ nerveMap PlainOperator.colours)
  {Y : ColourEmbedding (plainProj Q) (representationFamily.proj X B)
    (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours)} {m : ℕ}
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {Λ : Type u} [AddCommGroup Λ] {χ : Multiplicative Λ →* (SheafClasses B)ˣ}
  {D : ∀ n, (QCoh (localSystemsWithTuples X B (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (moduleObject n))} (hD : ∀ n, InfinityCat.IsEquivalence (D n))
  (hV : HasCharacterValues χ D Y)
  {M : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (moduleColours hcol' ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)

include hV hD hJ hM in
/-- The value of the unit colour is the structure sheaf. -/
theorem nonempty_orbit_unit_iso : Nonempty ((Y.orbitHom hq hR hcol').fibreFunctor.obj
    ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅
      (mapHo (underlyingPullback (forgetTuple X B (Labels.{u} m)) ≫ M) ⋙ fibreHoAt _ _ _).obj
        (hoObj (structureSheaf _))) := by
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X B fun i : Fin (m + 1) => i
  obtain ⟨M₀, -, hM₀⟩ := exists_relabelled
    ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩ (hD (m + 1))
  have hJE := mapHo_comp_fibreHoAt_eq Y.keptMap_comp (.of_hasPullback _ _)
    (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hJ.trans hE'.symm)
  have hME := mapHo_comp_fibreHoAt_eq (moduleColours_comp hcol')
    ((IsPullback.of_hasPullback (plainProj Q) (nerveMap relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)))
        (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hM.trans hM₀.symm)
  obtain ⟨v⟩ := hV.nonempty_iso hD (fun i => i) hE' hM₀ (0 : Labels.{u} m → Λ)
  obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := spreadPrestack X B (Labels.{u} m))
  have e : Nonempty (unitSheaf (spreadPrestack X B (Labels.{u} m)) ≅
      (characterFunctor X χ (0 : Labels.{u} m → Λ)).obj (unitSheaf (tuplesDeRham X _))) := by
    have h : (characterClass X χ (Labels.{u} m) (.ofAdd 0)).val = 1 := by
      rw [ofAdd_zero, map_one, Units.val_one]
    rw [characterFunctor, h]
    exact ⟨(i.app _ ≪≫ eqToIso (hoPullback_obj_unitSheaf _)).symm⟩
  obtain ⟨e⟩ := e
  let G := (hoFunctor.map (E ≫ fibreMap Y.orbit Y.orbit_comp _)).toFunctor
  let G' := (hoFunctor.map (underlyingPullback (restrictToTuple X B (Labels.{u} m)) ≫
    M₀)).toFunctor
  have w : G.obj (unitSheaf _) ≅ G'.obj (unitSheaf _) :=
    G.mapIso e ≪≫ v.app _ ≪≫ (G'.mapIso e).symm
  have h : G'.obj (unitSheaf _) = (mapHo M₀).obj ((mapHo (underlyingPullback
      (forgetTuple X B (Labels.{u} m)))).obj (unitSheaf _)) :=
    congrArg (mapHo M₀).obj ((hoPullback_obj_unitSheaf (restrictToTuple X B (Labels.{u} m))).trans
      (hoPullback_obj_unitSheaf (forgetTuple X B (Labels.{u} m))).symm)
  rw [hJE, mapHo_comp, Functor.assoc, hME]
  exact ⟨(hoFibre (moduleColours_comp hcol') _).mapIso (w ≪≫ eqToIso h)⟩

variable [Quasicategory (DGAlgebra k)] (hQ : IsCoCartesianFibration Q)
  {hcol : colours ≫ representationFamily.proj X B = Q ≫ nerveMap algebraPart}
  (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo (moduleColours hcol')) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  -- the torus
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
  (hact : ActsByExteriorProducts hcol (D (m + 1)))
  (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj m) (m + 1)))

include hQ hJ hP hη hH hL hact hid hD hV hM in
/-- **Crystals keep couniversal arrows** to exterior products with the pushforward of the structure
sheaf of an affine scheme. -/
theorem keepsCouniversal_of_pushforward {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {R : CommAlgCat.{u} k} {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ localSystems X B}
    {S : ColoursQCoh hm _ ⥤ ColoursQCoh hm (localSystems X B)} (adj : pullbackColourMap hm f ⊣ S)
    {K : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌}
    (i : (hoToColours hm _).obj (hoObj K) ≅ S.obj (𝟙_ _))
    {V : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {x : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : sheafClass x = pullbackClass (prod.fst (localSystems X B) (tuplesDeRham X (Labels m)))
      (sheafClass K) * pullbackClass (prod.snd _ _) (sheafClass V))
    (N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    KeepsCouniversal (Y.orbitHom hq hR hcol') hten hten'
      (wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))))
        (w.obj (hoObj N)) ((mapHo M ⋙ fibreHoAt _ _ _).obj (hoObj x)) := by
  intro w
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X B (Labels.{u} m)))
  obtain ⟨j⟩ := nonempty_exterior_wordAction_iso hQ hM hact hid hten' hP ht hT
  obtain ⟨I, u, hu⟩ := exists_actsAsCopower_wordAction hL adj i
  have hu := hu hQ (hD (m + 1)) hact hid hten' hP hM ht
  obtain ⟨a⟩ := sheafClass_eq_iff.1 (hx.trans ((mul_comm _ _).trans
    ((congrArg₂ (· * ·) (pullbackClass_sheafClass _ V) (pullbackClass_sheafClass _ K)).trans
      (sheafClass_tensorProduct hm hT _ _).symm)))
  let b : (mapHo M ⋙ fibreHoAt _ _ _).obj (hoObj x) ≅ hten'.valueFiber (w.obj (hoObj V))
      ((mapHo (underlyingPullback (forgetTuple X B (Labels.{u} m)) ≫ M) ⋙ fibreHoAt _ _ _).obj
        (hoObj K)) := (mapHo M ⋙ fibreHoAt _ _ _).mapIso a ≪≫ j.app (hoObj V, hoObj K)
  obtain ⟨v⟩ := nonempty_orbit_unit_iso hq hR hcol' hJ hD hV hM
  have := hasCoproducts_hoFunctor_qcoh (tuplesDeRham X (Labels.{u} m)) I
  obtain ⟨_, _⟩ := fullyFaithful_wordValues_crystals Y hten ht hP hJ hη hH hL
  obtain ⟨W, hW⟩ := exists_wordProducts hP ht (hoObj N)
  have := hW I
  have := preservesCoproducts_wordValues hQ hM (hD _) hact hid hten' hP ht
    (hoObj (structureSheaf _)) I
  have := preservesColimitsOfShape_wordValues_comp (Y.orbitHom hq hR hcol') hten hten' w v
    (J := Discrete I)
  exact KeepsCouniversal.of_iso (fun U c hc => bijective_actHom_of_copower _ hten hten' hu v
    (coproductIsCoproduct fun _ : I => hoObj V) hc W
      fun _ => isColocal_valueMap_crystals Y hten ht hP hJ hη hH hL (hoObj N)) b.symm

variable {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
  {M₀ : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj Q) (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hM₀ : M₀ ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)
  {a : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj Q) (nerveMap relabel))
      (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol') (moduleColours_comp hcol') _)
    (fst _ _ ≫ P))
  (haM : Carries (pullback.snd (plainProj Q) (nerveMap relabel))
    (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m).toModuleAlone a (snd _ _ ≫ M₀))
  {b : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj Q) (nerveMap relabel)) (nerveEquiv.symm _)}
  (hb : Carries (pullback.snd (plainProj Q) (nerveMap relabel))
    (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a b) (hb' : PreservesColimitsInEachVariable.{u} b)
  {c : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X B) (nerveMap LabelledOperator.colours))
      (nerveEquiv.symm _)}
  (hc : Carries (pullback.snd (representationFamily.proj X B) (nerveMap LabelledOperator.colours))
    (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c)
  (hc' : PreservesColimitsInEachVariable.{u} c)

include hQ hJ hP hη hχ hH hL hact hid hD hV e hM₀ ha haM hb hb' hc hc' in
/-- **Crystals keep couniversal arrows** among the arrows out of values of crystals. -/
theorem keepsCouniversal_crystals (N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (n : (mapHo (moduleColours hcol') ⋙ indexFunctor (relabelledProj _)).Fiber
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) :
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    KeepsCouniversal (Y.orbitHom hq hR hcol') hten hten'
      (wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))))
        (w.obj (hoObj N)) n := by
  intro w
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨M, hM⟩ : ∃ M : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (moduleColours hcol' ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)),
      M ≫ (fibre _ _).ι = M₀ ≫ (fibre _ _).ι := by
    rw [moduleColours_comp]
    exact ⟨M₀, rfl⟩
  have hM' : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      D (m + 1) ≫ (fibre _ _).ι := by
    rw [reassoc_of% hM]
    exact hM₀
  have hME := mapHo_comp_fibreHoAt_eq (moduleColours_comp hcol')
    ((IsPullback.of_hasPullback (plainProj Q) (nerveMap relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)))
        (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hM'.trans hM₀.symm)
  let E := mapHo M ⋙ fibreHoAt _ (moduleColours hcol') _
  have : E.IsEquivalence := isEquivalence_mapHo_fibreHoAt hQ hM' (hD (m + 1))
  obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective (E.objPreimage n)
  obtain ⟨G, hG, hG'⟩ := exists_crystalPart Y hten ht hP hJ hη hH hL
  have hgen := exists_generatesUnderColimits_exteriorProducts X hm hη e (Labels.{u} m)
  obtain ⟨n₀, R, f, S, adj, -, hS⟩ := hgen
  have : Quasicategory (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) :=
    quasicategory_qcoh _
  have : Quasicategory (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) := quasicategory_qcoh _
  have := hq.1
  let V := (underlyingPullback (spreadProj X B (Labels.{u} m))).app (op ⦋0⦌) N
  have h₀ := (preservesSmallColimits_iff _).1
    (PresentableObj.preservesSmallColimits_comp (hc'.2 V) hG)
  have h₁ := (preservesSmallColimits_iff _).1 (PresentableObj.preservesSmallColimits_comp
    (PresentableObj.preservesSmallColimits_comp (hb'.2 V)
      (hV.preservesSmallColimits_adjoint hη hH hL hχ hD fun i : Fin (m + 1) => i)) hG)
  have key := Y.keepsCouniversal_of_generators hq hR hcol' hten hten' ht ha haM hb hc (G := G) hG'
    hS V h₀ h₁ (fun y hy => by
      obtain ⟨i, K, V', ⟨a⟩, hy⟩ := hy
      have h := keepsCouniversal_of_pushforward hq hR hcol' hJ hD hV hM' hQ hten hten' ht hP hη hH
        hL hact hid (adj i) a hy N
      rw [hME] at h
      exact h) x
  refine KeepsCouniversal.of_iso key (eqToIso ?_ ≪≫ E.objObjPreimageIso n)
  rw [← hx]
  exact (congrArg (·.obj (hoObj x)) hME).symm

end SatakeTheory.Tori
