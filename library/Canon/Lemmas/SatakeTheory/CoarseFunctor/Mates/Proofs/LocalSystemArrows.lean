import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveFaithful
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ExteriorModules
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalParts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ExteriorWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpreadActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.SpreadFamilies
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# Crystals keep couniversal arrows to sheaves on local systems

Let the modules of a family be the sheaves on the local systems with tuples of points, let crystals
on the tuples act by exterior products, and let representations go to their restrictions.  Then the
value of the unit colour is the structure sheaf, so the words of crystals keep the couniversal
arrows to pullbacks of sheaves on the local systems.  Exterior products of sheaves are the values of
crystals on these pullbacks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_orbit_structureSheaf_iso`: the value of the unit colour.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_localSystems`: pullbacks.
* `SatakeTheory.CoarseFunctor.exists_keptValue_localSystems`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  LanglandsSpectral.RankOne SegalAction CategoryTheory.Triangulated.CompactThick
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback from the point to a perfect stack has a right adjoint. -/
theorem isLeftAdjoint_sheafPullback_toPoint {Y : Prestack k} (hY : IsPerfectArtinStack Y) :
    (sheafPullback (toPoint Y)).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, ⟨a⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres (prod.snd Y (point k))
    (Tori.hasPerfectFibres_prodSnd hY _) (quasicategory_qcoh _) (quasicategory_qcoh _)
  have h₁ : (sheafPullback (prod.snd Y (point k))).IsLeftAdjoint :=
    a.homotopyCategoryAdjunction.isLeftAdjoint
  let s : Y ⟶ prod Y (point k) := prod.lift (𝟙 _) (toPoint Y)
  have : IsIso s := ⟨Prestack.prod.fst _ _, Prestack.prod.lift_fst _ _, Prestack.prod.hom_ext
    (by rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Category.id_comp])
    (toPoint_ext _ _)⟩
  have h₂ : (sheafPullback s).IsEquivalence := isEquivalence_sheafPullback_of_isIso s
  have e : sheafPullback (toPoint Y) = sheafPullback (prod.snd Y (point k)) ⋙ sheafPullback s := by
    rw [← sheafPullback_comp, Prestack.prod.lift_snd]
  rw [e]
  infer_instance

open LabelledOperator ColourEmbedding

variable {X : Over (Spec (CommRingCat.of k))}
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
  {D : ∀ n, (QCoh (localSystemsWithTuples X B (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (moduleObject n))} (hD : ∀ n, InfinityCat.IsEquivalence (D n))
  (hV : Tori.HasRestrictionValues D Y)
  {M : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (moduleColours hcol' ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)

include hV hD hJ hM in
/-- The value of the unit colour is the structure sheaf. -/
theorem nonempty_orbit_structureSheaf_iso : Nonempty ((Y.orbitHom hq hR hcol').fibreFunctor.obj
    ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅
      (mapHo M ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) := by
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X B fun i : Fin (m + 1) => i
  obtain ⟨M₀, hM₁, hM₀⟩ := exists_relabelled
    ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩ (hD (m + 1))
  have := hM₁.2.1
  have hJE := Tori.mapHo_comp_fibreHoAt_eq Y.keptMap_comp (.of_hasPullback _ _)
    (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hJ.trans hE'.symm)
  have hME := Tori.mapHo_comp_fibreHoAt_eq (moduleColours_comp hcol')
    ((IsPullback.of_hasPullback (plainProj Q) (nerveMap relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)))
        (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hM.trans hM₀.symm)
  have := quasicategory_qcoh (spreadPrestack X B (Labels.{u} m))
  obtain ⟨v⟩ := (hV (fun i => i) hE' hM₀).nonempty_iso_hoFunctor
  have h : (mapHo (underlyingPullback (restrictToTuple X B (Labels.{u} m)) ≫ M₀)).obj
      (unitSheaf _) = (mapHo M₀).obj (unitSheaf _) :=
    congrArg (mapHo M₀).obj (hoPullback_obj_unitSheaf (restrictToTuple X B (Labels.{u} m)))
  rw [hJE, hME]
  exact ⟨(hoFibre (moduleColours_comp hcol') _).mapIso ((v.app (unitSheaf _)).symm ≪≫ eqToIso h)⟩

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
  [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))
  (hact : ActsByExteriorProducts hcol (D (m + 1)))
  (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj m) (m + 1)))

include hQ hJ hP hη hH hL hact hid hD hV hM in
/-- **Crystals keep couniversal arrows** to pullbacks of sheaves on local systems. -/
theorem keepsCouniversal_localSystems
    (N : hoFunctor.obj (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}))
    (K : hoFunctor.obj (QCoh (localSystems X B) : SSet.{u + 1})) :
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    KeepsCouniversal (Y.orbitHom hq hR hcol') hten hten'
      (wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))))
        (w.obj N) ((mapHo (underlyingPullback (forgetTuple X B (Labels.{u} m)) ≫ M) ⋙
          fibreHoAt _ _ _).obj K) := by
  intro w
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X B (Labels.{u} m)))
  obtain ⟨γ⟩ := nonempty_exterior_wordAction_iso hQ hM hact hid hten' hP ht hT
  obtain ⟨Φ, hΦ, ⟨e₀⟩, -, ⟨β⟩⟩ := Tori.exists_wordAction_crystals_iso Y hten ht hP hJ
  obtain ⟨v⟩ := nonempty_orbit_structureSheaf_iso hq hR hcol' hJ hD hV hM
  obtain ⟨f⟩ := nonempty_fullyFaithful_reductive (X := X) (J := Labels.{u} m) hη hH hL
  let Ψ : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (localSystems X B) : SSet.{u + 1}) :=
    sheafPullback (toPoint (localSystems X B))
  have : Ψ.IsLeftAdjoint := isLeftAdjoint_sheafPullback_toPoint hL
  let E : hoFunctor.obj (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⥤
      (mapHo (moduleColours hcol') ⋙ indexFunctor _).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) :=
    mapHo M ⋙ fibreHoAt (relabelledProj (representationFamily.proj X B)) (moduleColours hcol')
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
  have : E.IsEquivalence := isEquivalence_mapHo_fibreHoAt hQ hM (hD (m + 1))
  let κ := pullbackColourMap hm (spreadProj X B (Labels.{u} m))
  have := f.full
  have := f.faithful
  have : κ.Full := full_colourPullback (spreadProj X B (Labels.{u} m))
  have : κ.Faithful := faithful_colourPullback (spreadProj X B (Labels.{u} m))
  have hi (Z : Prestack k) : (hoFunctor.map (𝟙 (QCoh Z : SSet.{u + 1}))).toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  have h₁ (Z : Prestack k) : (hoFunctor.map (𝟙 (QCoh Z : SSet.{u + 1}))).toFunctor.Full := by
    rw [hi]
    infer_instance
  have h₂ (Z : Prestack k) : (hoFunctor.map (𝟙 (QCoh Z : SSet.{u + 1}))).toFunctor.Faithful := by
    rw [hi]
    infer_instance
  let β' := β ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (NatIso.prod (Iso.refl Φ)
    (Tori.hoToColoursSquare hm (spreadProj X B (Labels.{u} m)))) (tensor _))
  have hZ : IsIso (prod.lift (forgetTuple X B (Labels.{u} m))
      (prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} m)))) := by
    have h : prod.lift (prod.fst (localSystems X B) (tuplesDeRham X (Labels.{u} m)))
        (prod.snd _ _) = 𝟙 _ := Prestack.prod.hom_ext
      (by rw [Prestack.prod.lift_fst, Category.id_comp])
      (by rw [Prestack.prod.lift_snd, Category.id_comp])
    exact h.symm ▸ (inferInstance : IsIso (𝟙 (prod (localSystems X B) (tuplesDeRham X _))))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  rw [mapHo_comp (underlyingPullback (forgetTuple X B (Labels.{u} m))) M] at γ
  let W := localSystems X B
  let u : 𝟙_ _ ≅ (hoToColours hm W).obj (unitSheaf W) := colourUnit hm W
  let ψ : Ψ ⋙ (hoFunctor.map (𝟙 _)).toFunctor ⋙ hoToColours hm W ≅
      hoToColours hm (point k) ⋙ pullbackColourMap hm (toPoint W) ⋙
        tensorRight ((hoToColours hm W).obj (unitSheaf W)) :=
    Functor.isoWhiskerLeft Ψ (Functor.isoWhiskerRight (eqToIso (hi W)) _) ≪≫
      Tori.hoToColoursSquare hm (toPoint W) ≪≫
      Functor.isoWhiskerLeft (hoToColours hm (point k) ⋙ pullbackColourMap hm (toPoint W))
        ((rightUnitorNatIso _).symm ≪≫ (tensoringRight _).mapIso u)
  exact keepsCouniversal_of_exteriorProducts (Y.orbitHom hq hR hcol') hten hten' (hm := hm)
    (X := X) (ι := Labels.{u} m) hZ (κ := κ) (Φ := Φ)
    (fun {V V' e} he N => isColocal_whiskerRight_reductive hη hH hL he N) e₀ β'
    (ιA := 𝟙 _) (ιN := 𝟙 _) (J := underlyingPullback (forgetTuple X B (Labels.{u} m)))
    (by rw [Category.comp_id, Category.id_comp]) (M := E) hT
    (b := CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst _ _ ≫
        underlyingPullback (prod.snd (localSystems X B) (tuplesDeRham X (Labels m))))
      (CartesianMonoidalCategory.snd _ _ ≫ underlyingPullback (forgetTuple X B (Labels m))) ≫ T)
    (by rw [Category.comp_id, Category.comp_id]; rfl) γ (y := unitSheaf W)
    ((factorsFiniteSums.{u} _).prop_of_iso u (factorsFiniteSums_of_exactPairing hL (𝟙_ _) (𝟙_ _)))
    (v ≪≫ eqToIso (congrArg E.obj (hoPullback_obj_unitSheaf (forgetTuple X B (Labels m))).symm))
    (Ψ := Ψ) ψ N K

include hQ hJ hP hη hH hL hact hid hD hV in
/-- **Exterior products are values of crystals** on modules to which crystals keep couniversal
arrows. -/
theorem exists_keptValue_localSystems
    {M : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)
    {x : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {K : (QCoh (localSystems X B) : SSet.{u + 1}) _⦋0⦌}
    {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : sheafClass x = pullbackClass (prod.fst (localSystems X B) (tuplesDeRham X (Labels m)))
      (sheafClass K) * pullbackClass (prod.snd _ _) (sheafClass N)) :
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∃ V n, (∀ V', KeepsCouniversal (Y.orbitHom hq hR hcol') hten hten' t (w.obj V') n) ∧
      Nonempty (hten'.valueFiber (w.obj V) n ≅
        (mapHo M ⋙ hoFibre (moduleColours_comp hcol') _).obj (hoObj x)) := by
  intro w t
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨M', hM'⟩ : ∃ M' : (QCoh (localSystemsWithTuples X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (moduleColours hcol' ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)),
      M' ≫ (fibre _ _).ι = M ≫ (fibre _ _).ι := by
    rw [moduleColours_comp]
    exact ⟨M, rfl⟩
  have hM₁ : M' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      D (m + 1) ≫ (fibre _ _).ι := by
    rw [reassoc_of% hM']
    exact hM
  have hM₂ := Tori.mapHo_comp_fibreHoAt_eq (moduleColours_comp hcol')
    ((IsPullback.of_hasPullback (plainProj Q) (nerveMap relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)))
        (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hM₁.trans hM.symm)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X B (Labels.{u} m)))
  obtain ⟨j⟩ := nonempty_exterior_wordAction_iso hQ hM₁ hact hid hten' hP ht hT
  obtain ⟨a⟩ := sheafClass_eq_iff.1 (hx.trans ((mul_comm _ _).trans
    ((congrArg₂ (· * ·) (pullbackClass_sheafClass _ N) (pullbackClass_sheafClass _ K)).trans
      (sheafClass_tensorProduct hm hT _ _).symm)))
  refine ⟨hoObj N, _, fun V => keepsCouniversal_localSystems hq hR hcol' hJ hD hV hM₁ hQ hten hten'
    ht hP hη hH hL hact hid V (hoObj K), ⟨(j.app (hoObj N, hoObj K)).symm ≪≫ ?_⟩⟩
  rw [← hM₂]
  exact (mapHo M' ⋙ fibreHoAt _ _ _).mapIso a.symm

end SatakeTheory.CoarseFunctor
