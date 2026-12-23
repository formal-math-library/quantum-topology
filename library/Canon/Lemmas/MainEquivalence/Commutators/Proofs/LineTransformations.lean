import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CrystalSquares
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledOperators
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperatorLaws
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits

/-!
# The map of Hecke colours given by a line on chains

The crystals of half-twisted sheaves over one colour determine their maps.  So multiplication with
the class of a line on the chains with roots of one step is a natural map from the Hecke colours of
sheaves for one label to their second shifts.

## Main results

* `SatakeTheory.MainEquivalence.exists_twistedOperator`: operators on crystals, for half-twisted
  sheaves.
* `SatakeTheory.MainEquivalence.exists_lineTransformation`: multiplication with the class of a line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat FactorisationOperad Simplicial LanglandsSpectral
  MonoidalCategory SatakeTheory.LocalHecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Functors

variable {𝒯 C D C' B : Type*} [Category* 𝒯] [Category* C] [Category* D] [Category* C'] [Category* B]
  {σ : 𝒯 ⥤ 𝒯}

/-- A natural map of the images under a fully faithful functor comes from a natural map. -/
theorem exists_natTrans_of_fullyFaithful {F : 𝒯 ⥤ C} [F.Full] [F.Faithful] {P : C ⥤ C}
    (s : σ ⋙ F ≅ F ⋙ P) (ω : 𝟭 C ⟶ P) :
    ∃ κ : 𝟭 𝒯 ⟶ σ, ∀ x, F.map (κ.app x) ≫ s.hom.app x = ω.app (F.obj x) := by
  refine ⟨{ app := fun x => F.preimage (ω.app (F.obj x) ≫ s.inv.app x)
            naturality := fun x y f => F.map_injective ?_ }, fun x => ?_⟩
  · have h₁ := ω.naturality (F.map f)
    have h₂ := s.inv.naturality f
    simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
    simp [reassoc_of% h₁, h₂]
  · simp

/-- A natural map of functors on an equivalent category. -/
theorem exists_natTrans_of_isEquivalence {L : D ⥤ C'} [L.IsEquivalence] {I : C' ⥤ B} {S : D ⥤ 𝒯}
    {J : 𝒯 ⥤ B} (e : L ⋙ I = S ⋙ J) {τ : D ⥤ D} {Q : C' ⥤ C'} (q : τ ⋙ L ≅ L ⋙ Q)
    (s : τ ⋙ S ≅ S ⋙ σ) (κ : 𝟭 𝒯 ⟶ σ) :
    ∃ ρ : I ⟶ Q ⋙ I, ∀ A, ∃ (U : D) (a : J.obj (S.obj U) ≅ I.obj A)
      (a' : J.obj (σ.obj (S.obj U)) ≅ I.obj (Q.obj A)),
        J.map (κ.app (S.obj U)) ≫ a'.hom = a.hom ≫ ρ.app A := by
  let b : L ⋙ I ≅ S ⋙ J := eqToIso e
  let b' : L ⋙ Q ⋙ I ≅ (S ⋙ σ) ⋙ J := Functor.isoWhiskerRight q.symm I ≪≫
    Functor.isoWhiskerLeft τ b ≪≫ Functor.isoWhiskerRight s J
  obtain ⟨ρ, hρ⟩ := ((Functor.whiskeringLeft D C' B).obj L).map_surjective
    (b.hom ≫ Functor.whiskerRight (Functor.whiskerLeft S κ) J ≫ b'.inv)
  refine ⟨ρ, fun A => ⟨L.objPreimage A, (b.symm.app _) ≪≫ I.mapIso (L.objObjPreimageIso A),
    b'.symm.app _ ≪≫ (Q ⋙ I).mapIso (L.objObjPreimageIso A), ?_⟩⟩
  have h : ρ.app (L.obj (L.objPreimage A)) = b.hom.app _ ≫ J.map (κ.app _) ≫ b'.inv.app _ :=
    NatTrans.congr_app hρ (L.objPreimage A)
  have h' := ρ.naturality (L.objObjPreimageIso A).hom
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, h', h]
  simp

/-- The image of a map that is isomorphic to a natural one. -/
theorem nonempty_arrow_iso_of_operator {F : 𝒯 ⥤ C} {J : 𝒯 ⥤ B} [J.IsEquivalence] {Q : B ⥤ C}
    (hQ : Q = J.inv ⋙ F) {P : C ⥤ C} (ω : 𝟭 C ⟶ P) {N N' : 𝒯} {κ : N ⟶ N'}
    {s : F.obj N' ≅ P.obj (F.obj N)} (hs : F.map κ ≫ s.hom = ω.app (F.obj N)) {b b' : B}
    {r : b ⟶ b'} {a : J.obj N ≅ b} {a' : J.obj N' ≅ b'} (h : J.map κ ≫ a'.hom = a.hom ≫ r) :
    Nonempty (Arrow.mk (Q.map r) ≅ Arrow.mk (ω.app (Q.obj b))) := by
  subst hQ
  let t : F ≅ J ⋙ J.inv ⋙ F := Functor.isoWhiskerRight J.asEquivalence.unitIso F
  let g : F.obj N ≅ (J.inv ⋙ F).obj b := t.app N ≪≫ (J.inv ⋙ F).mapIso a
  let g' : F.obj N' ≅ (J.inv ⋙ F).obj b' := t.app N' ≪≫ (J.inv ⋙ F).mapIso a'
  have h₁ : F.map κ ≫ g'.hom = g.hom ≫ (J.inv ⋙ F).map r := by
    have h₂ : F.map κ ≫ t.hom.app N' = t.hom.app N ≫ (J.inv ⋙ F).map (J.map κ) :=
      t.hom.naturality κ
    change F.map κ ≫ t.hom.app N' ≫ (J.inv ⋙ F).map a'.hom =
      (t.hom.app N ≫ (J.inv ⋙ F).map a.hom) ≫ (J.inv ⋙ F).map r
    rw [← Category.assoc, h₂, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, h]
  have h₃ : g.hom ≫ ω.app _ = ω.app _ ≫ P.map g.hom := ω.naturality g.hom
  refine ⟨Arrow.isoMk (Iso.refl _) (g'.symm ≪≫ s ≪≫ P.mapIso g) ?_⟩
  refine (cancel_epi g.hom).1 ?_
  change g.hom ≫ 𝟙 _ ≫ ω.app _ = g.hom ≫ (J.inv ⋙ F).map r ≫ g'.inv ≫ s.hom ≫ P.map g.hom
  rw [Category.id_comp, h₃, ← Category.assoc g.hom, ← h₁, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% hs]

end Functors

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]

section Operators

variable {Y : FactorisationOperad.{u + 1}} {a : Fin Y.index.card} (ha : ∀ s, s = a)

include ha in
/-- The crystals of half-twisted sheaves over one colour determine the maps. -/
theorem full_faithful_twistedCrystalHo : (twistedCrystalHo (X := X) hL hH Y a).Full ∧
    (twistedCrystalHo (X := X) hL hH Y a).Faithful := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have : (colourCrystalHo hL hH Y a).IsEquivalence :=
    StableHomotopy.isEquivalence_map (LocalHecke.isEquivalence_colourCrystal hL hH ha)
  let T := fibreFunctor (isStableCategory_twistedFibre (X := X) hH) (isStableCategory_fibreQCat
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (S := (automorphicFamily k H X).ι) rfl Y
  obtain ⟨h₁, h₂⟩ : T.Full ∧ T.Faithful := full_faithful_map_fullSubfamily (q := sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (LocalHecke.halfTwistedObjects k H X) (nerveEquiv.symm Y) _ _
  let e := (twistedCrystalIso (X := X) hL hH Y a).symm
  exact ⟨Functor.Full.of_iso (F := T ⋙ colourCrystalHo hL hH Y a) e,
    Functor.Faithful.of_iso (F := T ⋙ colourCrystalHo hL hH Y a) e⟩

variable {ℓ : sheafColours (point k)} {n : ℤ}
  (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦n⟧)))

include ha i in
/-- **Operators on crystals** come from operators on half-twisted sheaves over one colour. -/
theorem exists_twistedOperator
    (ω : 𝟭 (sheafColours (localFibre hL (colourIdentity Y a)).deRham) ⟶
      tensorRight ((constantColour _).obj ℓ)) :
    ∃ κ : 𝟭 (StableHomotopy (isStableCategory_twistedFibre (X := X) hH Y)) ⟶ shiftFunctor _ n,
      ∀ N, ∃ j : (toColours _).obj ((twistedCrystalHo hL hH Y a).obj (N⟦n⟧)) ≅
          (toColours _).obj ((twistedCrystalHo hL hH Y a).obj N) ⊗ (constantColour _).obj ℓ,
        (toColours _).map ((twistedCrystalHo hL hH Y a).map (κ.app N)) ≫ j.hom =
          ω.app ((toColours _).obj ((twistedCrystalHo hL hH Y a).obj N)) := by
  obtain ⟨_, _⟩ := full_faithful_twistedCrystalHo (X := X) hL hH ha
  have : (toColours (localFibre hL (colourIdentity Y a)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := Prestack.quasicategory_qcoh (localFibre hL (colourIdentity Y a)).deRham
  have hs := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_automorphicFamily_ι (X := X) hH (nerveEquiv.symm Y))
      (LocalHecke.isEquivalence_colourCrystal hL hH ha).preservesSmallColimits
  obtain ⟨h, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_twistedFibre (X := X) hH Y)
    (hD := Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y a)).deRham) hs
  let : (twistedCrystalHo hL hH Y a).CommShift ℤ := h
  obtain ⟨t⟩ := nonempty_shift_comp_toColours_iso i (localFibre hL (colourIdentity Y a)).deRham
  let s : shiftFunctor _ n ⋙ twistedCrystalHo hL hH Y a ⋙ toColours _ ≅
      (twistedCrystalHo hL hH Y a ⋙ toColours _) ⋙ tensorRight ((constantColour _).obj ℓ) :=
    Functor.isoWhiskerRight ((twistedCrystalHo hL hH Y a).commShiftIso n) (toColours _) ≪≫
      Functor.isoWhiskerLeft (twistedCrystalHo hL hH Y a) t
  obtain ⟨κ, hκ⟩ := exists_natTrans_of_fullyFaithful s ω
  exact ⟨κ, fun N => ⟨s.app N, hκ N⟩⟩

end Operators

section Lines

attribute [local instance] RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves

variable {hL} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {ℓ : sheafColours (point k)}
  (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (j : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
  (c : unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L)

include hS i j in
/-- **Multiplication with the class of a line** on the chains of one step, as a natural map of the
Hecke colours of sheaves. -/
theorem exists_lineTransformation
    (M : StackLine (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1)))) :
    ∃ ρ : colourImage (spreadReading X BG) hΦ 0 ⟶
        tensorRight ((constantColour _).obj ℓ) ⋙ colourImage (spreadReading X BG) hΦ 0,
      ∀ B, Nonempty (Arrow.mk ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).map (ρ.app B)) ≅
        Arrow.mk ((M.lineOperator c).app ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj
          ((colourImage (spreadReading X BG) hΦ 0).obj B)))) := by
  let ω : 𝟭 (sheafColours (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))).deRham) ⟶
    tensorRight ((constantColour _).obj ((toColours (point k)).obj L)) := M.lineOperator c
  obtain ⟨κ, hκ⟩ := exists_twistedOperator (X := X) hL hH
    (fun s => Subsingleton.elim (α := Fin 1) s _) ⟨(toColours (point k)).mapIso j⟩ ω
  have : (toColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  obtain ⟨q⟩ := nonempty_shift_comp_toColours_iso i (spreadPrestack X BG (Labels.{u} 0))
  obtain ⟨_, _⟩ := exists_isTriangulated_hoSatake (n := 0) hH hS
  have e : toColours (spreadPrestack X BG (Labels.{u} 0)) ⋙ colourImage (spreadReading X BG) hΦ 0 =
    hoSatake hH hS 0 ⋙ hoToFiber X hH 0 := toSheafColours_comp_colourImage hH 0 hS hΦ
  obtain ⟨ρ, hρ⟩ := exists_natTrans_of_isEquivalence e q
    ((hoSatake hH hS 0).commShiftIso (2 : ℤ)) κ
  refine ⟨ρ, fun B => ?_⟩
  obtain ⟨U, a, a', h⟩ := hρ B
  obtain ⟨s, hs⟩ := hκ ((hoSatake hH hS 0).obj U)
  exact nonempty_arrow_iso_of_operator
    (F := twistedCrystalHo hL hH (wholeObj.{u} 0) (0 : Fin 1) ⋙ toColours _)
    (J := hoFiber (isStableCategory_twistedFibre (X := X) hH) (wholeObj.{u} 0)) rfl ω hs h

end Lines

end SatakeTheory.MainEquivalence
