import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedCrystals
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ProductArrows
import Canon.Lemmas.MainEquivalence.Local.TransportSquares
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Maps of half-twisted sheaves along operations, in crystals

A map of half-twisted sheaves over several colours gives a map of their transports along an
operation.  At an output that comes from one colour only, the two maps have the same crystals.  At
an output where two colours are joined, the product of the crystals of the first map is compared
with the crystal of the second by universal arrows.

## Main results

* `SatakeTheory.MainEquivalence.exists_joinSquare`: joins of two colours.
* `SatakeTheory.MainEquivalence.nonempty_arrow_iso_of_positionMap`: the map at one colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  InfinityCat FactorisationOperad Simplicial LanglandsSpectral MonoidalCategory
  SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Functors

/-- Natural universal arrows, and isomorphisms of the objects to which they go. -/
theorem exists_universal_square {D D' C E : Type*} [Category* D] [Category* D'] [Category* C]
    [Category* E] {P : D ⥤ C} {T : D ⥤ D'} {K : D' ⥤ E} {G : E ⥤ C} {η : P ⟶ (T ⋙ K) ⋙ G}
    (hη : ∀ x, G.IsUniversalArrowTo (η.app x)) {x x' : D} {y y' : D'} {t : x ⟶ x'} {g : y ⟶ y'}
    {i : T.obj x ≅ y} {i' : T.obj x' ≅ y'} (h : T.map t ≫ i'.hom = i.hom ≫ g) :
    ∃ (θ : P.obj x ⟶ G.obj (K.obj y)) (θ' : P.obj x' ⟶ G.obj (K.obj y')),
      G.IsUniversalArrowTo θ ∧ G.IsUniversalArrowTo θ' ∧ P.map t ≫ θ' = θ ≫ G.map (K.map g) := by
  refine ⟨η.app x ≫ G.map (K.map i.hom), η.app x' ≫ G.map (K.map i'.hom),
    (Functor.IsUniversalArrowTo.postcomp_iff (K.map i.hom) _).2 (hη x),
    (Functor.IsUniversalArrowTo.postcomp_iff (K.map i'.hom) _).2 (hη x'), ?_⟩
  have h₁ := η.naturality t
  simp only [Functor.comp_map] at h₁
  rw [reassoc_of% h₁, Category.assoc]
  simp only [← Functor.map_comp, h]

variable {D D' D₀ D₁ C E A : Type*} [Category* D] [Category* D'] [Category* D₀] [Category* D₁]
  [Category* C] [Category* E] [Category* A] {T : D ⥤ D₀} {T' : D' ⥤ D₁} {F' : D ⥤ D'}
  {F : D₀ ⥤ D₁} (ν : F' ⋙ T' ≅ T ⋙ F) {P : D₀ ⥤ A} {P' : D ⥤ A} (p : P' ≅ T ⋙ P) {a : A ⥤ C}

include ν p in
/-- Natural universal arrows, restricted along a functor. -/
theorem exists_natTrans_whiskerLeft {E₀ B : Type*} [Category* E₀] [Category* B] [MonoidalCategory C]
    {Q : D₀ ⥤ B} {Q' : D ⥤ B} (q : Q' ≅ T ⋙ Q) {K : D₁ ⥤ E₀} {K' : D' ⥤ E₀} (κ : K' ≅ T' ⋙ K)
    {b : B ⥤ C} {L : E₀ ⥤ E} {G : E ⥤ C} {η : (P ⋙ a) ⊗ (Q ⋙ b) ⟶ ((F ⋙ K) ⋙ L) ⋙ G}
    (hη : ∀ x, G.IsUniversalArrowTo (η.app x)) :
    ∃ θ : (P' ⋙ a) ⊗ (Q' ⋙ b) ⟶ (F' ⋙ K' ⋙ L) ⋙ G, ∀ x, G.IsUniversalArrowTo (θ.app x) :=
  Functor.IsUniversalArrowTo.exists_natTrans
    (Functor.isoWhiskerRight p a ⊗ᵢ Functor.isoWhiskerRight q b)
    (Functor.isoWhiskerRight ν.symm (K ⋙ L) ≪≫
      Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight κ.symm L))
    (η := Functor.whiskerLeft T η) fun x => hη (T.obj x)

include ν p in
/-- Naturally isomorphic functors, restricted along a functor, take a map and an isomorphic one to
isomorphic maps. -/
theorem nonempty_arrow_iso_of_square {B B' : Type*} [Category* B] [Category* B'] {K : D₁ ⥤ E}
    {K' : D' ⥤ E} (κ : K' ≅ T' ⋙ K) {G : E ⥤ C} (ε : (F ⋙ K) ⋙ G ≅ P ⋙ a) {J : B ⥤ D}
    {J' : B' ⥤ D'} {Q : B ⥤ A} {Q' : B' ⥤ E} (hQ : Q = J ⋙ P') (hQ' : Q' = J' ⋙ K') {x x' : B}
    {y y' : B'} {t : x ⟶ x'} {g : y ⟶ y'} {i : F'.obj (J.obj x) ≅ J'.obj y}
    {i' : F'.obj (J.obj x') ≅ J'.obj y'} (h : F'.map (J.map t) ≫ i'.hom = i.hom ≫ J'.map g) :
    Nonempty (Arrow.mk ((Q ⋙ a).map t) ≅ Arrow.mk ((Q' ⋙ G).map g)) := by
  subst hQ hQ'
  let e : P' ⋙ a ≅ F' ⋙ K' ⋙ G := Functor.isoWhiskerRight p a ≪≫ Functor.isoWhiskerLeft T ε.symm ≪≫
    Functor.isoWhiskerRight ν.symm (K ⋙ G) ≪≫
      Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight κ.symm G)
  refine ⟨Arrow.isoMk (e.app _ ≪≫ (K' ⋙ G).mapIso i) (e.app _ ≪≫ (K' ⋙ G).mapIso i') ?_⟩
  have h₁ : (P' ⋙ a).map (J.map t) ≫ e.hom.app _ = e.hom.app _ ≫ (K' ⋙ G).map (F'.map (J.map t)) :=
    e.hom.naturality _
  change (e.hom.app _ ≫ (K' ⋙ G).map i.hom) ≫ (K' ⋙ G).map (J'.map g) =
    (P' ⋙ a).map (J.map t) ≫ e.hom.app _ ≫ (K' ⋙ G).map i'.hom
  rw [← Category.assoc ((P' ⋙ a).map (J.map t)), h₁, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h]

end Functors

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin Z.index.card} {a b : Fin Y.index.card}

section Sheaves

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))]

/-- The crystal at an output that comes from one colour only. -/
theorem nonempty_colourCrystalHo_iso (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    (hs : ∀ s, c = s)
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c ↔ i = a) :
    Nonempty ((sheafTransport hq f ⋙ colourCrystalHo hL hH Z c ⋙ toSheafColours _) ⋙
      chainPullback hL (toOutputIdentity c f) ≅ (colourCrystalHo hL hH Y a ⋙ toSheafColours _) ⋙
        chainPullback hL (toInputIdentity ((hf a).2 rfl))) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _)
      (areNaturallyEquivalent_colourCrystal hL hH hs hf (carries_chosenTransport hq f))
  let o := toOutputIdentity c f
  let o' := toInputIdentity ((hf a).2 rfl)
  let e {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
      toSheafColours _ ⋙ chainPullback hL o ≅ transportPullbackHo hL o ⋙ toSheafColours _ :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  have j : sheafTransport hq f ⋙ colourCrystalHo hL hH Z c ⋙ transportPullbackHo hL o ≅
      colourCrystalHo hL hH Y a ⋙ transportPullbackHo hL o' :=
    Functor.isoWhiskerLeft (sheafTransport hq f) (eqToIso (StableHomotopy.map_comp _ _).symm) ≪≫
      eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _)
  exact ⟨Functor.isoWhiskerLeft (sheafTransport hq f ⋙ colourCrystalHo hL hH Z c) (e o) ≪≫
    Functor.isoWhiskerRight j (toSheafColours _) ≪≫
      Functor.isoWhiskerLeft (colourCrystalHo hL hH Y a) (e o').symm⟩

end Sheaves

variable [InnerFibration (automorphicFamily.proj k H X)]

include hH in
/-- The fibres of half-twisted sheaves are stable. -/
theorem isStableCategory_twistedFibre (Y : FactorisationOperad.{u + 1}) :
    IsStableCategory (fibreQCat (automorphicFamily.proj k H X) Y).obj :=
  isStableCategory_fibre_automorphicFamily hH _

/-- The crystals of half-twisted sheaves at a colour, on homotopy categories. -/
abbrev twistedCrystalHo (Y : FactorisationOperad.{u + 1}) (a : Fin Y.index.card) :
    StableHomotopy (isStableCategory_twistedFibre (X := X) hH Y) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y a)).deRham) :=
  StableHomotopy.map _ _ (fibreMap (p := automorphicFamily.proj k H X)
    (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (automorphicFamily k H X).ι rfl (nerveEquiv.symm Y) ≫
        colourCrystal hL hH Y a)

/-- They are the crystals of the sheaves on the local Hecke spaces. -/
def twistedCrystalIso [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] (Y : FactorisationOperad.{u + 1})
    (a : Fin Y.index.card) : twistedCrystalHo hL hH Y a ≅
      fibreFunctor (isStableCategory_twistedFibre hH) (isStableCategory_fibreQCat _ _)
        (S := (automorphicFamily k H X).ι) rfl Y ⋙ colourCrystalHo hL hH Y a :=
  eqToIso (StableHomotopy.map_comp _ _)

variable (f) in
include hH in
/-- Transport commutes with the inclusion of half-twisted sheaves. -/
theorem nonempty_twistedTransport_iso
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) :
    Nonempty (fibreTransport hA (isStableCategory_twistedFibre hH) f ⋙
      fibreFunctor (isStableCategory_twistedFibre hH) (isStableCategory_fibreQCat _ _)
        (S := (automorphicFamily k H X).ι) rfl Z ≅
      fibreFunctor (isStableCategory_twistedFibre hH) (isStableCategory_fibreQCat _ _)
        (S := (automorphicFamily k H X).ι) rfl Y ⋙ sheafTransport hq f) :=
  nonempty_fibreTransport_comp_fibreFunctor _ _ _ hA hq (fun _ he =>
    isCoCartesianEdge_of_fullSubfamily hq (isPushforwardClosed_isHalfTwisted (X := X) hH) he) f

variable {x x' : (twistedIndex k H X).Fiber Y} {z z' : (twistedIndex k H X).Fiber Z}
  {θ : x.1 ⟶ z.1} {θ' : x'.1 ⟶ z'.1} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
  (hθ' : (twistedIndex k H X).IsStronglyCocartesian f θ') {u : x ⟶ x'} {v : z ⟶ z'}
  (e : u.1 ≫ θ' = θ ≫ v.1)

include hθ hθ' e in
/-- **The map of a join of two colours**, in crystals on the chains over the operation. -/
theorem exists_joinSquare
    (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (hb : InfinityCat.positionMap FactorisationOperad.toFinPtd f b = some c) (hab : a < b)
    (h : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c → i = a ∨ i = b) :
    ∃ (η : (colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).obj x ⊗
          (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).obj x ⟶
        (colourCrystals hL hH Z c ⋙ chainPullback hL (toOutputIdentity c f)).obj z)
      (η' : (colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).obj x' ⊗
          (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).obj x' ⟶
        (colourCrystals hL hH Z c ⋙ chainPullback hL (toOutputIdentity c f)).obj z'),
      (chainPullback hL (toOutputIdentity c f)).IsUniversalArrowTo η ∧
      (chainPullback hL (toOutputIdentity c f)).IsUniversalArrowTo η' ∧
      ((colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).map u ⊗ₘ
          (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).map u) ≫ η' =
        η ≫ (colourCrystals hL hH Z c ⋙ chainPullback hL (toOutputIdentity c f)).map v := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted (X := X) hH)
  obtain ⟨η, hη⟩ := exists_productArrow hL hH hq ha hb hab h
  obtain ⟨ν⟩ := nonempty_twistedTransport_iso hH f hA hq
  obtain ⟨η, hη⟩ := exists_natTrans_whiskerLeft ν
    (Functor.isoWhiskerRight (twistedCrystalIso hL hH Y a) (toSheafColours _))
    (Functor.isoWhiskerRight (twistedCrystalIso hL hH Y b) (toSheafColours _))
    (twistedCrystalIso hL hH Z c) hη
  obtain ⟨i, i', hi⟩ := exists_fibreTransport_square (isStableCategory_twistedFibre (X := X) hH) hA
    hθ hθ' e
  exact exists_universal_square hη hi

include hθ hθ' e in
/-- The map at an output that comes from one colour only, in crystals. -/
theorem nonempty_colourCrystals_arrow_iso (hs : ∀ s, c = s)
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c ↔ i = a) :
    Nonempty (Arrow.mk ((colourCrystals hL hH Y a ⋙ chainPullback hL
        (toInputIdentity ((hf a).2 rfl))).map u) ≅
      Arrow.mk ((colourCrystals hL hH Z c ⋙ chainPullback hL (toOutputIdentity c f)).map v)) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted (X := X) hH)
  obtain ⟨ε⟩ := nonempty_colourCrystalHo_iso hL hH hq hs hf
  obtain ⟨ν⟩ := nonempty_twistedTransport_iso hH f hA hq
  obtain ⟨i, i', hi⟩ := exists_fibreTransport_square (isStableCategory_twistedFibre (X := X) hH) hA
    hθ hθ' e
  exact nonempty_arrow_iso_of_square ν
    (Functor.isoWhiskerRight (twistedCrystalIso hL hH Y a) (toSheafColours _))
    (Functor.isoWhiskerRight (twistedCrystalIso hL hH Z c) (toSheafColours _)) ε rfl rfl hi

/-- **The map at one colour of a tuple**, in crystals. -/
theorem nonempty_arrow_iso_of_positionMap (a : Fin Y.index.card)
    {x x' : (twistedIndex k H X).Fiber Y} {J J' : (twistedIndex k H X).Fiber (single (Y.colour a))}
    {m : x.1 ⟶ J.1} {m' : x'.1 ⟶ J'.1}
    (hm : (twistedIndex k H X).IsStronglyCocartesian (positionMap Y a) m)
    (hm' : (twistedIndex k H X).IsStronglyCocartesian (positionMap Y a) m')
    {u : x ⟶ x'} {g : J ⟶ J'} (e : u.1 ≫ m' = m ≫ g.1)
    (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd (positionMap Y a) a =
      some (0 : Fin 1)) :
    Nonempty (Arrow.mk ((colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity
        (f := positionMap Y a) (r := a) (s := (0 : Fin 1)) ha)).map u) ≅
      Arrow.mk ((colourCrystals hL hH (single (Y.colour a)) (0 : Fin 1) ⋙ chainPullback hL
        (toOutputIdentity (0 : Fin 1) (positionMap Y a))).map g)) :=
  nonempty_colourCrystals_arrow_iso hL hH hm hm' e (fun s => Subsingleton.elim (α := Fin 1) _ s)
    (positionMap_eq_some_iff Y a)

end SatakeTheory.MainEquivalence
