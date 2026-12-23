import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.Strata.FamilyMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata

/-!
# Pullback of sheaves along maps of labelled spaces

Pullback of sheaves along a map of spaces over the operations is, at each colour of a tuple,
pullback along the map of the points over it.  Rigidity of classes of sheaves is pulled back when
this is faithful over separate labels and has a right adjoint that respects strata.

## Main definitions and results

* `SatakeTheory.areNaturallyEquivalent_fibreMap_colourSheaf`: pullback at a colour.
* `SatakeTheory.HasLocalPush`: the condition on right adjoints.
* `SatakeTheory.isRigid_tuplePullbackHo`: rigidity.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
open SatakeTheory.LocalHecke (colourIdentity)
open LanglandsTheory.Sections (pullbackSections toFibre_fibreMap)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') [InnerFibration (sheafFamily.proj ω a)]
  [InnerFibration (sheafFamily.proj ω' a')]

/-- Maps between fibres, from maps between objects equivalent to them. -/
theorem areNaturallyEquivalent_comp_of_inverses {A A' B B' Q Q' : SSet.{u}} [Quasicategory A]
    [Quasicategory B'] [Quasicategory Q'] {t : B ⟶ A} {f : A ⟶ B} {t' : B' ⟶ A'} {f' : A' ⟶ B'}
    {F : A ⟶ A'} {P : B ⟶ B'} {s : B ⟶ Q} {s' : B' ⟶ Q'} {v : Q ⟶ Q'}
    (h : AreNaturallyEquivalent (f ≫ t) (𝟙 _)) (h' : AreNaturallyEquivalent (𝟙 _) (t' ≫ f'))
    (e : t ≫ F = P ≫ t') (e' : P ≫ s' = s ≫ v) :
    AreNaturallyEquivalent (F ≫ f' ≫ s') ((f ≫ s) ≫ v) := by
  have h₁ := h.symm.comp_right (F ≫ f' ≫ s')
  have h₂ := (h'.symm.comp_right s').comp_left (f ≫ P)
  rw [Category.id_comp, Category.assoc, reassoc_of% e] at h₁
  rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, e'] at h₂
  simpa only [Category.assoc] using h₁.trans h₂

/-- **Pullback of sheaves over a tuple is pullback at each colour.** -/
theorem areNaturallyEquivalent_fibreMap_colourSheaf (Y : FactorisationOperad.{u + 1})
    (i : Fin Y.index.card) :
    AreNaturallyEquivalent
      (fibreMap (sheafFamily.pullback g hω ha) (sheafFamily.pullback_proj g hω ha)
        (nerveEquiv.symm Y) ≫ colourSheaf hV' Y i)
      (colourSheaf hV Y i ≫ Prestack.underlyingPullback
        (operationPrestackMap hω ha hV hV' (colourIdentity Y i))) := by
  have hQ := (Prestack.isStableCategory_qcoh (colourPrestack hV' Y i)).quasicategory
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isEquivalence_fromFibre (ω := ω') (a := a') Y).2.1
  exact areNaturallyEquivalent_comp_of_inverses (fromFibre_toFibre Y) (toFibre_fromFibre Y)
    (toFibre_fibreMap _ _ _ _ _) (pullbackSections_positionSheaf hω ha hV hV' (.mk₀ Y) i)

/-- Pullback of sheaves on the points over a colour, on homotopy categories. -/
abbrev colourPullbackHo (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card) :
    StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV' Y i)) :=
  StableHomotopy.map _ _
    (Prestack.underlyingPullback (operationPrestackMap hω ha hV hV' (colourIdentity Y i)))

/-- Pullback of sheaves over a tuple, on homotopy categories. -/
abbrev tuplePullbackHo (Y : FactorisationOperad.{u + 1}) :
    StableHomotopy (isStableCategory_fibreQCat ω a Y) ⥤
      StableHomotopy (isStableCategory_fibreQCat ω' a' Y) :=
  fibreFunctor _ _ (sheafFamily.pullback_proj g hω ha) Y

/-- Pullback of sheaves over a tuple is, at each colour, pullback of the sheaf there. -/
theorem nonempty_tuplePullbackHo_comp (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card) :
    Nonempty (tuplePullbackHo hω ha Y ⋙ colourSheafHo hV' Y i ≅
      colourSheafHo hV Y i ⋙ colourPullbackHo hV hV' hω ha Y i) := by
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat ω a Y)
    (hD := Prestack.isStableCategory_qcoh _)
    (areNaturallyEquivalent_fibreMap_colourSheaf hV hV' hω ha Y i)
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ j ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

include hV hV' in
/-- Pullback of sheaves over a tuple is exact. -/
theorem isExactFunctor_tuplePullbackHo (Y : FactorisationOperad.{u + 1}) :
    IsExactFunctor (tuplePullbackHo hω ha Y) := by
  have : (Functor.pi' (colourSheafHo hV' Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV' Y
  have h' := Functor.FullyFaithful.ofFullyFaithful (Functor.pi' (colourSheafHo hV' Y))
  refine .of_comp (fun i => StableHomotopy.isExactFunctor_map.{u, u + 1}
    (preservesSmallColimits_colourSheaf hV' Y i)) h'.map_bijective fun i => ?_
  obtain ⟨j⟩ := nonempty_tuplePullbackHo_comp hV hV' hω ha Y i
  exact .of_iso j.symm ((StableHomotopy.isExactFunctor_map.{u, u + 1}
    (preservesSmallColimits_colourSheaf hV Y i)).comp (StableHomotopy.isExactFunctor_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)))

variable {hV} {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (S : LabelledSpace X hV)
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
  (hq' : IsCoCartesianFibration (sheafFamily.proj ω' a'))
  (hc : ∀ e, IsCoCartesianEdge (sheafFamily.proj ω a) e →
    IsCoCartesianEdge (sheafFamily.proj ω' a') ((sheafFamily.pullback g hω ha).app _ e))
  [AlgebraicGeometry.IsSmoothProjectiveCurve X.hom]

/-- Pullback of sheaves on the points over a colour has a right adjoint, and pushing forward what
is pulled back keeps the strata on which a sheaf vanishes. -/
def HasLocalPush (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card) : Prop :=
  ∃ (G : StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV' Y i)) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)))
    (_ : colourPullbackHo hV hV' hω ha Y i ⊣ G),
      ∀ R ≤ (Y.colour i).cluster, ∀ N, IsZero ((locusRestriction S i R R).obj N) →
        IsZero ((colourPullbackHo hV hV' hω ha Y i ⋙ G ⋙ locusRestriction S i R R).obj N)

include hq' hc in
/-- **Morphisms that split on strata**, from pushforward at each colour. -/
theorem exists_splitsOnStrata {Y : FactorisationOperad.{u + 1}}
    (hf : ∀ U : FactorisationOperad.{u + 1}, (∃ c, IsSeparateAt U c) →
      (tuplePullbackHo hω ha U).Faithful)
    (hY : ∀ i, HasLocalPush hV' hω ha S Y i)
    (N : StableHomotopy (isStableCategory_fibreQCat ω a Y)) :
    ∃ (N' : StableHomotopy (isStableCategory_fibreQCat ω a Y)) (η : N ⟶ N'),
      (hasColourStrata_sheafTransport S hq).stratification.SplitsOnStrata η ∧
        ∀ {J} (φ : J ⟶ N), (tuplePullbackHo hω ha Y).map φ = 0 → φ ≫ η = 0 := by
  let C := Functor.pi' (colourSheafHo hV Y)
  let C' := Functor.pi' (colourSheafHo hV' Y)
  have : C.IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have : C'.IsEquivalence := isEquivalence_pi'_colourSheaf hV' Y
  choose G adj hG using hY
  let M i := (colourSheafHo hV Y i).obj N
  let N' i := (G i).obj ((colourPullbackHo hV hV' hω ha Y i).obj (M i))
  let e : ∀ i, (colourSheafHo hV Y i).obj (C.objPreimage N') ≅ N' i := fun i =>
    Pi.isoApp (C.objObjPreimageIso N') i
  let η' : N ⟶ C.objPreimage N' := C.preimage fun i => (adj i).unit.app (M i) ≫ (e i).inv
  have hη' : ∀ i, (colourSheafHo hV Y i).map η' = (adj i).unit.app (M i) ≫ (e i).inv :=
    congrFun (C.map_preimage _)
  have h₀ : ∀ i, IsExactFunctor (colourSheafHo hV Y i) := fun i =>
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_colourSheaf hV Y i)
  have h₀' : ∀ i, IsExactFunctor (colourSheafHo hV' Y i) := fun i =>
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_colourSheaf hV' Y i)
  have hj := nonempty_tuplePullbackHo_comp hV hV' hω ha Y
  -- the pullback of the morphism splits
  have hs : IsSplitMono ((tuplePullbackHo hω ha Y).map η') := by
    have key : ∀ i, ∃ ρ, (colourSheafHo hV' Y i).map ((tuplePullbackHo hω ha Y).map η') ≫ ρ =
        𝟙 _ := fun i => by
      obtain ⟨j⟩ := hj i
      have h := j.hom.naturality η'
      dsimp only [Functor.comp_map] at h
      refine ⟨j.hom.app _ ≫ (colourPullbackHo hV hV' hω ha Y i).map (e i).hom ≫
        (adj i).counit.app _ ≫ j.inv.app N, ?_⟩
      rw [reassoc_of% h, hη', Functor.map_comp_assoc, ← Functor.map_comp_assoc _ (e i).inv,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Adjunction.left_triangle_components_assoc]
      exact j.hom_inv_id_app N
    choose ρ hρ using key
    refine ⟨⟨C'.preimage ρ, C'.map_injective (funext fun i => ?_)⟩⟩
    rw [C'.map_comp, C'.map_id]
    exact (congrArg (_ ≫ ·) (congrFun (C'.map_preimage ρ) i)).trans (hρ i)
  refine ⟨_, η', fun {U} r hr ⟨c, hc', hcl⟩ => ⟨?_, fun h => ?_⟩,
    fun {J} φ hφ => C.map_injective (funext fun i => ?_)⟩
  · have := hf U ⟨c, hc', hcl⟩
    obtain ⟨i⟩ := nonempty_fibreTransport_comp_fibreFunctor _ _ (sheafFamily.pullback_proj g hω ha)
      hq hq' hc r
    have : Mono ((fibreTransport hq' _ r).map ((tuplePullbackHo hω ha Y).map η')) := inferInstance
    exact (tuplePullbackHo hω ha U).mono_of_mono_map
      (@mono_of_mono_fac _ _ _ _ _ _ _ _ (@mono_comp _ _ _ _ _ (i.hom.app N) inferInstance _ this)
        (i.hom.naturality η'))
  · obtain ⟨i, R, D, hrR, hRD, hD⟩ := hr.exists_restrictsTo hc'
    obtain rfl : D = R := le_antisymm (fun {i j} hij => by
      obtain ⟨t, ht, -, hR, hD'⟩ := hrR.exists_label
      obtain rfl := hc' t
      have h' := (hD' i j).2 hij
      rw [hcl] at h'
      exact (hR i j).1 h') hRD
    obtain ⟨G', hG₁, hG₂, ⟨j⟩⟩ := exists_functor_restrict S hq hrR
    exact .of_full_of_faithful_of_isZero G' _ (((hG i D hD _ ((hG₂.isZero h).of_iso
      (j.symm.app N))).of_iso ((locusRestriction S i D D).mapIso (e i))).of_iso (j.app _))
  · obtain ⟨j⟩ := hj i
    have : (colourPullbackHo hV hV' hω ha Y i).map ((colourSheafHo hV Y i).map φ) = 0 := by
      refine (NatIso.naturality_1 j φ).symm.trans ?_
      rw [Functor.comp_map, hφ, (h₀' i).map_zero, zero_comp, comp_zero]
    change (colourSheafHo hV Y i).map (φ ≫ η') = (colourSheafHo hV Y i).map 0
    have h₁ : IsExactFunctor (colourPullbackHo hV hV' hω ha Y i) :=
      StableHomotopy.isExactFunctor_map.{u, u + 1}
        (Prestack.preservesSmallColimits_underlyingPullback_field _)
    have h₂ : (colourSheafHo hV Y i).map φ ≫ (adj i).unit.app (M i) = 0 :=
      ((adj i).homEquiv _ _).symm.injective (by
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, this,
          zero_comp, h₁.map_zero])
    change (colourSheafHo hV Y i).map (φ ≫ η') = (colourSheafHo hV Y i).map 0
    rw [Functor.map_comp, hη', reassoc_of% h₂, zero_comp, (h₀ i).map_zero]

include hc in
/-- **Rigidity is pulled back** along a map of labelled spaces, from conditions at each colour. -/
theorem isRigid_tuplePullbackHo {hV' : leftFibrations (lift ω' a')} (S' : LabelledSpace X hV')
    (hf : ∀ U : FactorisationOperad.{u + 1}, (∃ c, IsSeparateAt U c) →
      (tuplePullbackHo hω ha U).Faithful)
    (hY : ∀ (Y : FactorisationOperad.{u + 1}) i, HasLocalPush hV' hω ha S Y i)
    {𝒥 𝒩 : ∀ Y, ObjectProperty (StableHomotopy (isStableCategory_fibreQCat ω' a' Y))}
    [∀ Y, (𝒥 Y).IsClosedUnderIsomorphisms]
    (h𝒩 : (hasColourStrata_sheafTransport S' hq').stratification.IsClosedOnStrata 𝒩)
    (hr : (hasColourStrata_sheafTransport S' hq').stratification.IsRigid 𝒥 𝒩) :
    (hasColourStrata_sheafTransport S hq).stratification.IsRigid
      (fun Y => (𝒥 Y).inverseImage (tuplePullbackHo hω ha Y))
      fun Y => (𝒩 Y).inverseImage (tuplePullbackHo hω ha Y) :=
  (hasColourStrata_sheafTransport S hq).isRigid_inverseImage (hasColourStrata_sheafTransport S' hq')
    (isExactFunctor_tuplePullbackHo hV hV' hω ha)
    (fun f _ => nonempty_fibreTransport_comp_fibreFunctor _ _ _ hq hq' hc f)
    (exists_splitsOnStrata hV' hω ha S hq hq' hc hf (hY _)) h𝒩 hr

end SatakeTheory

end
