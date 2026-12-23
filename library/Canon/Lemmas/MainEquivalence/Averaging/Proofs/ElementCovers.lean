import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.LineImages.CompletedLine
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints

/-!
# Covers with an element of a functor

Let the points of a prestack cover a locus of another one.  Then its points with an element of a
functor over their algebras cover the pairs of an element and a point of the locus.  If they are
natural points of a scheme, those with a point of a second scheme cover the pairs of points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.timesFunctorPair`: the pairs over a prestack, with
  `SatakeTheory.MainEquivalence.isLocusCover_timesFunctorPair`.
* `SatakeTheory.MainEquivalence.timesFunctorPoint`: the pairs of points of schemes, with
  `SatakeTheory.MainEquivalence.isLocusCover_timesFunctorPoint`.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_prodSnd`: universal arrows to crystals of
  the second factor.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {S B : ClassicalPrestack k} (T : CommAlgCat.{u} k ⥤ Type u)
  (Φ : S.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- The element and the image of the point. -/
def timesFunctorPair :
    (timesFunctor S T).toBasedCategory ⥤ᵇ ((ofFunctor T).prod B).toBasedCategory :=
  prodLift (elementsPoint S T) ((timesFunctorProj S T).comp Φ)

variable {Φ}

private theorem bijective_map_timesFunctorPair
    (h : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) (a b : (timesFunctor S T).obj) :
    Function.Bijective ((timesFunctorPair T Φ).map : (a ⟶ b) → _) := by
  refine ⟨fun f g e => CategoryOfElements.ext _ _ _ ((h _ _).1 ?_), fun m => ?_⟩
  · exact congrArg (prodSnd _ _).map e
  · obtain ⟨f, hf⟩ := (h a.1 b.1).2 m.snd
    let g : S.p.obj a.1 ⟶ S.p.obj b.1 := m.fst.1
    have hm : B.p.IsHomLift g (Φ.map f) := hf ▸ FiberProductPoint.isHomLift_snd m
    have := (Φ.isHomLift_iff g f).1 hm
    have e : g = S.p.map f := IsHomLift.eq_of_isHomLift S.p g f
    exact ⟨CategoryOfElements.homMk a b f ((congrArg (fun g => T.map g a.2) e).symm.trans m.fst.2),
      FiberProductPoint.Hom.ext (CategoryOfElements.ext T _ _ e.symm) hf⟩

private theorem smooth_comp_eqToHom {A B B' : CommAlgCat.{u} k} (h : B = B') {n : A ⟶ B}
    {q : PrimeSpectrum A} (hn : n.hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap n.hom.toRingHom)) :
    (n ≫ eqToHom h).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap (n ≫ eqToHom h).hom.toRingHom) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id]

private theorem coversLocus_timesFunctorPair {Z : Set B.obj} (h : CoversLocus Φ Z) :
    CoversLocus (timesFunctorPair T Φ) {x | x.snd ∈ Z} where
  mem b hb := h.mem b.1 hb
  exists_smooth x hx hred p := by
    obtain ⟨⟨R, t⟩, y, i, hi⟩ := x
    obtain rfl : B.p.obj y = R := FiberProductPoint.base_eq
      (⟨⟨R, t⟩, y, i, hi⟩ : FiberProductPoint (ofFunctor T).toFinal B.toFinal)
    obtain ⟨b, m, hm⟩ := h.exists_smooth y hx hred p
    let f : B.p.obj y ⟶ S.p.obj b := B.p.map m ≫ eqToHom (Φ.w_obj b)
    let x : ((ofFunctor T).prod B).obj := ⟨⟨B.p.obj y, t⟩, y, i, hi⟩
    let z : (timesFunctor S T).obj := ⟨b, T.map f t⟩
    let g : x.fst ⟶ ((timesFunctorPair T Φ).obj z).fst := ⟨f, rfl⟩
    obtain ⟨n, hn, -⟩ := exists_prod_hom_of_isHomLift (P := x) (Q := (timesFunctorPair T Φ).obj z)
      f g m (IsHomLift.map (ofFunctor T).p g)
      ((IsHomLift.lift_comp_eqToHom_iff ..).2 (IsHomLift.map B.p m))
    have e : ((ofFunctor T).prod B).p.map n = f := congrArg Subtype.val hn
    refine ⟨z, n, ?_⟩
    rw [e]
    exact smooth_comp_eqToHom (Φ.w_obj b) hm

/-- **Pairs of an element and a point of a covered locus** are covered. -/
theorem isLocusCover_timesFunctorPair [CharZero k] {O : Set B.obj} (h : IsLocusCover Φ O) :
    IsLocusCover (timesFunctorPair T Φ) {x | x.snd ∈ O} := by
  obtain ⟨⟨Z, hZ, hc⟩, hb⟩ := h
  exact ⟨⟨_, hZ.preimage (prodSnd (ofFunctor T) B), coversLocus_timesFunctorPair T hc⟩,
    bijective_map_timesFunctorPair T hb⟩

variable (Φ) in
/-- Pairs with an element of another functor. -/
theorem timesFunctorPair_comp_timesMap {T'} (v : T ⟶ T') :
    (timesFunctorPair T Φ).comp (timesMap (ofFunctorMap v) B) =
      (timesFunctorIncl S v).comp (timesFunctorPair T' Φ) :=
  rfl

variable (Q : Over (Spec (.of k))) {Y : Over (Spec (.of k))} (y : NaturalPoint S Y)

/-- A point of a scheme and a natural point of another one. -/
def timesFunctorPoint :
    NaturalPoint (timesFunctor S ((Scheme.schemePoints (.of k)).obj Q)) (Q ⨯ Y) where
  app x := prod.lift x.2 (y.app x.1)
  map_app f := (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift f.2 (y.map_app f.1))

variable {y}

private theorem bijective_map_timesFunctorPoint
    (h : ∀ a b, Function.Bijective (y.functor.map : (a ⟶ b) → _))
    (a b : (timesFunctor S ((Scheme.schemePoints (.of k)).obj Q)).obj) :
    Function.Bijective ((timesFunctorPoint Q y).functor.map : (a ⟶ b) → _) := by
  refine ⟨fun f g e => CategoryOfElements.ext _ _ _ ((h _ _).1 (Subtype.ext ?_)), fun m => ?_⟩
  · exact (congrArg Subtype.val e :)
  · have hm : prod.lift ((algSpec (.of k)).map (Quiver.Hom.op m.1) ≫ a.2)
        ((algSpec (.of k)).map (Quiver.Hom.op m.1) ≫ y.app a.1) = prod.lift b.2 (y.app b.1) :=
      (prod.comp_lift _ _ _).symm.trans m.2
    have h₁ := (prod.lift_fst _ _).symm.trans ((congrArg (· ≫ prod.fst) hm).trans
      (prod.lift_fst _ _))
    have h₂ := (prod.lift_snd _ _).symm.trans ((congrArg (· ≫ prod.snd) hm).trans
      (prod.lift_snd _ _))
    obtain ⟨f, hf⟩ := (h a.1 b.1).2 ⟨m.1, h₂⟩
    have e : S.p.map f = m.1 := congrArg Subtype.val hf
    exact ⟨CategoryOfElements.homMk a b f ((congrArg (fun g : S.p.obj a.1 ⟶ S.p.obj b.1 =>
      (algSpec (.of k)).map g.op ≫ a.2) e).trans h₁), Subtype.ext e⟩

private theorem coversLocus_timesFunctorPoint {Z : Set (schemeFunctor Y).obj}
    (h : CoversLocus y.functor Z) : CoversLocus (timesFunctorPoint Q y).functor
      {x | (schemeMap (prod.snd : Q ⨯ Y ⟶ Y)).obj x ∈ Z} where
  mem b hb := by
    have e : (schemeMap prod.snd).obj ((timesFunctorPoint Q y).functor.obj b) =
        y.functor.obj b.1 :=
      Sigma.ext rfl (heq_of_eq (prod.lift_snd b.2 (y.app b.1)))
    exact (congrArg (· ∈ Z) e).mpr (h.mem b.1 hb)
  exists_smooth x hx hred p := by
    obtain ⟨b, m, hm⟩ := h.exists_smooth _ hx hred p
    refine ⟨⟨b, (algSpec (.of k)).map m.1.op ≫ x.2 ≫ prod.fst⟩, ⟨m.1, ?_⟩, hm⟩
    have h₂ : (algSpec (.of k)).map m.1.op ≫ x.2 ≫ prod.snd = y.app b := m.2
    refine Limits.prod.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans (prod.lift_fst _ _).symm
    · exact (Category.assoc _ _ _).trans (h₂.trans (prod.lift_snd _ _).symm)

/-- **Pairs of a point of a scheme and one of a covered locus** are covered. -/
theorem isLocusCover_timesFunctorPoint [CharZero k] {O : Set (schemeFunctor Y).obj}
    (h : IsLocusCover y.functor O) : IsLocusCover (timesFunctorPoint Q y).functor
      {x | (schemeMap (prod.snd : Q ⨯ Y ⟶ Y)).obj x ∈ O} := by
  obtain ⟨⟨Z, hZ, hc⟩, hb⟩ := h
  exact ⟨⟨_, hZ.preimage (schemeMap prod.snd), coversLocus_timesFunctorPoint Q hc⟩,
    bijective_map_timesFunctorPoint Q hb⟩

/-- **Universal arrows over a second factor** pass from the points of a scheme to those of a
prestack with a common cover. -/
theorem exists_isUniversalArrowTo_prodSnd [CharZero k] {O : Set B.obj}
    {U : Set (schemeFunctor Y).obj} (hΦ : IsLocusCover Φ O) (hy : IsLocusCover y.functor U)
    {M : Crystals ((schemeFunctor Q).prod B)} {N : Crystals B}
    {M₀ : Crystals (schemeFunctor (Q ⨯ Y))} {N₀ : Crystals (schemeFunctor Y)}
    (hM : ZeroOver {x : ((schemeFunctor Q).prod B).obj | x.snd ∈ O} M) (hN : ZeroOver O N)
    (hM₀ : ZeroOver {x | (schemeMap (prod.snd : Q ⨯ Y ⟶ Y)).obj x ∈ U} M₀) (hN₀ : ZeroOver U N₀)
    (i : Nonempty ((crystalPullback (timesFunctorPair _ Φ)).obj M ≅
      (crystalPullback (timesFunctorPoint Q y).functor).obj M₀))
    (j : Nonempty ((crystalPullback Φ).obj N ≅ (crystalPullback y.functor).obj N₀))
    {η₀ : M₀ ⟶ (crystalPullback (schemeMap prod.snd)).obj N₀}
    (hη₀ : (crystalPullback _).IsUniversalArrowTo η₀) :
    ∃ η : M ⟶ (crystalPullback (prodSnd (schemeFunctor Q) B)).obj N,
      (crystalPullback _).IsUniversalArrowTo η := by
  have h₁ : (timesFunctorPair _ Φ).comp (prodSnd (schemeFunctor Q) B) =
      (timesFunctorProj S ((Scheme.schemePoints (.of k)).obj Q)).comp Φ := rfl
  have h₂ : (timesFunctorPoint Q y).functor.comp (schemeMap prod.snd) =
      (timesFunctorProj S ((Scheme.schemePoints (.of k)).obj Q)).comp y.functor :=
    ofFunctor_based_ext fun z => Sigma.ext rfl (heq_of_eq (prod.lift_snd z.2 (y.app z.1)))
  exact exists_isUniversalArrowTo_of_covers h₁ h₂ hΦ (isLocusCover_timesFunctorPair _ hΦ) hy
    (isLocusCover_timesFunctorPoint Q hy) hM hN hM₀ hN₀ i j hη₀

end SatakeTheory.MainEquivalence

end
