import Canon.Lemmas.MainEquivalence.Contraction.InverseImageTorsion
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.Crystals.OpenParts
import Canon.Lemmas.MainEquivalence.PrincipalSteps.DifferencePart
import Canon.Lemmas.MainEquivalence.PrincipalSteps.FlatVanishing
import Canon.Lemmas.MainEquivalence.PrincipalSteps.PrincipalBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.StratumMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.MainEquivalence.PrincipalStep

/-!
# Lower bounds for crystals on one stratum

Let a crystal vanish on an open part `U` of a prestack in groupoids and have no maps to the crystals
that vanish on a larger one `V`.  If `V` comes from `U` by a step with `N` principal pieces, the
bounds of the crystal on the charts in `V` are bounds on all charts up to `N - 1`.

## Main results

* `SatakeTheory.MainEquivalence.isCarriedBy_differencePart`
* `SatakeTheory.MainEquivalence.isZero_chartModule_of_isPrincipalStep`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {U V : ObjectProperty X.obj}

/-- **A crystal on one stratum is carried by it.** -/
theorem isCarriedBy_differencePart (hV : ∀ {a b : X.obj}, (a ⟶ b) → V a → V b)
    {S : Set X.obj} (hU' : CutOut X (avoiding X {a | U a}) {a | U a}) (hV' : CutOut X S {a | V a})
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : ZeroOver {a | U a} M)
    (hM' : ∀ Z : StableHomotopy (isStableCategory_qcoh X.deRham), ZeroOver {a | V a} Z →
      ∀ f : M ⟶ Z, f = 0) :
    IsCarriedBy (restrictPointsι X (differencePart U V) (differencePart_of_hom hV)) M := by
  intro Z hZ f
  have h := bijective_pullback_stratum (Φ := restrictPointsι X (differencePart U V)
    (differencePart_of_hom hV)) hV hU' hV' (coversLocus_restrictPointsι (differencePart_of_hom hV))
    (fun b => b.property.2)
    (fun _ _ _ => ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    hM hM' Z
  exact h.1 (hZ.eq_of_tgt _ _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The modules of a crystal vanish smooth locally.** -/
theorem isZero_chartModule_of_smooth {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (h : ∀ p : PrimeSpectrum (X.p.obj w), ∃ (y : X.obj) (_ : Algebra.Smooth k (X.p.obj y))
      (g : w ⟶ y), (X.p.map g).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map g).hom.toRingHom) ∧
          IsZero ((chartModule y).obj F)) : IsZero ((chartModule w).obj F) := by
  choose y hy g hg hp hF using h
  let _ (p : PrimeSpectrum (X.p.obj w)) := (X.p.map (g p)).hom.toRingHom.toAlgebra
  have (p : PrimeSpectrum (X.p.obj w)) : IsScalarTower k (X.p.obj w) (X.p.obj (y p)) :=
    .of_algebraMap_eq fun r => ((X.p.map (g p)).hom.commutes r).symm
  have (p : PrimeSpectrum (X.p.obj w)) : Algebra.Smooth (X.p.obj w) (X.p.obj (y p)) := hg p
  let _ := functionsModule (k := k) ((chartModule w).obj F)
  have := MainEquivalence.subsingleton_of_forall_tensorProduct (M := (chartModule w).obj F)
    (fun p => X.p.obj (y p)) (fun p => ⟨p, hp p⟩) fun p => by
      obtain ⟨i⟩ := nonempty_chartModule_iso (g p) (hg p)
      have : Subsingleton ((inverseImage k (X.p.obj w) (X.p.obj (y p))).obj
        ((chartModule w).obj F)) := ModuleCat.subsingleton_of_isZero ((hF p).of_iso (i.app F))
      exact (inverseImageFunctions _).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **Lower bounds from principal open parts of a chart** that contain a stratum. -/
theorem isZero_chartModule_of_away (hV : ∀ {a b : X.obj}, (a ⟶ b) → V a → V b)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : IsCarriedBy (restrictPointsι X (differencePart U V) (differencePart_of_hom hV)) M)
    {b : X.obj} [Algebra.Smooth k (X.p.obj b)] (hl : X.HasInfinitesimalLifting b)
    (hb : ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : b ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {N : ℕ} {f : Fin N → X.p.obj b}
    (hf : ∀ (y : X.obj) (g : b ⟶ y) (i : Fin N), IsUnit ((X.p.map g).hom (f i)) → V y)
    (hf' : ∀ (y : X.obj) (g : b ⟶ y), differencePart U V y →
      (Ideal.span (Set.range f)).map (X.p.map g).hom = ⊤) {c : ℤ}
    (hc : ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], X.HasInfinitesimalLifting w → V w →
      ∀ m < c, IsZero ((chartModule w).obj (M⟦m⟧))) {m : ℤ} (hm : m < c + 1 - N) :
    IsZero ((chartModule b).obj (M⟦m⟧)) := by
  choose y g e hg using fun i => X.exists_lift_iso b (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (X.p.obj b) (Localization.Away (f i))))
  let _ (i : Fin N) := (X.p.map (g i)).hom.toRingHom.toAlgebra
  have (i : Fin N) : IsScalarTower k (X.p.obj b) (X.p.obj (y i)) :=
    .of_algebraMap_eq fun r => ((X.p.map (g i)).hom.commutes r).symm
  have (i : Fin N) : IsLocalization.Away (f i) (X.p.obj (y i)) :=
    IsLocalization.isLocalization_of_algEquiv (.powers (f i)) (AlgEquiv.ofRingEquiv
      (f := (CommAlgCat.algEquivOfIso (e i)).toRingEquiv) fun r =>
        (congrArg (fun g => g.hom r) (hg i)).symm : Localization.Away (f i) ≃ₐ[_] X.p.obj (y i))
  have hs (i : Fin N) : Algebra.Smooth (X.p.obj b) (X.p.obj (y i)) := .of_isLocalization_Away (f i)
  have (i : Fin N) : Algebra.Smooth k (X.p.obj (y i)) := .comp k (X.p.obj b) _
  have := CoarseFunctor.Spencer.isNoetherianRing_differentialOperators (k := k) (R := X.p.obj b)
  let I (i : Fin N) := inverseImage k (X.p.obj b) (X.p.obj (y i))
  have h := isGE_of_away f (S := fun i => X.p.obj (y i)) (Q := (chartComplex b).obj M) (a := c)
    (fun i j hj => ?_) fun K hK φ =>
      hM.eq_zero hb (fun a n => hf' _ n a.property) (fun i => powerTorsion_iff.2 fun j =>
        IsInverseImage.exists_pow_smul_eq_zero (φ := (X.p.map (g i)).hom) ⟨Iso.refl _⟩
          inferInstance (hK i j)) φ
  · obtain ⟨i⟩ := nonempty_chartModule_shift_iso b M m
    exact ((isGE_iff _ _).1 h m (by simpa using hm)).of_iso i
  · obtain ⟨i₁⟩ := nonempty_chartModule_shift_iso b M j
    obtain ⟨i₂⟩ := nonempty_chartModule_iso (g i) (hs i)
    exact (hc (y i) (hl.away (g i) (f i) (e i) (hg i)) (hf _ (g i) i
      (IsLocalization.Away.algebraMap_isUnit (S := X.p.obj (y i)) (f i))) j hj).of_iso
        ((I i).mapIso i₁.symm ≪≫ i₂.app (M⟦j⟧))

/-- **Lower bounds on deeper strata**: a crystal on one stratum that is bounded below on the charts
in the larger open part is so on all charts. -/
theorem isZero_chartModule_of_isPrincipalStep [IsAlgClosed k] (hU : X.IsOpenPart U)
    (hV : X.IsOpenPart V) (hX : ∀ a : X.obj, IsReduced (X.p.obj a) →
      ∃ x : X.obj, Algebra.FiniteType k (X.p.obj x) ∧ Nonempty (x ⟶ a))
    (hb : ∀ (b : X.obj) (_ : Algebra.Smooth k (X.p.obj b)), X.HasInfinitesimalLifting b →
      ∀ x : X.obj, ∃ (d : X.obj) (m : x ⟶ d) (n : b ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {N : ℕ} (h : X.IsPrincipalStep N U V) {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ZeroOver {a | U a} M) (hM' : ∀ Z : StableHomotopy (isStableCategory_qcoh X.deRham),
      ZeroOver {a | V a} Z → ∀ f : M ⟶ Z, f = 0) {c : ℤ}
    (hc : ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], X.HasInfinitesimalLifting w → V w →
      ∀ m < c, IsZero ((chartModule w).obj (M⟦m⟧))) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    (hw : X.HasInfinitesimalLifting w) {m : ℤ} (hm : m < c + 1 - N) :
    IsZero ((chartModule w).obj (M⟦m⟧)) := by
  refine isZero_chartModule_of_smooth fun p => ?_
  obtain ⟨y, g, hg, hp, f, hf⟩ := h w p
  have hy : Algebra.Smooth k (X.p.obj y) :=
    let := (X.p.map g).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj y) :=
      .of_algebraMap_eq fun r => ((X.p.map g).hom.commutes r).symm
    have : Algebra.Smooth (X.p.obj w) (X.p.obj y) := hg
    .comp k (X.p.obj w) _
  have hl := CoarseFunctor.hasInfinitesimalLifting_of_smooth hw g hg
  refine ⟨y, hy, g, hg, hp, isZero_chartModule_of_away hV.of_hom (isCarriedBy_differencePart
    hV.of_hom (hU.cutOut hX) (hV.cutOut hX) hM hM') hl (hb y hy hl)
    (fun z n i hi => (hf z n).1 ⟨i, hi⟩) (fun z n hz => map_eq_top_of_differencePart hU hV
      (fun z n hz hVz hUz => ?_) n hz) hc hm⟩
  obtain ⟨i, hi⟩ := (hf z n).2 hz hVz hUz
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)) hi

end SatakeTheory.MainEquivalence

end
