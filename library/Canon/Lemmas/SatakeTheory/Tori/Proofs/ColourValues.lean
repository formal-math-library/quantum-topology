import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves

/-!
# Orbits whose values are restrictions to tuples of points

Let the modules of a family over the operators of Hecke actions be the sheaves on local systems with
tuples of points.  An orbit of colours on a module sends representations over tuples of points to
modules.  The cases of interest are those in which a representation goes to the sheaf that it
defines on local systems: for the spectral family this holds for all representations, for the family
of a Satake map of a torus for those that are products of a family of characters with crystals.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3,
4.4.

## Main definitions and results

* `SatakeTheory.Tori.HasRestrictionValues D Y`: all representations go to their restrictions.
* `SatakeTheory.Tori.HasCharacterValues ψ D Y`: products of characters with crystals do.
* `SatakeTheory.Tori.HasRestrictionValues.hasCharacterValues`: the first implies the second.
* `SatakeTheory.Tori.HasCharacterValues.exists_equivalence`: such values correspond in two families.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite CartesianMonoidalCategory SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

/-- Equivalences out of the same infinity-category differ by an equivalence. -/
theorem exists_equivalence_comp {C M N : SSet.{u}} {f : C ⟶ M} {g : C ⟶ N} (hf : IsEquivalence f)
    (hg : IsEquivalence g) : ∃ D, IsEquivalence D ∧ AreNaturallyEquivalent f (g ≫ D) := by
  have := hf.2.1
  have := hg.2.1
  obtain ⟨_, _, G, hG, hG'⟩ := id hg
  refine ⟨G ≫ f, IsEquivalence.comp ⟨inferInstance, hg.1, g, hG'.symm, hG.symm⟩ hf, ?_⟩
  simpa only [Category.assoc, Category.id_comp] using hG.comp_right f

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {Λ : Type u} [AddCommGroup Λ] (ψ : Multiplicative Λ →* (SheafClasses BG)ˣ)
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  (D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n)))
  {colA : plainPart Q ⟶ representationFamily X BG}
  (Y : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA)

/-- The orbit `Y` sends products of characters with crystals to the restrictions to tuples. -/
def HasCharacterValues : Prop :=
  ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (_ : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)
    [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k)) {T}
    (_ : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
    (c : Labels m → Λ) {O} (_ : sheafClass O = characterClass X ψ (Labels m) (.ofAdd c)),
    AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
        fibreMap Y.orbit Y.orbit_comp _)
      ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫
        underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)

/-- The orbit `Y` sends all representations to their restrictions to tuples. -/
def HasRestrictionValues : Prop :=
  ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (_ : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (_ : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι),
    AreNaturallyEquivalent (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
      (E ≫ fibreMap Y.orbit Y.orbit_comp _)

variable {ψ D Y}

/-- Products of characters with crystals are representations. -/
theorem HasRestrictionValues.hasCharacterValues (hD : ∀ n, IsEquivalence (D n))
    (h : HasRestrictionValues D Y) : HasCharacterValues ψ D Y := by
  intro s m l E hE M hM _ hq T _ c O _
  have : Quasicategory (fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) : SSet.{u + 1}) :=
    (exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD (m + 1))).choose_spec.1.2.1
  exact ((h l hE hM).comp_left _).symm

/-- The values of `Y` factor through the restriction to tuples by an equivalence. -/
theorem HasRestrictionValues.exists_values (hD : ∀ n, IsEquivalence (D n))
    (h : HasRestrictionValues D Y) {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι) :
    ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
      (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
      (E ≫ fibreMap Y.orbit Y.orbit_comp _) := by
  obtain ⟨M, hM, hM'⟩ := exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD (m + 1))
  exact ⟨M, hM, h l hE hM'⟩

/-- The values of products of characters with crystals on homotopy categories. -/
theorem HasCharacterValues.nonempty_iso (hD : ∀ n, IsEquivalence (D n))
    (h : HasCharacterValues ψ D Y) {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (QCoh (localSystemsWithTuples X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D (m + 1) ≫ (fibre _ _).ι)
    (c : Labels.{u} m → Λ) :
    Nonempty (characterFunctor X ψ c ⋙
        (hoFunctor.map (E ≫ fibreMap Y.orbit Y.orbit_comp _)).toFunctor ≅
      characterFunctor X ψ c ⋙
        (hoFunctor.map (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)).toFunctor) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := (exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD (m + 1))).choose_spec.1.2.1
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels m)))
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (characterClass X ψ (Labels m) (.ofAdd c) : SheafClasses (spreadPrestack X BG (Labels m)))
  exact nonempty_characterFunctor_comp_iso X ψ hq hT hO (h l hE hM hq hT c hO)

/-- **The values of products of characters with crystals correspond** in two families. -/
theorem HasCharacterValues.exists_equivalence (hD : ∀ n, IsEquivalence (D n))
    (h : HasCharacterValues ψ D Y) {B : SSet.{u + 1}} {Q' : B ⟶ nerve HeckeActionOperad.{u + 1}}
    {D' : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre Q' (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
    (hD' : ∀ n, IsEquivalence (D' n)) {colB : plainPart Q' ⟶ representationFamily X BG}
    {Y' : ColourEmbedding (plainProj Q') (representationFamily.proj X BG) colB}
    (h' : HasCharacterValues ψ D' Y') {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k)) {T}
    (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
    (c : Labels m → Λ) {O} (hO : sheafClass O = characterClass X ψ (Labels m) (.ofAdd c)) :
    ∃ D, IsEquivalence D ∧ AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
        fibreMap Y.orbit Y.orbit_comp _)
      (((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
        fibreMap Y'.orbit Y'.orbit_comp _) ≫ D) := by
  obtain ⟨M, hM, hM'⟩ := exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD (m + 1))
  obtain ⟨N, hN, hN'⟩ := exists_relabelled ⟨PlainOperator.moduleObject s, m, l⟩ (hD' (m + 1))
  have := hM.2.1
  have := hN.2.1
  obtain ⟨G, hG, hG'⟩ := exists_equivalence_comp hM hN
  refine ⟨G, hG, (h l hE hM' hq hT c hO).trans (AreNaturallyEquivalent.trans ?_
    ((h' l hE hN' hq hT c hO).comp_right G).symm)⟩
  simpa only [Category.assoc] using hG'.comp_left
    ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫
      underlyingPullback (restrictToTuple X BG (Labels m)))

end SatakeTheory.Tori
