import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledRetracts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PartsOffPoints

/-!
# The sheaf of a Hecke colour with one label

A Hecke colour acts by a kernel on the pairs of bundles that agree off the zeros of a section of a
line bundle, if the zeros have labels.  If they have no other labels over any smooth domain, then
the kernel is a retract of the sheaf of the colour on labelled chains there.  One zero has no other
label.

## Main results

* `SatakeTheory.MainEquivalence.exists_extended_labels`: the chains of pairs over an extension.
* `SatakeTheory.MainEquivalence.isLabelledRetract_of_forall_eq`: labels that are known.
* `SatakeTheory.MainEquivalence.isLabelledRetract_of_hasZeros`: one label.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry LanglandsSpectral LanglandsTheory
open InfinityCat MainEquivalence SSet SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)

/-- Over an integral base two lists of zeros of a section, counted with multiplicities, of at most
one member are equal. -/
theorem MainEquivalence.SectionOfLine.HasZeros.eq_of_subsingleton {k : Type u} [Field k]
    {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [IsIntegral S.left]
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {ι κ : Type*} [Fintype ι]
    [Subsingleton ι] [Fintype κ] [Subsingleton κ] {y : ι → (S ⟶ X)} {x : κ → (S ⟶ X)}
    (hy : s.HasZeros y) (hx : s.HasZeros x) (i : ι) (j : κ) : y i = x j := by
  have := L.flat
  have := L.surjective
  have e := graphsIdeal_comp_equiv
    (equivOfSubsingletonOfSubsingleton (fun _ : Unit => j) fun _ => ()) x
  obtain ⟨i', hi'⟩ := exists_eq_of_graphsIdeal_le y (y := x j)
    ((Scheme.IdealSheafData.eq_of_comap_eq L.proj.left (hy.trans hx.symm)).trans e.symm).le
  exact (congrArg y (Subsingleton.elim _ _)).trans hi'

namespace SatakeTheory.MainEquivalence

section Labels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {f : S ⟶ R}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → (testScheme S ⟶ X)} {z' : Fin ρ.tgt.size → (testScheme R ⟶ X)}

/-- **Chains of pairs over an extension of the base**: if the zeros of the pulled back section are
those over the base, the chains of pairs over the extension are those over the base. -/
theorem exists_extended_labels (hz : ∀ i, z' i = testHom f ≫ z i)
    (h : (s.pullback (X ◁ testHom f)).HasZeros fun i => z' (l i))
    {d : graphsComplement (fun i => z (l i)) ⟶ s.part}
    {hd : d ≫ lift s.partToCurve s.partToBase = graphsComplementι fun i => z (l i)}
    {V : ClassicalPrestack k} {r : V.toBasedCategory ⥤ᵇ (stepTarget l L).toBasedCategory}
    {c : (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory ⥤ᵇ V.toBasedCategory}
    (α : labelledPairs L d hd ⟶ c.comp r)
    {Q : ∀ {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ testScheme R} {q : U ⟶ s.part},
      IsPullback q p s.partToBase (testHom f) →
        ((rootedPairsOff L p (q ≫ s.partToCurve)).toBasedCategory ⥤ᵇ V.toBasedCategory) → Prop}
    (hQ : ∀ {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ testScheme R} {q : U ⟶ s.part}
      (hq : IsPullback q p s.partToBase (testHom f)),
        Q hq ((extendPairs L hq s.partToCurve).comp c)) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (p : U ⟶ testScheme R) (q : U ⟶ s.part)
      (hq : IsPullback q p s.partToBase (testHom f)) (d : graphsComplement (fun i => z' (l i)) ≅ U)
      (hd : d.hom ≫ lift (q ≫ s.partToCurve) p = graphsComplementι _)
      (c : (rootedPairsOff L p (q ≫ s.partToCurve)).toBasedCategory ⥤ᵇ V.toBasedCategory)
      (_ : labelledPairs L d.hom hd ⟶ c.comp r), Q hq c := by
  obtain ⟨e, he, he'⟩ := h.isComplement
  have := s.mono_lift_part
  obtain ⟨β⟩ := nonempty_labelledPairs_hom L
    (IsPullback.of_hasPullback s.partToBase (testHom f)) hz d hd e he'
  exact ⟨_, _, _, .of_hasPullback _ _, asIso e, he', _, β ≫ BasedCategory.whiskerLeft _ α, hQ _⟩

end Labels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

/-- **The sheaf of a colour whose labels are known** on the pairs of bundles that agree off the
zeros of a section is a retract of the sheaf of the colour on labelled chains. -/
theorem isLabelledRetract_of_forall_eq {n t : ℕ} {e : Fin (n + 1) → Fin t}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    {z : Fin t → ((algSpec (.of k)).obj (op S) ⟶ X)}
    (hz : ∀ {R : CommAlgCat.{u} k} (f : S ⟶ R) (z' : Fin t → (testScheme R ⟶ X)),
      Algebra.Smooth k R → IsDomain R →
        (s.pullback (X ◁ testHom f)).HasZeros (fun i => z' (actionLabels.{u} e i)) →
          ∀ i, z' i = testHom f ≫ z i)
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ s.part}
    {hd : d.hom ≫ lift s.partToCurve s.partToBase =
      graphsComplementι fun i => z (actionLabels.{u} e i)}
    {c : (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory ⥤ᵇ
      (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} e))) :
    IsLabelledRetract hG e hv₀ s ((colourPullback (deRhamMap c)).obj
      ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) := by
  intro R f z' hR hR' h _
  exact exists_extended_labels (L := L) (ρ := mapOperation (colourAction.{u + 1} n e))
    (l := actionLabels.{u} e) (z := z) (z' := z') (hz f z' hR hR' h) h α fun hq =>
      ⟨.ofIso (eqToIso (Functor.congr_obj (colourPullback_deRhamMap_comp _ c).symm _))⟩

/-- **The sheaf of a colour with one label** on the pairs of bundles that agree off the zero of a
section is a retract of the sheaf of the colour on labelled chains. -/
theorem isLabelledRetract_of_hasZeros {e : Fin (0 + 1) → Fin 1}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀)
    {z : Fin 1 → ((algSpec (.of k)).obj (op S) ⟶ X)}
    (hz : s.HasZeros fun _ : PUnit.{u + 1} => z 0)
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ s.part}
    {hd : d.hom ≫ lift s.partToCurve s.partToBase =
      graphsComplementι fun i => z (actionLabels.{u} e i)}
    {c : (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory ⥤ᵇ
      (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L (ρ := mapOperation (colourAction.{u + 1} 0 e)) (z := z) d.hom hd ⟶
      c.comp (chainRoots L (isStep_colourAction.{u} e))) :
    IsLabelledRetract hG e hv₀ s ((colourPullback (deRhamMap c)).obj
      ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) := by
  refine isLabelledRetract_of_forall_eq hG hv₀ (fun {R} f z' _ _ h i => ?_) α
  have : IsIntegral (testScheme R).left := inferInstanceAs (IsIntegral (Spec (.of R)))
  have : Subsingleton (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Subsingleton (ULift (Fin 1)))
  exact (congrArg z' (Subsingleton.elim (α := Fin 1) i _)).trans ((h.eq_of_subsingleton
    (hz.pullback (testHom f)) ⟨0⟩ PUnit.unit).trans
      (congrArg (testHom f ≫ z ·) (Subsingleton.elim 0 i)))

end SatakeTheory.MainEquivalence
