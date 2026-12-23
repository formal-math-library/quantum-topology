import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AnimatedExcision
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SliceRestrictions
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPathsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SectionsBaseChange
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SectionsDescent
import Canon.Lemmas.MainEquivalence.HorizontalSections.SectionsPrestack

/-!
# Sections near tuples of points are affine

Let a family of tuples of points of a smooth curve be given.  The sections over the points near the
tuples of an affine left fibration are affine over the family.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_relativeSections_of_tuples`: affineness.
* `MainEquivalence.isAffineMorphism_sectionsBase`: the form for prestacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace LanglandsSpectral

/-- An affine pullback of a left fibration stays affine along left fibrations. -/
theorem isAffineMorphism_pullback_comp {L Γ Y P : SSet.{u + 1}} [Quasicategory Γ]
    {g : Γ ⟶ Y} {p : P ⟶ Y} (ha : IsAffineMorphism (pullback.snd p g)) {s : L ⟶ Γ}
    (hs : leftFibrations s) : IsAffineMorphism (pullback.snd p (s ≫ g)) := by
  have : Quasicategory L := quasicategory_of_leftFibrations hs
  refine ha.of_isPullback (l := s) (l' := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ s) (by rw [Category.assoc, pullback.condition])) ?_ hs
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p g)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- **Sections near tuples under an affine are affine** when the incidence is exhausted by cuts. -/
theorem isAffineMorphism_relativeSections_of_slice {K Γ Y P : SSet.{u + 1}}
    {t : K ⟶ (tuplesDeRham X ι).points} (ht : leftFibrations (t ≫ (tuplesDeRham X ι).proj))
    {h : Γ ⟶ (incidenceDeRham X ι).left} {z : Γ ⟶ K}
    (sq : IsPullback h z (incidenceDeRham X ι).hom t) {g : Γ ⟶ Y} {p : P ⟶ Y}
    (hp : leftFibrations p) (ha : IsAffineMorphism (pullback.snd p g))
    (hcuts : ∃ (m : ℕ) (Q : ℕ → Set (Γ _⦋0⦌)),
        (∃ s : K ⟶ Γ, s ≫ z = 𝟙 K ∧ leftFibrations s ∧ Q 0 = Set.range (s.app (op ⦋0⦌))) ∧
        Q m = Set.univ ∧ (∀ i γ γ', SSet.Edge γ γ' → γ ∈ Q i → γ' ∈ Q i) ∧
        ∀ i, i < m → Q i ⊆ Q (i + 1) ∧ ∃ s : K ⟶ Γ, s ≫ z = 𝟙 K ∧ leftFibrations s ∧
          (∀ y, s.app _ y ∈ Q (i + 1)) ∧ ∀ γ ∈ Q (i + 1),
            ∃ a b : pointRing (animatedAlgebras.piZero k) (z ≫ t ≫ (tuplesDeRham X ι).proj) γ,
              IsNilpotent (a * b) ∧ ∀ γ' (e : SSet.Edge γ γ'),
                (γ' ∈ Q i ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                  (z ≫ t ≫ (tuplesDeRham X ι).proj) e).hom a)) ∧
                (γ' ∈ Set.range (s.app _) ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k)
                  (z ≫ t ≫ (tuplesDeRham X ι).proj) e).hom b))) :
    IsAffineMorphism (relativeSections z g p).hom := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory K := quasicategory_of_leftFibrations ht
  have hz : leftFibrations z := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
    (isDiscreteLeftFibration_incidenceDeRham X ι).leftFibrations
  obtain ⟨m, Q, h0, hn, hQ, hstep⟩ := hcuts
  exact isAffineMorphism_endsPushforward_of_cuts (animatedAlgebras.piZero k)
    (v := t ≫ (tuplesDeRham X ι).proj) ht isAffineMorphism_partInclusion_nilArrows_animated
    (restricts_ι_of_isNilpotent_mul_animated fun _ _ hv _ hx a _ hP hPa _ hW hw =>
      isAffineMorphism_partInclusion_of_isStronglyInitial hv hx a hP hPa hW hw)
    m _ hz _ (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp) ha Q h0 hn hQ
    hstep

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Finite ι] [Nonempty ι]

/-- **Sections near tuples of points are affine**: sections over the incidence of a family of
tuples of points of a curve of an affine left fibration. -/
theorem isAffineMorphism_relativeSections_of_tuples {K Γ Y P : SSet.{u + 1}} [Quasicategory Y]
    {t : K ⟶ (tuplesDeRham X ι).points} (ht : leftFibrations (t ≫ (tuplesDeRham X ι).proj))
    {h : Γ ⟶ (incidenceDeRham X ι).left} {z : Γ ⟶ K}
    (sq : IsPullback h z (incidenceDeRham X ι).hom t) {g : Γ ⟶ Y} {p : P ⟶ Y}
    (hp : leftFibrations p) (ha : IsAffineMorphism (pullback.snd p g)) :
    IsAffineMorphism (relativeSections z g p).hom := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have : Quasicategory K := quasicategory_of_leftFibrations ht
  have hz : leftFibrations z := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
    (isDiscreteLeftFibration_incidenceDeRham X ι).leftFibrations
  have : Quasicategory Γ := quasicategory_of_leftFibrations hz
  intro y
  obtain ⟨n, r, c, hsum, hloc⟩ := exists_incidenceCuts (t.app _ y)
  refine relativeSections.exists_isStronglyInitial_of_localisations
    (π := animatedAlgebras.piZero k) (hasLocalisations_piZero hT) (restricts_unitArrows_slice hT)
    (hasGluedAlgebras_piZero hT) ht hz hp ha y r c hsum fun j y' e he => ?_
  obtain ⟨x, hx, hxy⟩ := exists_slice_vertex y'
  let σ := altSlice.forget (SSet.const y' : Δ[0] ⟶ K)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσt : leftFibrations ((σ ≫ t) ≫ (tuplesDeRham X ι).proj) := by
    rw [Category.assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ ht
  have sq' := IsPullback.of_hasPullback z σ
  have hσz : leftFibrations (pullback.fst z σ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hσ
  have key := isAffineMorphism_relativeSections_of_slice hσt (sq'.paste_horiz sq) hp
    (isAffineMorphism_pullback_comp ha hσz)
    (hloc j _ (e.map t) he _ (σ ≫ t) x hx (congrArg (t.app _) hxy) _ _ _ (sq'.paste_horiz sq))
  refine (exists_isStronglyInitial_pointFibreProduct_iff_underObjects _ _).2 (hxy ▸ ?_)
  exact (relativeSections.exists_isStronglyInitial_underObjects_iff sq'.w rfl hσ hz hp sq' x).1
    (isAffineMorphism_iff_forall_underObjects.1 key x)

end LanglandsSpectral

namespace MainEquivalence

/-- A map of prestacks followed by the projection of its target is a left fibration. -/
theorem leftFibrations_comp_proj {k : Type u} [CommRing k] {T Y : Prestack k} (f : T ⟶ Y) :
    leftFibrations (Prestack.Hom.points f ≫ Y.proj) :=
  (congrArg (fun m => leftFibrations m) (Prestack.Hom.points_proj f)).mpr T.property

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {ι : Type u} [Finite ι] [Nonempty ι]

/-- **Sections near tuples of points are affine** over the prestack of a family of tuples. -/
theorem isAffineMorphism_sectionsBase {T Γ Y E : Prestack k} (t : T ⟶ tuplesDeRham X ι)
    {z : Γ ⟶ T} {h : Γ.points ⟶ (incidenceDeRham X ι).left}
    (sq : IsPullback h (Prestack.Hom.points z) (incidenceDeRham X ι).hom (Prestack.Hom.points t))
    (g : Γ ⟶ Y) {q : E ⟶ Y} (hq : leftFibrations (Prestack.Hom.points q))
    (ha : IsAffineMorphism (Prestack.Hom.points q)) :
    IsAffineMorphism (Prestack.Hom.points (sectionsBase z g q hq)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  exact isAffineMorphism_relativeSections_of_tuples (leftFibrations_comp_proj t) sq hq
    (ha.of_isPullback_over hq Y.property (leftFibrations_comp_proj g)
      (IsPullback.of_hasPullback _ _))

end MainEquivalence

end
