import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingMem
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.PrRLimits.PullbackPresentable

/-!
# Affine opens of fibre products by paths

Let `P`, `Q` and `R` be upward closed sets of points of left fibrations `X`, `U` and `V` over a
base with pushouts and an initial object, each with a strongly initial point, and let `f` and `g`
carry `P` and `Q` into `R`.  Then the points of the fibre product by paths whose projections lie
in `P` and `Q` have a strongly initial one: no separation of `V` is needed, as only paths inside
`R` occur.  It is obtained by pushouts from the three initial points, so it lies over every set of
vertices of the base that is closed under pushouts and holds the initial object and their images.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pairsIn`: pairs over the base.
* `DerivedGeometry.exists_isStronglyInitial_pairsIn_mem`,
  `DerivedGeometry.exists_isStronglyInitial_pathsIn_mem`: where they lie.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.InfinityCat SatakeTheory.RankOne.InfinityCat

variable {B : SSet.{u}} [Quasicategory B]

section Mem

variable (Φ : Set (B _⦋0⦌))
  (hΦ : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ B, (∀ i, σ.app _ i ∈ Φ) →
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧ (altSlice.forget σ).app _ c ∈ Φ)
  {o : B _⦋0⦌} (ho : IsStronglyInitial o) (hoΦ : o ∈ Φ)

include hΦ ho hoΦ

/-- Pairs over the base of points of two corepresented left fibrations are corepresented, by a
point over `Φ` if the two are. -/
theorem exists_isStronglyInitial_pairsIn_mem {X U : SSet.{u}} {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {P : Set (X _⦋0⦌)} {Q : Set (U _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌,
      IsStronglyInitial a ∧ p.app _ a.1 ∈ Φ)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U Q : SSet.{u}) _⦋0⦌,
      IsStronglyInitial b ∧ q.app _ b.1 ∈ Φ) :
    ∃ w : (InfinityCat.fullSubcomplex (pullback p q)
        {z | (pullback.fst p q).app _ z ∈ P ∧ (pullback.snd p q).app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w ∧ (pullback.fst p q ≫ p).app _ w.1 ∈ Φ := by
  obtain ⟨a, ha, haΦ⟩ := hP
  obtain ⟨b, hb, hbΦ⟩ := hQ
  obtain ⟨a₀, b₀, h, ha₀, -⟩ := exists_isPullback_fullSubcomplex_ι (IsPullback.of_hasPullback p q) P
    Q
  obtain ⟨w, hw, hwΦ⟩ := exists_isStronglyInitial_of_isPullback_mem Φ hΦ
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι P hPu) hp)
    (MorphismProperty.id_mem leftHornInclusions.{u}.rlp B)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hQu) hq)
    (Category.comp_id _) (Category.comp_id _)
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hQu) hq)
    ha ho hb h haΦ hoΦ hbΦ
  refine ⟨w, hw, ?_⟩
  rw [reassoc_of% ha₀] at hwΦ
  exact hwΦ

end Mem

omit [Quasicategory B] in
/-- With all pushouts the set of all vertices is closed under them. -/
theorem spanColimit_univ
    (hpush : InfinityCat.HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    (σ : pushout intervalZero.{u} intervalZero.{u} ⟶ B)
    (_ : ∀ i, σ.app (op ⦋0⦌) i ∈ (Set.univ : Set (B _⦋0⦌))) :
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧
      (altSlice.forget σ).app _ c ∈ (Set.univ : Set (B _⦋0⦌)) :=
  let ⟨c, hc⟩ := hasColimitsOfShape_iff_altSlice.1 hpush σ
  ⟨c, hc, trivial⟩

variable (hpush : InfinityCat.HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
  (ho : ∃ o : B _⦋0⦌, IsStronglyInitial o)

include hpush ho

/-- Pairs over the base of points of two corepresented left fibrations are corepresented. -/
theorem exists_isStronglyInitial_pairsIn {X U : SSet.{u}} {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {P : Set (X _⦋0⦌)} {Q : Set (U _⦋0⦌)}
    (hPu : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQu : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hP : ∃ a : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌, IsStronglyInitial a)
    (hQ : ∃ b : (InfinityCat.fullSubcomplex U Q : SSet.{u}) _⦋0⦌, IsStronglyInitial b) :
    ∃ w : (InfinityCat.fullSubcomplex (pullback p q)
        {z | (pullback.fst p q).app _ z ∈ P ∧ (pullback.snd p q).app _ z ∈ Q} : SSet.{u}) _⦋0⦌,
      IsStronglyInitial w :=
  let ⟨_, ho⟩ := ho
  let ⟨a, ha⟩ := hP
  let ⟨b, hb⟩ := hQ
  let ⟨w, hw, _⟩ := exists_isStronglyInitial_pairsIn_mem Set.univ (spanColimit_univ hpush) ho
    trivial hp hq hPu hQu ⟨a, ha, trivial⟩ ⟨b, hb, trivial⟩
  ⟨w, hw⟩

end SatakeTheory.RankOne.DerivedGeometry
