/-
The complexes of data of monopole Floer theory with the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.Twist
import Canon.Lemmas.MonopoleFloer.ModTwo.Counts
import Canon.Lemmas.MonopoleFloer.Opposite.Degree
import Canon.Lemmas.MonopoleFloer.Opposite.Values

/-!
# Complexes and the opposite orientation

The trajectories for the opposite orientation run backwards.  So the complex of the opposite datum
has the transposed differential, up to the signs of the degrees, and degrees and levels change their
signs.  Modulo two no signs of trajectories are needed for this.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasOppositeCounts R`: over the ring `R` the differential
  is transposed.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasOppositeCounts_modTwo`: this holds modulo two.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.exists_of_opposite`: the complex of the
  opposite datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasHighReducibles.exists_mem_complexes`: near data have
  such complexes.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten (imQCLM)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Over the ring `R` the trajectories for the opposite orientation are counted by the transposed
matrix: with the signs of the degrees, the differential of a complex that counts them is that of the
datum, up to a sign for each generator. -/
def HasOppositeCounts (R : Type*) [CommRing R] : Prop :=
  ∀ {D : SliceDatum}, IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation →
    ∀ (d : D.OrientationData) (d' : D.opposite.OrientationData) {N : ℕ} (K : LevelComplex N ℤ)
      {s : ZMod N → ℤˣ} (hs : ∀ k, s (k - 1) = -s k) {i : K.Generator → D.BlownUpClass},
      (∀ a, i a ∈ irreducibleClasses _ _ _) →
      (∀ a b, K.differential (.single a 1) b =
        integralRigid d' (D.oppositeClass (i a)) (D.oppositeClass (i b))) →
      ∃ ε : K.Generator → Rˣ, ∀ a b : K.Generator,
        ((K.twist (LevelComplex.periodic_two hs)).differential (Finsupp.single a 1) b : R) =
          ε a * ε b * integralRigid d (i b) (i a)

/-- **Modulo two** the differential for the opposite orientation is the transposed one. -/
theorem hasOppositeCounts_modTwo : HasOppositeCounts (ZMod 2) := by
  refine fun {D} hD d d' N K s hs i _ hK => ⟨1, fun a b => ?_⟩
  have hD' := D.areOpposite.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn hD
  have h1 (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  rw [K.twist_differential_single _ a b, hK, Int.cast_mul, h1,
    intCast_integralRigid D.opposite.isTame hD' d', intCast_integralRigid D.isTame hD d,
    Pi.one_apply, Pi.one_apply, Units.val_one, one_mul, one_mul, one_mul]
  exact D.areOpposite.parity_rigidTrajectories D.isLocalFrameOn D.opposite.isLocalFrameOn _ _

/-- The points of the blow-up over opposite pairs. -/
theorem blowUp_oppositeField (x : MonopoleFloer.Field D.Slice) :
    blowUp D.opposite.frame (oppositeField x) = oppositePoint (blowUp D.frame x) := by
  have h := D.areOpposite.frameVolume D.isLocalFrameOn
  simp only [blowUp, h]
  rfl

/-- The pairs of opposite classes. -/
theorem isRepresentedBy_oppositeClass {a : D.BlownUpClass} {x : MonopoleFloer.Field D.Slice} :
    (D.oppositeClass a).IsRepresentedBy _ _ _ (blowUp D.opposite.frame (oppositeField x)) ↔
      a.IsRepresentedBy _ _ _ (blowUp D.frame x) := by
  rw [blowUp_oppositeField]
  refine ⟨fun h => ?_, D.areOpposite.isRepresentedBy D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  have h1 := D.areOpposite.symm.isRepresentedBy D.opposite.isLocalFrameOn D.isLocalFrameOn h
  rwa [oppositePoint_oppositePoint, show D.areOpposite.symm.classMap D.opposite.isLocalFrameOn
    D.isLocalFrameOn (D.oppositeClass a) = a from D.oppositeClass.left_inv a] at h1

/-- Pairs of low degree are allowed. -/
theorem HasDegree.mem_allowed {x : MonopoleFloer.Field D.Slice} {k m : ℤ} (h : D.HasDegree x k)
    (hk : k ≤ m) : x ∈ (D.upTo m).allowed :=
  ⟨fun _ => 1, const_mem_gaugeGroup norm_one, k, hk, by rwa [gaugeField_one]⟩

/-- **The complex of the opposite datum** counts the trajectories of the given one backwards, up to
the signs of the degrees. -/
theorem IsComplex.exists_of_opposite {R : Type*} [CommRing R] (hR : HasOppositeCounts R)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {m : ℤ} {d' : D.opposite.OrientationData} {p : D.Slice}
    {σ : {σ // IsGenericSection D.opposite.isLocalFrameOn D.opposite.field D.opposite.perturbation p
      σ}} {κ c : ℝ} {N : ℕ} {K : LevelComplex N ℤ}
    {j : K.Generator ≃ (D.opposite.upTo m).CriticalClass}
    (hK : (D.opposite.upTo m).IsComplex d' σ κ c K j) {s : ZMod N → ℤˣ}
    (hs : ∀ k, s (k - 1) = -s k) :
    ∃ (i : K.Generator → D.BlownUpClass) (ε : K.Generator → Rˣ), Function.Injective i ∧
      (∀ a, ∃ x, IsMonopole D.isLocalFrameOn D.field D.perturbation x ∧
        (i a).IsRepresentedBy _ _ _ (blowUp D.frame x)) ∧
      (∀ x k, IsMonopole D.isLocalFrameOn D.field D.perturbation x → D.HasDegree x k → -m ≤ k →
        ∃ a, (i a).IsRepresentedBy _ _ _ (blowUp D.frame x)) ∧
      (∀ a b, ((K.twist (LevelComplex.periodic_two hs)).differential (Finsupp.single a 1) b : R) =
        ε a * ε b * integralRigid d (i b) (i a)) ∧
      ∀ a x k, (i a).IsRepresentedBy _ _ _ (blowUp D.frame x) → D.HasDegree x k →
        K.degree a = ((-k : ℤ) : ZMod N) ∧ ∀ l : ℤ, K.level a l = κ * -D.value x (k + l) + c := by
  have ho := D.areOpposite
  let i (a : K.Generator) : D.BlownUpClass := D.oppositeClass.symm (j a).1
  have hi (a : K.Generator) : D.oppositeClass (i a) = (j a).1 := D.oppositeClass.apply_symm_apply _
  obtain ⟨ε, hε⟩ := hR hD d d' K hs (i := i)
    (fun a => ho.symm.mem_irreducibleClasses D.opposite.isLocalFrameOn D.isLocalFrameOn
      (j a).mem_irreducibleClasses) fun a b => by
        rw [hi, hi]
        exact hK.differential_apply a b
  have hrep (a : K.Generator) (x : MonopoleFloer.Field D.Slice) :
      (i a).IsRepresentedBy _ _ _ (blowUp D.frame x) ↔ (j a).IsRepresentedBy (oppositeField x) := by
    rw [← isRepresentedBy_oppositeClass, hi]
    rfl
  have hdeg {x : MonopoleFloer.Field D.Slice} {k : ℤ}
      (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x) (hk : D.HasDegree x k) :
      D.opposite.HasDegree (oppositeField x) (-k) := hk.opposite hx (hD.1 _ hx.isCriticalPoint)
  refine ⟨i, ε, fun a b hab => j.injective (Subtype.ext (D.oppositeClass.symm.injective hab)),
    fun a => ?_, fun x k hx hk hkm => ?_, hε, fun a x k hx hk => ?_⟩
  · obtain ⟨(x : MonopoleFloer.Field D.Slice), hx⟩ := (j a).exists_isRepresentedBy
    rw [← oppositeField_oppositeField x] at hx
    have h1 := (hrep a (oppositeField x)).2 hx
    exact ⟨_, isMonopole_of_isCriticalPoint h1.choose, h1⟩
  · have h1 := ho.isCriticalPoint D.isLocalFrameOn D.opposite.isLocalFrameOn hx.isCriticalPoint
    rw [← blowUp_oppositeField] at h1
    have h3 := isMonopole_of_isCriticalPoint h1
    have h2 : (D.opposite.upTo m).IsGenerator (oppositeField x) :=
      ⟨h3, (hdeg hx hk).mem_allowed (by omega)⟩
    obtain ⟨b, hb⟩ := h2.exists_isRepresentedBy
    exact ⟨j.symm b, (hrep _ x).2 (by rwa [j.apply_symm_apply])⟩
  · have h0 := isMonopole_of_isCriticalPoint hx.choose
    have h1 := hdeg h0 hk
    have h2 := (hrep a x).1 hx
    refine ⟨hK.degree_eq h2 h1, fun l => (hK.level_eq h2 h1 l).trans ?_⟩
    have h3 := value_opposite h0.smooth (-k - l)
    rw [neg_sub, sub_neg_eq_add, add_comm] at h3
    exact congrArg (κ * · + c) h3

/-- **Near data for the opposite orientation** have complexes in low degrees. -/
theorem HasHighReducibles.exists_mem_complexes {m : ℤ} (h : D.opposite.HasHighReducibles m)
    {c₀ : D.Slice → Fin 3 → ℝ} (hc₀ : D.perturbation = fun _ => (c₀, 0)) {N : ℕ}
    (hN : D.opposite.HasDegreePeriod N) (κ c : ℝ) {δ : ℝ} (hδ : δ ≤ (3 + ‖imQCLM‖)⁻¹)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hch : D.IsSmallChange δ q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) :
    ∃ K ∈ D.opposite.complexes κ c m N ℤ δ, ∃ (d : (D.perturb hq).opposite.OrientationData)
      (p : D.Slice) (σ : _) (j : _),
      ((D.perturb hq).opposite.upTo m).IsComplex (p := p) d σ κ c K j := by
  have hq' := (D.perturb hq).opposite.isTame
  have hch' := hch.opposite
  have ha' := (D.perturb hq).areOpposite.isAdmissiblePerturbation D.isLocalFrameOn
    D.opposite.isLocalFrameOn ha
  have hc₀' : D.opposite.perturbation = fun _ => (c₀, 0) := by
    funext x
    simp [hc₀, oppositeField]
  obtain ⟨K, d, p, σ, j, hK⟩ := h.exists_isComplex hc₀' hN hq' (hch'.mono hδ) ha' κ c ℤ
  exact ⟨K, ⟨_, hq', hch', ha', h.isRegular_upTo hc₀' hq' (hch'.mono hδ) ha', d, p, σ, j, hK⟩, d,
    p, σ, j, hK⟩

end FurtherProofs.MonopoleKnot.SliceDatum
