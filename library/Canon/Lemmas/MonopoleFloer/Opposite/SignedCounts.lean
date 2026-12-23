/-
The signed counts of trajectories for the opposite orientation of a slice.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Opposite.OrbitSigns
import Canon.Lemmas.MonopoleFloer.Signs.TrajectorySigns

/-!
# Signed counts for the opposite orientation

The rigid trajectories of a slice run backwards for the opposite orientation, and so do the
reducible ones.  So the signed counts agree up to signs of the classes.

## Main results

* `MonopoleFloer.signedCount_eq_mul`: signed counts which correspond to each other.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_integralRigid_eq`: **the counts.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

/-- Signed counts which correspond to each other up to a sign. -/
theorem signedCount_eq_mul {α β : Type*} {S : Set α} {S' : Set β} {R : α → ℤ → Prop}
    {R' : β → ℤ → Prop} {f : α → β} (hf : BijOn f S S') {c : ℤ} (h : ∀ P ∈ S, ∃! σ, R P σ)
    (h' : ∀ P ∈ S', ∃! σ, R' P σ) (hR : ∀ P ∈ S, ∀ σ, R P σ → R' (f P) (c * σ)) :
    signedCount S' R' = c * signedCount S R := by
  classical
  by_cases hS : S.Finite
  · rw [signedCount, signedCount, if_pos hS, if_pos (hf.image_eq ▸ hS.image f),
      mul_finsum_mem]
    refine (finsum_mem_eq_of_bijOn f hf fun P hP => ?_).symm
    rw [dif_pos (h P hP), dif_pos (h' _ (hf.mapsTo hP))]
    exact (h' _ (hf.mapsTo hP)).unique (hR P hP _ (h P hP).choose_spec.1)
      (h' _ (hf.mapsTo hP)).choose_spec.1
  · rw [signedCount, signedCount, if_neg hS, if_neg fun h => hS (hf.finite_iff_finite.2 h),
      mul_zero]

/-- Numbers which agree as soon as there is a sign give the same multiple of the signed count. -/
theorem mul_signedCount_eq {α : Type*} {S : Set α} {R : α → ℤ → Prop} {x y : ℤ}
    (h : ∀ P ∈ S, ∃! σ, R P σ) (hxy : ∀ P ∈ S, ∀ σ, R P σ → x = y) :
    x * signedCount S R = y * signedCount S R := by
  by_cases h0 : signedCount S R = 0
  · rw [h0, mul_zero, mul_zero]
  · obtain ⟨P, hP⟩ := nonempty_of_signedCount_ne_zero h0
    obtain ⟨σ, hσ, -⟩ := h P hP
    rw [hxy P hP σ hσ]

namespace AreOpposite

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}
  (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include h

/-- **Rigid trajectories** correspond to each other. -/
theorem bijOn_rigidTrajectories (a b : CriticalClass he u q) :
    BijOn (reversePath '' ·) (rigidTrajectories he u q a b)
      (rigidTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a)) := by
  refine ⟨fun P hP => h.image_mem_rigidTrajectories he he' hP,
    (image_injective.2 reversePath_injective).injOn, fun P hP => ⟨reversePath '' P, ?_, ?_⟩⟩
  · have h1 := h.symm.image_mem_rigidTrajectories he' he hP
    rwa [h.classMap_classMap, h.classMap_classMap] at h1
  · simp [image_image]

/-- **Rigid reducible trajectories** correspond to each other. -/
theorem bijOn_rigidReducibleTrajectories (a b : CriticalClass he u q) :
    BijOn (reversePath '' ·) (rigidReducibleTrajectories he u q a b)
      (rigidReducibleTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a)) := by
  refine ⟨fun P hP => h.image_mem_rigidReducibleTrajectories he he' hP,
    (image_injective.2 reversePath_injective).injOn, fun P hP => ⟨reversePath '' P, ?_, ?_⟩⟩
  · have h1 := h.symm.image_mem_rigidReducibleTrajectories he' he hP
    rwa [h.classMap_classMap, h.classMap_classMap] at h1
  · simp [image_image]

end AreOpposite

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (d : D.OrientationData) (d' : D.opposite.OrientationData)

include hD in
/-- Borders of trajectories which run backwards. -/
private theorem isRigidBorder_turned {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} (g : D.opposite.turns)
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    (hβ : IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β)
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice) :
    IsRigidBorder D.opposite.isLocalFrameOn D.opposite.field D.opposite.perturbation
      (fun t => (reversePath γ t).gauge (e := D.opposite.frame) D.opposite.isLocalFrameOn
        D.opposite.field fun y => (g.1 y : ℂ))
      ((reverseBorder β).transport
        (gaugePath (e := D.opposite.frame) D.opposite.isLocalFrameOn D.opposite.field
          fun y => (g.1 y : ℂ))
        (gaugePath (e := D.opposite.frame) D.opposite.isLocalFrameOn D.opposite.field
          fun y => (g.1 y : ℂ)⁻¹)) := by
  obtain ⟨x, ⟨hx, -⟩, h₀⟩ := hγ.2.2.2.1
  obtain ⟨y, ⟨hy, -⟩, h₁⟩ := hγ.2.2.2.2
  exact isRigidBorder_gauge (D.areOpposite.isTrajectory D.isLocalFrameOn D.opposite.isLocalFrameOn
    hγ) g (isRigidBorder_reverse hD hγ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h₀ h₁ hβ hψ)

include hD in
/-- **The signed counts for the opposite orientation** are those of the slice, up to one sign `ε`
for each class and signs which depend on the parities `p` of the classes. -/
theorem exists_integralRigid_eq : ∃ ε p : D.BlownUpClass → ℤ,
    (∀ a, ε a * ε a = 1) ∧ (∀ a, p a * p a = 1) ∧
    (∀ a b, a ∉ stableClasses _ _ _ → b ∉ unstableClasses _ _ _ →
      integralRigid d' (D.oppositeClass b) (D.oppositeClass a) =
        -(p b * (ε a * ε b)) * integralRigid d a b ∧ p a * integralRigid d a b =
          -(p b * integralRigid d a b)) ∧
    (∀ a ∈ unstableClasses _ _ _, ∀ b ∈ unstableClasses _ _ _,
      integralRigidReducible d' (D.oppositeClass b) (D.oppositeClass a) =
        p b * (ε a * ε b) * integralRigidReducible d a b ∧ p a * integralRigidReducible d a b =
          -(p b * integralRigidReducible d a b)) ∧
    ∀ a ∈ stableClasses _ _ _, ∀ b ∈ unstableClasses _ _ _,
      integralRigidReducible d' (D.oppositeClass b) (D.oppositeClass a) =
        ε a * ε b * integralRigidReducible d a b ∧ p a * integralRigidReducible d a b =
          p b * integralRigidReducible d a b := by
  obtain ⟨ε, hε, hp, h⟩ := exists_isSignOf_opposite hD d d'
  have hp1 (a) : borderParity (d.framing a) * borderParity (d.framing a) = 1 := by
    rw [borderParity, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h0 {a b γ s} := h (a := a) (b := b) (γ := γ) (s := s)
    (B := fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0)
    (B' := fun γ β => IsRigidBorder D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation γ β ∧ β.m = 0) (k := 0)
    (fun γ β h => ⟨h.1, h.2, fun j => (Fin.cast h.2 j).elim0⟩) fun {a b γ β} g hγ h =>
      ⟨isRigidBorder_turned hD g hγ h.1 fun j => (Fin.cast h.2 j).elim0, h.2⟩
  have h1 {a b γ s} := h (a := a) (b := b) (γ := γ) (s := s)
    (B := fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ IsCompleted γ β)
    (B' := fun γ β => IsRigidBorder D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation γ β ∧ IsCompleted γ β) (k := 1)
    (fun γ β h => ⟨h.1, h.2.1, fun j => (h.2.2 j).mem_decayingPaths (h.1.1.1 j)⟩)
    fun {a b γ β} g hγ h => ⟨isRigidBorder_turned hD g hγ h.1 fun j =>
      (h.2.2 j).mem_decayingPaths (h.1.1.1 j), isCompleted_gauge g h.2.reverse⟩
  have hD' : IsAdmissiblePerturbation D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation :=
    D.areOpposite.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn hD
  have hS (a : D.BlownUpClass) : D.oppositeClass a ∈ stableClasses _ _ _ ↔
      a ∈ unstableClasses _ _ _ :=
    ⟨fun ha => D.areOpposite.classMap_classMap D.isLocalFrameOn D.opposite.isLocalFrameOn a ▸
      D.areOpposite.symm.mem_unstableClasses D.opposite.isLocalFrameOn D.isLocalFrameOn ha,
      D.areOpposite.mem_stableClasses D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  have hU (a : D.BlownUpClass) : D.oppositeClass a ∈ unstableClasses _ _ _ ↔
      a ∈ stableClasses _ _ _ :=
    ⟨fun ha => D.areOpposite.classMap_classMap D.isLocalFrameOn D.opposite.isLocalFrameOn a ▸
      D.areOpposite.symm.mem_stableClasses D.opposite.isLocalFrameOn D.isLocalFrameOn ha,
      D.areOpposite.mem_unstableClasses D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  refine ⟨ε, fun a => borderParity (d.framing a), hε, hp1, fun a b ha hb => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩
  · have h2 : ¬(a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) := fun h => ha h.1
    have h2' : ¬(D.oppositeClass b ∈ stableClasses _ _ _ ∧
        D.oppositeClass a ∈ unstableClasses _ _ _) := fun h => hb ((hS b).1 h.1)
    have h3 (P) (hP : P ∈ rigidTrajectories D.isLocalFrameOn D.field D.perturbation a b) :=
      existsUnique_isSignOf_of_mem_rigidTrajectories D.isTame hD d h2 hP
    have h4 := signedCount_eq_mul (D.areOpposite.bijOn_rigidTrajectories D.isLocalFrameOn
      D.opposite.isLocalFrameOn a b) h3 (fun P hP =>
        existsUnique_isSignOf_of_mem_rigidTrajectories D.opposite.isTame hD' d' h2' hP)
      (c := -(borderParity (d.framing b) * (ε a * ε b))) fun P hP s hs => by
        obtain ⟨γ, hγ, -, -, rfl⟩ := hP
        have h5 := (h0 hγ hs).2
        rwa [zero_add, pow_one, pow_zero, mul_one, neg_one_mul, neg_mul] at h5
    rw [integralRigid, if_neg h2', integralRigid, if_neg h2]
    refine ⟨h4, (mul_signedCount_eq h3 fun P hP s hs => ?_).trans (neg_mul _ _)⟩
    obtain ⟨γ, hγ, -, -, rfl⟩ := hP
    linear_combination borderParity (d.framing b) * (h0 hγ hs).1 -
      borderParity (d.framing a) * hp1 b
  · have h2 : b ∉ stableClasses _ _ _ := fun h => (disjoint_classes D).2.2.notMem_of_mem_left h hb
    have h2' : D.oppositeClass a ∉ unstableClasses _ _ _ := fun h =>
      (disjoint_classes D).2.2.notMem_of_mem_left ((hU a).1 h) ha
    have h2'' : D.oppositeClass b ∉ unstableClasses _ _ _ := fun h => h2 ((hU b).1 h)
    have ha' : a ∉ stableClasses _ _ _ := fun h => (disjoint_classes D).2.2.notMem_of_mem_left h ha
    have h3 (P) (hP : P ∈ rigidReducibleTrajectories D.isLocalFrameOn D.field D.perturbation a b) :=
      (existsUnique_isSignOf_of_mem_rigidReducibleTrajectories D.isTame hD d hP).2.2
        (iff_of_false ha' h2)
    have h4 := signedCount_eq_mul (D.areOpposite.bijOn_rigidReducibleTrajectories D.isLocalFrameOn
      D.opposite.isLocalFrameOn a b) h3 (fun P hP =>
        (existsUnique_isSignOf_of_mem_rigidReducibleTrajectories D.opposite.isTame hD' d' hP).2.2
          (iff_of_true ((hS b).2 hb) ((hS a).2 ha)))
      (c := -(borderParity (d.framing b) * (ε a * ε b))) fun P hP s hs => by
        obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
        have h5 := (h0 hγ hs).2
        rwa [zero_add, pow_one, pow_zero, mul_one, neg_one_mul, neg_mul] at h5
    rw [integralRigidReducible, if_neg fun h => h2' h.2, if_neg fun h => h2'' h.1, if_neg h2'',
      integralRigidReducible, if_neg fun h => ha' h.1, if_neg fun h => h2 h.2, if_pos ha]
    refine ⟨h4.trans (neg_mul_comm _ _), ?_⟩
    have h6 := mul_signedCount_eq (x := borderParity (d.framing a))
      (y := -borderParity (d.framing b)) h3 fun P hP s hs => by
        obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
        linear_combination borderParity (d.framing b) * (h0 hγ hs).1 -
          borderParity (d.framing a) * hp1 b
    linear_combination -h6
  · have h3 (P) (hP : P ∈ rigidReducibleTrajectories D.isLocalFrameOn D.field D.perturbation a b) :=
      (existsUnique_isSignOf_of_mem_rigidReducibleTrajectories D.isTame hD d hP).1 ⟨ha, hb⟩
    have h4 := signedCount_eq_mul (D.areOpposite.bijOn_rigidReducibleTrajectories D.isLocalFrameOn
      D.opposite.isLocalFrameOn a b) h3 (fun P hP =>
        (existsUnique_isSignOf_of_mem_rigidReducibleTrajectories D.opposite.isTame hD' d' hP).1
          ⟨(hS b).2 hb, (hU a).2 ha⟩)
      (c := borderParity (d.framing a) * borderParity (d.framing b) * (ε a * ε b))
        fun P hP s hs => by
          obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
          have h5 := (h1 hγ hs).2
          rwa [one_add_one_eq_two, neg_one_sq, pow_one, one_mul] at h5
    have h6 := mul_signedCount_eq (x := borderParity (d.framing a))
      (y := borderParity (d.framing b)) h3 fun P hP s hs => by
        obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
        linear_combination borderParity (d.framing b) * (h1 hγ hs).1 -
          borderParity (d.framing a) * hp1 b
    rw [integralRigidReducible, if_pos ⟨(hS b).2 hb, (hU a).2 ha⟩, integralRigidReducible,
      if_pos ⟨ha, hb⟩, hp]
    refine ⟨(congrArg (borderParity (d.framing b) * ·) h4).trans ?_, ?_⟩
    · linear_combination borderParity (d.framing a) * (ε a * ε b) * signedCount _ _ * hp1 b
    · linear_combination borderParity (d.framing a) * h6

end FurtherProofs.MonopoleKnot.SliceDatum
