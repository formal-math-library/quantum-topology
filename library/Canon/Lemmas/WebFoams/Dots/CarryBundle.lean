/-
Parallel transport of a connection on a bifold bundle between two times of a curve, and in its
lifts.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Transport
import Canon.Lemmas.WebFoams.Dots.Carry

/-!
# Transport in a bundle and in its lifts

The transport of a connection on a bifold bundle between two times of a curve of regular points is a
rotation, and the transport in a lift of the bundle is a unit quaternion over it.

## Main results

* `WebFoams.isRotation_carry`: the transport is a rotation.
* `WebFoams.liftsRotation_carry`: the transport in a lift lies over it.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.FrameSystem
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace WebFoams

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S R : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {B : FrameOneForm A} {c : ℝ → M} {s t : ℝ}

/-- Regular points have frames. -/
theorem exists_isOver {m : M} (hm : m ∉ S) : ∃ p, (rotationFrames P).IsOver m p :=
  have ⟨i, x, hx, hix⟩ := exists_isRegularPoint A hm
  ⟨(i, x), hx, hix⟩

/-- **Transport is a rotation.** -/
theorem isRotation_carry (hB : P.IsConnection B) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hcS : ∀ t, c t ∉ S)
    {p q : A.Index × Coord n} (hp : (rotationFrames P).IsOver (c s) p)
    (hq : (rotationFrames P).IsOver (c t) q) :
    IsRotation ((rotationFrames P).carry (formPotential B) c s t p q) := by
  have hα := isPotential_formPotential hB
  have hcov (t : ℝ) := exists_isOver (P := P) (hcS t)
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov (min_le_max (a := s) (b := t))
  have hs : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hu' := hu.mul_const (star (u s p.1 p.2))
  have h1 := hu'.eq_carry_mul hα hc hcov hs ht hp hq
  simp only [(hu1 s hs p hp).2, mul_one] at h1
  rw [← h1]
  refine isRotation_of_isTransport hB hc (fun r _ => ?_) hu' hs ht hp.1 hq.1 hp.2 hq.2 ?_
  · obtain ⟨o, ho⟩ := hcov r
    exact ⟨o.1, o.2, ho⟩
  · rw [(hu1 s hs p hp).2]
    exact FlatModel.isRotation_one

variable (L : SpinLift P R)

/-- The points over which a lift is defined have frames of it. -/
theorem exists_isOver_lift {m : M} (hm : m ∈ R) : ∃ p, (spinFrames L).IsOver m p :=
  have ⟨p, hp, x, hx, hpx⟩ := L.exists_piece m hm
  ⟨(⟨p, hp⟩, x), hx, hpx⟩

/-- The frame of the bundle under a frame of a lift. -/
def frameUnder (p : L.pieces × Coord n) : A.Index × Coord n := (p.1.1.1, p.2)

variable {L} in
theorem isOver_frameUnder {m : M} {p : L.pieces × Coord n} (hp : (spinFrames L).IsOver m p) :
    (rotationFrames P).IsOver m (frameUnder L p) :=
  ⟨((L.isOpen_piece p.1.1 p.1.2).2 p.2 hp.1).1, hp.2⟩

/-- **Transport in a lift lies over transport of rotations.** -/
theorem liftsRotation_carry (hB : P.IsConnection B) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcR : ∀ t, c t ∈ R) {p q : L.pieces × Coord n} (hp : (spinFrames L).IsOver (c s) p)
    (hq : (spinFrames L).IsOver (c t) q) :
    LiftsRotation ((spinFrames L).carry (spinPotential L B) c s t p q)
      ((rotationFrames P).carry (formPotential B) c s t (frameUnder L p) (frameUnder L q)) := by
  have hα := isPotential_formPotential hB
  have hβ := isPotential_spinPotential L hB
  have hcov' (t : ℝ) := exists_isOver_lift L (hcR t)
  have hcov (t : ℝ) : ∃ p, (rotationFrames P).IsOver (c t) p :=
    have ⟨o, ho⟩ := hcov' t
    ⟨_, isOver_frameUnder ho⟩
  wlog hst : s ≤ t generalizing s t p q
  · rw [← star_carry hα hc hcov (isOver_frameUnder hq) (isOver_frameUnder hp),
      ← star_carry hβ hc hcov' hq hp]
    exact (lifts_star (this hq hp (le_of_not_ge hst))).1
  obtain ⟨u, hu, hu1⟩ := exists_unitary_transport hα hc hcov hst
  obtain ⟨g, hg, hg1⟩ := exists_unitary_transport hβ hc hcov' hst
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have ht : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have hu' := hu.mul_const (star (u s (frameUnder L p).1 (frameUnder L p).2))
  have hg' := hg.mul_const (star (g s p.1 p.2))
  have h1 := hu'.eq_carry_mul hα hc hcov hs ht (isOver_frameUnder hp) (isOver_frameUnder hq)
  have h2 := hg'.eq_carry_mul hβ hc hcov' hs ht hp hq
  simp only [(hu1 s hs _ (isOver_frameUnder hp)).2, (hg1 s hs p hp).2, mul_one] at h1 h2
  rw [← h1, ← h2]
  exact liftsRotation_transport L hB hc (fun r _ => hcR r) hu' hg' hp.1 hp.2
    (hu1 s hs _ (isOver_frameUnder hp)).2 (hg1 s hs p hp).2 ht hq.1 hq.2

end WebFoams
