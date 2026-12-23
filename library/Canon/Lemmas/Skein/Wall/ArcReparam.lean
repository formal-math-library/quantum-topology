/-
A parametrisation of a boundary tangle whose rectangles are composed with diffeomorphisms of
the rectangle.
-/
import Canon.Lemmas.Skein.TangleStack

/-!
# Reparametrised rectangles of a boundary tangle

The rectangles of a parametrisation of a boundary tangle may be read in other parameters: each
of them is composed with a diffeomorphism of the rectangle `[0, 1] × [-1, 1]` which preserves
the two ends and runs through them upwards.  The result is a parametrisation of the same
boundary tangle, with the same ends.

## Main statement

* `Skein.IsTangleParam.comp_arc`: a tangle param with reparametrised rectangles.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A tangle param with reparametrised rectangles.**  The rectangles of a parametrisation of
a boundary tangle composed with diffeomorphisms of the rectangle `[0, 1] × [-1, 1]` which
preserve the two ends, upwards, are a parametrisation of the same boundary tangle, with the
same ends. -/
theorem IsTangleParam.comp_arc (hp : IsTangleParam I X c a) {Θ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΘ : ∀ j, ContDiffOn ℝ ∞ (Θ j) bandRect) (hbij : ∀ j, BijOn (Θ j) bandRect bandRect)
    (hder : ∀ j, ∀ p ∈ bandRect, Injective (fderivWithin ℝ (Θ j) bandRect p))
    (hend : ∀ j, ∀ p ∈ bandRect, ((Θ j p).1 = 0 ↔ p.1 = 0) ∧ ((Θ j p).1 = 1 ↔ p.1 = 1))
    (hmono : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      StrictMonoOn (fun s => (Θ j (t, s)).2) (Icc (-1) 1)) :
    IsTangleParam I X c (fun j => a j ∘ Θ j) ∧
      bandSystemSet c (fun j => a j ∘ Θ j) = bandSystemSet c a ∧
      ∀ {L : Type*} (σ : Fin m → Bool → L), bandEnds (fun j => a j ∘ Θ j) σ = bandEnds a σ := by
  obtain ⟨⟨hc, hsm, hader, hinj, hbd, hdisj⟩, hends, hamono, hheight⟩ := hp
  have hmaps : ∀ j, MapsTo (Θ j) bandRect bandRect := fun j => (hbij j).mapsTo
  -- the ends of the rectangle are mapped onto themselves
  have hendpt : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      Θ j (t, s) = (t, (Θ j (t, s)).2) ∧ (Θ j (t, s)).2 ∈ Icc (-1 : ℝ) 1 := by
    intro j t ht s hs
    have hmem : ((t, s) : ℝ × ℝ) ∈ bandRect := by
      rcases ht with rfl | rfl
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    refine ⟨Prod.ext ?_ rfl, (hmaps j hmem).2⟩
    rcases ht with rfl | rfl
    · exact (hend j _ hmem).1.2 rfl
    · exact (hend j _ hmem).2.2 rfl
  have hendsurj : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∃ s' ∈ Icc (-1 : ℝ) 1, Θ j (t, s') = (t, s) := by
    intro j t ht s hs
    have hmem : ((t, s) : ℝ × ℝ) ∈ bandRect := by
      rcases ht with rfl | rfl
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    obtain ⟨q, hq, hqe⟩ := (hbij j).surjOn hmem
    have hq1 : q.1 = t := by
      rcases ht with rfl | rfl
      · exact (hend j q hq).1.1 (by rw [hqe])
      · exact (hend j q hq).2.1 (by rw [hqe])
    obtain ⟨q1, q2⟩ := q
    obtain rfl : q1 = t := hq1
    exact ⟨q2, hq.2, hqe⟩
  -- the sets
  have haset : arcBandSet (fun j => a j ∘ Θ j) = arcBandSet a := by
    unfold arcBandSet
    refine iUnion_congr fun j => ?_
    rw [image_comp, (hbij j).image_eq]
  have hset : bandSystemSet c (fun j => a j ∘ Θ j) = bandSystemSet c a := by
    unfold bandSystemSet
    rw [haset]
  refine ⟨⟨⟨hc, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun j p hp => ?_, ?_⟩, fun j t ht s hs => ?_, fun j t ht => ?_, ?_⟩, hset,
    fun {L} σ => ?_⟩
  · exact (hsm j).comp (hΘ j).contMDiffOn (hmaps j)
  · -- the chain rule
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Θ j) bandRect p :=
      (hΘ j).contMDiffOn.mdifferentiableOn (by simp) p hp
    have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (Θ j p) :=
      (hsm j).mdifferentiableOn (by simp) _ (hmaps j hp)
    rw [mfderivWithin_comp p hg hf (hmaps j) hu, mfderivWithin_eq_fderivWithin]
    exact (hader j _ (hmaps j hp)).comp (hder j p hp)
  · obtain ⟨rfl, hpp⟩ := hinj j j' _ (hmaps j hp) _ (hmaps j' hp') e
    exact ⟨rfl, (hbij j).injOn hp hp' hpp⟩
  · change a j (Θ j p) ∈ _ ↔ _
    rw [hbd j _ (hmaps j hp), (hend j p hp).1, (hend j p hp).2]
  · rw [haset]
    exact hdisj
  · have e1 := (hendpt j t ht s hs).1
    have e0 := (hendpt j t ht 0 ⟨by norm_num, by norm_num⟩).1
    change (a j (Θ j (t, s))).1 ∈ X ∧ (a j (Θ j (t, s))).1 = (a j (Θ j (t, 0))).1
    rw [e1, e0]
    have h1 := hends j t ht _ (hendpt j t ht s hs).2
    have h0 := hends j t ht _ (hendpt j t ht 0 ⟨by norm_num, by norm_num⟩).2
    exact ⟨h1.1, h1.2.trans h0.2.symm⟩
  · intro s hs s' hs' hss'
    change (a j (Θ j (t, s))).2 < (a j (Θ j (t, s'))).2
    rw [(hendpt j t ht s hs).1, (hendpt j t ht s' hs').1]
    exact hamono j t ht (hendpt j t ht s hs).2 (hendpt j t ht s' hs').2 (hmono j t ht hs hs' hss')
  · rw [hset]
    exact hheight
  · funext l
    ext x
    constructor
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · refine ⟨j, _, (hendpt j 0 (by simp) s hs).2, Or.inl ⟨hσ, ?_⟩⟩
        exact congrArg (a j) (hendpt j 0 (by simp) s hs).1.symm
      · refine ⟨j, _, (hendpt j 1 (by simp) s hs).2, Or.inr ⟨hσ, ?_⟩⟩
        exact congrArg (a j) (hendpt j 1 (by simp) s hs).1.symm
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · obtain ⟨s', hs', e⟩ := hendsurj j 0 (by simp) s hs
        exact ⟨j, s', hs', Or.inl ⟨hσ, congrArg (a j) e⟩⟩
      · obtain ⟨s', hs', e⟩ := hendsurj j 1 (by simp) s hs
        exact ⟨j, s', hs', Or.inr ⟨hσ, congrArg (a j) e⟩⟩

end Skein
