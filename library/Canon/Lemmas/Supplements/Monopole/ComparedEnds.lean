/-
The sign of a trajectory of monopoles compares orientations of determinant lines.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TrajectoryBorders
import Canon.Lemmas.Supplements.DeterminantLine.ComparedOrientations
import Canon.Lemmas.Supplements.Monopole.FramingSigns
import Canon.Lemmas.MonopoleFloer.Reducible.Framing
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Orientations

/-!
# Signs of trajectories and determinant lines

## Main result

* `MonopoleFloer.existsUnique_isTrajectorySign_iff`: an orientation of the determinant line of a
  trajectory is a bijection from the orientations of the determinant line of its start to those of
  its end, and the sign of the trajectory tells whether it takes one to the other.
-/

open scoped Manifold ContDiff
open Set Manifold Filter Module Supplements Supplements.DeterminantLine
open FurtherTheory (neg_mem_evalForms)
open FurtherProofs.MonopoleKnot (slowPaths)
open SingularInstanton (Border relSign relSign_comm)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q x y γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hγ hc hc' h₀ h₁

section Framings

variable {b f g : Border (ExtendedPath Y) (ExtendedPath Y)}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Framings orient a trajectory. -/
private theorem orientsTrajectory_iff : OrientsTrajectory he u q γ b f g ↔
    b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) ∧
    f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
    g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
  refine ⟨fun ⟨_, _, _, hb, ⟨d, _, k0, hf⟩, d', _, k1, hg⟩ => ?_, fun ⟨hb, hf, hg⟩ =>
    ⟨hu, hu0, ⟨x, y, hγ⟩, hb, ⟨c, hc.1, h₀, hf⟩, c', hc'.1, h₁, hg⟩⟩
  obtain rfl := k0.unique h₀
  obtain rfl := k1.unique h₁
  exact ⟨hb, hf, hg⟩

variable (hb : b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
    (evalForms Y))
  (hf : f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
  (hg : g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y))

include hq hb hf hg

/-- An oriented trajectory has one sign. -/
private theorem exists_isTrajectorySign_iff :
    ∃ σ : ℤˣ, ∀ τ, IsTrajectorySign he u q γ b f g τ ↔ τ = σ := by
  obtain ⟨s, hs⟩ := exists_isGluingSign hu hu0 hq hγ hc hc' h₀ h₁ hb hf hg
  have hε : IsUnit (spareSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y) b f) := isUnit_neg_one.pow _
  refine ⟨hε.unit * hs.1.unit, fun τ => ⟨?_, ?_⟩⟩
  · rintro ⟨-, t, rfl, -, -, ht⟩
    obtain ⟨hsu, ⟨d, hd, hds⟩, -⟩ := hs
    rw [← ht d s hd hsu hds]
    rfl
  · rintro rfl
    exact ⟨(orientsTrajectory_iff hu hu0 hγ hc hc' h₀ h₁).2 ⟨hb, hf, hg⟩, s, rfl, hs⟩

/-- Other framings change the sign by their relative signs. -/
private theorem isTrajectorySign_mul {b₀ f₀ g₀ : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hb₀ : b₀.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y))
    (hf₀ : f₀.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    (hg₀ : g₀.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y))
    {σ τ : ℤ} (h : IsTrajectorySign he u q γ b₀ f₀ g₀ σ) (h' : IsTrajectorySign he u q γ b f g τ) :
    τ * σ = relSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
        (evalForms Y) b₀ b *
      relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) f₀ f *
      relSign (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) g₀ g := by
  obtain ⟨-, s, rfl, hs⟩ := h
  obtain ⟨-, s', rfl, hs'⟩ := h'
  have h2 := mul_eq_relSign_of_isGluingSign hu hu0 hq hγ hc hc' h₀ h₁ hb hf hf₀ hg hg₀ hb₀ hs' hs
  -- framings of the start have the same parity
  have h3 : f₀.n + f.m = f.n + f₀.m := by_contra fun h3 => (hs.1.mul hs'.1).ne_zero <| by
    simp [h2, show relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) f₀ f = 0 from if_neg fun h => h3 h.2.2]
  have hleast {b : Border (ExtendedPath Y) (ExtendedPath Y)}
      (hb : b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
        (evalForms Y)) := Nat.sInf_le (s := {m | ∃ b' : Border (ExtendedPath Y) (ExtendedPath Y),
      b'.m = m ∧ b'.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y)}) ⟨b, rfl, hb⟩
  rw [mul_mul_mul_comm, mul_comm s', h2, ← mul_assoc, spareSign, spareSign, ← pow_add, ← pow_add,
    Even.neg_one_pow, one_mul]
  have h6 : Even (f₀.m + f₀.n) ↔ Even (f.m + f.n) := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rw [Nat.even_add, Nat.even_add, Nat.even_mul, Nat.even_mul, Nat.even_mul,
    Nat.even_sub (hleast hb), Nat.even_sub (hleast hb₀), Nat.even_add (m := b.m), h6]
  tauto

end Framings

include hq

/-- **The sign of a trajectory compares orientations of determinant lines.**  An orientation of the
determinant line of the linearised operator `D` of a trajectory amounts to a bijection `φ` from the
orientations of the determinant line of the operator `A` of its start to those of the operator `B`
of its end.  For framings that give these orientations the trajectory has the sign `σ` if and only
if `φ` takes that of the start to `σ` times that of the end. -/
theorem existsUnique_isTrajectorySign_iff
    (hD : IsLinearMap ℝ fun v : slowPaths Y 0 => pathOperator he u q γ (fun _ => 0) v)
    (hA : IsLinearMap ℝ fun v : slowPaths Y 0 => endOperator he u q c v)
    (hB : IsLinearMap ℝ fun v : slowPaths Y 0 => endOperator he u q c' v) :
    ∃! φ : Ray ℝ (Line hD (slowPaths Y 0)) ≃
        (Ray ℝ (Line hA (slowPaths Y 0)) ≃ Ray ℝ (Line hB (slowPaths Y 0))),
      ∀ {b f g o o'}, OrientsTrajectory he u q γ b f g → IsInducedBy b o → IsInducedBy f o' →
        ∀ σ : ℤˣ, IsTrajectorySign he u q γ b f g σ ↔ IsInducedBy g (σ • φ o o') := by
  have hframe {c : BlownUp Y} (hc : IsNondegenerate he u q c) :
      ∃ f : Border (ExtendedPath Y) (ExtendedPath Y), f.IsFraming (endOperator he u q c)
        (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
    by_cases h0 : c.radius = 0
    · exact exists_isFraming_endOperator_reducible hu hu0 hq hc h0
    · obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
      exact FurtherProofs.MonopoleKnot.SliceDatum.exists_isFraming_endOperator
        (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hc h0
  have hb₀ := (exists_isFraming_pathOperator hu hu0 hq hγ hc hc' h₀ h₁).choose_spec
  have hf₀ := (hframe hc).choose_spec
  have hg₀ := (hframe hc').choose_spec
  have key := existsUnique_equiv_ray_of_relSign (T0 := slowPaths Y 0)
    (P := IsTrajectorySign he u q γ) hD hA hB (fun l => neg_mem_evalForms)
    ⟨(0, Classical.arbitrary Y), 0, 0, 0, by simp⟩ hb₀ hf₀ hg₀
    (fun hb hf hg => exists_isTrajectorySign_iff hu hu0 hq hγ hc hc' h₀ h₁ hb hf hg)
    fun hb hf hg => isTrajectorySign_mul hu hu0 hq hγ hc hc' h₀ h₁ hb hf hg hb₀ hf₀ hg₀
  refine (existsUnique_congr fun φ => Iff.intro ?_ ?_).1 key
  · intro h b f g o o' k
    have k' := (orientsTrajectory_iff hu hu0 hγ hc hc' h₀ h₁).1 k
    exact h k'.1 k'.2.1 k'.2.2
  · intro h b f g o o' hb hf hg
    exact h ((orientsTrajectory_iff hu hu0 hγ hc hc' h₀ h₁).2 ⟨hb, hf, hg⟩)

end MonopoleFloer
