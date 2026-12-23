/-
Other sections for data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Push.SectionFamily

/-!
# Other sections for data with hills

The sections of the line bundle of a basepoint have no influence on the data with hills.  So other
generic sections can be taken for the same data.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.withSections`: the data with other sections.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_sections`: the sections.
-/

open scoped Topology
open Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p p' : D.Slice} {σ σ' : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}
  (P : D.Push p σ k)

/-- The same data with other sections, which tend to `σ'`. -/
def withSections {S : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ}
    (hS : IsSectionFamily D.isLocalFrameOn D.field p' S) (h0 : S 0 = σ')
    {κ : ℕ → lp (fun _ : ℕ => ℝ) 1} (hκ : Tendsto κ atTop (𝓝 0))
    (h : ∀ n, IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
      (P.datum n).perturbation p' (S (κ n))) : D.Push p' σ' k :=
  { P with
    sections := S
    isSectionFamily := hS
    sections_zero := h0
    parameter := κ
    tendsto_parameter := hκ
    isGenericSection := h }

/-- **There are generic sections** for the data with hills which tend to any generic section. -/
theorem exists_sections (hσ' : IsGenericSection D.isLocalFrameOn D.field D.perturbation p' σ') :
    ∃ (S : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ) (κ : ℕ → lp (fun _ : ℕ => ℝ) 1),
      IsSectionFamily D.isLocalFrameOn D.field p' S ∧ S 0 = σ' ∧ Tendsto κ atTop (𝓝 0) ∧
      ∀ n, IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
        (P.datum n).perturbation p' (S (κ n)) := by
  obtain ⟨S, hS, hS0, hS'⟩ := exists_isSectionFamily hσ'
  choose κ hκ hκ' using fun n : ℕ =>
    ((hS' _ (P.isTame n) (P.isAdmissiblePerturbation n)).and_eventually
      (Metric.ball_mem_nhds 0 (show 0 < 1 / ((n : ℝ) + 1) by positivity))).exists
  exact ⟨S, κ, hS, hS0, squeeze_zero_norm (fun n => (mem_ball_zero_iff.1 (hκ' n)).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, hκ⟩

variable {S : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ}
  (hS : IsSectionFamily D.isLocalFrameOn D.field p' S) (h0 : S 0 = σ')
  {κ : ℕ → lp (fun _ : ℕ => ℝ) 1} (hκ : Tendsto κ atTop (𝓝 0))
  (h : ∀ n, IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
    (P.datum n).perturbation p' (S (κ n)))

/-- The lifts of classes do not depend on the sections. -/
theorem IsLiftFamily.withSections {P : D.Push p σ k} {Q : Set D.BlownUpClass}
    {i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass} (hQ : P.IsLiftFamily Q i j) (h) :
    (P.withSections hS h0 hκ h).IsLiftFamily Q i j :=
  ⟨hQ.finite, hQ.isFirstLift, hQ.isSecondLift, hQ.eventually_injOn⟩

end FurtherProofs.MonopoleKnot.SliceDatum.Push
