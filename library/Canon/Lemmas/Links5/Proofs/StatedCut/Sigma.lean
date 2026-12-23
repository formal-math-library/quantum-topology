/-
The members of a family of surfaces are summands of their disjoint union.
-/
import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.Lemmas.Skein.TangleSummand

/-!
# The disjoint union of a family of surfaces

## Main results

* `Links5.contMDiff_sigma`: a map of the disjoint union is smooth when it is so on the members.
* `Links5.mk_mem_boundary_iff`: the boundary of the disjoint union.
* `Links5.exists_isSummand_sigmaMk`: the members are summands.
-/

open Set FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace Links5

attribute [local instance] sigmaChartedSpace

variable {ι : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)]

/-- A point of a member is a boundary point of the disjoint union when it is one of the member. -/
theorem mk_mem_boundary_iff {i : ι} {x : M i} :
    (⟨i, x⟩ : Σ i, M i) ∈ I.boundary (Σ i, M i) ↔ x ∈ I.boundary (M i) := by
  show extChartAt I (Sigma.mk i x) (Sigma.mk i x) ∈ frontier (range I) ↔ _
  rw [extChartAt_sigmaMk]
  rfl

variable [∀ i, IsManifold I ∞ (M i)]

/-- A map of the disjoint union is smooth when it is smooth on the members. -/
theorem contMDiff_sigma {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {f : (Σ i, M i) → N} (hf : ∀ i, ContMDiff I J ∞ fun x => f ⟨i, x⟩) : ContMDiff I J ∞ f := by
  rintro ⟨i, x⟩
  obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorph_sigmaMk M I (n := ∞) i x
  have h : Φ x = ⟨i, x⟩ := (hΦ hx).symm
  have hmem : (⟨i, x⟩ : Σ i, M i) ∈ Φ.target := h ▸ Φ.map_source hx
  have hs : ContMDiffAt I I ∞ Φ.symm (⟨i, x⟩ : Σ i, M i) :=
    (Φ.contMDiffOn_invFun _ hmem).contMDiffAt (Φ.open_target.mem_nhds hmem)
  refine ((hf i).contMDiffAt.comp _ hs).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hmem] with z hz
  have hz' : Φ (Φ.symm z) = z := Φ.right_inv hz
  exact congrArg f (hz'.symm.trans (hΦ (Φ.map_target hz)).symm)

/-- **The members of a family are summands of the disjoint union.** -/
theorem exists_isSummand_sigmaMk (o : ∀ i, Manifold.Orientation I (M i)) (i : ι)
    [Nonempty (M i)] :
    letI := isManifold_sigmaChartedSpace M I (n := ∞)
    ∃ r, Skein.IsSummand (o i) (sigmaOrientation o) (Sigma.mk i) r := by
  classical
  let := isManifold_sigmaChartedSpace M I (n := ∞)
  refine ⟨fun z => if h : z.1 = i then h ▸ z.2 else Classical.arbitrary _,
    (isLocalDiffeomorph_sigmaMk M I (n := ∞) i).contMDiff, contMDiff_sigma fun j => ?_,
    fun x => by simp, ?_, ?_, fun x hx => mk_mem_boundary_iff.2 hx⟩
  · rcases eq_or_ne j i with rfl | hij
    · exact contMDiff_id.congr fun x => by simp
    · simpa [hij] using contMDiff_const
  · exact ⟨isClosedMap_sigmaMk.isClosed_range, isOpenMap_sigmaMk.isOpen_range⟩
  · exact preserves_sigmaMk o i

end Links5
