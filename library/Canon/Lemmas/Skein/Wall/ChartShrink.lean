/-
The picture of an exchange of states in a chart at the boundary shrunk along the first
coordinate.
-/
import Canon.Lemmas.Skein.Wall.ChartStretch

/-!
# The picture of an exchange of states in a shrunk chart

In the picture of an exchange of states (`Skein.StatedTangle.IsStateExchange`) the first tangle
is the two standard strands inside the image of the standard half-ball, the third one is the
standard cap there, and the two coincide outside.  The strands and the cap coincide where
`x₀ ≥ 2`; so the same holds for the part `x₀ ≤ 5/2` of the half-ball, which is the half-ball of
the chart shrunk along `x₀` (`Skein.KRel.halfPlaneStretch`).

## Main statements

* `Skein.KRel.inter_image_eq_of_subset`, `Skein.KRel.diff_image_eq_of_subset`: a picture which
  is given inside the image of a set `D` is given inside the image of a subset `Z` of `D`; two
  sets with pictures in `D` which coincide outside `Z`, and which coincide outside the image of
  `D`, coincide outside the image of `Z`.
* `Skein.KRel.exists_chart_zone`: the chart whose half-ball is the part `x₀ ≤ 5/2` of the
  half-ball of a picture of an exchange of states, with the same picture and the same ends.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

section Sets

variable {α β : Type*} {P : α → β} {D Z A A₁ A₃ : Set α} {B B₁ B₃ : Set β}

/-- If the set `B` is the image of `A` inside the image of `D` under a map injective on `D`,
then it is the image of `A` inside the image of every subset of `D`. -/
theorem inter_image_eq_of_subset (hP : InjOn P D) (hZ : Z ⊆ D)
    (h : B ∩ P '' D = P '' (A ∩ D)) : B ∩ P '' Z = P '' (A ∩ Z) := by
  ext y
  constructor
  · rintro ⟨hyB, z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ : P z ∈ P '' (A ∩ D) := h ▸ ⟨hyB, z, hZ hz, rfl⟩
    obtain rfl := hP hz'.2 (hZ hz) he
    exact ⟨z', ⟨hz'.1, hz⟩, rfl⟩
  · rintro ⟨z, ⟨hzA, hz⟩, rfl⟩
    have hmem : P z ∈ B ∩ P '' D := h ▸ ⟨z, ⟨hzA, hZ hz⟩, rfl⟩
    exact ⟨hmem.1, z, hz, rfl⟩

/-- One inclusion of `Skein.KRel.diff_image_eq_of_subset`. -/
theorem diff_image_subset_of_subset (hA : ∀ z ∈ D, z ∉ Z → z ∈ A₁ → z ∈ A₃)
    (h₁ : B₁ ∩ P '' D = P '' (A₁ ∩ D)) (h₃ : B₃ ∩ P '' D = P '' (A₃ ∩ D))
    (hout : B₁ \ P '' D ⊆ B₃) : B₁ \ P '' Z ⊆ B₃ \ P '' Z := by
  rintro y ⟨hy, hyZ⟩
  refine ⟨?_, hyZ⟩
  by_cases hyD : y ∈ P '' D
  · obtain ⟨z, hz, rfl⟩ : y ∈ P '' (A₁ ∩ D) := h₁ ▸ ⟨hy, hyD⟩
    have hmem : P z ∈ B₃ ∩ P '' D :=
      h₃ ▸ ⟨z, ⟨hA z hz.2 (fun hzZ => hyZ ⟨z, hzZ, rfl⟩) hz.1, hz.2⟩, rfl⟩
    exact hmem.1
  · exact hout ⟨hy, hyD⟩

/-- Let the sets `B₁`, `B₃` be the images of `A₁`, `A₃` inside the image of `D`, and let them
coincide outside the image of `D`.  If `A₁` and `A₃` have the same points of `D` outside a
set `Z`, then `B₁` and `B₃` coincide outside the image of `Z`. -/
theorem diff_image_eq_of_subset (hA : ∀ z ∈ D, z ∉ Z → (z ∈ A₁ ↔ z ∈ A₃))
    (h₁ : B₁ ∩ P '' D = P '' (A₁ ∩ D)) (h₃ : B₃ ∩ P '' D = P '' (A₃ ∩ D))
    (hout : B₁ \ P '' D = B₃ \ P '' D) : B₁ \ P '' Z = B₃ \ P '' Z :=
  Subset.antisymm
    (diff_image_subset_of_subset (fun z hz hzZ => (hA z hz hzZ).1) h₁ h₃
      (hout.trans_subset sdiff_subset))
    (diff_image_subset_of_subset (fun z hz hzZ => (hA z hz hzZ).2) h₃ h₁
      (hout.symm.trans_subset sdiff_subset))

end Sets

/-- Where `x₀ ≥ 2` the standard strands and the standard cap coincide. -/
theorem mem_endStrands_iff_mem_endCap {p : EuclideanHalfSpace 2 × ℝ} (hp : 2 ≤ p.1.1 0) :
    p ∈ endStrands ↔ p ∈ endCap := by
  have h1 : Real.smoothTransition (1 - p.1.1 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : Real.smoothTransition (2 - p.1.1 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  change (p.1.1 1 = -1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4) ∨
      (p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ↔
    p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - p.1.1 0) = 1 ∧ |p.2| ≤ 1 / 4
  rw [h1, h2, sub_zero, mul_zero, add_zero, mul_self_eq_one_iff]
  tauto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The picture of an exchange of states in the shrunk chart.**  Let the sets `B₁`, `B₃` of
the thickened surface have the standard strands and the standard cap in the half-ball of the
chart `ψ` at the boundary with the change of heights `f`, and coincide outside.  Then there is
a chart `ψ'` at the boundary whose half-ball is the part `x₀ ≤ 5/2` of the half-ball of `ψ`, in
which `B₁`, `B₃` have the same pictures, with the same two ends and the same base point. -/
theorem exists_chart_zone {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {B₁ B₃ : Set (S × ℝ)}
    (h₁ : B₁ ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall))
    (h₃ : B₃ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : B₁ \ Prod.map ψ f '' standardHalfBall = B₃ \ Prod.map ψ f '' standardHalfBall) :
    ∃ ψ' : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ' ∧
      Prod.map ψ' f '' standardHalfBall =
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) ∧
      B₁ ∩ Prod.map ψ' f '' standardHalfBall =
        Prod.map ψ' f '' (endStrands ∩ standardHalfBall) ∧
      B₃ ∩ Prod.map ψ' f '' standardHalfBall = Prod.map ψ' f '' (endCap ∩ standardHalfBall) ∧
      B₁ \ Prod.map ψ' f '' standardHalfBall = B₃ \ Prod.map ψ' f '' standardHalfBall ∧
      Prod.map ψ' f '' upperEnd = Prod.map ψ f '' upperEnd ∧
      Prod.map ψ' f '' lowerEnd = Prod.map ψ f '' lowerEnd ∧ ψ' 0 = ψ 0 := by
  obtain ⟨g, hg, hg', hgid, hg3⟩ := exists_chartStretch
  have hg0 : g 0 = 0 := hgid 0 (by norm_num)
  have hg3' : g 3 ≤ 3 := by rw [hg3]; norm_num
  have hP : InjOn (Prod.map ψ f) standardHalfBall := fun p hp q hq hpq =>
    Prod.ext (hψ.2.2.1 hp.1 hq.1 (congrArg Prod.fst hpq))
      ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd hpq))
  have hZ : standardHalfBall ∩ {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 ≤ 5 / 2} ⊆
      standardHalfBall := inter_subset_left
  have hball := image_comp_halfPlaneStretch_standardHalfBall (ψ := ψ) (f := f) hg hg' hg0 hg3'
  have hstr := image_comp_halfPlaneStretch_endStrands (ψ := ψ) (f := f) hg hg' hgid hg3'
  have hcap := image_comp_halfPlaneStretch_endCap (ψ := ψ) (f := f) hg hg' hgid hg3'
  obtain ⟨hup, hlow, h0⟩ := image_comp_halfPlaneStretch_ends (ψ := ψ) (f := f) hg0
  rw [hg3] at hball hstr hcap
  refine ⟨ψ ∘ halfPlaneStretch g, hψ.comp_halfPlaneStretch hg hg' hg0 hg3', hball, ?_, ?_, ?_,
    hup, hlow, h0⟩
  · rw [hball, hstr, inter_assoc]
    exact inter_image_eq_of_subset hP hZ h₁
  · rw [hball, hcap, inter_assoc]
    exact inter_image_eq_of_subset hP hZ h₃
  · rw [hball]
    refine diff_image_eq_of_subset (fun z hz hzZ => mem_endStrands_iff_mem_endCap ?_) h₁ h₃ hout
    have hlt : (5 / 2 : ℝ) < z.1.1 0 := not_le.1 fun hle => hzZ ⟨hz, hle⟩
    linarith

end KRel

end Skein
