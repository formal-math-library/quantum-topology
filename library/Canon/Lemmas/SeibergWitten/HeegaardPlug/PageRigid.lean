/-
The line of a generator and a page is an official rigid line.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnd
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine
import Canon.Lemmas.SeibergWitten.VortexSurface.LabelledLine

/-!
# The rigid line of a page

For a large multiple of the field of a plug there is an exact line that leads from a generator of
the Heegaard diagram to the same generator with one point more of the short orbit. Its zeros follow
the lines of the generator and one page outside the plug. Read backwards, it is a rigid solution
for the opposite orientation. It joins monopoles with labels whose degrees differ by two.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isRigidLine`
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The lines of a generator and a page**, read backwards, are rigid lines between monopoles with
labels, for all fine fields. The spinor has a zero near the middle of the page. -/
theorem IsAligning.holds_exists_isRigidLine {M S : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)}
    {T L w δ₀ : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (hw : 0 < w)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {J : Type*}
    {gen : J → SymmetricProductSpace S g}
    (hgen : ∀ x, gen x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : J → Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ x j, P j (x' x j) ∈ points (gen x)) {ε₁ : ℝ} (hfine : (F 0).IsFine ε₁) {K : Set S}
    (hK : Disjoint K (c.symm '' closedBall 0 1))
    (hKε : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε₁))
    {a' C : ℝ} (hC : 4 * (a' + 2) * π < C) (x : J) {X : (F 0).PageDisc} {O : Set (ℝ × M)}
    (Z : X.Clocks O) (hO : O ∈ 𝓝 (0, X.point 0)) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ)
    (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n h H _ _} η N =>
      letI : MeasurableSpace M := borel M
      haveI : BorelSpace M := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (k : ℕ) (δ₁ η₁ : ℝ)
        (R : N.RigidSurface (K₁ h H.stretch H.radius) κ ℓ C₁ η (fun _ => gen x) v (G x) (G x)
          (gen x) k (k + 1) 2 δ₁ η₁ (some X.time)), δ₁ ≤ 1 / 10 →
        direction N.isFrame v = Q.direction →
        (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M)) →
        R.IsPage (x' x) Z → R.HasEnds (gen x) → (k + 1 : ℕ) < T →
        (F n).action (gen x) + (k + 1) ≤ a' →
      ∀ x₁ x₂ z, R.AreLines (gen x) ε₁ x₁ x₂ z → ∀ᶠ r in atTop,
        (∃ p ∈ O, alphaPart ((F n).field p.2) (Q.direction p.2) ((z r p.1).2 p.2) = 0) ∧
        ∀ D, (F n).HasLabelDegrees Q gen (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet Q.direction ε₁ r a' D gen
        let B := Q.opposite.datum r
        ∀ w₁ b' η₂, B.IsClusterLabelling lab w₁ (π * r)⁻¹ b' a' η₂ (C * r) → η₂ ≤ 1 →
          (∃ t ∈ Icc (0 : ℝ) 1, w₁ t = r • (G x).field) →
          ∃ (i : ℤ) (left right : MonopoleFloer.Field M), left ∈ lab ⟨(x, k + 1), i + 2⟩ ∧
            right ∈ lab ⟨(x, k), i⟩ ∧
            B.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) ⟨(x, k + 1), i + 2⟩
              ⟨(x, k), i⟩ (reverseField (z r)) ∧
            B.IsRigidLine (fun _ => r • (G x).field) (-(1 / 2)) (fun i t => R.weight i (-t)) R.test
              left right (reverseField (z r)) := by
  borelize M
  -- the middle of the disc
  have hσ : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith [hD.lt]
  have hplane (n : ℕ) : ((0 : ℝ), X.point 0) ∈ (F n).plane X.time := by
    have h1 := X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le)
    rw [(F 0).planeMap_zero] at h1
    have h2 : ((0 : ℝ), X.point 0) ∈ (F 0).plane X.time := by
      rw [PlugField.plane_eq_range hD.lt hσ]
      exact ⟨_, h1⟩
    rwa [PlugField.plane, hF.winding_eq n]
  have hXA : ∀ᶠ n in atTop, X.point 0 ∉ A n := by
    have h1 := (F 0).mem_back (X.point 0) ((X.time.re - (0 : ℝ) : ℝ) + X.time.im * I)
      (by simpa using hσ) (PlugField.mem_plane_iff.1 (hplane 0))
    exact (hA.eventually_notMem _ (.inl (.inr h1))).curry.mono fun n hn => hn.self_of_nhds
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ =>
      (F n).IsThin ∧ X.point 0 ∉ A n :=
    .of_eventually (((hF.eventually_isThin hD.lt).and hXA).mono fun n hn _ => hn)
  refine ((hA.holds_exists_page_eq hF hD hw (hgen x) (hx' x)).and hthin).mono
      fun {n h H μ B} η N _ hh G G₀ Q hG v k δ₁ η₁ R hδ₁ hdir hvs hR hRe hkT hk x₁ x₂ z hlines => ?_
  obtain ⟨⟨hd, hμ, hB, hε, hFA, hH, -⟩, hthin, hXA⟩ := hh
  have hfine' := (hF.isFine_iff n).2 hfine
  have hQ1 := hG.isFitting.dotProduct_self
  have hv0 (y : M) : v y ≠ 0 := fun h => by
    have h1 := hQ1 y
    rw [← hdir] at h1
    simp [direction, h] at h1
  have hwind' : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  have hk' : (k : ℝ) < T := by
    push_cast at hkT
    linarith
  -- a small point near the middle of the disc
  obtain ⟨G₁, -, -, ⟨E₁, μ₁, hG₁⟩, h₁⟩ := hRe 0
  obtain ⟨G₂, -, -, ⟨E₂, μ₂, hG₂⟩, h₂⟩ := hRe 1
  have hsmall := hlines.eventually_exists_alphaPart_eq_zero hδ₁ hvs hv0 hD (hA.isClosed n) hFA hκ hℓ
    hμ hd ⟨hε.1, by linarith [hε.2]⟩ hB hH hwind' ⟨0, fun ζ _ p hp hpc => absurd
      (image_mono (closedBall_subset_closedBall one_le_two) hpc)
        ((hD.nodup_points (hgen x)).2 p (by simpa [narrowDisc] using hp))⟩
    (by rintro z (rfl | rfl) <;> exact hgen x) hG₁ hG₂ hfine' hR.isRigidSurface h₁ h₂ (hplane n)
    hXA hO
  -- the official line
  have hrigid := hlines.eventually_exists_label (x := x) (y := x) hQ1 (a' := a')
  specialize hrigid (by linarith) (by push_cast; linarith) hG.isFieldPath hG.frame_eq hdir
  have hconst (r : ℝ) : (fun t => R.perturbation r (-t)) = fun _ => r • (G x).field :=
    funext₂ fun t y => R.perturbation_eq_smul r (-t) fun t => by rw [hR.field_eq]
  filter_upwards [hsmall, hrigid, eventually_gt_atTop 0] with r ⟨p, hpO, hp⟩ hrigid hr
  refine ⟨⟨p, hpO, hdir ▸ hp⟩, ?_⟩
  intro D hLD lab B' w₁ b' η₂ hcl hη₂ ⟨t, ht, hwt⟩
  have hgr {k : ℕ} (hk : (k : ℝ) < T) := hLD.isGraded hQ1 hthin hfine' hK hKε hgen x hk a'
  obtain ⟨left, right, l, hl0, hl1, hll, hlr, hdeg, hline⟩ := hrigid D (hgr hk') (hgr hkT)
  simp only [hconst] at hline
  have hl0' : l 0 = ⟨(x, k + 1), (l 1).degree + 2⟩ := GradedLabel.ext hl0 hdeg
  have hl1' : l 1 = ⟨(x, k), (l 1).degree⟩ := GradedLabel.ext hl1 rfl
  have hlf : B'.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) (l 0) (l 1)
      (reverseField (z r)) := by
    rw [← hwt] at hline ⊢
    refine hline.isLabelledFlow rfl hcl (by positivity) hη₂ ?_ ht hll hlr ?_
    · rw [div_inv_eq_mul]
      nlinarith
    · rw [hl0]
      push_cast
      exact hk
  rw [hl0', hl1'] at hlf
  rw [hl0'] at hll
  rw [hl1'] at hlr
  exact ⟨(l 1).degree, left, right, hll, hlr, hlf,
    { hline with neg_half_le := le_rfl, eq_left := fun _ => rfl, eq_right := fun _ => rfl }⟩

end SeibergWitten.HeegaardPlug
