/-
Framed links of a half-space moved within it to drawn links with their blackboard framing.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.SlidDrawing
import Canon.Lemmas.FurtherTheory.TreeChart.SphereGerm
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Lemmas.Manifold.GermExtension
import Canon.Models.FurtherTheory.FoamHomology.FramedLinks

/-!
# Drawn links in a half-space

Every framed link of a half-space `0 < σ x₀`, `σ = ± 1`, is moved within the half-space to a drawn
link with the vertical framing, whose diagram lies on the same side of its axis: the link is first
moved far away from the boundary plane, where an isotopy of space to a drawn link leaves the plane
alone.

## Main result

* `FurtherNotions.FoamAlgebra.exists_drawnSide`: the drawn link and the isotopy.
-/

open Set Function Filter Metric Knot FoamCat Lasagna FurtherTheory.TreeChart Manifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- The half-space on the side `σ` of the plane `x₀ = 0`. -/
def halfSpace (σ : ℝ) : Set Space := {x | 0 < σ * x 0}

theorem isOpen_halfSpace (σ : ℝ) : IsOpen (halfSpace σ) :=
  isOpen_lt continuous_const (by fun_prop)

private theorem neg_abs_le_mul {σ : ℝ} (hσ : σ * σ = 1) (x : ℝ) : -|x| ≤ σ * x := by
  have hσ1 : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have h := neg_abs_le (σ * x)
  rwa [abs_mul, hσ1, one_mul] at h

/-- A supported family of space moved far to one side. -/
private theorem exists_shifted {σ : ℝ} (hσ : σ * σ = 1) {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily univ Θ) :
    ∃ R : ℝ, 0 ≤ R ∧ IsSupportedFamily (halfSpace σ) fun t x =>
      Θ t (x - EuclideanSpace.single 0 (σ * R)) + EuclideanSpace.single 0 (σ * R) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, h5⟩ := hΘ
  obtain ⟨R, hR0, hR⟩ := hC.isBounded.exists_pos_norm_lt
  refine ⟨R, hR0.le, ?_, fun x => by simp only [h2, sub_add_cancel],
    ⟨fun t x => Θ' t (x - EuclideanSpace.single 0 (σ * R)) + EuclideanSpace.single 0 (σ * R), ?_,
      fun t x => ?_⟩,
    (· + EuclideanSpace.single 0 (σ * R)) '' C, hC.image (continuous_add_const _), ?_,
    fun t x hx => ?_⟩
  · exact (h1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  · exact (h3.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  · simp only [add_sub_cancel_right, (h4 t _).1, (h4 t _).2, sub_add_cancel, and_self]
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x (0 : Fin 3)
    have h := neg_abs_le_mul hσ (x 0)
    show 0 < σ * (x + EuclideanSpace.single (0 : Fin 3) (σ * R)) 0
    have e : σ * (x + EuclideanSpace.single (0 : Fin 3) (σ * R)) 0 = σ * x 0 + (σ * σ) * R := by
      simp
      ring
    rw [e, hσ]
    linarith [hR x hx]
  · simp only [h5 t _ fun h => hx ⟨_, h, sub_add_cancel _ _⟩, sub_add_cancel]

/-- **A framed link of a half-space is moved within it to a drawn link.** -/
theorem exists_drawnSide {σ : ℝ} (hσ : σ * σ = 1) {n : ℕ} (M : FramedLink Space n)
    (hM : ∀ i t, M.toFun i t ∈ halfSpace σ) :
    ∃ (X : DrawnLink) (G : ℝ → Space → Space), IsSupportedFamily (halfSpace σ) G ∧
      X.link.carrier ⊆ halfSpace σ ∧ (∀ j, 0 < σ * (X.diagram.tail j).1) ∧
      ∀ {Ξ : sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1},
        (∀ i t, ∀ᶠ x in 𝓝 (M.toFun i t), Ξ (stereoInv x) = stereoInv (G 1 x)) →
        ∀ {K K' : SphereLink}, IsSphereImage K M → IsVerticalLink K' X.link →
          K.IsMappedTo Ξ K' := by
  obtain ⟨P, M₀, e, hiso, hb, hl⟩ := FurtherTheory.FoamHomology.exists_isBlackboardDiagram M
  obtain ⟨Θ, hΘ, h0, h1⟩ := FramedLink.IsotopicB.exists_supportedFamily_fderiv hiso
  obtain ⟨R, hR, hΘ'⟩ := exists_shifted hσ hΘ
  set w : Space := EuclideanSpace.single 0 (σ * R) with hw
  -- the link is moved away from the plane
  have hcar : IsCompact M.toLink.carrier := M.toLink.isCompact_carrier
  have hside : ∀ x ∈ halfSpace σ, ∀ r : ℝ, 0 ≤ r → x + r • w ∈ halfSpace σ := fun x hx r hr => by
    have e : σ * (x + r • w) 0 = σ * x 0 + (σ * σ) * (r * R) := by
      simp [hw]
      ring
    show 0 < σ * (x + r • w) 0
    rw [e, hσ, one_mul]
    exact add_pos_of_pos_of_nonneg hx (mul_nonneg hr hR)
  have hsub : M.toLink.carrier ⊆ halfSpace σ := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
    exact hM i t
  obtain ⟨Θ₁, τ, hΘ₁, -, -, -, hτ, -, hag⟩ := exists_supportedFamily_extending
    (f := fun r y => y + r • w) hcar isOpen_univ (subset_univ _)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn (fun y _ => by simp)
    (isOpen_halfSpace σ) isOpen_empty (fun _ _ hy => hy.1.elim)
    (fun s _ x _ y _ h => add_right_cancel h) (fun s _ y _ => by
      rw [fderiv_add_const]
      exact fderiv_fun_id (𝕜 := ℝ) (x := y) ▸ bijective_id)
    (fun s hs y hy => Or.inl (hside y (hsub hy) s hs.1))
  have hG := hΘ'.comp hΘ₁
  have hnear : ∀ i t, ∀ᶠ y in 𝓝 (M.toFun i t), Θ 1 (Θ₁ 1 y - w) + w = Θ 1 y + w := fun i t => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hag _ (Link.mem_carrier.2 ⟨i, t, rfl⟩)]
      with y hy
    rw [hy, hτ, one_smul, add_sub_cancel_right]
  have hG1 : ∀ i t, Θ 1 (Θ₁ 1 (M.toFun i t) - w) + w = M₀.toFun i t + w := fun i t => by
    rw [(hnear i t).self_of_nhds, h0]
  -- the drawn link there
  let B : ℝ := 1 + ∑ j, |(P.target.diagram.tail j).1|
  let X : DrawnLink := slidDrawing P.target (σ * B, 0) (-(σ * R))
  have hslid : ∀ i t, slidLink M₀.toLink (-(σ * R)) i t = M₀.toFun i t + w := fun i t => by
    rw [slidLink_apply, hw, sub_eq_add_neg]
    congr 1
    ext j
    fin_cases j <;> simp
  have hX : ∀ i, (slidLink M₀.toLink (-(σ * R))).toFun i = X.link (e i) := fun i => funext fun t =>
    congrArg (fun f : ℝ → Space => f t - EuclideanSpace.single 0 (-(σ * R))) (hl i)
  let M' : FramedLink Space n := .blackboard (slidLink M₀.toLink (-(σ * R)))
    (EuclideanSpace.single 2 1) fun i t c => by
      have hd : deriv (slidLink M₀.toLink (-(σ * R)) i) t = deriv (M₀.toFun i) t :=
        deriv_sub_const _
      exact hd ▸ hb.not_tangent i t c
  refine ⟨X, _, hG, fun x hx => ?_, fun j => ?_, fun {Ξ} hΞ {K K'} hK hK' =>
    isMappedTo_of_isSphereImage (M' := M') (fun i t => (hG.contDiff 1).differentiable (by simp) _)
      (fun i t => (hG1 i t).trans (hslid i t).symm) (fun i t => ?_) hΞ hK ?_⟩
  · obtain ⟨j, t, rfl⟩ := Link.mem_carrier.1 hx
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [show X.link (e i) t = _ from (congrFun (hX i) t).symm.trans (hslid i t), ← hG1]
    exact hG.mapsTo 1 (hM i t)
  · show 0 < σ * (σ * B + (P.target.diagram.tail j).1)
    have h2 : |(P.target.diagram.tail j).1| ≤ ∑ j, |(P.target.diagram.tail j).1| :=
      Finset.single_le_sum (f := fun j => |(P.target.diagram.tail j).1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    rw [mul_add, ← mul_assoc, hσ, one_mul]
    linarith [neg_abs_le_mul hσ (P.target.diagram.tail j).1]
  · rw [EventuallyEq.fderiv_eq (hnear i t), fderiv_add_const, h1]
    exact hb i t
  · constructor
    · rw [hK'.1]
      simp only [toSphere_velocity]
      refine Set.ext fun v => ⟨?_, ?_⟩
      · rintro ⟨j, t, a, ha, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨i, t, a, ha, by rw [← hX]; rfl⟩
      · rintro ⟨i, t, a, ha, rfl⟩
        exact ⟨e i, t, a, ha, by rw [← hX]; rfl⟩
    · rw [hK'.2]
      refine Set.ext fun v => ⟨?_, ?_⟩
      · rintro ⟨j, t, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨i, t, by rw [← hX]; rfl⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨e i, t, by rw [← hX]; rfl⟩

end FurtherNotions.FoamAlgebra

end
