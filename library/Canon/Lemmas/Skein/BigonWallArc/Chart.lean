/-
The band of a trivial arc of the bigon, scaled to a finger at the wall.
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonWallArc.Sign
import Canon.Lemmas.Skein.BigonWallArc.Snoc
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.BigonStrip.BoxModelsLoop
import Canon.Lemmas.Skein.BigonRightRelators

/-!
# The band of a trivial arc, scaled to a finger at the wall

A trivial arc of a stated tangle of the bigon `[0, 1] × ℝ` is the image, by an
orientation-preserving chart `ψ` at a boundary point and a change of heights `f`, of the
standard arc over the parabola `4 x₀ = 1 - x₁²` of the half-plane.  The scalings
`(x₀, x₁) ↦ (l² x₀, l x₁)` of the half-plane (`Skein.parabolaScale`) carry this parabola to the
parabolas `4 x₀ = l² - x₁²`, so the chart `ψ` after the scaling by `l`, with the change of
heights `h ↦ f (1/2 + l (h - 1/2))`, gives a band (`Skein.scaledReturnBand`) whose core lies
over the arc `t ↦ ψ (l² t (1 - t), l (2 t - 1))`, at the heights `f (1/2 + l (1/2 - t))`.

For `0 < l ≤ 1` these bands stay in the half-ball of the chart, so beside a tangle which the
half-ball does not meet, and whose ends on the wall have their heights outside the heights of
the half-ball, they are germs of tangles.  For small `l` the core lies in any given box round
the point `(ψ 0, f (1/2))` of the wall, and the second coordinate of the strip is strictly
monotone along it (`Skein.Bigon.exists_forall_derivWithin_snd_neg`): the band is a strict finger.

## Main definitions

* `Skein.parabolaScale l`: the scaling `(x₀, x₁) ↦ (l² x₀, l x₁)` of the half-plane.
* `Skein.scaledReturnBand ψ f l`: the band of the trivial arc of `ψ`, `f` scaled by `l` towards
  the point `(ψ 0, f (1/2))`, with the transversal variable clamped.

## Main statements

* `Skein.IsOrientedHalfDisc.comp_parabolaScale`: a chart after a scaling by `0 < l ≤ 1` is a
  chart.
* `Skein.isTangleGerm_scaledReturnBand`: a scaled band alone is a germ of a tangle.
* `Skein.contMDiffOn_scaledReturnBand_family`: the scaled bands depend smoothly on the factor.
* `Skein.Bigon.exists_isStrictFinger_scaledReturnBand`: the small scaled bands are strict
  fingers in a given box.
* `Skein.Bigon.exists_isTangleGermFamily_returnBand`: the band of a trivial arc off a tangle is
  moved, by a family of germs beside the germ of the tangle, to a strict finger in a given box.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein

/-! ### The scaling of the half-plane which keeps the parabolas -/

/-- The scaling `(x₀, x₁) ↦ (l² x₀, l x₁)` of the half-plane: it carries the parabola
`4 x₀ = 1 - x₁²` to the parabola `4 x₀ = l² - x₁²`. -/
def parabolaScale (l : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[l ^ 2 * x.1 0, l * x.1 1], by simpa using mul_nonneg (sq_nonneg l) x.2⟩

/-- The first coordinate of a scaled point. -/
theorem parabolaScale_val_zero (l : ℝ) (x : EuclideanHalfSpace 2) :
    (parabolaScale l x).val 0 = l ^ 2 * x.val 0 :=
  rfl

/-- The second coordinate of a scaled point. -/
theorem parabolaScale_val_one (l : ℝ) (x : EuclideanHalfSpace 2) :
    (parabolaScale l x).val 1 = l * x.val 1 :=
  rfl

/-- The scaling by the factor `1` is the identity. -/
theorem parabolaScale_one (x : EuclideanHalfSpace 2) : parabolaScale 1 x = x :=
  PuncturedHalfPlane.ext_val (by rw [parabolaScale_val_zero, one_pow, one_mul])
    (by rw [parabolaScale_val_one, one_mul])

/-- The scaling is a squeeze towards the boundary line after a stretch along it. -/
theorem parabolaScale_eq (l : ℝ) :
    parabolaScale l = halfPlaneSqueeze l ∘ HalfPlaneBoundary.stretch l 0 := by
  funext x
  refine PuncturedHalfPlane.ext_val ?_ ?_
  · rw [parabolaScale_val_zero, Function.comp_apply, halfPlaneSqueeze_val_zero]
    exact congrArg _ (HalfPlaneBoundary.stretch_val_zero l 0 x).symm
  · rw [parabolaScale_val_one, Function.comp_apply, halfPlaneSqueeze_val_one]
    exact ((HalfPlaneBoundary.stretch_val_one l 0 x).trans (add_zero _)).symm

/-- The scalings by the factors of a smooth path depend smoothly on the time and the point
together. -/
theorem contMDiff_parabolaScale_family {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => parabolaScale (ρ p.1) p.2 := by
  refine Surface.HalfSpace.contMDiff_prod_of_contDiffOn
    (F := fun t x => parabolaScale (ρ t) x)
    (Ψ := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => !₂[ρ q.1 ^ 2 * q.2 0, ρ q.1 * q.2 1]) ?_
    fun t x => rfl
  have hcoord : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 k :=
    fun k => (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  refine ContDiff.contDiffOn ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ((hρ.comp contDiff_fst).pow 2).mul (hcoord 0)
  · simpa using (hρ.comp contDiff_fst).mul (hcoord 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An orientation-preserving chart at a boundary point, precomposed with an
orientation-preserving chart of the half-plane at its boundary which maps the standard half-disc
into itself, is such a chart. -/
theorem IsOrientedHalfDisc.comp_of_mapsTo {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    {φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hφ : IsOrientedHalfDisc halfPlaneOrientation φ)
    (hmaps : MapsTo φ standardHalfDisc standardHalfDisc) : IsOrientedHalfDisc o (ψ ∘ φ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  obtain ⟨k1, k2, k3, k4⟩ := hφ
  refine ⟨h1.comp k1, fun x => ?_, h3.comp k3 hmaps, fun x => ?_⟩
  · exact (h2 _).comp (k2 x) (h1.mdifferentiableAt (by simp)) (k1.mdifferentiableAt (by simp))
  · rw [Function.comp_apply, h4, ← k4 x, Manifold.mem_boundary_euclideanHalfSpace_iff]

/-- An orientation-preserving chart at a boundary point, precomposed with the scaling
`(x₀, x₁) ↦ (l² x₀, l x₁)` for `0 < l ≤ 1`, is such a chart. -/
theorem IsOrientedHalfDisc.comp_parabolaScale {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {l : ℝ} (hl : 0 < l)
    (hl1 : l ≤ 1) : IsOrientedHalfDisc o (ψ ∘ parabolaScale l) := by
  rw [parabolaScale_eq, ← Function.comp_assoc]
  refine (hψ.comp_halfPlaneSqueeze hl.ne' (by nlinarith)).comp_of_mapsTo
    (HalfPlaneBoundary.isOrientedHalfDisc_stretch hl 0) fun x hx k => ?_
  fin_cases k
  · change |(HalfPlaneBoundary.stretch l 0 x).val 0| ≤ 3
    rw [HalfPlaneBoundary.stretch_val_zero]
    exact hx 0
  · change |(HalfPlaneBoundary.stretch l 0 x).val 1| ≤ 3
    rw [HalfPlaneBoundary.stretch_val_one, add_zero, abs_mul, abs_of_pos hl]
    have := hx 1
    nlinarith [abs_nonneg (x.val 1)]

/-! ### The band of a trivial arc, scaled towards the base point of its chart -/

/-- The band of the trivial arc of the chart `ψ` and the change of heights `f`, scaled by the
factor `l` towards the point `(ψ 0, f (1/2))`: the band of the trivial arc of the chart
`ψ ∘ parabolaScale l` and of the change of heights `h ↦ f (1/2 + l (h - 1/2))`, with the
transversal variable clamped.  Its core runs over the arc of parabola
`t ↦ ψ (l² t (1 - t), l (2 t - 1))`, at the heights `f (1/2 + l (1/2 - t))`. -/
def scaledReturnBand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (l : ℝ) (p : ℝ × ℝ) : S × ℝ :=
  returnBand (ψ ∘ parabolaScale l) (fun h => f (1 / 2 + l * (h - 1 / 2))) (p.1, bandClamp p.2)

omit [TopologicalSpace S] in
/-- The points of the scaled band. -/
theorem scaledReturnBand_apply (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (l t s : ℝ) :
    scaledReturnBand ψ f l (t, s) =
      (ψ (parabolaScale l (halfDiscCompress (arch (fun t => 2 * t - 1) t))),
        f (1 / 2 + l * (1 / 2 - t + bandClamp s / 4))) := by
  refine Prod.ext rfl ?_
  change f (1 / 2 + l * (1 + (0 - 1) * t + 1 / 4 * bandClamp s - 1 / 2)) = _
  congr 1
  ring

omit [TopologicalSpace S] in
/-- For the factor `1` the scaled band is the band of the trivial arc, clamped. -/
theorem scaledReturnBand_one (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    scaledReturnBand ψ f 1 = fun p => returnBand ψ f (p.1, bandClamp p.2) := by
  have h1 : ψ ∘ parabolaScale 1 = ψ := funext fun x => congrArg ψ (parabolaScale_one x)
  have h2 : (fun h : ℝ => f (1 / 2 + 1 * (h - 1 / 2))) = f := funext fun h => by
    congr 1
    ring
  funext p
  rw [scaledReturnBand, h1, h2]

/-- The point of the parameter `t ∈ [0, 1]` of the scaled arc of parabola. -/
theorem parabolaScale_halfDiscCompress_arch (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parabolaScale l (halfDiscCompress (arch (fun t => 2 * t - 1) t)) =
      halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)) := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hfix : halfDiscCompress (arch (fun t => 2 * t - 1) t) = arch (fun t => 2 * t - 1) t := by
    refine halfDiscCompress_of_abs_le fun k => ?_
    fin_cases k
    · change |(arch (fun t => 2 * t - 1) t).val 0| ≤ 2
      rw [arch_val_zero, max_eq_left h0, abs_of_nonneg h0]
      nlinarith [ht.1, ht.2]
    · change |(arch (fun t => 2 * t - 1) t).val 1| ≤ 2
      rw [arch_val_one, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  rw [hfix]
  refine PuncturedHalfPlane.ext_val ?_ ?_
  · rw [parabolaScale_val_zero, arch_val_zero, max_eq_left h0, halfPlanePt_val_zero,
      max_eq_left (mul_nonneg (sq_nonneg l) h0)]
  · rw [parabolaScale_val_one, arch_val_one, halfPlanePt_val_one]

omit [TopologicalSpace S] in
/-- The core of the scaled band. -/
theorem scaledReturnBand_core (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (l : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    scaledReturnBand ψ f l (t, 0) =
      (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1))), f (1 / 2 + l * (1 / 2 - t))) := by
  rw [scaledReturnBand_apply, parabolaScale_halfDiscCompress_arch l ht, bandClamp_zero, zero_div,
    add_zero]

/-- The scaled change of heights is a change of heights. -/
theorem isHeightChange_scaled {f : ℝ → ℝ} (hf : IsHeightChange f) {l : ℝ} (hl : 0 < l) :
    IsHeightChange fun h => f (1 / 2 + l * (h - 1 / 2)) := by
  have hd : ∀ h : ℝ, HasDerivAt (fun h : ℝ => 1 / 2 + l * (h - 1 / 2)) l h := fun h => by
    have := (((hasDerivAt_id h).sub_const (1 / 2)).const_mul l).const_add (1 / 2)
    simpa using this
  refine ⟨hf.1.comp (by fun_prop), fun h => ?_⟩
  have hfd : HasDerivAt f (deriv f (1 / 2 + l * (h - 1 / 2))) (1 / 2 + l * (h - 1 / 2)) :=
    (hf.1.differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun h => f (1 / 2 + l * (h - 1 / 2)))
      (deriv f (1 / 2 + l * (h - 1 / 2)) * l) h := hfd.comp h (hd h)
  rw [hcomp.deriv]
  exact mul_pos (hf.2 _) hl

omit [IsManifold I ∞ S] in
/-- The scaled bands by the factors of a smooth path depend smoothly on the time and the
parameters of the band together. -/
theorem contMDiffOn_scaledReturnBand_family {ψ : EuclideanHalfSpace 2 → S}
    (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => scaledReturnBand ψ f (ρ q.1) q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  -- the standard band with the transversal variable clamped, with the time beside it
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ∞
      (fun q : ℝ × ℝ × ℝ => (q.1,
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)
          (q.2.1, bandClamp q.2.2)))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((isTangleParam_returnArc.1.2.1 0).comp
        (contDiff_prodMap_bandClamp.comp contDiff_snd).contMDiff.contMDiffOn
        fun q hq => prodMap_bandClamp_mem_bandRect hq.2)
  -- the chart and the change of heights, with the scaling of the time
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ => (q.1, halfDiscCompress q.2.1) :=
    contMDiff_fst.prodMk (contMDiff_halfDiscCompress.comp (contMDiff_fst.comp contMDiff_snd))
  have hρq : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ => ρ q.1 := hρ.contMDiff.comp contMDiff_fst
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ => q.2.2 := contMDiff_snd.comp contMDiff_snd
  have hheight : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ => f (1 / 2 + ρ q.1 * (q.2.2 - 1 / 2)) :=
    hf.contMDiff.comp (contMDiff_const.add (hρq.mul (hh.sub contMDiff_const)))
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ =>
        (ψ (parabolaScale (ρ q.1) (halfDiscCompress q.2.1)),
          f (1 / 2 + ρ q.1 * (q.2.2 - 1 / 2))) :=
    (hψ.comp ((contMDiff_parabolaScale_family hρ).comp h2)).prodMk hheight
  exact h3.comp_contMDiffOn h1

variable [FiniteDimensional ℝ E]

/-- **The scaled band alone is a germ of a tangle.** -/
theorem isTangleGerm_scaledReturnBand {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {f : ℝ → ℝ}
    (hf : IsHeightChange f) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    IsTangleGerm I (I.boundary S) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))
      fun _ : Fin 1 => scaledReturnBand ψ f l :=
  (isTangleParam_returnBand (hψ.comp_parabolaScale hl hl1)
    (isHeightChange_scaled hf hl)).isTangleGerm_clampArc

end Skein

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
  {f : ℝ → ℝ}

/-! ### The small scaled bands are strict fingers -/

/-- The band of a trivial arc at a wall of the strip, scaled by a small factor towards the base
point of its chart, is a strict finger in a given box round this point. -/
theorem exists_isStrictFinger_scaledReturnBand (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {r y₀ y₁ h₀ h₁ : ℝ} (hr : 0 < r) (hy₀ : y₀ < (ψ 0).2)
    (hy₁ : (ψ 0).2 < y₁) (hh₀ : h₀ < f (1 / 2)) (hh₁ : f (1 / 2) < h₁) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ l₁ ≤ 1 ∧
      IsStrictFinger ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) (scaledReturnBand ψ f l₁) := by
  obtain ⟨l₀, hl₀, hsign⟩ := exists_forall_derivWithin_snd_neg hψ
  -- the cores of the scaled bands: a continuous map of the factor and the parameter
  have hGc : Continuous fun q : ℝ × ℝ =>
      (ψ (halfPlanePt (q.1 ^ 2 * (q.2 * (1 - q.2))) (q.1 * (2 * q.2 - 1))),
        f (1 / 2 + q.1 * (1 / 2 - q.2))) := by
    have h1 : Continuous fun q : ℝ × ℝ =>
        (q.1 ^ 2 * (q.2 * (1 - q.2)), q.1 * (2 * q.2 - 1)) := by fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => 1 / 2 + q.1 * (1 / 2 - q.2) := by fun_prop
    exact (hψ.1.continuous.comp (continuous_halfPlanePt.comp h1)).prodMk
      (hf.1.continuous.comp h2)
  -- the open box
  have hUo : IsOpen {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ | |(p.1.1 : ℝ) - ((ψ 0).1 : ℝ)| < r ∧
      y₀ < p.1.2 ∧ p.1.2 < y₁ ∧ h₀ < p.2 ∧ p.2 < h₁} := by
    have c1 : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => |(p.1.1 : ℝ) - ((ψ 0).1 : ℝ)| := by
      fun_prop
    have c2 : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.1.2 := by fun_prop
    have c3 : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.2 := by fun_prop
    exact (isOpen_lt c1 continuous_const).and ((isOpen_lt continuous_const c2).and
      ((isOpen_lt c2 continuous_const).and ((isOpen_lt continuous_const c3).and
        (isOpen_lt c3 continuous_const))))
  have hzero : ψ (halfPlanePt 0 0) = ψ 0 :=
    congrArg ψ (eq_halfPlanePt_zero (x := 0) (b := 0) rfl rfl).symm
  obtain ⟨u, v, hu, -, h0u, hIv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hUo.preimage hGc) (by
      rintro ⟨l, t⟩ ⟨hl, -⟩
      obtain rfl : l = 0 := hl
      change |((ψ (halfPlanePt ((0 : ℝ) ^ 2 * (t * (1 - t))) (0 * (2 * t - 1)))).1 : ℝ) -
        ((ψ 0).1 : ℝ)| < r ∧ y₀ < (ψ (halfPlanePt ((0 : ℝ) ^ 2 * (t * (1 - t)))
          (0 * (2 * t - 1)))).2 ∧ (ψ (halfPlanePt ((0 : ℝ) ^ 2 * (t * (1 - t)))
          (0 * (2 * t - 1)))).2 < y₁ ∧ h₀ < f (1 / 2 + 0 * (1 / 2 - t)) ∧
          f (1 / 2 + 0 * (1 / 2 - t)) < h₁
      have e1 : (0 : ℝ) ^ 2 * (t * (1 - t)) = 0 := by ring
      rw [e1, zero_mul, zero_mul, add_zero, hzero, sub_self, abs_zero]
      exact ⟨hr, hy₀, hy₁, hh₀, hh₁⟩)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  -- the factor
  obtain ⟨l, hl, hl1, hll₀, hlη⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ l₀ ∧ l < η :=
    ⟨min 1 (min l₀ (η / 2)), lt_min one_pos (lt_min hl₀ (half_pos hη)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)⟩
  have hlu : l ∈ u := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl]
    exact hlη)
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1,
      |((ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).1 : ℝ) - ((ψ 0).1 : ℝ)| < r ∧
        y₀ < (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2 ∧
        (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2 < y₁ ∧
        h₀ < f (1 / 2 + l * (1 / 2 - t)) ∧ f (1 / 2 + l * (1 / 2 - t)) < h₁ :=
    fun t ht => huv (mk_mem_prod hlu (hIv ht))
  have h0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  refine ⟨l, hl, hl1, (isTangleGerm_scaledReturnBand hψ hf hl hl1).contMDiffOn 0,
    fun t _ s => ?_, fun t _ => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [scaledReturnBand_apply, scaledReturnBand_apply]
  · -- the transversals are run through upwards
    have hclamp : HasDerivAt bandClamp 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq bandClamp_eventuallyEq
    have hin : HasDerivAt (fun s : ℝ => 1 / 2 + l * (1 / 2 - t + bandClamp s / 4)) (l * (1 / 4))
        0 := by
      have := (((hclamp.div_const 4).const_add (1 / 2 - t)).const_mul l).const_add (1 / 2)
      simpa using this
    have hfd : HasDerivAt f (deriv f (1 / 2 + l * (1 / 2 - t + bandClamp 0 / 4)))
        (1 / 2 + l * (1 / 2 - t + bandClamp 0 / 4)) :=
      (hf.1.differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt (fun s => (scaledReturnBand ψ f l (t, s)).2)
        (deriv f (1 / 2 + l * (1 / 2 - t + bandClamp 0 / 4)) * (l * (1 / 4))) 0 := by
      have := hfd.comp 0 hin
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      change (scaledReturnBand ψ f l (t, s)).2 = f (1 / 2 + l * (1 / 2 - t + bandClamp s / 4))
      rw [scaledReturnBand_apply]
    rw [hcomp.deriv]
    exact mul_pos (hf.2 _) (mul_pos hl (by norm_num))
  · -- the core lies in the box
    rw [scaledReturnBand_core ψ f l ht]
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbox t ht
    exact ⟨b1.le, ⟨b2.le, b3.le⟩, ⟨b4.le, b5.le⟩⟩
  · -- the core meets the wall exactly at its two ends
    rw [scaledReturnBand_core ψ f l ht]
    constructor
    · intro he
      have hb : ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1))) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
        rw [mem_boundary_strip_iff] at h0 ⊢
        rwa [he]
      have hv := (hψ.2.2.2 _).1 hb
      rw [halfPlanePt_val_zero] at hv
      have h1 : l ^ 2 * (t * (1 - t)) ≤ 0 := hv ▸ le_max_left _ _
      have h2 : t * (1 - t) ≤ 0 := by
        by_contra hpos
        exact absurd h1 (not_le.2 (mul_pos (pow_pos hl 2) (not_le.1 hpos)))
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · right
        have : 1 - t ≤ 0 := by
          by_contra hpos
          exact absurd h2 (not_le.2 (mul_pos h (not_le.1 hpos)))
        linarith [ht.2]
    · rintro (rfl | rfl)
      · have e1 : l ^ 2 * ((0 : ℝ) * (1 - 0)) = 0 := by ring
        rw [e1]
        exact fst_halfPlanePt_eq hψ _
      · have e1 : l ^ 2 * ((1 : ℝ) * (1 - 1)) = 0 := by ring
        rw [e1]
        exact fst_halfPlanePt_eq hψ _
  · -- the second coordinate is strictly monotone along the core
    have hcongr : derivWithin (fun t => (scaledReturnBand ψ f l (t, 0)).1.2) (Icc 0 1) t =
        derivWithin (fun t : ℝ => (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2)
          (Icc 0 1) t :=
      derivWithin_congr (fun t' ht' => by rw [scaledReturnBand_core ψ f l ht'])
        (by rw [scaledReturnBand_core ψ f l ht])
    rw [hcongr]
    exact hsign l ⟨hl, hll₀⟩ t ht
  · -- the end `t = 1` is the lower one
    rw [scaledReturnBand_core ψ f l (right_mem_Icc.2 zero_le_one),
      scaledReturnBand_core ψ f l (left_mem_Icc.2 zero_le_one)]
    exact hmono (by linarith)

/-! ### The family -/

/-- The band of a trivial arc off a tangle is moved, by a family of
germs beside the germ of the tangle, to a strict finger in a given box round the point
`(ψ 0, f (1/2))` of the wall. -/
theorem exists_isTangleGermFamily_returnBand
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) (bandSystemSet c a))
    (hgap : IsWallGap a ψ f) {r y₀ y₁ h₀ h₁ : ℝ} (hr : 0 < r) (hy₀ : y₀ < (ψ 0).2)
    (hy₁ : (ψ 0).2 < y₁) (hh₀ : h₀ < f (1 / 2)) (hh₁ : f (1 / 2) < h₁) :
    ∃ Φ : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun _ => c)
        (fun u => Fin.snoc (clampArc a) (Φ u)) ∧
      Φ 0 = (fun p => returnBand ψ f (p.1, bandClamp p.2)) ∧
      IsStrictFinger ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) (Φ 1) := by
  obtain ⟨l₁, hl₁, hl₁1, hfinger⟩ :=
    exists_isStrictFinger_scaledReturnBand hψ hf hr hy₀ hy₁ hh₀ hh₁
  have hg := hc.isTangleGerm_clampArc
  have hρ : ContDiff ℝ ∞ fun u : ℝ => 1 + u * (l₁ - 1) := by fun_prop
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 + u * (l₁ - 1) ∧ 1 + u * (l₁ - 1) ≤ 1 := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the heights of the cores of the scaled bands
  have hht : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      1 / 2 + l * (1 / 2 - t) ∈ Icc (0 : ℝ) 1 := fun l hl hl1 t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  -- the cores of the scaled bands lie in the half-ball of the chart
  have hball : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      scaledReturnBand ψ f l (t, 0) ∈ Prod.map ψ f '' standardHalfBall := fun l hl hl1 t ht => by
    rw [scaledReturnBand_core ψ f l ht]
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have h1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have hl2 : l ^ 2 ≤ 1 := by nlinarith
    refine ⟨(halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)), 1 / 2 + l * (1 / 2 - t)),
      ⟨halfPlanePt_mem_standardHalfDisc (by nlinarith [sq_nonneg l]) ?_, ?_, ?_⟩, rfl⟩
    · rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    · linarith [(hht l hl hl1 t ht).1]
    · linarith [(hht l hl hl1 t ht).2]
  refine ⟨fun u => scaledReturnBand ψ f (1 + u * (l₁ - 1)),
    ⟨fun i => hg.isTangleGermFamily_const.1 i, fun j => ?_, fun u hu => ?_⟩, ?_, ?_⟩
  · -- the family is jointly smooth
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact contMDiffOn_scaledReturnBand_family hψ.1 hf.1 hρ
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact hg.isTangleGermFamily_const.2.1 j
  · -- at every time the germ of the tangle and the scaled band form a germ
    obtain ⟨hpos, hle⟩ := hmem u hu
    refine IsTangleGerm.snoc hg (isTangleGerm_scaledReturnBand hψ hf hpos hle)
      (fun k s hs t ht hEq => ?_) (fun j t ht t' ht' hw hEq => ?_)
    · -- the core of the scaled band is in the half-ball, which the tangle does not meet
      replace hEq : core c (clampArc a) k s = scaledReturnBand ψ f (1 + u * (l₁ - 1)) (t, 0) :=
        hEq
      refine Set.disjoint_left.1 hdisj (hball _ hpos hle t ht) ?_
      rw [← hEq]
      rcases k with i | j
      · exact core_mem_bandSystemSet c a (Sum.inl i) hs
      · have := core_mem_bandSystemSet c a (Sum.inr j) hs
        change clampArc a j (s, 0) ∈ bandSystemSet c a
        rwa [clampArc_zero]
    · -- the ends of the scaled band have their heights in the gap of the half-ball
      replace hw : ((clampArc a j (t, 0)).1.1 : ℝ) =
          ((scaledReturnBand ψ f (1 + u * (l₁ - 1)) (t', 0)).1.1 : ℝ) := hw
      replace hEq : (clampArc a j (t, 0)).2 =
          (scaledReturnBand ψ f (1 + u * (l₁ - 1)) (t', 0)).2 := hEq
      have ht'I : t' ∈ Icc (0 : ℝ) 1 := by
        rcases ht' with rfl | rfl
        · exact left_mem_Icc.2 zero_le_one
        · exact right_mem_Icc.2 zero_le_one
      have hwall : ((scaledReturnBand ψ f (1 + u * (l₁ - 1)) (t', 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) := by
        rw [scaledReturnBand_core ψ f _ ht'I]
        rcases ht' with rfl | rfl
        · have e1 : (1 + u * (l₁ - 1)) ^ 2 * ((0 : ℝ) * (1 - 0)) = 0 := by ring
          rw [e1]
          exact fst_halfPlanePt_eq hψ _
        · have e1 : (1 + u * (l₁ - 1)) ^ 2 * ((1 : ℝ) * (1 - 1)) = 0 := by ring
          rw [e1]
          exact fst_halfPlanePt_eq hψ _
      rw [clampArc_zero] at hw hEq
      rw [hwall] at hw
      rw [scaledReturnBand_core ψ f _ ht'I] at hEq
      have hI := hht _ hpos hle t' ht'I
      have hlo : f (-3) < f (1 / 2 + (1 + u * (l₁ - 1)) * (1 / 2 - t')) :=
        hmono (by linarith [hI.1])
      have hhi : f (1 / 2 + (1 + u * (l₁ - 1)) * (1 / 2 - t')) < f 3 :=
        hmono (by linarith [hI.2])
      obtain ⟨b, rfl⟩ : ∃ b : Bool, t = endParam b := by
        rcases ht with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      change (a j (endParam b, 0)).2 = f (1 / 2 + (1 + u * (l₁ - 1)) * (1 / 2 - t')) at hEq
      rcases hgap j b hw with ⟨h, -⟩ | ⟨h, -⟩
      · linarith
      · linarith
  · -- at the time `0` the band is the band of the trivial arc
    change scaledReturnBand ψ f (1 + 0 * (l₁ - 1)) = _
    rw [zero_mul, add_zero]
    exact scaledReturnBand_one ψ f
  · -- at the time `1` the band is a strict finger in the box
    change IsStrictFinger _ _ _ (scaledReturnBand ψ f (1 + 1 * (l₁ - 1)))
    have e1 : 1 + 1 * (l₁ - 1) = l₁ := by ring
    rwa [e1]

end Skein.Bigon
