/-
Exact pictures of framed tangles of the box under a shear in a picture chart.
-/
import Canon.Lemmas.Skein.BigonPictureMove
import Canon.Lemmas.Skein.BigonStrip.AffineChart

/-!
# Exact pictures under a chart shear

A shear `q ↦ q + V q • e` along one coordinate of a picture chart of the box
(`Skein.Bigon.pictureChart`), with `V` smooth, zero off a box of the chart over the square of
half side `5/2`, and `∂V/∂e > -1`, is the expression in the chart of a map `Ψ` of the box which
is the identity off the image of that box.  This file follows the framed set of a framed tangle
under the rule of `Ψ` (`Skein.Bigon.tangentRule`): the column over the square and its complement
are mapped to themselves; a framed tangle which is exactly a picture `P` over the square
(`Skein.Bigon.IsExactPictureOn`) goes to one which is exactly the sheared picture, if `V` does
not depend on the depth near `P`; and off the column the framed set does not change.

## Main results

* `Skein.Bigon.chartShear_mem_square_iff`: a chart shear maps the square of half side `5/2`
  and its complement to themselves.
* `Skein.Bigon.shearMap_mem_pictureColumn_iff`: the map of the box maps the column over the
  square and its complement to themselves.
* `Skein.Bigon.IsExactPictureOn.chartShear`: the exact picture of the sheared tangle.
* `Skein.Bigon.mem_framing_chartShear_iff`: off the column the framed set does not change.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Skein.Bigon

/-! ### The shear in the coordinates of the chart -/

/-- A strictly increasing map of the line which is the identity off the interval `[-b, b]` maps
this interval and its complement to themselves. -/
private theorem abs_le_iff_of_strictMono {ψ : ℝ → ℝ} {b : ℝ} (hψ : StrictMono ψ)
    (hout : ∀ s, b < |s| → ψ s = s) (s : ℝ) : |ψ s| ≤ b ↔ |s| ≤ b := by
  constructor
  · intro hs
    by_contra hlt
    rw [not_le] at hlt
    rw [hout s hlt] at hs
    exact absurd hs (not_le.2 hlt)
  · intro hs
    rw [abs_le] at hs ⊢
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨b', hb'1, hb'2⟩ := exists_between hlt
      have h1 : ψ b' = b' := hout b' (by
        rw [abs_of_neg (by linarith)]
        linarith)
      have h2 : ψ b' < ψ s := hψ (by linarith [hs.1])
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨b', hb'1, hb'2⟩ := exists_between hlt
      have h1 : ψ b' = b' := hout b' (by
        rw [abs_of_pos (by linarith)]
        exact hb'1)
      have h2 : ψ s < ψ b' := hψ (by linarith [hs.2])
      linarith

variable {V : ℝ × ℝ × ℝ → ℝ} {Θ : ℝ} {e : ℝ × ℝ × ℝ}

/-- **A chart shear keeps the square of half side `5/2`.**  A shear `q ↦ q + V q • e` along one
coordinate, with `V` smooth, zero off the box `|ξ|, |ζ| ≤ 5/2`, `|θ| ≤ Θ`, and `∂V/∂e > -1`,
maps the points over the square `|ξ|, |ζ| ≤ 5/2` and the other points to themselves: along
every line in the direction `e` it is increasing, and the identity off the box. -/
theorem chartShear_mem_square_iff (hV : ContDiff ℝ ∞ V)
    (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1))
    (hmono : ∀ q, -1 < fderiv ℝ V q e) (q : ℝ × ℝ × ℝ) :
    |(q + V q • e).1| ≤ 5 / 2 ∧ |(q + V q • e).2.2| ≤ 5 / 2 ↔
      |q.1| ≤ 5 / 2 ∧ |q.2.2| ≤ 5 / 2 := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  rcases he with rfl | rfl | rfl
  · -- the shear across
    have hψ : StrictMono fun s : ℝ => s + V (s, q.2.1, q.2.2) := by
      refine strictMono_of_deriv_pos fun s => ?_
      have h1 : HasDerivAt (fun s : ℝ => ((s, q.2.1, q.2.2) : ℝ × ℝ × ℝ))
          ((1, 0, 0) : ℝ × ℝ × ℝ) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (q.2.1, q.2.2))
      have h2 := (hVd (s, q.2.1, q.2.2)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 : deriv (fun s : ℝ => s + V (s, q.2.1, q.2.2)) s =
          1 + fderiv ℝ V (s, q.2.1, q.2.2) (1, 0, 0) := ((hasDerivAt_id s).add h2).deriv
      rw [h3]
      linarith [hmono (s, q.2.1, q.2.2)]
    have hout : ∀ s : ℝ, 5 / 2 < |s| → s + V (s, q.2.1, q.2.2) = s := by
      intro s hs
      have h0 : V (s, q.2.1, q.2.2) = 0 := by
        by_contra hne
        exact absurd (hsupp _ hne).1 (not_le.2 hs)
      rw [h0, add_zero]
    have h : |q.1 + V q| ≤ 5 / 2 ↔ |q.1| ≤ 5 / 2 := abs_le_iff_of_strictMono hψ hout q.1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    exact and_congr_left fun _ => h
  · -- the shear in the depth
    simp
  · -- the shear along the box
    have hψ : StrictMono fun s : ℝ => s + V (q.1, q.2.1, s) := by
      refine strictMono_of_deriv_pos fun s => ?_
      have h1 : HasDerivAt (fun s : ℝ => ((q.1, q.2.1, s) : ℝ × ℝ × ℝ))
          ((0, 0, 1) : ℝ × ℝ × ℝ) s :=
        (hasDerivAt_const s q.1).prodMk ((hasDerivAt_const s q.2.1).prodMk (hasDerivAt_id s))
      have h2 := (hVd (q.1, q.2.1, s)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 : deriv (fun s : ℝ => s + V (q.1, q.2.1, s)) s =
          1 + fderiv ℝ V (q.1, q.2.1, s) (0, 0, 1) := ((hasDerivAt_id s).add h2).deriv
      rw [h3]
      linarith [hmono (q.1, q.2.1, s)]
    have hout : ∀ s : ℝ, 5 / 2 < |s| → s + V (q.1, q.2.1, s) = s := by
      intro s hs
      have h0 : V (q.1, q.2.1, s) = 0 := by
        by_contra hne
        exact absurd (hsupp _ hne).2.2 (not_le.2 hs)
      rw [h0, add_zero]
    have h : |q.2.2 + V q| ≤ 5 / 2 ↔ |q.2.2| ≤ 5 / 2 := abs_le_iff_of_strictMono hψ hout q.2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    exact and_congr_right fun _ => h

/-! ### The chart -/

variable {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}

/-- A point of a picture chart lies in the column over a square exactly if its coordinates
across and along the box lie in the square. -/
private theorem pictureChart_mem_pictureColumn_iff (hc : IsPictureChart w h f g Z₀ κ)
    (q : ℝ × ℝ × ℝ) (ρ : ℝ) :
    pictureChart f g Z₀ κ q ∈ pictureColumn f Z₀ κ ρ ↔ |q.1| ≤ ρ ∧ |q.2.2| ≤ ρ := by
  obtain ⟨-, -, hf', -, hκ, -⟩ := hc
  have hfi : Function.Injective f := (strictMono_of_deriv_pos hf').injective
  constructor
  · rintro ⟨ξ, ζ, hξ, hζ, h1, h2⟩
    have h3 : q.1 = ξ := hfi h1
    have h4 : q.2.2 = ζ := mul_left_cancel₀ hκ.ne' (add_left_cancel h2)
    rw [h3, h4]
    exact ⟨hξ, hζ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, q.2.2, h1, h2, rfl, rfl⟩

/-- A picture chart is differentiable. -/
private theorem differentiable_pictureChart (hc : IsPictureChart w h f g Z₀ κ) :
    Differentiable ℝ (pictureChart f g Z₀ κ) := by
  obtain ⟨hf, hg, -, -, -, -⟩ := hc
  have h1 : ContDiff ℝ ∞ (pictureChart f g Z₀ κ) :=
    (hf.comp contDiff_fst).prodMk ((hg.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
  exact h1.differentiable (by simp)

/-- The derivative of a picture chart in the direction of the depth. -/
private theorem fderiv_pictureChart_depth (hc : IsPictureChart w h f g Z₀ κ) (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (pictureChart f g Z₀ κ) x (0, 1, 0) = (0, deriv g x.2.1, 0) := by
  obtain ⟨hf, hg, -, -, -, -⟩ := hc
  have hA : HasFDerivAt (fun q : ℝ × ℝ × ℝ => f q.1)
      (deriv f x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    ((hf.differentiable (by simp)) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
  have hB : HasFDerivAt (fun q : ℝ × ℝ × ℝ => g q.2.1)
      (deriv g x.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((hg.differentiable (by simp)) x.2.1).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_fst.comp x hasFDerivAt_snd)
  have hC : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Z₀ + κ * q.2.2)
      (κ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((hasFDerivAt_snd.comp x hasFDerivAt_snd).const_mul κ).const_add Z₀
  have hD : HasFDerivAt (pictureChart f g Z₀ κ) _ x := hA.prodMk (hB.prodMk hC)
  rw [hD.fderiv]
  simp

/-! ### The map of the box -/

variable {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The map of a chart shear keeps the column.**  The map `Ψ` of the box which is a chart
shear in a picture chart, and the identity off the image of the box of the shear, maps the column
over the square of half side `5/2` and its complement to themselves. -/
theorem shearMap_mem_pictureColumn_iff (hc : IsPictureChart w h f g Z₀ κ)
    (hV : ContDiff ℝ ∞ V)
    (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1))
    (hmono : ∀ q, -1 < fderiv ℝ V q e)
    (hΨc : ∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e))
    (hΨid : ∀ p, p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p) (p : ℝ × ℝ × ℝ) :
    Ψ p ∈ pictureColumn f Z₀ κ (5 / 2) ↔ p ∈ pictureColumn f Z₀ κ (5 / 2) := by
  by_cases hp : p ∈ range (pictureChart f g Z₀ κ)
  · obtain ⟨q, rfl⟩ := hp
    rw [hΨc, pictureChart_mem_pictureColumn_iff hc, pictureChart_mem_pictureColumn_iff hc]
    exact chartShear_mem_square_iff hV hsupp he hmono q
  · rw [hΨid p fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩]

/-- Off the column over the square of half side `5/2` the map of a chart shear is the identity
near the point: its value is the point and its differential is the identity.  (The image of the
box of the shear is compact and lies in the column.) -/
private theorem shearMap_eq_of_notMem (hc : IsPictureChart w h f g Z₀ κ)
    (hΨid : ∀ p, p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ pictureColumn f Z₀ κ (5 / 2)) :
    Ψ p = p ∧ fderiv ℝ Ψ p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have hbox : {q : ℝ × ℝ × ℝ | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} =
      Icc (-(5 / 2) : ℝ) (5 / 2) ×ˢ (Icc (-Θ) Θ ×ˢ Icc (-(5 / 2) : ℝ) (5 / 2)) := by
    ext q
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  have hK : IsCompact (pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2}) := by
    rw [hbox]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (differentiable_pictureChart hc).continuous
  have hpK : p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} := by
    rintro ⟨q, hq, rfl⟩
    exact hp ((pictureChart_mem_pictureColumn_iff hc q _).2 ⟨hq.1, hq.2.2⟩)
  have hev : Ψ =ᶠ[𝓝 p] id := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with p' hp'
    exact hΨid p' hp'
  exact ⟨hΨid p hpK, hev.fderiv_eq.trans fderiv_id⟩

/-- The rule of the map of a chart shear on the vectors in the direction of the depth, at a
point of the chart where the shear does not depend on the depth: the vector `l ∂/∂θ` at `x`
goes to the vector `l ∂/∂θ` at the image of `x`. -/
private theorem fderiv_shearMap_depth (hc : IsPictureChart w h f g Z₀ κ)
    (hV : ContDiff ℝ ∞ V) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : ∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e))
    {x : ℝ × ℝ × ℝ} (hx : fderiv ℝ V x (0, 1, 0) = 0) (l : ℝ) :
    fderiv ℝ Ψ (pictureChart f g Z₀ κ x) (0, l * deriv g x.2.1, 0) =
      (0, l * deriv g (x + V x • e).2.1, 0) := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hcd := differentiable_pictureChart hc
  have hD : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q + V q • e)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + (fderiv ℝ V x).smulRight e) x :=
    (hasFDerivAt_id x).add ((hVd x).hasFDerivAt.smul_const e)
  have h1 : HasFDerivAt (fun q => Ψ (pictureChart f g Z₀ κ q))
      ((fderiv ℝ Ψ (pictureChart f g Z₀ κ x)).comp (fderiv ℝ (pictureChart f g Z₀ κ) x)) x :=
    (hΨd (pictureChart f g Z₀ κ x)).hasFDerivAt.comp x (hcd x).hasFDerivAt
  have h2 : HasFDerivAt (fun q => pictureChart f g Z₀ κ (q + V q • e))
      ((fderiv ℝ (pictureChart f g Z₀ κ) (x + V x • e)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + (fderiv ℝ V x).smulRight e)) x :=
    HasFDerivAt.comp (f := fun q : ℝ × ℝ × ℝ => q + V q • e) x
      (hcd (x + V x • e)).hasFDerivAt hD
  have h3 : (fun q => Ψ (pictureChart f g Z₀ κ q)) =
      fun q => pictureChart f g Z₀ κ (q + V q • e) := funext hΨc
  rw [h3] at h1
  have h4 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (0, 1, 0)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, hx, zero_smul, add_zero] at h4
  rw [fderiv_pictureChart_depth hc, fderiv_pictureChart_depth hc] at h4
  have h5 : ((0, l * deriv g x.2.1, 0) : ℝ × ℝ × ℝ) = l • (0, deriv g x.2.1, 0) := by simp
  rw [h5, map_smul, h4]
  simp

/-! ### The framed sets -/

/-- **The picture under a shear.**  Let `Ψ` be the map of the box of a chart shear
`D q = q + V q • e` along one coordinate of a picture chart, `B'` a framed tangle whose framed
set is the image of the one of `B` under the rule of `Ψ`, and let `B` be exactly the picture `P`
over the square of half side `5/2` of the chart.  If `V` does not depend on the depth at the
points of `P` over the square, then `B'` is exactly the picture `D '' P`. -/
theorem IsExactPictureOn.chartShear {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}
    (hc : IsPictureChart w h f g Z₀ κ) {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    {Θ : ℝ} (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    {e : ℝ × ℝ × ℝ} (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1))
    (hmono : ∀ q, -1 < fderiv ℝ V q e) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : ∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e))
    (hΨid : ∀ p, p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p)
    {a c a' c' : ℕ} {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    (hB' : B'.framing = tangentRule Ψ '' B.framing) {l : ℝ} {P : Set (ℝ × ℝ × ℝ)}
    (hP : IsExactPictureOn f g Z₀ κ l P B)
    (hflat : ∀ x ∈ P, |x.1| ≤ 5 / 2 → |x.2.2| ≤ 5 / 2 → fderiv ℝ V x (0, 1, 0) = 0) :
    IsExactPictureOn f g Z₀ κ l ((fun q => q + V q • e) '' P) B' := by
  intro q hq
  rw [hB']
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyC : y.1 ∈ pictureColumn f Z₀ κ (5 / 2) :=
      (shearMap_mem_pictureColumn_iff hc hV hsupp he hmono hΨc hΨid y.1).1 hq
    obtain ⟨x, hxP, hx1, hx3, rfl⟩ := (hP y hyC).1 hy
    have hD := (chartShear_mem_square_iff hV hsupp he hmono x).2 ⟨hx1, hx3⟩
    refine ⟨x + V x • e, ⟨x, hxP, rfl⟩, hD.1, hD.2, ?_⟩
    simp only [tangentRule]
    rw [hΨc, fderiv_shearMap_depth hc hV hΨ hΨc (hflat x hxP hx1 hx3) l]
  · rintro ⟨x', ⟨x, hxP, rfl⟩, hx'1, hx'3, rfl⟩
    obtain ⟨hx1, hx3⟩ := (chartShear_mem_square_iff hV hsupp he hmono x).1 ⟨hx'1, hx'3⟩
    have hy : (pictureChart f g Z₀ κ x, ((0 : ℝ), l * deriv g x.2.1, (0 : ℝ))) ∈ B.framing :=
      (hP _ ((pictureChart_mem_pictureColumn_iff hc x _).2 ⟨hx1, hx3⟩)).2
        ⟨x, hxP, hx1, hx3, rfl⟩
    refine ⟨_, hy, ?_⟩
    simp only [tangentRule]
    rw [hΨc, fderiv_shearMap_depth hc hV hΨ hΨc (hflat x hxP hx1 hx3) l]

/-- **Off the column.**  In the situation of `IsExactPictureOn.chartShear`, off the column
over the square of half side `5/2` the framed sets of `B` and `B'` are the same. -/
theorem mem_framing_chartShear_iff {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}
    (hc : IsPictureChart w h f g Z₀ κ) {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    {Θ : ℝ} (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    {e : ℝ × ℝ × ℝ} (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1))
    (hmono : ∀ q, -1 < fderiv ℝ V q e) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (_hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : ∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e))
    (hΨid : ∀ p, p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p)
    {a c a' c' : ℕ} {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    (hB' : B'.framing = tangentRule Ψ '' B.framing) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1 ∉ pictureColumn f Z₀ κ (5 / 2)) : q ∈ B'.framing ↔ q ∈ B.framing := by
  have hfix : ∀ y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), y.1 ∉ pictureColumn f Z₀ κ (5 / 2) →
      tangentRule Ψ y = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := shearMap_eq_of_notMem hc hΨid hy
    simp only [tangentRule]
    rw [h1, h2]
    rfl
  rw [hB']
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyC : y.1 ∉ pictureColumn f Z₀ κ (5 / 2) := fun hyC =>
      hq ((shearMap_mem_pictureColumn_iff hc hV hsupp he hmono hΨc hΨid y.1).2 hyC)
    rw [hfix y hyC]
    exact hy
  · intro hqB
    exact ⟨q, hqB, hfix q hq⟩

end Skein.Bigon
