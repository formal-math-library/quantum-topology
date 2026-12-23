/-
The flat lift of a map of the surface to a fibred three-manifold with a squared height.
-/
import Canon.Lemmas.Skein.SignedHeight.Basic
import Canon.Lemmas.Skein.SignedHeight.MapSign
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The flat lift of a map of the surface

Let `Q` be a squared height of `p : M → F` over an open part `W` of the surface
(`Skein.SignedHeight.IsSqHeight`).  In flat charts the interior of `M` over `W` is
`(chart of the surface) × ℝ`, and two flat charts differ by `(v, z) ↦ (τ v, ± z)` with the sign
of the Jacobian determinant of `τ`.  A map `g` of the surface therefore has a canonical lift to
the interior of `M` over `W ∩ g⁻¹ W`: in flat charts `(v, z) ↦ (e' (g (e⁻¹ v)), ± z)`, the sign
being the sign of the Jacobian determinant of `e' ∘ g ∘ e⁻¹`.  No isotopy of `g` to the identity
is needed.

## Main definitions

* `Skein.SignedHeight.flatLift J o p Q g`: the flat lift of `g`, a map `M → M`.

## Main results

* `Skein.SignedHeight.IsFlatChart.flatLift_apply`: the formula in any pair of flat charts.
* `Skein.SignedHeight.IsSqHeight.proj_flatLift`, `isInteriorPoint_flatLift`: the flat lift
  covers `g` and stays in the interior.
* `Skein.SignedHeight.IsSqHeight.flatLift_id`, `flatLift_comp`, `flatLift_symm_flatLift`: the
  flat lift is functorial.
* `Skein.SignedHeight.IsSqHeight.contMDiffAt_flatLift`: the flat lifts of a smooth family of
  diffeomorphisms are smooth in the parameter and the point.
* `Skein.SignedHeight.IsSqHeight.preservesAt_flatLift`: the flat lift of a diffeomorphism
  preserves the orientation of `M`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {o : Manifold.Orientation I M} {p : M → F} {Q : M → ℝ} {W : Set F}
  {e e' e'' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' ψ'' : EuclideanSpace ℝ (Fin 3) → M}

/-- The lift of the map `g` of the surface read in the fibre charts `ψ` over `e` and `ψ'` over
`e'`: the point `x` of the first chart is sent to the point of the second chart over the image
under `g` of the shadow of `x`, at the height of `x` times the sign of `g` in the base
charts. -/
def chartLift (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ' : EuclideanSpace ℝ (Fin 3) → M) (g : F → F) (x : M) : M :=
  ψ' (planeLift (e' (g (p x))) + heightLift (mapSign e e' g (p x) * fibreInv ψ x 2))

/-- **The flat lift of a map of the surface.**  For a function `Q` on `M` with flat charts, a
map `g` of the surface and a point `x` of a flat chart whose shadow `g` sends into the base of
a flat chart, `flatLift J o p Q g x` is the point over the image under `g` of the shadow of `x`
at the height of `x`, the sign of the height being transported by the differential of `g`; it
is read in some pair of flat charts, and does not depend on them.  Elsewhere it is `x`. -/
def flatLift (J : ModelWithCorners ℝ E' H') (o : Manifold.Orientation I M) (p : M → F)
    (Q : M → ℝ) (g : F → F) (x : M) : M :=
  open Classical in
  if h : ∃ c : (OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M)) × OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M),
      IsFlatChart J o p Q c.1.1 c.1.2 ∧ IsFlatChart J o p Q c.2.1 c.2.2 ∧ x ∈ range c.1.2 ∧
        g (p x) ∈ c.2.1.source then
    chartLift p h.choose.1.1 h.choose.1.2 h.choose.2.1 h.choose.2.2 g x
  else x

/-- The lift of a map read in two pairs of flat charts is the same. -/
theorem IsFlatChart.chartLift_eq {e₁ e₁' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ₁ ψ₁' : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFlatChart J o p Q e ψ) (h' : IsFlatChart J o p Q e' ψ')
    (h₁ : IsFlatChart J o p Q e₁ ψ₁) (h₁' : IsFlatChart J o p Q e₁' ψ₁') {g : F → F} {x : M}
    (hg : ContMDiffAt J J ∞ g (p x)) (hx : I.IsInteriorPoint x) (hxe : p x ∈ e.source)
    (hgx : g (p x) ∈ e'.source) (hxe₁ : p x ∈ e₁.source) (hgx₁ : g (p x) ∈ e₁'.source) :
    chartLift p e₁ ψ₁ e₁' ψ₁' g x = chartLift p e ψ e' ψ' g x := by
  set y := p x with hy
  set y' := g y with hy'
  -- the point of the first lift, read in the chart `ψ'`
  set z₁ : ℝ := mapSign e₁ e₁' g y * fibreInv ψ₁ x 2 with hz₁
  set x₁ : M := ψ₁' (planeLift (e₁' y') + heightLift z₁) with hx₁
  have hpx₁ : p x₁ = y' := by
    rw [hx₁, h₁'.isFibreChart.proj, shadow_planeLift_add_heightLift, e₁'.left_inv hgx₁]
  have hint : I.IsInteriorPoint x₁ := h₁'.isFibreChart.isInteriorPoint _
  have h1 := h₁'.fibreInv_eq h' hint (by rw [hpx₁]; exact hgx₁) (by rw [hpx₁]; exact hgx)
  rw [hpx₁, hx₁, h₁'.isFibreChart.fibreInv_apply, planeLift_add_heightLift_apply_two] at h1
  have hr : x₁ ∈ range ψ' := h'.isFibreChart.mem_range _ hint (by rw [hpx₁]; exact hgx)
  have h2 : x₁ = ψ' (fibreInv ψ' x₁) := (h'.isFibreChart.apply_fibreInv hr).symm
  -- the signs
  have hs1 : mapSign e e' g y = baseSign e e₁ y * mapSign e₁ e' g y := by
    have := mapSign_comp h.isSmoothChart h₁.isSmoothChart h'.isSmoothChart (g := id) (g' := g)
      (y := y) contMDiffAt_id hg hxe hxe₁ hgx
    rw [mapSign_id] at this
    exact this
  have hs2 : mapSign e₁ e' g y = mapSign e₁ e₁' g y * baseSign e₁' e' y' := by
    have := mapSign_comp h₁.isSmoothChart h₁'.isSmoothChart h'.isSmoothChart (g := g)
      (g' := id) (y := y) hg contMDiffAt_id hxe₁ hgx₁ hgx
    rw [mapSign_id] at this
    exact this
  have hh : fibreInv ψ₁ x 2 = baseSign e e₁ y * fibreInv ψ x 2 :=
    h.fibreInv_apply_two h₁ hx hxe hxe₁
  show x₁ = ψ' (planeLift (e' y') + heightLift (mapSign e e' g y * fibreInv ψ x 2))
  rw [h2, hx₁, h1, hz₁, hh, hs1, hs2]
  congr 3
  ring

/-- **The flat lift in flat charts.**  In flat charts `(e, ψ)` around `x` and `(e', ψ')` around
the image under `g` of the shadow of `x`, the flat lift of `g` is
`(v, z) ↦ (e' (g (e⁻¹ v)), ± z)`, the sign being the sign of `g` in the base charts. -/
theorem IsFlatChart.flatLift_apply (h : IsFlatChart J o p Q e ψ)
    (h' : IsFlatChart J o p Q e' ψ') {g : F → F} {x : M} (hg : ContMDiffAt J J ∞ g (p x))
    (hx : I.IsInteriorPoint x) (hxe : p x ∈ e.source) (hgx : g (p x) ∈ e'.source) :
    flatLift J o p Q g x =
      ψ' (planeLift (e' (g (p x))) + heightLift (mapSign e e' g (p x) * fibreInv ψ x 2)) := by
  classical
  have hex : ∃ c : (OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M)) × OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M),
      IsFlatChart J o p Q c.1.1 c.1.2 ∧ IsFlatChart J o p Q c.2.1 c.2.2 ∧ x ∈ range c.1.2 ∧
        g (p x) ∈ c.2.1.source :=
    ⟨((e, ψ), (e', ψ')), h, h', h.isFibreChart.mem_range x hx hxe, hgx⟩
  rw [flatLift, dif_pos hex]
  obtain ⟨h₁, h₁', hr, hgx₁⟩ := hex.choose_spec
  have hxe₁ : p x ∈ hex.choose.1.1.source := by
    obtain ⟨q, hq⟩ := hr
    have h2 := h₁.isFibreChart.proj_mem_source q
    rw [hq] at h2
    exact h2
  exact h.chartLift_eq h' h₁ h₁' hg hx hxe hgx hxe₁ hgx₁

/-- The projection is smooth at the points of a flat chart. -/
theorem IsFlatChart.contMDiffAt_proj (h : IsFlatChart J o p Q e ψ) {x : M}
    (hx : x ∈ range ψ) : ContMDiffAt I J ∞ p x := by
  have h1 : ContMDiffAt I J ∞ (fun x' => e.symm (Reidemeister.shadowL (fibreInv ψ x'))) x :=
    h.contMDiff_symm.contMDiffAt.comp x
      (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp x
        (h.isFibreChart.contMDiffAt_fibreInv hx))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h.isFibreChart.isOpen_range.mem_nhds hx] with x' hx'
  rw [← h.isFibreChart.chart_proj_fibreInv hx', e.left_inv]
  obtain ⟨q, rfl⟩ := hx'
  exact h.isFibreChart.proj_mem_source q

namespace IsSqHeight

/-- The flat lift of a map of the surface covers the map. -/
theorem proj_flatLift (hQ : IsSqHeight J o p W Q) {g : F → F} {x : M}
    (hg : ContMDiffAt J J ∞ g (p x)) (hx : I.IsInteriorPoint x) (hxW : p x ∈ W)
    (hgW : g (p x) ∈ W) : p (flatLift J o p Q g x) = g (p x) := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  obtain ⟨e', ψ', h', hgx, -⟩ := hQ.exists_chart_at _ hgW
  rw [h.flatLift_apply h' hg hx hxe hgx, h'.isFibreChart.proj, shadow_planeLift_add_heightLift,
    e'.left_inv hgx]

/-- The flat lift of a map of the surface takes its values in the interior of `M`. -/
theorem isInteriorPoint_flatLift (hQ : IsSqHeight J o p W Q) {g : F → F} {x : M}
    (hg : ContMDiffAt J J ∞ g (p x)) (hx : I.IsInteriorPoint x) (hxW : p x ∈ W)
    (hgW : g (p x) ∈ W) : I.IsInteriorPoint (flatLift J o p Q g x) := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  obtain ⟨e', ψ', h', hgx, -⟩ := hQ.exists_chart_at _ hgW
  rw [h.flatLift_apply h' hg hx hxe hgx]
  exact h'.isFibreChart.isInteriorPoint _

/-- The flat lift of the identity map of the surface is the identity. -/
theorem flatLift_id (hQ : IsSqHeight J o p W Q) {x : M} (hx : I.IsInteriorPoint x)
    (hxW : p x ∈ W) : flatLift J o p Q id x = x := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  rw [h.flatLift_apply h contMDiffAt_id hx hxe hxe, mapSign_id, baseSign_self e hxe, one_mul]
  exact (eq_apply_of_isFibreChart h.isFibreChart hx hxe).symm

/-- The flat lift of a composition is the composition of the flat lifts. -/
theorem flatLift_comp (hQ : IsSqHeight J o p W Q) {g g' : F → F} {x : M}
    (hg : ContMDiffAt J J ∞ g (p x)) (hg' : ContMDiffAt J J ∞ g' (g (p x)))
    (hx : I.IsInteriorPoint x) (hxW : p x ∈ W) (hgW : g (p x) ∈ W)
    (hg'W : g' (g (p x)) ∈ W) :
    flatLift J o p Q g' (flatLift J o p Q g x) = flatLift J o p Q (g' ∘ g) x := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  obtain ⟨e', ψ', h', hgx, -⟩ := hQ.exists_chart_at _ hgW
  obtain ⟨e'', ψ'', h'', hg'x, -⟩ := hQ.exists_chart_at _ hg'W
  have hp := hQ.proj_flatLift hg hx hxW hgW
  have hint := hQ.isInteriorPoint_flatLift hg hx hxW hgW
  have h1 : fibreInv ψ' (flatLift J o p Q g x) 2 = mapSign e e' g (p x) * fibreInv ψ x 2 := by
    rw [h.flatLift_apply h' hg hx hxe hgx, h'.isFibreChart.fibreInv_apply,
      planeLift_add_heightLift_apply_two]
  rw [h'.flatLift_apply h'' (by rw [hp]; exact hg') hint (by rw [hp]; exact hgx)
      (by rw [hp]; exact hg'x), hp, h1,
    h.flatLift_apply h'' (ContMDiffAt.comp (p x) hg' hg) hx hxe hg'x,
    mapSign_comp h.isSmoothChart h'.isSmoothChart h''.isSmoothChart hg hg' hxe hgx hg'x]
  simp only [Function.comp_apply]
  congr 3
  ring

/-- The flat lift of the inverse of a diffeomorphism of the surface undoes the flat lift of the
diffeomorphism. -/
theorem flatLift_symm_flatLift (hQ : IsSqHeight J o p W Q) (g : F ≃ₘ⟮J, J⟯ F) {x : M}
    (hx : I.IsInteriorPoint x) (hxW : p x ∈ W) (hgW : g (p x) ∈ W) :
    flatLift J o p Q g.symm (flatLift J o p Q g x) = x := by
  have h1 := hQ.flatLift_comp (g := g) (g' := g.symm) g.contMDiff.contMDiffAt
    g.symm.contMDiff.contMDiffAt hx hxW hgW (by rw [g.symm_apply_apply]; exact hxW)
  have h2 : (g.symm ∘ g : F → F) = id := funext g.symm_apply_apply
  rw [h1, h2, hQ.flatLift_id hx hxW]

/-- **The flat lifts of a smooth family of diffeomorphisms of the surface form a smooth
family**: the flat lift is smooth in the parameter and the point together, at the interior
points of `M` over the points of `W` which the diffeomorphism sends into `W`. -/
theorem contMDiffAt_flatLift (hQ : IsSqHeight J o p W Q) (g : ℝ → F ≃ₘ⟮J, J⟯ F)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × F => g q.1 q.2) {t : ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hxW : p x ∈ W) (hgW : g t (p x) ∈ W) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => flatLift J o p Q (g q.1) q.2) (t, x) := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  obtain ⟨e', ψ', h', hgx, -⟩ := hQ.exists_chart_at _ hgW
  have hr : x ∈ range ψ := h.isFibreChart.mem_range x hx hxe
  have hpx : ContMDiffAt I J ∞ p x := h.contMDiffAt_proj hr
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
      (fun q : ℝ × M => (q.1, p q.2)) (t, x) :=
    contMDiffAt_fst.prodMk (hpx.comp (t, x) contMDiffAt_snd)
  have hgp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞ (fun q : ℝ × M => g q.1 (p q.2)) (t, x) :=
    (hg (t, p x)).comp (t, x) hpair
  set σ₀ : ℝ := mapSign e e' (g t) (p x) with hσ₀
  have hsign : ∀ᶠ q : ℝ × M in 𝓝 (t, x), mapSign e e' (g q.1) (p q.2) = σ₀ :=
    hpair.continuousAt.eventually (eventually_mapSign_eq h.isSmoothChart h'.isSmoothChart
      (g := fun t y => g t y) (hg (t, p x)) hxe hgx
      (det_fderiv_map_ne_zero h.isSmoothChart h'.isSmoothChart (g t) hxe hgx))
  have hev : (fun q : ℝ × M => flatLift J o p Q (g q.1) q.2) =ᶠ[𝓝 (t, x)] fun q =>
      ψ' (planeLift (e' (g q.1 (p q.2))) + heightLift (σ₀ * fibreInv ψ q.2 2)) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (h.isFibreChart.isOpen_range.mem_nhds hr),
      hgp.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hgx), hsign] with q hq1 hq2 hq3
    have hq1' : q.2 ∈ range ψ := hq1
    have hint : I.IsInteriorPoint q.2 := by
      obtain ⟨q', hq'⟩ := hq1'
      rw [← hq']
      exact h.isFibreChart.isInteriorPoint q'
    have hsrc : p q.2 ∈ e.source := by
      obtain ⟨q', hq'⟩ := hq1'
      rw [← hq']
      exact h.isFibreChart.proj_mem_source q'
    rw [h.flatLift_apply h' (g q.1).contMDiff.contMDiffAt hint hsrc hq2, hq3]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hcoord : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin 3) => q 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × M => e' (g q.1 (p q.2))) (t, x) :=
    (h'.contMDiffOn.contMDiffAt (e'.open_source.mem_nhds hgx)).comp (t, x) hgp
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => fibreInv ψ q.2 2) (t, x) :=
    hcoord.contMDiffAt.comp (t, x)
      ((h.isFibreChart.contMDiffAt_fibreInv hr).comp (t, x) contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × M => planeLift (e' (g q.1 (p q.2))) + heightLift (σ₀ * fibreInv ψ q.2 2))
      (t, x) :=
    (planeLift.contDiff.contMDiff.contMDiffAt.comp (t, x) h1).add
      (heightLift.contDiff.contMDiff.contMDiffAt.comp (t, x) (contMDiffAt_const.mul h2))
  exact h'.isFibreChart.contMDiff.contMDiffAt.comp (t, x) h3

/-- The flat lift of a diffeomorphism of the surface is smooth at the interior points of `M`
over the points of `W` which the diffeomorphism sends into `W`. -/
theorem contMDiffAt_flatLift_diffeomorph (hQ : IsSqHeight J o p W Q) (g : F ≃ₘ⟮J, J⟯ F)
    {x : M} (hx : I.IsInteriorPoint x) (hxW : p x ∈ W) (hgW : g (p x) ∈ W) :
    ContMDiffAt I I ∞ (flatLift J o p Q g) x := by
  have h1 := hQ.contMDiffAt_flatLift (fun _ => g) (g.contMDiff.comp contMDiff_snd) (t := 0)
    hx hxW hgW
  have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => ((0 : ℝ), x)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact h1.comp x h2

/-- **The flat lift of a diffeomorphism of the surface preserves orientation.** -/
theorem preservesAt_flatLift (hQ : IsSqHeight J o p W Q) (g : F ≃ₘ⟮J, J⟯ F) {x : M}
    (hx : I.IsInteriorPoint x) (hxW : p x ∈ W) (hgW : g (p x) ∈ W) :
    o.PreservesAt o (flatLift J o p Q g) x := by
  obtain ⟨e, ψ, h, hxe, -⟩ := hQ.exists_chart_at _ hxW
  obtain ⟨e', ψ', h', hgx, -⟩ := hQ.exists_chart_at _ hgW
  have hr : x ∈ range ψ := h.isFibreChart.mem_range x hx hxe
  set q₀ : EuclideanSpace ℝ (Fin 3) := fibreInv ψ x with hq₀
  have hxq : ψ q₀ = x := h.isFibreChart.apply_fibreInv hr
  have hsh : Reidemeister.shadowL q₀ = e (p x) := (h.isFibreChart.chart_proj_fibreInv hr).symm
  set σ₀ : ℝ := mapSign e e' g (p x) with hσ₀
  set τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => e' (g (e.symm v))
    with hτ
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ τ (Reidemeister.shadowL q₀) with hL
  have hLd : HasFDerivAt τ L (Reidemeister.shadowL q₀) := by
    rw [hL, hsh]
    exact ((h.isSmoothChart.contDiffAt_map h'.isSmoothChart g.contMDiff.contMDiffAt hxe
      hgx).differentiableAt (by simp)).hasFDerivAt
  -- the flat lift read in the charts
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => planeLift (τ (Reidemeister.shadowL q)) + heightLift (σ₀ * q 2) with hT
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    planeLift.comp (L.comp Reidemeister.shadowL) +
      heightLift.comp (σ₀ • (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) with hA
  have hTd : HasFDerivAt T A q₀ := by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => τ (Reidemeister.shadowL q))
        (L.comp Reidemeister.shadowL) q₀ := hLd.comp q₀ Reidemeister.shadowL.hasFDerivAt
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => σ₀ * q 2)
        (σ₀ • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q₀ :=
      ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul σ₀
    exact (planeLift.hasFDerivAt.comp q₀ h1).add (heightLift.hasFDerivAt.comp q₀ h2)
  have hAu : ∀ u, A u = planeLift (L (Reidemeister.shadowL u)) + heightLift (σ₀ * u 2) :=
    fun u => rfl
  have hdet : 0 < (fderiv ℝ T q₀).det := by
    rw [hTd.fderiv]
    have h1 : A.det = L.det * A (heightLift 1) 2 :=
      det_eq_det_mul_of_shadowL_comp A L fun u => by
        rw [hAu, shadowL_planeLift_add_heightLift]
    have h2 : A (heightLift 1) 2 = σ₀ := by
      have h3 : (heightLift (1 : ℝ)) 2 = 1 := by
        have := planeLift_add_heightLift_apply_two 0 1
        rwa [map_zero, zero_add] at this
      rw [hAu, planeLift_add_heightLift_apply_two, h3, mul_one]
    have h4 : σ₀ = Real.sign L.det := by
      rw [hσ₀, mapSign, hL, hsh]
    have hne : L.det ≠ 0 := by
      rw [hL, hsh]
      exact det_fderiv_map_ne_zero h.isSmoothChart h'.isSmoothChart g hxe hgx
    rw [h1, h2, h4]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [Real.sign_of_neg hneg]; linarith
    · rw [Real.sign_of_pos hpos]; linarith
  have hTpres : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) T q₀ :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
  -- the flat lift in the chart `ψ` is `ψ' ∘ T` near `q₀`
  have hcψ : ContinuousAt ψ q₀ := h.isFibreChart.contMDiff.continuous.continuousAt
  have hsign : ∀ᶠ y in 𝓝 (p x), mapSign e e' g y = σ₀ := by
    have h1 := eventually_mapSign_eq h.isSmoothChart h'.isSmoothChart (g := fun _ y => g y)
      (t₀ := 0) ((g.contMDiff.comp contMDiff_snd) ((0 : ℝ), p x)) hxe hgx
      (det_fderiv_map_ne_zero h.isSmoothChart h'.isSmoothChart g hxe hgx)
    have h2 : ContinuousAt (fun y : F => ((0 : ℝ), y)) (p x) :=
      continuousAt_const.prodMk continuousAt_id
    exact h2.eventually h1
  have hpψ : ContinuousAt (fun q => p (ψ q)) q₀ := by
    have h1 : (fun q => p (ψ q)) = fun q => e.symm (Reidemeister.shadowL q) :=
      funext fun q => h.isFibreChart.proj q
    rw [h1]
    exact h.contMDiff_symm.continuous.continuousAt.comp
      Reidemeister.shadowL.continuous.continuousAt
  have hpq₀ : p (ψ q₀) = p x := by rw [hxq]
  have hev : (flatLift J o p Q g ∘ ψ) =ᶠ[𝓝 q₀] ψ' ∘ T := by
    have h1 : ∀ᶠ q in 𝓝 q₀, mapSign e e' g (p (ψ q)) = σ₀ := by
      have hsign' : ∀ᶠ y in 𝓝 (p (ψ q₀)), mapSign e e' g y = σ₀ := by rw [hpq₀]; exact hsign
      exact hpψ.eventually hsign'
    have h2 : ∀ᶠ q in 𝓝 q₀, g (p (ψ q)) ∈ e'.source :=
      (g.continuous.continuousAt.comp hpψ).preimage_mem_nhds
        (e'.open_source.mem_nhds (by
          show g (p (ψ q₀)) ∈ e'.source
          rw [hpq₀]; exact hgx))
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [Function.comp_apply]
    rw [h.flatLift_apply h' g.contMDiff.contMDiffAt (h.isFibreChart.isInteriorPoint q)
      (h.isFibreChart.proj_mem_source q) hq2, hq1, h.isFibreChart.fibreInv_apply,
      h.isFibreChart.proj]
    rfl
  have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt o (ψ' ∘ T) q₀ :=
    Manifold.Orientation.PreservesAt.comp (h'.isFibreChart.preserves (T q₀)) hTpres
      (h'.isFibreChart.contMDiff.mdifferentiable (by simp) (T q₀))
      hTd.differentiableAt.mdifferentiableAt
  have hcomp' : (Manifold.Orientation.euclidean 3).PreservesAt o (flatLift J o p Q g ∘ ψ) q₀ :=
    hcomp.congr_of_eventuallyEq hev.symm
  have hfl : ContMDiffAt I I ∞ (flatLift J o p Q g) (ψ q₀) := by
    rw [hxq]
    exact hQ.contMDiffAt_flatLift_diffeomorph g hx hxW hgW
  rw [← hxq]
  exact Manifold.Orientation.PreservesAt.of_comp_right (h.isFibreChart.preserves q₀) hcomp'
    (hfl.mdifferentiableAt (by simp)) (h.isFibreChart.contMDiff.mdifferentiable (by simp) q₀)

end IsSqHeight

end Skein.SignedHeight
