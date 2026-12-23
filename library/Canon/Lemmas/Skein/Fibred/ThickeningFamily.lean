/-
Thickenings of smooth families of band germs over a surface.
-/
import Canon.Lemmas.Skein.Fibred.Thickening

/-!
# Thickenings of smooth families of band germs

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `Γ` a smooth
family of band germs, a map of the three variables time `u`, parameter of the core `s` and
transverse parameter `t`.  This file thickens all the bands of the family at once: there is a
map `Φ` of four variables `(u, s, t, r)`, smooth near `t = r = 0` over a given interval of times
and of period `1` in `s`, with `Φ (u, s, t, 0) = Γ (u, s, t)` and such that the three partial
derivatives in `s`, `t`, `r` along the cores have positive determinant in every fibre chart
(`Skein.Fibred.exists_thickening_family`).

The construction is the one of `Skein.Fibred.exists_thickening` with the time as a parameter:
the family is pushed, in finitely many fibre charts which cover the cores over the interval of
times, along `r` times the normals of the bands in the chart, cut off by bump functions of the
shadow of the core.  The members of a thickening of a family are thickenings of the bands
(`Skein.Fibred.IsThickeningFamily.slice`), which reduces the determinants to those of a single
band.

## Main definitions

* `Skein.Fibred.IsThickeningFamily`, `Skein.Fibred.thickenFamily`: thickenings of a family of
  bands, and a thickening pushed in a fibre chart.

## Main results

* `Skein.Fibred.IsFibreChart.contDiff_windowNormal_prod`: the cut-off normals of a smooth family
  of bands are smooth in the time and the parameter of the core.
* `Skein.Fibred.IsThickeningFamily.thicken`: a thickening of a family pushed in a fibre chart is
  a thickening.
* `Skein.Fibred.exists_thickening_family`: a smooth family of band germs has a thickening with
  positive determinant over every bounded interval of times.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Functions of the chart shadow along maps of two parameters -/

/-- The shadow of a smooth map into `M`, read in the base chart of a fibre chart, is smooth at the
parameters whose image is an interior point over the domain of the chart. -/
theorem IsFibreChart.contDiffAt_chart_proj_comp (h : IsFibreChart o p e ψ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → M} {y : P}
    (hσ : ContMDiffAt 𝓘(ℝ, P) I ∞ σ y) (hi : I.IsInteriorPoint (σ y)) (hs : p (σ y) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun z => e (p (σ z))) y := by
  have hx : σ y ∈ range ψ := h.mem_range _ hi hs
  have h1 : ContDiffAt ℝ ∞ (fun z => shadowL (fibreInv ψ (σ z))) y :=
    shadowL.contDiff.contDiffAt.comp y
      (contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hx).comp y hσ))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hσ.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hx)] with z hz
  exact h.chart_proj_fibreInv hz

/-- A smooth function of the chart shadow which vanishes outside a disc, extended by zero along a
smooth family of curves of interior points and multiplied by a function which is smooth where
the shadow lies in the domain of the chart, is smooth in the two parameters. -/
theorem IsFibreChart.contDiff_cutAlong_smul_prod [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ × ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ σ)
    (hint : ∀ y, I.IsInteriorPoint (σ y)) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hfr : ∀ x, r < dist x x₀ → f x = 0) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ × ℝ → V} (hB : ∀ y, p (σ y) ∈ e.source → ContDiffAt ℝ ∞ B y) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => cutAlong p e f (fun s => σ (y.1, s)) y.2 • B y := by
  have hcont : Continuous fun y => p (σ y) := hp.continuous_comp hσ.continuous hint
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hs : p (σ y) ∈ e.source
  · have h1 : ContDiffAt ℝ ∞ (fun z => f (e (p (σ z)))) y :=
      hf.contDiffAt.comp y (h.contDiffAt_chart_proj_comp hσ.contMDiffAt (hint y) hs)
    have h2 : (fun z : ℝ × ℝ => cutAlong p e f (fun s => σ (z.1, s)) z.2) =ᶠ[𝓝 y]
        fun z => f (e (p (σ z))) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)] with z hz
      exact cutAlong_of_mem (σ := fun s => σ (z.1, s)) (s := z.2) hz
    exact (h1.congr_of_eventuallyEq h2).smul (hB y hs)
  · have h1 : p (σ y) ∉ chartDisc e x₀ r := fun hmem => hs (h.mem_chartDisc_iff.1 hmem).1
    have h2 : (fun z : ℝ × ℝ => cutAlong p e f (fun s => σ (z.1, s)) z.2 • B z) =ᶠ[𝓝 y]
        fun _ => (0 : V) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((h.isClosed_chartDisc x₀ r).isOpen_compl.mem_nhds h1)] with z hz
      by_cases hm : p (σ z) ∈ e.source
      · have h3 : r < dist (e (p (σ z))) x₀ := by
          by_contra hcon
          exact hz (h.mem_chartDisc_iff.2 ⟨hm, not_lt.1 hcon⟩)
        rw [cutAlong_of_mem (σ := fun s => σ (z.1, s)) (s := z.2) hm, hfr _ h3, zero_smul]
      · rw [cutAlong_of_notMem (σ := fun s => σ (z.1, s)) (s := z.2) hm, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h2

/-- The cut-off normals of a smooth family of bands are smooth in the parameter of the family and
the parameter of the core. -/
theorem IsFibreChart.contDiff_windowNormal_prod [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {Γ : ℝ × ℝ × ℝ → M} (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Γ)
    (hint : ∀ u s, I.IsInteriorPoint (Γ (u, s, 0))) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => windowNormal p e ψ x₀ (fun q => Γ (y.1, q)) y.2 := by
  have hι : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((y.1, y.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  refine h.contDiff_cutAlong_smul_prod hp (σ := fun y : ℝ × ℝ => Γ (y.1, y.2, 0))
    (hΓ.comp hι.contMDiff) (fun y => hint y.1 y.2) (f := bumpIn x₀) (bumpIn x₀).contDiff
    (x₀ := x₀) (r := 7 / 4) (fun _ hx => (bumpIn x₀).zero_of_le_dist hx.le) (fun y hy => ?_)
  have hx : Γ (y.1, y.2, 0) ∈ range ψ := h.mem_range _ (hint y.1 y.2) hy
  set X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => fibreInv ψ (Γ x) with hX
  have hXsm : ContDiffAt ℝ ∞ X (y.1, y.2, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hx).comp _ hΓ.contMDiffAt)
  have hXd : ∀ᶠ z : ℝ × ℝ in 𝓝 y, DifferentiableAt ℝ X (z.1, z.2, 0) := by
    have h1 : ∀ᶠ x in 𝓝 ((y.1, y.2, 0) : ℝ × ℝ × ℝ), ContDiffAt ℝ 1 X x :=
      (hXsm.of_le (by simp)).eventually (by simp)
    have h2 : Filter.Tendsto (fun z : ℝ × ℝ => ((z.1, z.2, 0) : ℝ × ℝ × ℝ)) (𝓝 y)
        (𝓝 (y.1, y.2, 0)) := hι.continuous.continuousAt
    filter_upwards [h2.eventually h1] with z hz
    exact hz.differentiableAt (by simp)
  have hpart : ∀ v : ℝ × ℝ, (fun z : ℝ × ℝ => fderiv ℝ (fun q => X (z.1, q)) (z.2, 0) v) =ᶠ[𝓝 y]
      fun z => fderiv ℝ X (z.1, z.2, 0) ((0 : ℝ), v) := by
    intro v
    filter_upwards [hXd] with z hz
    have h1 := (hz.hasFDerivAt.comp ((z.2, 0) : ℝ × ℝ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 ((z.2, 0) : ℝ × ℝ))).fderiv
    have h2 : (fun q : ℝ × ℝ => X (z.1, q)) = X ∘ fun q : ℝ × ℝ => ((z.1, q) : ℝ × ℝ × ℝ) := rfl
    rw [h2, h1]
    simp
  have hfd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ X (z.1, z.2, 0)) y :=
    ContDiffAt.comp (g := fderiv ℝ X) y (hXsm.fderiv_right (m := ∞) (by simp)) hι.contDiffAt
  have hA : ∀ v : ℝ × ℝ, ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => fderiv ℝ (fun q => X (z.1, q)) (z.2, 0) v) y := fun v =>
    (hfd.clm_apply contDiffAt_const).congr_of_eventuallyEq (hpart v)
  have hc : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Knot.cross z.1 z.2 := Knot.contDiff_cross contDiff_fst contDiff_snd
  exact ContDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    Knot.cross z.1 z.2) y hc.contDiffAt ((hA (1, 0)).prodMk (hA (0, 1)))

/-! ### Thickenings of a family of bands -/

/-- The map `Φ` of four variables is a thickening of the family of bands `Γ` on the set `Ω`: the
set `Ω` is open, contains the plane of the first two variables and is invariant under the unit
translation of the second variable; `Φ` is smooth at the points of `Ω`, has period `1` in the
second variable, and on the points of `Ω` in the space of the first three variables it is the
family of bands. -/
def IsThickeningFamily (I : ModelWithCorners ℝ E H) (Γ : ℝ × ℝ × ℝ → M)
    (Φ : ℝ × ℝ × ℝ × ℝ → M) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ (∀ u s : ℝ, ((u, s, 0, 0) : ℝ × ℝ × ℝ × ℝ) ∈ Ω) ∧
  (∀ u s t r : ℝ, ((u, s + 1, t, r) : ℝ × ℝ × ℝ × ℝ) ∈ Ω ↔ ((u, s, t, r) : ℝ × ℝ × ℝ × ℝ) ∈ Ω) ∧
  (∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ Φ x) ∧
  (∀ u s t r : ℝ, Φ (u, s + 1, t, r) = Φ (u, s, t, r)) ∧
  ∀ u s t : ℝ, ((u, s, t, 0) : ℝ × ℝ × ℝ × ℝ) ∈ Ω → Φ (u, s, t, 0) = Γ (u, s, t)

omit [IsManifold I ∞ M] in
/-- The members of a thickening of a family of bands are thickenings of the bands. -/
theorem IsThickeningFamily.slice {Γ : ℝ × ℝ × ℝ → M} {Φ : ℝ × ℝ × ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} (hΦ : IsThickeningFamily I Γ Φ Ω) (u : ℝ) :
    IsThickening I (fun q => Γ (u, q)) (fun x => Φ (u, x)) {x | (u, x) ∈ Ω} := by
  obtain ⟨hΩ, hcore, hΩper, hsm, hper, hzero⟩ := hΦ
  have hι : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((u, x) : ℝ × ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk contDiff_id
  exact ⟨hΩ.preimage hι.continuous, fun s => hcore u s, fun s t r => hΩper u s t r,
    fun x hx => ContMDiffAt.comp (g := Φ) x (hsm (u, x) hx) hι.contMDiff.contMDiffAt,
    fun s t r => hper u s t r, fun s t h => hzero u s t h⟩

/-- The map `Φ` of four variables pushed in the fibre chart `ψ`: the point of parameters
`(u, s, t, r)` is moved, in the chart, by `r` times the vector `m (u, s)`. -/
def thickenFamily (ψ : EuclideanSpace ℝ (Fin 3) → M) (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ × ℝ × ℝ × ℝ → M) (x : ℝ × ℝ × ℝ × ℝ) : M :=
  thicken ψ (fun s => m (x.1, s)) (fun z => Φ (x.1, z)) x.2

/-- The topological support of a function of two variables of period `1` in the second variable
is invariant under the unit translation of the second variable. -/
theorem add_one_mem_tsupport_prod_iff {V : Type*} [Zero V] {m : ℝ × ℝ → V}
    (hm : ∀ u s, m (u, s + 1) = m (u, s)) (u s : ℝ) :
    (u, s + 1) ∈ tsupport m ↔ (u, s) ∈ tsupport m := by
  set τ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (1 : ℝ)) with hτ
  have h1 : m ∘ τ = m := funext fun y => hm y.1 y.2
  have h2 := tsupport_comp_eq_preimage m τ
  rw [h1] at h2
  conv_rhs => rw [h2]
  rfl

/-- **Pushing a thickening of a family in a fibre chart.**  A thickening of a family of bands,
pushed in a fibre chart by a smooth vector of period `1` whose support lies over the chart, is a
thickening on a smaller set. -/
theorem IsThickeningFamily.thicken {Γ : ℝ × ℝ × ℝ → M} {Φ : ℝ × ℝ × ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} (hΦ : IsThickeningFamily I Γ Φ Ω) (h : IsFibreChart o p e ψ)
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ ∞ m)
    (hmper : ∀ u s, m (u, s + 1) = m (u, s))
    (hmW : ∀ y ∈ tsupport m, Γ (y.1, y.2, 0) ∈ range ψ) :
    IsThickeningFamily I Γ (thickenFamily ψ m Φ)
      (Ω ∩ {x : ℝ × ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ tsupport m → Φ x ∈ range ψ}) := by
  obtain ⟨hΩ, hcore, hΩper, hsm, hper, hzero⟩ := hΦ
  have hcontOn : ContinuousOn Φ Ω := fun x hx => (hsm x hx).continuousAt.continuousWithinAt
  have hπ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => ((x.1, x.2.1) : ℝ × ℝ) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Ω ∩ {x : ℝ × ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ tsupport m → Φ x ∈ range ψ} =
        (Ω ∩ {x : ℝ × ℝ × ℝ × ℝ | (x.1, x.2.1) ∉ tsupport m}) ∪ (Ω ∩ Φ ⁻¹' range ψ) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_preimage]
      tauto
    rw [h1]
    exact (hΩ.inter ((isClosed_tsupport m).isOpen_compl.preimage hπ)).union
      (hcontOn.isOpen_inter_preimage hΩ h.isOpen_range)
  · intro u s
    refine ⟨hcore u s, fun hs => ?_⟩
    show Φ (u, s, 0, 0) ∈ range ψ
    rw [hzero u s 0 (hcore u s)]
    exact hmW (u, s) hs
  · intro u s t r
    simp only [mem_inter_iff, mem_ofPred_eq]
    rw [hΩper, hper, add_one_mem_tsupport_prod_iff hmper]
  · rintro x ⟨hxΩ, hx⟩
    by_cases hxs : (x.1, x.2.1) ∈ tsupport m
    · have hxr : Φ x ∈ range ψ := hx hxs
      have hev : ∀ᶠ y in 𝓝 x, Φ y ∈ range ψ :=
        (hsm x hxΩ).continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hxr)
      have hform : thickenFamily ψ m Φ =ᶠ[𝓝 x]
          fun y => ψ (fibreInv ψ (Φ y) + y.2.2.2 • m (y.1, y.2.1)) := by
        filter_upwards [hev] with y hy
        exact h.thicken_eq (m := fun s => m (y.1, s)) (Φ := fun z => Φ (y.1, z)) (x := y.2) hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hform
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y => fibreInv ψ (Φ y)) x := (h.contMDiffAt_fibreInv hxr).comp x (hsm x hxΩ)
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2 • m (y.1, y.2.1)) x :=
        ((contDiff_snd.snd.snd).smul
          (hm.comp (contDiff_fst.prodMk contDiff_snd.fst))).contMDiff.contMDiffAt
      exact h.contMDiff.contMDiffAt.comp x (h1.add h2)
    · have hev : thickenFamily ψ m Φ =ᶠ[𝓝 x] Φ := by
        have h1 : {y : ℝ × ℝ × ℝ × ℝ | (y.1, y.2.1) ∉ tsupport m} ∈ 𝓝 x :=
          ((isClosed_tsupport m).isOpen_compl.preimage hπ).mem_nhds hxs
        filter_upwards [h1] with y hy
        have h2 : m (y.1, y.2.1) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [thickenFamily, Fibred.thicken, h2]
      exact (hsm x hxΩ).congr_of_eventuallyEq hev
  · intro u s t r
    simp only [thickenFamily, Fibred.thicken]
    rw [hmper, hper]
  · rintro u s t ⟨hΩ', hx⟩
    by_cases hms : m (u, s) = 0
    · simp [thickenFamily, Fibred.thicken, hms, hzero u s t hΩ']
    · have hs : (u, s) ∈ tsupport m := subset_tsupport m hms
      have h1 := h.thicken_eq (m := fun s => m (u, s)) (Φ := fun z => Φ (u, z))
        (x := ((s, t, 0) : ℝ × ℝ × ℝ)) (hx hs)
      have h2 : thickenFamily ψ m Φ (u, s, t, 0) =
          Fibred.thicken ψ (fun s => m (u, s)) (fun z => Φ (u, z)) (s, t, 0) := rfl
      rw [h2, h1, zero_smul, add_zero, h.apply_fibreInv (hx hs)]
      exact hzero u s t hΩ'

omit [TopologicalSpace M] in
/-- Away from the support of the vector, pushing a family in a fibre chart does not change the
determinant of the partial derivatives of its members read in a fibre chart. -/
theorem tripleDet_thickenFamily_of_notMem (ψ ψ' : EuclideanSpace ℝ (Fin 3) → M)
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (Φ : ℝ × ℝ × ℝ × ℝ → M) {u s : ℝ}
    (hs : s ∉ tsupport fun s => m (u, s)) :
    tripleDet (fun x => fibreInv ψ' (thickenFamily ψ m Φ (u, x))) (s, 0, 0) =
      tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0) := by
  have h1 := tripleDet_thicken_of_notMem ψ ψ' (fun z => Φ (u, z)) hs
  simp only [thickenFamily]
  exact h1

/-- **The determinant of a pushed thickening of a family.**  Pushing a thickening of a family of
bands in a fibre chart `ψ` by the vector `m` adds to the determinant of the partial derivatives
of its members at a point of the core, read in a fibre chart `ψ'`, a positive multiple of the
determinant of the two partial derivatives of the band read in `ψ` and of the vector. -/
theorem IsThickeningFamily.tripleDet_thickenFamily {Γ : ℝ × ℝ × ℝ → M}
    {Φ : ℝ × ℝ × ℝ × ℝ → M} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} (hΦ : IsThickeningFamily I Γ Φ Ω)
    (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ ∞ m) {u s : ℝ}
    (hs : Γ (u, s, 0) ∈ range ψ) (hs' : Γ (u, s, 0) ∈ range ψ') :
    ∃ κ : ℝ, 0 < κ ∧
      tripleDet (fun x => fibreInv ψ' (thickenFamily ψ m Φ (u, x))) (s, 0, 0) =
        tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0) + κ *
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
            ![fderiv ℝ (fun y => fibreInv ψ (Γ (u, y))) (s, 0) (1, 0),
              fderiv ℝ (fun y => fibreInv ψ (Γ (u, y))) (s, 0) (0, 1), m (u, s)] := by
  have h1 := (hΦ.slice u).tripleDet_thicken h h'
    (m := fun s => m (u, s)) (hm.comp (contDiff_const.prodMk contDiff_id)) hs hs'
  simp only [thickenFamily]
  exact h1

/-- The support of the cut-off normals of a smooth family of bands lies over the fibre chart. -/
theorem IsFibreChart.mem_range_of_mem_tsupport_windowNormal_prod [T2Space F]
    (h : IsFibreChart o p e ψ) (hp : IsFibred o p) {Γ : ℝ × ℝ × ℝ → M}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Γ) (hint : ∀ u s, I.IsInteriorPoint (Γ (u, s, 0)))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ × ℝ}
    (hy : y ∈ tsupport fun y : ℝ × ℝ => windowNormal p e ψ x₀ (fun q => Γ (y.1, q)) y.2) :
    Γ (y.1, y.2, 0) ∈ range ψ := by
  have hι : Continuous fun y : ℝ × ℝ => ((y.1, y.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
  have hcont : Continuous fun y : ℝ × ℝ => p (Γ (y.1, y.2, 0)) :=
    hp.continuous_comp (hΓ.continuous.comp hι) fun y => hint y.1 y.2
  have hclosed : IsClosed {y : ℝ × ℝ | p (Γ (y.1, y.2, 0)) ∈ chartDisc e x₀ (7 / 4)} :=
    (h.isClosed_chartDisc x₀ (7 / 4)).preimage hcont
  have hsub : (tsupport fun y : ℝ × ℝ => windowNormal p e ψ x₀ (fun q => Γ (y.1, q)) y.2) ⊆
      {y : ℝ × ℝ | p (Γ (y.1, y.2, 0)) ∈ chartDisc e x₀ (7 / 4)} := by
    refine closure_minimal (fun y hy => ?_) hclosed
    have h1 : cutAlong p e (bumpIn x₀) (fun s => Γ (y.1, s, 0)) y.2 ≠ 0 := by
      intro h0
      apply hy
      simp only [windowNormal]
      rw [h0, zero_smul]
    obtain ⟨h2, h3⟩ := mem_source_of_cutAlong_ne_zero h1
    refine h.mem_chartDisc_iff.2 ⟨h2, ?_⟩
    by_contra hcon
    exact h3 ((bumpIn x₀).zero_of_le_dist (not_le.1 hcon).le)
  exact h.mem_range _ (hint y.1 y.2) (h.mem_chartDisc_iff.1 (hsub hy)).1

/-! ### Existence of a thickening of a family with positive determinant -/

omit [IsManifold I ∞ M] in
/-- The family of bands itself, constant in the fourth variable, is a thickening. -/
theorem isThickeningFamily_band {Γ : ℝ × ℝ × ℝ → M} (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Γ)
    (hper : ∀ u s t, Γ (u, s + 1, t) = Γ (u, s, t)) :
    IsThickeningFamily I Γ (fun x : ℝ × ℝ × ℝ × ℝ => Γ (x.1, x.2.1, x.2.2.1)) univ :=
  ⟨isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ => Iff.rfl,
    fun _ _ => (hΓ.comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)).contMDiff).contMDiffAt,
    fun u s t _ => hper u s t, fun _ _ _ _ => rfl⟩

/-- **Thickenings of a family with nonnegative determinant.**  Given a fibre chart and a centre
for every pair of real numbers, a smooth family of band germs has, for every finite set of
pairs, a thickening whose partial derivatives along the cores have nonnegative determinant in
every fibre chart, and positive determinant at the parameters where the cut-off of one of the
charts of the finite set does not vanish. -/
theorem exists_isThickeningFamily_of_finset [T2Space F] (hp : IsFibred o p)
    {Γ : ℝ × ℝ × ℝ → M} (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Γ)
    (hper : ∀ u s t, Γ (u, s + 1, t) = Γ (u, s, t))
    (hinj : ∀ u s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Γ (u, q)) (s, 0)))
    (hint : ∀ u s, I.IsInteriorPoint (Γ (u, s, 0)))
    {e : ℝ × ℝ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) → M} (hch : ∀ a, IsFibreChart o p (e a) (ψ a))
    (x₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (t : Finset (ℝ × ℝ)) :
    ∃ (Φ : ℝ × ℝ × ℝ × ℝ → M) (Ω : Set (ℝ × ℝ × ℝ × ℝ)), IsThickeningFamily I Γ Φ Ω ∧
      (∀ u s e' ψ', IsFibreChart o p e' ψ' → Γ (u, s, 0) ∈ range ψ' →
        0 ≤ tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0)) ∧
      ∀ a ∈ t, ∀ u s, cutAlong p (e a) (bumpIn (x₀ a)) (fun s => Γ (u, s, 0)) s ≠ 0 →
        ∀ e' ψ', IsFibreChart o p e' ψ' → Γ (u, s, 0) ∈ range ψ' →
          0 < tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0) := by
  classical
  have hβ : ∀ u, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => Γ (u, q) := fun u =>
    hΓ.comp (contDiff_const.prodMk contDiff_id).contMDiff
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨_, _, isThickeningFamily_band hΓ hper, fun u s e' ψ' h' hs' => ?_, fun a ha => ?_⟩
    · have h1 : tripleDet (fun x : ℝ × ℝ × ℝ => fibreInv ψ' (Γ (u, x.1, x.2.1))) (s, 0, 0) = 0 :=
        h'.tripleDet_band (hβ u) hs'
      exact h1.ge
    · simp at ha
  | insert a t ha ih =>
    obtain ⟨Φ, Ω, hΦ, hnn, hpos⟩ := ih
    obtain ⟨m, hm⟩ : ∃ m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), m = fun y =>
      windowNormal p (e a) (ψ a) (x₀ a) (fun q => Γ (y.1, q)) y.2 := ⟨_, rfl⟩
    have hmsm : ContDiff ℝ ∞ m := by
      rw [hm]
      exact (hch a).contDiff_windowNormal_prod hp hΓ hint (x₀ a)
    have hmW : ∀ y ∈ tsupport m, Γ (y.1, y.2, 0) ∈ range (ψ a) := by
      rw [hm]
      exact fun y hy => (hch a).mem_range_of_mem_tsupport_windowNormal_prod hp hΓ hint hy
    have hmper : ∀ u s, m (u, s + 1) = m (u, s) := by
      rw [hm]
      exact fun u s => windowNormal_add_one (β := fun q => Γ (u, q)) (fun s t => hper u s t) s
    have hmu : ∀ u s, s ∈ (tsupport fun s => m (u, s)) → (u, s) ∈ tsupport m := by
      intro u s hs
      have hc : Continuous fun s : ℝ => ((u, s) : ℝ × ℝ) := by fun_prop
      exact tsupport_comp_subset_preimage m hc hs
    have key : ∀ u s e' ψ', IsFibreChart o p e' ψ' → Γ (u, s, 0) ∈ range ψ' →
        tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0) ≤
            tripleDet (fun x => fibreInv ψ' (thickenFamily (ψ a) m Φ (u, x))) (s, 0, 0) ∧
          (cutAlong p (e a) (bumpIn (x₀ a)) (fun s => Γ (u, s, 0)) s ≠ 0 →
            tripleDet (fun x => fibreInv ψ' (Φ (u, x))) (s, 0, 0) <
              tripleDet (fun x => fibreInv ψ' (thickenFamily (ψ a) m Φ (u, x))) (s, 0, 0)) := by
      intro u s e' ψ' h' hs'
      by_cases hs : Γ (u, s, 0) ∈ range (ψ a)
      · obtain ⟨κ, hκ, heq⟩ := hΦ.tripleDet_thickenFamily (hch a) h' hmsm hs hs'
        obtain ⟨hd0, hd1⟩ := (hch a).det_windowNormal (x₀ := x₀ a) (hβ u) (hinj u s) hs
        have hmus : m (u, s) = windowNormal p (e a) (ψ a) (x₀ a) (fun q => Γ (u, q)) s := by
          rw [hm]
        rw [heq, hmus]
        exact ⟨le_add_of_nonneg_right (mul_nonneg hκ.le hd0),
          fun h0 => lt_add_of_pos_right _ (mul_pos hκ (hd1 h0))⟩
      · have hs2 : s ∉ tsupport fun s => m (u, s) := fun h0 => hs (hmW (u, s) (hmu u s h0))
        rw [tripleDet_thickenFamily_of_notMem (ψ a) ψ' Φ hs2]
        refine ⟨le_rfl, fun h0 => ?_⟩
        exact absurd ((hch a).mem_range _ (hint u s)
          (mem_source_of_cutAlong_ne_zero h0).1) hs
    refine ⟨_, _, hΦ.thicken (hch a) hmsm hmper hmW,
      fun u s e' ψ' h' hs' => (hnn u s e' ψ' h' hs').trans (key u s e' ψ' h' hs').1,
      fun a' ha' u s hρ e' ψ' h' hs' => ?_⟩
    rcases Finset.mem_insert.1 ha' with ha'' | ha''
    · rw [ha''] at hρ
      exact lt_of_le_of_lt (hnn u s e' ψ' h' hs') ((key u s e' ψ' h' hs').2 hρ)
    · exact lt_of_lt_of_le (hpos a' ha'' u s hρ e' ψ' h' hs') (key u s e' ψ' h' hs').1

/-- **A thickening of a smooth family of band germs.**  A smooth family of band germs over a
fibred map has, over every bounded interval of times, a thickening: a map `Φ` of four
variables, smooth on a tube `|t|, |r| < δ` over the interval and of period `1` in the second
variable, which in the space of the first three variables is the family of bands and whose
three partial derivatives along the cores have positive determinant in every fibre chart. -/
theorem exists_thickening_family [T2Space F] (hp : IsFibred o p) {Γ : ℝ × ℝ × ℝ → M}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Γ) (hper : ∀ u s t, Γ (u, s + 1, t) = Γ (u, s, t))
    (hinj : ∀ u s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Γ (u, q)) (s, 0)))
    (hint : ∀ u s, I.IsInteriorPoint (Γ (u, s, 0))) (a b : ℝ) :
    ∃ (Φ : ℝ × ℝ × ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧
      (∀ x : ℝ × ℝ × ℝ × ℝ, x.1 ∈ Icc a b → |x.2.2.1| < δ → |x.2.2.2| < δ →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ Φ x) ∧
      (∀ u s t r, Φ (u, s + 1, t, r) = Φ (u, s, t, r)) ∧
      (∀ u ∈ Icc a b, ∀ s t, |t| < δ → Φ (u, s, t, 0) = Γ (u, s, t)) ∧
      ∀ u ∈ Icc a b, ∀ s e ψ, IsFibreChart o p e ψ → Γ (u, s, 0) ∈ range ψ →
        0 < tripleDet (fun x => fibreInv ψ (Φ (u, x))) (s, 0, 0) := by
  choose e ψ hch hsrc using fun y : ℝ × ℝ => hp (Γ (y.1, y.2, 0)) (hint y.1 y.2)
  set x₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun y => e y (p (Γ (y.1, y.2, 0))) with hx₀
  set ρ : ℝ × ℝ → ℝ × ℝ → ℝ := fun c y =>
    cutAlong p (e c) (bumpIn (x₀ c)) (fun s => Γ (y.1, s, 0)) y.2 with hρ
  have hι : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((y.1, y.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hρcont : ∀ c, Continuous (ρ c) := by
    intro c
    have h1 := (hch c).contDiff_cutAlong_smul_prod hp (σ := fun y : ℝ × ℝ => Γ (y.1, y.2, 0))
      (hΓ.comp hι.contMDiff) (fun y => hint y.1 y.2) (f := bumpIn (x₀ c))
      (bumpIn (x₀ c)).contDiff (x₀ := x₀ c) (r := 7 / 4)
      (fun _ hx => (bumpIn (x₀ c)).zero_of_le_dist hx.le) (B := fun _ => (1 : ℝ))
      (fun _ _ => contDiffAt_const)
    have h2 : ρ c = fun y : ℝ × ℝ =>
        cutAlong p (e c) (bumpIn (x₀ c)) (fun s => Γ (y.1, s, 0)) y.2 • (1 : ℝ) := by
      funext y
      simp [hρ]
    rw [h2]
    exact h1.continuous
  have hρc : ∀ c, ρ c c = 1 := by
    intro c
    simp only [hρ]
    rw [cutAlong_of_mem (hsrc c)]
    exact (bumpIn (x₀ c)).one_of_mem_closedBall (by
      rw [hx₀]
      exact Metric.mem_closedBall_self (by norm_num [bumpIn]))
  have hρper : ∀ c u s, ρ c (u, s + 1) = ρ c (u, s) := fun c u s =>
    cutAlong_congr (σ := fun s => Γ (u, s, 0)) (hper u s 0)
  obtain ⟨t, -, ht⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover
    (fun c => {y | ρ c y ≠ 0})
    (fun c (_ : c ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) =>
      (isOpen_ne_fun (hρcont c) continuous_const).mem_nhds (by simp [hρc c]))
  obtain ⟨Φ, Ω, hΦ, hnn, hpos⟩ :=
    exists_isThickeningFamily_of_finset hp hΓ hper hinj hint hch x₀ t
  obtain ⟨hΩ, hcore, hΩper, hsm, hperΦ, hzero⟩ := hΦ
  have hK : IsCompact ((fun y : ℝ × ℝ => ((y.1, y.2, 0, 0) : ℝ × ℝ × ℝ × ℝ)) ''
      (Icc a b ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩ (by
    rintro _ ⟨y, -, rfl⟩
    exact hcore y.1 y.2)
  have hfract : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hmemΩ : ∀ x : ℝ × ℝ × ℝ × ℝ, x.1 ∈ Icc a b → |x.2.2.1| < δ → |x.2.2.2| < δ → x ∈ Ω := by
    rintro ⟨u, s, t, r⟩ hu ht hr
    have h1 : ((u, Int.fract s, t, r) : ℝ × ℝ × ℝ × ℝ) ∈ Ω := by
      apply hδΩ
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, Int.fract s, 0, 0), ⟨(u, Int.fract s), ⟨hu, hfract s⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero]
      exact max_lt hδ (max_lt hδ (max_lt ht hr))
    have hP : Function.Periodic (fun s : ℝ => ((u, s, t, r) : ℝ × ℝ × ℝ × ℝ) ∈ Ω) 1 := fun s =>
      propext (hΩper u s t r)
    have h2 := hP.int_mul ⌊s⌋ (Int.fract s)
    simp only [mul_one, Int.fract_add_floor] at h2
    exact h2.mpr h1
  refine ⟨Φ, δ, hδ, fun x hu h1 h2 => hsm x (hmemΩ x hu h1 h2), hperΦ,
    fun u hu s t ht => hzero u s t (hmemΩ (u, s, t, 0) hu ht (by simpa using hδ)),
    fun u hu s e' ψ' h' hs' => ?_⟩
  obtain ⟨c, hct, hcs⟩ := mem_iUnion₂.1
    (ht (⟨hu, hfract s⟩ : ((u, Int.fract s) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc (0 : ℝ) 1))
  have hcs' : ρ c (u, Int.fract s) ≠ 0 := hcs
  have hP : Function.Periodic (fun s => ρ c (u, s)) 1 := hρper c u
  have h2 := hP.int_mul ⌊s⌋ (Int.fract s)
  simp only [mul_one, Int.fract_add_floor] at h2
  have hcs'' : ρ c (u, s) ≠ 0 := by
    rw [h2]
    exact hcs'
  exact hpos c hct u s hcs'' e' ψ' h' hs'

end Skein.Fibred
