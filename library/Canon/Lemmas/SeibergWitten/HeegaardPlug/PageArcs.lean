/-
Arcs in the pages over the points of a tuple.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMotion

/-!
# Arcs in the pages

A tuple of points of the surface is a constant disc. In the pages of a plug its surface is the
product of the line and arcs, one over each point of the tuple.

## Main definitions

* `SeibergWitten.HeegaardPlug.ArePointCharts`: charts about the points of a tuple.
* `SeibergWitten.HeegaardPlug.PlugField.pagePoint`: the points of the pages.

## Main results

* `SeibergWitten.HeegaardPlug.ArePointCharts.injOn_pagePoint`: the arcs.
* `SeibergWitten.HeegaardPlug.ArePointCharts.fderiv_eq_mul`: motions of the tuple are normal fields
  of the arcs.
* `SeibergWitten.HeegaardPlug.ArePointCharts.exists_fderiv_ne_zero`: they are not all zero.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- Charts `φ i` of the surface about the points of the tuple `z`. In the disc about `m i` of the
radius `ρ i` there is one point. -/
structure ArePointCharts (φ : Fin g → OpenPartialHomeomorph S ℂ) (m : Fin g → ℂ) (ρ : Fin g → ℝ)
    (z : SymmetricProductSpace S g) : Prop where
  mem_maximalAtlas (i : Fin g) : φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  subset_target (i : Fin g) : closedBall (m i) (ρ i) ⊆ (φ i).target
  mem_onePoint (i : Fin g) : z ∈ onePoint (φ i) (m i) (ρ i) g
  injective : Function.Injective fun i => (φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z)

/-- Different points have charts with small discs about them. -/
theorem exists_arePointCharts [IsManifold 𝓘(ℂ) ω S] {z : SymmetricProductSpace S g}
    (hz : (points z).Nodup) : ∃ φ m ρ, ArePointCharts φ m ρ z := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  have hp (i : Fin g) : p i ∈ points (mk p) := mem_points_mk.2 ⟨i, rfl⟩
  choose ρ hρ hρφ hρz using fun i => exists_mem_onePoint hz (hp i) (mem_chart_source ℂ (p i))
  have h1 (i : Fin g) : (chartAt ℂ (p i)).symm (chartAt ℂ (p i) (p i) +
      coordinate (chartAt ℂ (p i)) (chartAt ℂ (p i) (p i)) (ρ i) (mk p)) = p i := by
    rw [coordinate_eq_of_mem (hρz i) (hp i) (mem_chart_source ℂ (p i)) (by simpa using hρ i),
      sub_self, add_zero, (chartAt ℂ (p i)).left_inv (mem_chart_source ℂ (p i))]
  rw [points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hz
  exact ⟨fun i => chartAt ℂ (p i), fun i => chartAt ℂ (p i) (p i), ρ,
    fun i => IsManifold.chart_mem_maximalAtlas (p i), hρφ, hρz, by simpa only [h1] using hz⟩

/-- The point of the pages over the point `s` of the surface, with the place `z` in the strip. -/
def PlugField.pagePoint (F : PlugField o ι a b c thin T L) (ε : ℝ) (z : ℂ) (s : S) : ℝ × M :=
  F.pageMap (ε + (1 - 2 * ε : ℝ) * z, s)

/-- **The arcs** in the pages over the points of a tuple. -/
theorem ArePointCharts.injOn_pagePoint {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ}
    {ρ : Fin g → ℝ} {z : SymmetricProductSpace S g} (h : ArePointCharts φ m ρ z)
    (hz : c.symm 0 ∉ points z) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 2)) (i : Fin g) :
    InjOn (fun x : ℝ => (F.pagePoint ε x ((φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z))).2)
      (Ioo 0 1) := by
  obtain ⟨t, ht, -⟩ := exists_points_eq_cons_coordinate (h.mem_onePoint i) rfl
  have h0 : (φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z) ≠ c.symm 0 :=
    fun h => hz (h ▸ ht ▸ Multiset.mem_cons_self _ _)
  have h1 (x : ℝ) (hx : x ∈ Ioo 0 1) :
      ((φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z), 2 - (ε + (1 - 2 * ε : ℝ) * x : ℂ).re) ∈
        F.page.source := by
    refine PlugField.mem_page_source_of_mem_Ioo h0 ?_
    simp only [add_re, ofReal_re, re_ofReal_mul]
    constructor <;> nlinarith [hx.1, hx.2, hε.1, hε.2]
  intro x hx y hy hxy
  have h2 := congrArg Prod.snd (F.page.injOn (h1 x hx) (h1 y hy) hxy)
  simp only [add_re, ofReal_re, re_ofReal_mul] at h2
  exact mul_left_cancel₀ (by linarith [hε.2] : 1 - 2 * ε ≠ 0) (by linarith)

/-- The pages in coordinates of the surface. -/
private theorem PlugField.exists_inverse (F : PlugField o ι a b c thin T L) {ε x : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 2)) (hx : x ∈ Ioo 0 1) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : ℂ} (hw : w ∈ φ.target)
    (h0 : φ.symm w ≠ c.symm 0) :
    let G (k : ℂ × ℝ) : M := (F.pagePoint ε k.2 (φ.symm k.1)).2
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (w, x) ∧ ∃ f : M → ℂ × ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f (G (w, x)) ∧ f (G (w, x)) = (w, x) ∧
        ∀ᶠ y in 𝓝 (G (w, x)), G (f y) = y := by
  intro G
  have hε' : 1 - 2 * ε ≠ 0 := by linarith [hε.2]
  have hG (k : ℂ × ℝ) : G k = F.page (φ.symm k.1, 2 - ε - (1 - 2 * ε) * k.2) := by
    refine congrArg (fun t => F.page (φ.symm k.1, t)) ?_
    simp only [add_re, ofReal_re, re_ofReal_mul]
    ring
  have hs : (φ.symm w, 2 - ε - (1 - 2 * ε) * x) ∈ F.page.source := by
    refine mem_page_source_of_mem_Ioo h0 ?_
    constructor <;> nlinarith [hx.1, hx.2, hε.1, hε.2]
  have hφ' := mem_maximalAtlas_real hφ
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ').contMDiffAt (φ.open_target.mem_nhds hw)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (φ.symm w) :=
    (contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt (φ.open_source.mem_nhds (φ.map_target hw))
  have h3 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)
  have h4 := F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
    (F.page.open_target.mem_nhds (F.page.map_source hs))
  refine ⟨?_, fun y => (φ (F.page.symm y).1, (2 - ε - (F.page.symm y).2) / (1 - 2 * ε)), ?_, ?_, ?_⟩
  · rw [funext hG]
    exact (h3.comp (w, x) (f := fun k : ℂ × ℝ => (φ.symm k.1, 2 - ε - (1 - 2 * ε) * k.2))
      ((h1.comp (w, x) (f := Prod.fst) contDiff_fst.contMDiff.contMDiffAt).prodMk
        (ContDiff.contMDiff (by fun_prop)).contMDiffAt)).mdifferentiableAt (by simp)
  · rw [hG]
    have h5 : ContDiff ℝ ∞ fun t : ℝ => (2 - ε - t) / (1 - 2 * ε) := by fun_prop
    exact ((h2.comp_of_eq (contMDiffAt_fst.comp _ h4)
      (congrArg Prod.fst (F.page.left_inv hs))).prodMk_space (h5.contMDiff.contMDiffAt.comp _
        (contMDiffAt_snd.comp _ h4))).mdifferentiableAt (by simp)
  · beta_reduce
    rw [hG, F.page.left_inv hs, φ.right_inv hw, sub_sub_cancel, mul_div_cancel_left₀ _ hε']
  · have h5 : ContinuousAt (fun y => (F.page.symm y).1) (G (w, x)) := by
      rw [hG]
      exact (contMDiffAt_fst.comp _ h4).continuousAt
    filter_upwards [h5.eventually_mem (φ.open_source.mem_nhds (by
      rw [hG, F.page.left_inv hs]
      exact φ.map_target hw)), F.page.open_target.mem_nhds (by
        rw [hG]
        exact F.page.map_source hs)] with y h6 h7
    rw [hG, φ.left_inv h6, mul_div_cancel₀ _ hε', sub_sub_cancel, F.page.right_inv h7]

variable [RiemannSurface S] [Nonempty S]

/-- A small motion of a point of a tuple is a motion of the tuple. -/
private theorem surjective_fderiv_coordinate {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {m : ℂ} {ρ : ℝ} (hm : closedBall m ρ ⊆ φ.target)
    {z : SymmetricProductSpace S g} (hz : z ∈ onePoint φ m ρ g) :
    Function.Surjective (fderiv ℝ
      (fun v => coordinate φ m ρ ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)) := by
  obtain ⟨h1, h2, h3⟩ := onePoint_props hφ hm (d := g)
  obtain ⟨p, t, hp⟩ := id hz
  have hn : ‖coordinate φ m ρ z‖ < ρ := by
    rw [coordinate_eq hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
    exact hp.2.2.1
  have h0 : moveIn φ m ρ 0 z = z := by
    refine SymmetricProductSpace.ext ?_
    rw [points_moveIn hp.1 hp.2.1 hp.2.2.1 hp.2.2.2, add_zero, φ.left_inv hp.2.1, hp.1]
  have h4 : MDifferentiableAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ m ρ) z :=
    (show ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) ω (coordinate φ m ρ) z from
      have h := h2.contMDiffAt (h1.mem_nhds hz)
      ⟨h.1, h.2.restrict_scalars ℝ⟩).mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) (fun y => moveIn φ m ρ y z) 0 :=
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) ω (fun y => moveIn φ m ρ y z) 0 from
      have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω (fun y => moveIn φ m ρ y z) 0 :=
        (h3 z hz 0 (by rwa [add_zero])).2.2.comp (0 : ℂ) (f := fun y => (z, y))
          (contMDiffAt_const.prodMk contMDiffAt_id)
      ⟨h.1, h.2.restrict_scalars ℝ⟩).mdifferentiableAt (by simp)
  have h6 : fderiv ℝ (fun v => coordinate φ m ρ ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
      (extChartAt 𝓘(ℝ, Fin g → ℂ) z z) =
        mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ m ρ) z := by
    rw [h4.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [h6]
  have h7 := HasMFDerivAt.comp (0 : ℂ) (by rw [h0]; exact h4.hasMFDerivAt) h5.hasMFDerivAt
  have h8 : HasFDerivAt (fun y => coordinate φ m ρ z + y) (.id ℝ ℂ) (0 : ℂ) :=
    (hasFDerivAt_id _).const_add _
  have h9 : (fun y => coordinate φ m ρ (moveIn φ m ρ y z)) =ᶠ[𝓝 0]
      fun y => coordinate φ m ρ z + y := by
    have h : ContinuousAt (fun y : ℂ => ‖coordinate φ m ρ z + y‖) 0 := by fun_prop
    filter_upwards [h.eventually_lt_const (u := ρ) (by simpa using hn)] with y hy
      using (h3 z hz y hy).2.1
  intro y
  refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) (fun y => moveIn φ m ρ y z) 0 y, ?_⟩
  exact DFunLike.congr_fun
    (hasMFDerivAt_unique h7 (h8.congr_of_eventuallyEq h9).hasMFDerivAt) y

omit [RiemannSurface S] [Nonempty S] in
/-- Motions of a point of the tuple are motions of an arc. -/
private theorem ArePointCharts.exists_fderiv_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ} {ρ : Fin g → ℝ}
    {z : SymmetricProductSpace S g} (h : ArePointCharts φ m ρ z) (hz : c.symm 0 ∉ points z) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 2)) (i : Fin g) {x : ℝ} (hx : x ∈ Ioo 0 1) (v : ℂ) :
    let w : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
    let Q (v : ℂ) : ℝ × M := F.pagePoint ε x ((φ i).symm v)
    ∃ h : ℍ[ℝ], ∀ {σ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ →
      fderiv ℝ (fun v => σ (Q v).2) w v = pathDeriv e (fun _ => σ) 0 (Q w).2 h := by
  intro w Q
  obtain ⟨t, ht, -⟩ := exists_points_eq_cons_coordinate (h.mem_onePoint i) rfl
  obtain ⟨hG, -⟩ := F.exists_inverse hε hx (h.mem_maximalAtlas i)
    (add_coordinate_mem (h.mem_onePoint i)).1 fun h => hz (h ▸ ht ▸ Multiset.mem_cons_self _ _)
  have hG' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun v => ((0 : ℝ), (Q v).2)) w :=
    mdifferentiableAt_const.prodMk (hG.comp w (f := fun v : ℂ => (v, x))
      (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)))
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := (0, (Q w).2))
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun v => ((0 : ℝ), (Q v).2)) w v)
  exact ⟨h, fun {σ} hσ => (derivMap_eq_fderiv (σ := fun _ => σ) (hσ.comp contMDiff_snd) hG'
    hh.symm).symm.trans (derivMap_apply ..)⟩

omit [RiemannSurface S] [Nonempty S] in
/-- **Motions of the tuple** are normal fields of the arcs. In a section with the derivatives of
`σ₀` times `q` the fields are those in `σ₀` times `q`. -/
theorem ArePointCharts.fderiv_eq_mul {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ} {ρ : Fin g → ℝ}
    {z : SymmetricProductSpace S g} (h : ArePointCharts φ m ρ z) (hz : c.symm 0 ∉ points z) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 2)) (i : Fin g) {x : ℝ} (hx : x ∈ Ioo 0 1) {σ₀ σ₁ : M → ℍ[ℝ]}
    (hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀) (hσ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₁) {q : ℍ[ℝ]} :
    let w : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
    let Q (v : ℂ) : ℝ × M := F.pagePoint ε x ((φ i).symm v)
    (∀ b, pathDeriv e (fun _ => σ₁) 0 (Q w).2 b = pathDeriv e (fun _ => σ₀) 0 (Q w).2 b * q) →
      ∀ v, fderiv ℝ (fun v => σ₁ (Q v).2) w v = fderiv ℝ (fun v => σ₀ (Q v).2) w v * q := by
  intro w Q hq v
  obtain ⟨h, hh⟩ := h.exists_fderiv_eq (F := F) he hz hε i hx v
  exact (hh hσ₁).trans ((hq h).trans (congrArg (· * q) (hh hσ₀).symm))

/-- **Motions of the tuple are not all zero** in a section with transverse zeros along the arcs. -/
theorem ArePointCharts.exists_fderiv_ne_zero {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ} {ρ : Fin g → ℝ}
    {z : SymmetricProductSpace S g} (h : ArePointCharts φ m ρ z) (hz : c.symm 0 ∉ points z) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 2)) {i : Fin g} {σ₀ : M → ℍ[ℝ]} (hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀)
    (h0 : ∀ x ∈ Ioo (0 : ℝ) 1,
      σ₀ (F.pagePoint ε x ((φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z))).2 = 0) {x : ℝ}
    (hx : x ∈ Ioo 0 1) (hker : ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 → pathDeriv e (fun _ => σ₀) 0
      (F.pagePoint ε x ((φ i).symm (m i + coordinate (φ i) (m i) (ρ i) z))).2 h = 0 →
        ∃ a : ℝ, h = a • h₀) {Λ₀ : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hΛ₀ : Function.Surjective Λ₀) :
    let w : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
    let Q (v : ℂ) : ℝ × M := F.pagePoint ε x ((φ i).symm v)
    let Λ : (Fin g → ℂ) →L[ℝ] ℍ[ℝ] := (fderiv ℝ (fun v => σ₀ (Q v).2) w).comp
      ((fderiv ℝ (fun v => coordinate (φ i) (m i) (ρ i) ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp Λ₀)
    ∃ j b, Λ (Pi.single j b) ≠ 0 := by
  intro w Q Λ
  obtain ⟨t, ht, -⟩ := exists_points_eq_cons_coordinate (h.mem_onePoint i) rfl
  have hw : w ∈ (φ i).target := (add_coordinate_mem (h.mem_onePoint i)).1
  obtain ⟨hG, f, hf, hf₀, hf₁⟩ := F.exists_inverse hε hx (h.mem_maximalAtlas i) hw
    fun h => hz (h ▸ ht ▸ Multiset.mem_cons_self _ _)
  by_contra! hΛ
  have h1 (v : ℂ) : fderiv ℝ (fun v => σ₀ (Q v).2) w v = 0 := by
    obtain ⟨v, rfl⟩ := surjective_fderiv_coordinate (h.mem_maximalAtlas i) (h.subset_target i)
      (h.mem_onePoint i) v
    obtain ⟨X, rfl⟩ := hΛ₀ v
    change Λ X = 0
    rw [← Finset.univ_sum_single X, map_sum]
    exact Finset.sum_eq_zero fun j _ => hΛ j _
  let H (k : ℂ × ℝ) : ℍ[ℝ] := σ₀ (F.pagePoint ε k.2 ((φ i).symm k.1)).2
  have h2 : HasFDerivAt H (fderiv ℝ H (w, x)) (w, x) := (mdifferentiableAt_iff_differentiableAt.1
    ((hσ₀.mdifferentiableAt (by simp)).comp _ hG)).hasFDerivAt
  have h3 : fderiv ℝ H (w, x) = 0 := by
    have h4 : HasFDerivAt (fun v => H (v, x)) ((fderiv ℝ H (w, x)).comp (.inl ℝ ℂ ℝ)) w :=
      h2.comp w (f := fun v => (v, x)) (hasFDerivAt_prodMk_left w x)
    have h5 : HasFDerivAt (fun y => H (w, y)) ((fderiv ℝ H (w, x)).comp (.inr ℝ ℂ ℝ)) x :=
      h2.comp x (f := fun y => (w, y)) (hasFDerivAt_prodMk_right w x)
    have h6 : (fun y : ℝ => H (w, y)) =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) h0
    refine ContinuousLinearMap.ext fun k => ?_
    rw [← Prod.fst_add_snd k, map_add]
    exact (congrArg₂ (· + ·) ((DFunLike.congr_fun h4.fderiv k.1).symm.trans (h1 k.1))
      (DFunLike.congr_fun (h5.unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq h6))
        k.2)).trans (add_zero _)
  have h4 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) σ₀ (Q w).2 0 := by
    rw [h3] at h2
    have h5 := HasMFDerivAt.comp (Q w).2 (by rw [hf₀]; exact h2.hasMFDerivAt) hf.hasMFDerivAt
    exact (h5.congr_mfderiv (ContinuousLinearMap.zero_comp _)).congr_of_eventuallyEq
      (hf₁.mono fun y hy => congrArg σ₀ hy.symm)
  have h5 (h : ℍ[ℝ]) : pathDeriv e (fun _ => σ₀) 0 (Q w).2 h = 0 := by
    have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × M => σ₀ p.2)
      (0, (Q w).2) 0 := HasMFDerivAt.comp (0, (Q w).2) h4 (hasMFDerivAt_snd _)
    rw [pathDeriv_eq_mfderiv_apply h6.mdifferentiableAt, h6.mfderiv]
    rfl
  obtain ⟨h₀, hh⟩ := hker
  obtain ⟨r, hr⟩ := hh ⟨0, 1, 0, 0⟩ rfl (h5 _)
  obtain ⟨s, hs⟩ := hh ⟨0, 0, 1, 0⟩ rfl (h5 _)
  have h6 : 1 = r * h₀.imI := congrArg QuaternionAlgebra.imI hr
  have h7 : 0 = r * h₀.imJ := congrArg QuaternionAlgebra.imJ hr
  have h8 : 1 = s * h₀.imJ := congrArg QuaternionAlgebra.imJ hs
  obtain h9 | h9 := mul_eq_zero.1 h7.symm <;> simp [h9] at h6 h8

end SeibergWitten.HeegaardPlug
