import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The placed sphere at a minimum of the height

Near a non-degenerate minimum of the height of a position on the sphere, in coordinates turned so
that the placed point is on the third axis, the placed sphere is the graph of a function `P` over
a small disc, and the squared distance `ρ² + P²` rises along every ray of the disc.

## Main definitions

* `Canon.BridgeSphere.IsBowl`.

## Main statements

* `Canon.BridgeSphere.exists_isBowl`: every such minimum has a bowl.
* `Canon.BridgeSphere.IsBowl.germ_graph`: the height in the charts, read on the graph.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The horizontal coordinates of a point. -/
def foot : E →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

/-- The squared radius of a foot. -/
def footSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

lemma contDiff_footSq : ContDiff ℝ ∞ footSq := by unfold footSq; fun_prop

lemma footSq_nonneg (u : ℝ × ℝ) : 0 ≤ footSq u := by unfold footSq; positivity

lemma footSq_pos {u : ℝ × ℝ} (h : u ≠ 0) : 0 < footSq u := by
  rcases not_and_or.1 (fun hh : u.1 = 0 ∧ u.2 = 0 => h (Prod.ext hh.1 hh.2)) with h | h <;>
    · unfold footSq; positivity

/-- The supremum norm of a foot is at most its radius. -/
lemma sq_norm_le_footSq (u : ℝ × ℝ) : ‖u‖ ^ 2 ≤ footSq u := by
  rw [Prod.norm_def, footSq]
  rcases max_choice ‖u.1‖ ‖u.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
    nlinarith [sq_nonneg u.1, sq_nonneg u.2]

lemma footSq_smul (t : ℝ) (u : ℝ × ℝ) : footSq (t • u) = t ^ 2 * footSq u := by
  simp [footSq]; ring

/-- The squared norm is the squared radius of the foot plus the squared height. -/
lemma norm_sq_eq_foot (p : E) : ‖p‖ ^ 2 = footSq (foot p) + p 2 ^ 2 := by
  simp [Tie.norm_sq_coords, foot, footSq]

/-- The foot of a point given by its foot and height. -/
@[simp] lemma foot_vec (u : ℝ × ℝ) (z : ℝ) : foot !₂[u.1, u.2, z] = u := by simp [foot]

/-- The squared norm of a point given by its foot and height. -/
lemma norm_vec_sq (u : ℝ × ℝ) (z : ℝ) : ‖(!₂[u.1, u.2, z] : E)‖ ^ 2 = footSq u + z ^ 2 := by
  rw [norm_sq_eq_foot, foot_vec]; simp

/-- The derivative of the squared radius. -/
lemma fderiv_footSq (u v : ℝ × ℝ) : fderiv ℝ footSq u v = 2 * u.1 * v.1 + 2 * u.2 * v.2 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).pow 2)
  have h' : HasFDerivAt footSq _ u := h
  rw [h'.fderiv]
  simp

/-- The thickened coordinates are smooth where they are defined. -/
lemma contDiffAt_thickCoord {s : Bool} {p : E} (h : 0 < ‖p‖ + chartSign s * p 2) :
    ContDiffAt ℝ ∞ (thickCoord s) p := by
  have hp : p ≠ 0 := fun h0 => by simp [h0] at h
  have hn : ContDiffAt ℝ ∞ (fun q : E => ‖q‖) p := contDiffAt_norm ℝ hp
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : E => q j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd := hn.add ((contDiffAt_const (c := chartSign s)).mul (hc 2))
  exact (((hc 0).div hd h.ne').prodMk ((hc 1).div hd h.ne')).prodMk (hn.sub contDiffAt_const)

/-- The placed chart of the sphere is an immersion. -/
lemma injective_fderiv_placedChart (φ : AmbientIsotopy) (s : Bool) (e : E ≃ₗᵢ[ℝ] E)
    (y : ℝ × ℝ) :
    Injective (fderiv ℝ (fun y => e (φ.toFun 1 (sphereChart s y))) y) := by
  set L : E → ℝ × ℝ := fun q => (thickCoord s (φ.invFun 1 (e.symm q))).1
  set F : ℝ × ℝ → E := fun y => e (φ.toFun 1 (sphereChart s y))
  have hLF : L ∘ F = id := funext fun z => by
    have h := (thickCoord_smul_sphereChart (s := s) (z := (z, (0 : ℝ))) (by norm_num)).2
    simp only [add_zero, one_smul] at h
    simp [L, F, φ.left_inv, h]
  have hF : ContDiff ℝ ∞ F :=
    e.contDiff.comp ((φ.smooth_at 1).comp (contDiff_sphereChart s))
  have hL : DifferentiableAt ℝ L (F y) := by
    have hpos : 0 < ‖φ.invFun 1 (e.symm (F y))‖ +
        chartSign s * φ.invFun 1 (e.symm (F y)) 2 := by
      have h := (thickCoord_smul_sphereChart (s := s) (z := (y, (0 : ℝ))) (by norm_num)).1
      simpa [F, φ.left_inv] using h
    have h₁ : ContDiffAt ℝ ∞ (fun q => φ.invFun 1 (e.symm q)) (F y) :=
      ((φ.smooth_inv_at 1).comp e.symm.contDiff).contDiffAt
    exact ((contDiffAt_thickCoord hpos).comp (F y) h₁).fst.differentiableAt (by simp)
  have h := (hL.hasFDerivAt.comp y (hF.differentiable (by simp) y).hasFDerivAt).unique
    (hLF ▸ hasFDerivAt_id y)
  exact fun v w hvw => by
    have := congrArg (fderiv ℝ L (F y)) hvw
    simpa [← ContinuousLinearMap.comp_apply, h] using this

/-- The data of a non-degenerate minimum of the height at `x`: after the linear isometry `e` the
placed point is `(0, 0, a)`, and in the box of radius `δ` and half height `η` round it the placed
sphere is the graph of `P`, on which the squared distance rises along rays. -/
structure IsBowl (φ : AmbientIsotopy) (x : E) (e : E ≃ₗᵢ[ℝ] E) (a δ η μ C : ℝ) (P : ℝ × ℝ → ℝ) :
    Prop where
  norm_eq : ‖x‖ = 1
  apply_eq : e (φ.toFun 1 x) = !₂[0, 0, a]
  radius_pos : 0 < δ
  height_pos : 0 < η
  height_lt : η < a
  slope_pos : 0 < μ
  const_nonneg : 0 ≤ C
  smooth : ContDiffOn ℝ ∞ P {u | footSq u < δ ^ 2}
  apply_zero : P 0 = a
  window : ∀ u, footSq u < δ ^ 2 → |P u - a| < η
  graph : ∀ p : E, footSq (foot (e p)) < δ ^ 2 → |e p 2 - a| < η →
    (p ∈ φ.toFun 1 '' Metric.sphere 0 1 ↔ e p 2 = P (foot (e p)))
  rises : ∀ u, footSq u < δ ^ 2 → μ * footSq u ≤ footSq u + P u * fderiv ℝ P u u
  bound : ∀ u, footSq u < δ ^ 2 → |fderiv ℝ P u u| ≤ C * footSq u

/-- The discs are open. -/
lemma isOpen_disc (δ : ℝ) : IsOpen {u : ℝ × ℝ | footSq u < δ ^ 2} :=
  isOpen_lt contDiff_footSq.continuous continuous_const

/-- Near a point of the sphere placed in the box, the height in a chart is the squared distance
on the graph at the foot, and the foot has bijective differential. -/
theorem IsBowl.germ_graph {φ : AmbientIsotopy} {x : E} {e : E ≃ₗᵢ[ℝ] E} {a δ η μ C : ℝ}
    {P : ℝ × ℝ → ℝ} (h : IsBowl φ x e a δ η μ C P) {s : Bool} {y : ℝ × ℝ}
    (hy : footSq (foot (e (φ.toFun 1 (sphereChart s y)))) < δ ^ 2)
    (hy' : |e (φ.toFun 1 (sphereChart s y)) 2 - a| < η) :
    (∀ᶠ z in 𝓝 y, footSq (foot (e (φ.toFun 1 (sphereChart s z)))) < δ ^ 2 ∧
        e (φ.toFun 1 (sphereChart s z)) 2 = P (foot (e (φ.toFun 1 (sphereChart s z))))) ∧
      Bijective (fderiv ℝ (fun z => foot (e (φ.toFun 1 (sphereChart s z)))) y) := by
  set F : ℝ × ℝ → E := fun z => e (φ.toFun 1 (sphereChart s z))
  have hF : ContDiff ℝ ∞ F := e.contDiff.comp ((φ.smooth_at 1).comp (contDiff_sphereChart s))
  have hev : ∀ᶠ z in 𝓝 y, footSq (foot (F z)) < δ ^ 2 ∧ F z 2 = P (foot (F z)) := by
    have h₁ : ∀ᶠ z in 𝓝 y, footSq (foot (F z)) < δ ^ 2 :=
      ((contDiff_footSq.continuous.comp (foot.continuous.comp hF.continuous)).continuousAt
        ).preimage_mem_nhds (Iio_mem_nhds hy)
    have h₂ : ∀ᶠ z in 𝓝 y, |F z 2 - a| < η :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hF.continuous).sub
        continuous_const).abs.continuousAt).preimage_mem_nhds (Iio_mem_nhds hy')
    filter_upwards [h₁, h₂] with z hz hz'
    refine ⟨hz, ((h.graph (φ.toFun 1 (sphereChart s z)) hz hz').1
      ⟨sphereChart s z, ?_, rfl⟩)⟩
    simp [norm_sphereChart]
  refine ⟨hev, ?_⟩
  set π : ℝ × ℝ → ℝ × ℝ := fun z => foot (F z)
  have hπ : ContDiff ℝ ∞ π := foot.contDiff.comp hF
  have hP : DifferentiableAt ℝ P (π y) :=
    (h.smooth.contDiffAt ((isOpen_disc δ).mem_nhds hy)).differentiableAt (by simp)
  have hF' := (hF.differentiable (by simp) y).hasFDerivAt
  have e₀ : fderiv ℝ π y = foot.comp (fderiv ℝ F y) := (foot.hasFDerivAt.comp y hF').fderiv
  have e₂ : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ F y) =
      (fderiv ℝ P (π y)).comp (fderiv ℝ π y) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp y hF').congr_of_eventuallyEq
      (hev.mono fun z hz => hz.2.symm)).unique
      (hP.hasFDerivAt.comp y (hπ.differentiable (by simp) y).hasFDerivAt)
  have hinj : Injective (fderiv ℝ π y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine (injective_iff_map_eq_zero _).1 (injective_fderiv_placedChart φ s e y) v ?_
    have h2 := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) e₂
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h2
    rw [e₀, ContinuousLinearMap.comp_apply] at hv
    simp only [foot, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    ext j
    fin_cases j
    exacts [hv.1, hv.2, h2]
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ π y).toLinearMap) |>.1 hinj⟩

/-- A critical point of the height on the sphere, not placed at the origin, with a non-negative
second derivative has a bowl, if all critical points are non-degenerate. -/
theorem exists_isBowl {φ : AmbientIsotopy} (hM : IsSphereMorse (radialHeight φ)) {s : Bool}
    {y₀ : ℝ × ℝ} (hne : φ.toFun 1 (sphereChart s y₀) ≠ 0)
    (hcrit : fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ = 0)
    (hpos : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (radialHeight φ ∘ sphereChart s)) y₀ v v) :
    ∃ e a δ η μ C P, IsBowl φ (sphereChart s y₀) e a δ η μ C P := by
  set x := φ.toFun 1 (sphereChart s y₀) with hx
  set a := ‖x‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hne
  have hna : ‖x‖ = ‖(!₂[0, 0, a] : E)‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Tie.norm_sq_coords !₂[0, 0, a]]
    simp [ha]
  set e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x - !₂[0, 0, a]))ᗮ.reflection
  have hex : e x = !₂[0, 0, a] := Submodule.reflection_sub hna
  set g₀ := radialHeight φ ∘ sphereChart s
  set F : ℝ × ℝ → E := fun y => e (φ.toFun 1 (sphereChart s y))
  set π : ℝ × ℝ → ℝ × ℝ := fun y => foot (F y)
  have hF : ContDiff ℝ ∞ F := e.contDiff.comp ((φ.smooth_at 1).comp (contDiff_sphereChart s))
  have hπ : ContDiff ℝ ∞ π := foot.contDiff.comp hF
  have hF₀ : F y₀ = !₂[0, 0, a] := hex
  have hπ₀ : π y₀ = 0 := by simp [π, hF₀, foot]
  have hg₀ : g₀ = fun y => ‖F y‖ ^ 2 := funext fun y => by simp [g₀, F, radialHeight]
  have hF' := (hF.differentiable (by simp) y₀).hasFDerivAt
  have hg₀' : ∀ v, fderiv ℝ g₀ y₀ v = 2 * a * fderiv ℝ F y₀ v 2 := fun v => by
    rw [hg₀, (hF'.norm_sq).fderiv]
    simp [hF₀, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hbij : Bijective (fderiv ℝ π y₀) := by
    have hinj : Injective (fderiv ℝ π y₀) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      refine (injective_iff_map_eq_zero _).1 (injective_fderiv_placedChart φ s e y₀) v ?_
      rw [show fderiv ℝ π y₀ = _ from (foot.hasFDerivAt.comp y₀ hF').fderiv,
        ContinuousLinearMap.comp_apply] at hv
      simp only [foot, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      have h2 := hg₀' v
      rw [hcrit] at h2
      ext j
      fin_cases j
      exacts [hv.1, hv.2, by simpa [ha0.ne'] using h2.symm]
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ π y₀).toLinearMap) |>.1 hinj⟩
  obtain ⟨c, hc₀, -, hceq, -, hcsymm⟩ := exists_smoothChart isOpen_univ hπ.contDiffOn
    (mem_univ y₀) hbij
  set P : ℝ × ℝ → ℝ := fun u => F (c.symm u) 2 with hPdef
  have hmem : (0 : ℝ × ℝ) ∈ c.target := hπ₀ ▸ hceq hc₀ ▸ c.map_source hc₀
  have hsymm0 : c.symm 0 = y₀ := by
    rw [← hπ₀, ← hceq hc₀, c.left_inv hc₀]
  have hPsm : ContDiffOn ℝ ∞ P c.target :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hF).comp_contDiffOn hcsymm
  have hP0 : P 0 = a := by simp [P, hsymm0, hF₀]
  -- the placed sphere near the point
  set N := thickChart φ s '' ((c.source ×ˢ Ioo (-1 : ℝ) 1))
  have hN : N ∈ 𝓝 x := by
    rw [hx, ← thickChart_zero, ← map_thickChart_nhds φ (by norm_num : (-1 : ℝ) < (y₀, (0 : ℝ)).2)]
    exact image_mem_map ((c.open_source.prod isOpen_Ioo).mem_nhds ⟨hc₀, by norm_num⟩)
  have hsphere : ∀ p ∈ N, p ∈ φ.toFun 1 '' Metric.sphere 0 1 →
      e p 2 = P (foot (e p)) := by
    rintro - ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩ hp
    obtain rfl : w = 0 := (thickChart_mem_sphere_iff hw.1).1 hp
    rw [thickChart_zero]
    show F y 2 = F (c.symm (π y)) 2
    rw [← hceq hy, c.left_inv hy]
  have honto : ∀ u ∈ c.target, e.symm !₂[u.1, u.2, P u] = φ.toFun 1 (sphereChart s (c.symm u)) :=
    fun u hu => by
    rw [e.symm_apply_eq]
    have h : π (c.symm u) = u := by rw [← hceq (c.map_target hu), c.right_inv hu]
    ext j
    fin_cases j
    exacts [(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm, rfl]
  -- the squared distance on the graph is convex near the centre
  set g : ℝ × ℝ → ℝ := fun u => footSq u + P u ^ 2
  have hgsm : ContDiffOn ℝ ∞ g c.target := contDiff_footSq.contDiffOn.add (hPsm.pow 2)
  have hgπ : g ∘ π =ᶠ[𝓝 y₀] g₀ := by
    filter_upwards [c.open_source.mem_nhds hc₀] with y hy
    simp only [g, comp_apply, P, hg₀, ← hceq hy, c.left_inv hy]
    rw [hceq hy, norm_sq_eq_foot]
  have hgd : DifferentiableAt ℝ g 0 :=
    (hgsm.contDiffAt (c.open_target.mem_nhds hmem)).differentiableAt (by simp)
  have hg1 : fderiv ℝ g 0 = 0 := by
    have h := hgπ.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y₀ (hπ₀ ▸ hgd) (hπ.differentiable (by simp) y₀), hπ₀,
      hcrit] at h
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hbij.2 w
    simpa using congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A v) h
  have hg2 : ∀ w : ℝ × ℝ, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 w w := by
    intro w hw
    obtain ⟨v, rfl⟩ := hbij.2 w
    have hv : v ≠ 0 := fun h => hw (by simp [h])
    have hH : ∀ u v, fderiv ℝ (fderiv ℝ g₀) y₀ u v =
        fderiv ℝ (fderiv ℝ g) 0 (fderiv ℝ π y₀ u) (fderiv ℝ π y₀ v) := fun u v => by
      rw [← hgπ.fderiv.fderiv_eq, fderiv_fderiv_comp_apply
        (hπ₀ ▸ (hgsm.contDiffAt (c.open_target.mem_nhds hmem)).of_le (by norm_cast))
        (hπ.contDiffAt.of_le (by norm_cast)) (hπ₀ ▸ hg1), hπ₀]
    rw [← hH]
    refine lt_of_le_of_ne (hpos v) fun h0 => hv ?_
    refine hM s y₀ hcrit v fun u => ?_
    have hsym : ∀ u v, fderiv ℝ (fderiv ℝ g₀) y₀ u v = fderiv ℝ (fderiv ℝ g₀) y₀ v u := fun u v =>
      ((((contDiff_radialHeight φ).comp (contDiff_sphereChart s)).contDiffAt).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) u v
    set A := fderiv ℝ (fderiv ℝ g₀) y₀
    show A v u = 0
    by_contra hne
    have key : ∀ t : ℝ, 0 ≤ 2 * t * A v u + t ^ 2 * A u u := fun t => by
      have := hpos (v + t • u)
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul, ← h0, hsym u v] at this
      linarith
    have hb : 0 < |A u u| + 1 := by positivity
    have := key (-(A v u) / (|A u u| + 1))
    have hq : 0 < A v u ^ 2 := by positivity
    field_simp at this
    nlinarith [le_abs_self (A u u)]
  obtain ⟨K, T, hT, hK⟩ := ((hPsm.contDiffAt (c.open_target.mem_nhds hmem)).fderiv_right
    (m := 1) (WithTop.coe_le_coe.2 le_top)).exists_lipschitzOnWith
  have hP1 : fderiv ℝ P 0 = 0 := by
    have hd : HasFDerivAt g _ 0 := ((contDiff_footSq.differentiable (by simp) 0).hasFDerivAt.add
      (((hPsm.contDiffAt (c.open_target.mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt.pow 2))
    have h := hd.fderiv.symm.trans hg1
    refine ContinuousLinearMap.ext fun w => ?_
    have := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A w) h
    simpa [hP0, ha0.ne', fderiv_footSq] using this
  -- the sizes of the box
  obtain ⟨w₀, hw₀, hw₀m⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn
    ⟨(1, 0), by simp⟩ (((fderiv ℝ (fderiv ℝ g) 0).continuous.clm_apply
      continuous_id).continuousOn (s := Metric.sphere (0 : ℝ × ℝ) 1))
  set μ := fderiv ℝ (fderiv ℝ g) 0 w₀ w₀ / 2 with hμdef
  have hμ : 0 < μ := half_pos (hg2 w₀ fun h => by simp [h] at hw₀)
  have hrises : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), u ∈ c.target ∧
      ∀ w ∈ Metric.sphere (0 : ℝ × ℝ) 1, μ < fderiv ℝ (fderiv ℝ g) u w w := by
    refine Filter.inter_mem (c.open_target.mem_nhds hmem)
      ((isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun w hw => ?_)
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2)
        (0, w) := by
      have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) (0 : ℝ × ℝ) :=
        (((hgsm.contDiffAt (c.open_target.mem_nhds hmem)).fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0) le_rfl).continuousAt
      exact ((h2.comp (x := ((0 : ℝ × ℝ), w)) continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd
    refine hc.preimage_mem_nhds (Ioi_mem_nhds ?_)
    show μ < fderiv ℝ (fderiv ℝ g) 0 w w
    have hmin : 2 * μ ≤ fderiv ℝ (fderiv ℝ g) 0 w w := by
      rw [hμdef, mul_div_cancel₀ _ two_ne_zero]
      exact hw₀m hw
    linarith
  obtain ⟨η₀, hη₀, hbox⟩ : ∃ η₀ > 0, ∀ p : E, footSq (foot (e p)) < η₀ ^ 2 →
      |e p 2 - a| < η₀ → p ∈ N := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨ε / 2, half_pos hε, fun p hp hp' => hball ?_⟩
    rw [Metric.mem_ball, ← e.dist_map, hex, dist_eq_norm,
      ← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero, norm_sq_eq_foot]
    have h1 : foot (e p - !₂[0, 0, a]) = foot (e p) := by simp [foot]
    rw [h1]
    simp only [PiLp.sub_apply, Matrix.cons_val]
    nlinarith [abs_nonneg (e p 2 - a), sq_abs (e p 2 - a)]
  set η := min η₀ (a / 2) with hη
  have hwin : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |P u - a| < η := by
    have hc := ((hPsm.continuousOn.continuousAt (c.open_target.mem_nhds hmem)).sub
      (continuousAt_const (y := a))).abs
    exact hc.preimage_mem_nhds (Iio_mem_nhds (by
      simp [hP0]; exact lt_min hη₀ (half_pos ha0)))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 ((hrises.and hwin).and hT)
  set δ := min r η₀
  have hdisc : ∀ u, footSq u < δ ^ 2 → dist u 0 < r := fun u hu => by
    rw [dist_zero_right]
    refine ((pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_)
    exact (sq_norm_le_footSq u).trans_lt (hu.trans_le
      (pow_le_pow_left₀ (le_min hr.le hη₀.le) (min_le_left _ _) 2))
  refine ⟨e, a, δ, η, μ / 4, K, P, norm_sphereChart s y₀, hex, lt_min hr hη₀,
    lt_min hη₀ (half_pos ha0), (min_le_right _ _).trans_lt (half_lt_self ha0), by positivity, K.2,
    hPsm.mono fun u hu => ((hr' (hdisc u hu)).1.1).1, hP0,
    fun u hu => (hr' (hdisc u hu)).1.2, fun p hp hp' => ⟨fun h => hsphere p ?_ h, fun h => ?_⟩,
    fun u hu => ?_, fun u hu => ?_⟩
  · exact hbox p (hp.trans_le (pow_le_pow_left₀ (le_min hr.le hη₀.le) (min_le_right _ _) 2))
      (hp'.trans_le (min_le_left _ _))
  · have ht : foot (e p) ∈ c.target := ((hr' (hdisc _ hp)).1.1).1
    refine ⟨sphereChart s (c.symm (foot (e p))), by simp [norm_sphereChart], ?_⟩
    rw [← honto _ ht, e.symm_apply_eq]
    ext j
    fin_cases j
    exacts [rfl, rfl, h.symm]
  · -- the derivative along the ray increases from zero at a positive rate
    have hline : ∀ t ∈ Icc (0 : ℝ) 1, footSq (t • u) < δ ^ 2 := fun t ht => by
      rw [footSq_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (footSq_nonneg u)
        (pow_le_one₀ ht.1 ht.2)) hu
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => fderiv ℝ g (t • u) u - t * (μ * ‖u‖ ^ 2))
          (fderiv ℝ (fderiv ℝ g) (t • u) u u - μ * ‖u‖ ^ 2) t := fun t ht => by
      have hm := ((hr' (hdisc _ (hline t ht))).1.1).1
      have h2 := ((hgsm.contDiffAt (c.open_target.mem_nhds hm)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
      exact (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t
        (h2.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const u))).sub
          ((hasDerivAt_id t).mul_const _)).congr_deriv (by simp)
    have hmono : MonotoneOn (fun t : ℝ => fderiv ℝ g (t • u) u - t * (μ * ‖u‖ ^ 2))
        (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hd t (interior_subset ht)).deriv, sub_nonneg]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have := ((hr' (hdisc _ (hline t (interior_subset ht)))).1.1).2 (‖u‖⁻¹ • u)
        (by simp [norm_smul, hn.ne'])
      simp only [map_smul, smul_apply, smul_eq_mul] at this
      field_simp at this
      linarith
    have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [zero_smul, one_smul, hg1, zero_apply, zero_mul, sub_zero, one_mul,
      sub_nonneg] at h01
    have hd : HasFDerivAt g _ u := ((contDiff_footSq.differentiable (by simp) u).hasFDerivAt.add
      (((hPsm.contDiffAt (c.open_target.mem_nhds ((hr' (hdisc u hu)).1.1).1)).differentiableAt
        (by simp)).hasFDerivAt.pow 2))
    rw [hd.fderiv] at h01
    have hf : footSq u ≤ 2 * ‖u‖ ^ 2 := by
      have h₁ : |u.1| ≤ ‖u‖ := norm_fst_le u
      have h₂ : |u.2| ≤ ‖u‖ := norm_snd_le u
      unfold footSq
      nlinarith [sq_abs u.1, sq_abs u.2, abs_nonneg u.1, abs_nonneg u.2]
    simp [fderiv_footSq] at h01
    simp [footSq] at h01 hf ⊢
    nlinarith
  · have h := hK.dist_le_mul u (hr' (hdisc u hu)).2 0 (mem_of_mem_nhds hT)
    rw [dist_eq_norm, hP1, sub_zero, dist_zero_right] at h
    calc |fderiv ℝ P u u| ≤ ‖fderiv ℝ P u‖ * ‖u‖ := (fderiv ℝ P u).le_opNorm u
      _ ≤ (K * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right h (norm_nonneg u)
      _ = K * ‖u‖ ^ 2 := by ring
      _ ≤ K * footSq u := mul_le_mul_of_nonneg_left (sq_norm_le_footSq u) K.2

end Canon.BridgeSphere
