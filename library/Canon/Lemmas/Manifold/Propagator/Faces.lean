/-
Boundary values of the solid angle of a direction map.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Propagator.BoundaryValue
import Canon.Lemmas.Manifold.Propagator.EndField
import Canon.Lemmas.Manifold.Propagator.DirectionMap
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Boundary values on the diagonal and at one point at infinity

A two-form that near the diagonal and the lines at infinity is the solid angle of a direction map
plus a smooth form with zero pull-backs to the diagonal and the two lines has the boundary values
of a propagator.

## Main results

* `Manifold.IsDirectionDecomposition`: such a form.
* `Manifold.IsDirectionDecomposition.hasDiagonalValue`, `.hasFirstInfinityValue`: the boundary
  values on the diagonal and where the first point tends to infinity.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- The set of pairs of distinct points other than infinity. -/
def finitePairs (e : E₃ → M) : Set (M × M) :=
  {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0}

variable [IsManifold (𝓡 3) ∞ M]

/-- The two-form `η` is on the open set `N`, a neighbourhood of the diagonal and of the lines at
infinity, the solid angle of the direction map `G` plus the smooth form `β`, whose pull-backs to
these three vanish. -/
structure IsDirectionDecomposition (e : E₃ → M) (r : ℝ)
    (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G : M × M → E₃)
    (β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (N : Set (M × M)) : Prop where
  /-- The form is smooth at the pairs of distinct finite points. -/
  smoothOn : IsSmoothFormOn I₂ (finitePairs e) η
  /-- The direction map is smooth away from infinity. -/
  contMDiffAt : ∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p
  /-- Near infinity it is the difference of the end field. -/
  apply_eq : ∀ x y : M, x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
    G (x, y) = invertedEndField e r y - invertedEndField e r x
  /-- It vanishes on the diagonal. -/
  apply_self : ∀ x, G (x, x) = 0
  /-- Its differential on the diagonal inverts the framing. -/
  mfderiv_diag : ∀ x, x ≠ e 0 → ∀ v : E₃,
    mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v
  /-- The set is open. -/
  isOpen : IsOpen N
  /-- It contains the diagonal and the lines at infinity. -/
  mem : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ N
  /-- The form there. -/
  eq_add : ∀ p ∈ N, p ∈ finitePairs e → η p = directionAngle I₂ G p + β p
  /-- The correction is smooth. -/
  smooth : IsSmoothForm I₂ β
  /-- It vanishes on the first line at infinity. -/
  pullback_left : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β = 0
  /-- It vanishes on the second line at infinity. -/
  pullback_right : pullback (𝓡 3) I₂ (fun x : M => (x, e 0)) β = 0
  /-- It vanishes on the diagonal. -/
  pullback_diag : pullback (𝓡 3) I₂ (fun x : M => (x, x)) β = 0

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a pair of maps that factor through parameters of the manifold. -/
theorem mfderiv_pair_apply {ψ₁ ψ₂ : E₃ → M} {m₁ m₂ : P → E₃} {q : P}
    (h₁ : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) ψ₁ (m₁ q))
    (h₂ : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) ψ₂ (m₂ q))
    (hm₁ : DifferentiableAt ℝ m₁ q) (hm₂ : DifferentiableAt ℝ m₂ q) (a : P) :
    mfderiv 𝓘(ℝ, P) I₂ (fun x => (ψ₁ (m₁ x), ψ₂ (m₂ x))) q a =
      ((show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ₁ (m₁ q) (fderiv ℝ m₁ q a)),
        (show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ₂ (m₂ q) (fderiv ℝ m₂ q a))) := by
  have e₁ := mfderiv_comp q h₁ hm₁.mdifferentiableAt
  have e₂ := mfderiv_comp q h₂ hm₂.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at e₁ e₂
  rw [mfderiv_prodMk (f := fun x => ψ₁ (m₁ x)) (g := fun x => ψ₂ (m₂ x))
    (h₁.comp q hm₁.mdifferentiableAt) (h₂.comp q hm₂.mdifferentiableAt)]
  exact Prod.ext (congrArg (fun L => L a) e₁) (congrArg (fun L => L a) e₂)

namespace IsDirectionDecomposition

/-- The correction vanishes on vectors along the first line at infinity. -/
theorem apply_left (hd : IsDirectionDecomposition e r τ η G β N) (y : M)
    (v : Fin 2 → E₃ × E₃) (hv : ∀ i, (v i).1 = 0) : β (e 0, y) v = 0 := by
  have h : pullback (𝓡 3) I₂ (fun y : M => (e 0, y)) β y (fun i => (v i).2) = 0 := by
    rw [hd.pullback_left]
    rfl
  refine (congrArg (β (e 0, y)) (funext fun i => ?_)).trans ((pullback_apply _ _ _ _).symm.trans h)
  rw [mfderiv_prod_right]
  exact Prod.ext (hv i) rfl

/-- The correction vanishes on vectors along the diagonal. -/
theorem apply_diag (hd : IsDirectionDecomposition e r τ η G β N) (x : M)
    (v : Fin 2 → E₃ × E₃) (hv : ∀ i, (v i).1 = (v i).2) : β (x, x) v = 0 := by
  have h : pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x (fun i => (v i).2) = 0 := by
    rw [hd.pullback_diag]
    rfl
  refine (congrArg (β (x, x)) (funext fun i => ?_)).trans
    ((pullback_apply (fun x : M => (x, x)) β x _).symm.trans h)
  rw [mfderiv_prodMk (f := fun x : M => x) (g := fun x : M => x) mdifferentiableAt_id
    mdifferentiableAt_id, show mfderiv (𝓡 3) (𝓡 3) (fun x : M => x) x = _ from mfderiv_id]
  exact Prod.ext (hv i) rfl

/-- The general criterion in this situation. -/
theorem hasBoundaryValue (hd : IsDirectionDecomposition e r τ η G β N) {k : ℕ} {Q : P → M × M}
    {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G₀ : P → E₃}
    (hdense : dom ⊆ closure {q | q ∈ dom ∧ ∀ i, 0 < depth i q})
    (hnonneg : ∀ q ∈ dom, ∀ i, 0 ≤ depth i q)
    (hQ : ∀ q ∈ dom, ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q x)
    (hint : ∀ q ∈ dom, (∀ i, 0 < depth i q) → Q q ∈ finitePairs e)
    (hQN : ∀ q ∈ dom, ∀ i, depth i q = 0 → (Q q).1 = (Q q).2 ∨ (Q q).1 = e 0 ∨ (Q q).2 = e 0)
    (hface : ∀ q ∈ dom, ∀ i, depth i q = 0 → ∃ (U : Set P) (D : P → E₃) (c : P → ℝ),
      IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ D U ∧ D q ≠ 0 ∧
      (∀ x ∈ U, x ∈ dom → (∀ j, 0 < depth j x) →
        0 < c x ∧ DifferentiableAt ℝ c x ∧ (fun y => G (Q y)) =ᶠ[𝓝 x] fun y => c y • D y) ∧
      DifferentiableAt ℝ G₀ q ∧
      ∀ j, depth j q = 0 → D q = G₀ q ∧ ∀ᶠ x in 𝓝 q, depth j x = 0 → D x = G₀ x)
    (hβface : ∀ q ∈ dom, ∀ i, depth i q = 0 → ∀ a b, depth i a = 0 → depth i b = 0 →
      β (Q q) ![mfderiv 𝓘(ℝ, P) I₂ Q q a, mfderiv 𝓘(ℝ, P) I₂ Q q b] = 0) :
    HasBoundaryValue η Q dom depth G₀ :=
  hasBoundaryValue_add hdense hnonneg hQ
    (fun q hq hpos x hx => hd.smoothOn x (by rw [show x = Q q from hx]; exact hint q hq hpos))
    (fun q hq hpos => (hd.contMDiffAt _ (hint q hq hpos).2.1 (hint q hq hpos).2.2).mdifferentiableAt
      (by simp))
    hd.smooth hd.isOpen (fun q hq hpos hN => hd.eq_add _ hN (hint q hq hpos))
    (fun q hq i hi => hd.mem _ (hQN q hq i hi)) hface hβface

/-- **The first point at infinity.** -/
theorem hasFirstInfinityValue [T2Space M] (hd : IsDirectionDecomposition e r τ η G β N)
    (h : IsStandardAtInfinity o e r τ) (x₀ : M) : HasFirstInfinityValue η e r x₀ := by
  have hr := h.2.1
  set φ := extChartAt (𝓡 3) x₀
  set Q : ℝ × E₃ × E₃ → M × M := fun q => (e (q.1 • q.2.1), φ.symm q.2.2)
  have hm : Continuous fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 := continuous_fst.smul continuous_snd.fst
  have hmd : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 := contDiff_fst.smul contDiff_snd.fst
  have hes : ∀ q : ℝ × E₃ × E₃, ‖q.1 • q.2.1‖ < r → q.2.2 ∈ φ.target →
      ContMDiffAt 𝓘(ℝ, ℝ × E₃ × E₃) I₂ ∞ Q q := fun q h3 h4 =>
    ((h.1.contMDiffAt (h.mem_ball h3)).comp q hmd.contMDiff.contMDiffAt).prodMk
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds h4)).comp q contDiff_snd.snd.contMDiff.contMDiffAt)
  have hev : ∀ q : ℝ × E₃ × E₃, q.2.1 ≠ 0 → ‖q.1 • q.2.1‖ < r → q.2.2 ∈ φ.target →
      φ.symm q.2.2 ≠ e 0 → φ.symm q.2.2 ≠ e (q.1 • q.2.1) →
      ∀ᶠ x in 𝓝 q, ((x.2.1 ≠ 0 ∧ ‖x.1 • x.2.1‖ < r) ∧ x.2.2 ∈ φ.target) ∧
        φ.symm x.2.2 ≠ e 0 ∧ φ.symm x.2.2 ≠ e (x.1 • x.2.1) := by
    intro q h2 h3 h4 h5 h6
    have hQc : ContinuousAt Q q := (hes q h3 h4).continuousAt
    exact (((continuous_snd.fst.continuousAt.eventually_ne h2).and
      (hm.norm.continuousAt.eventually (gt_mem_nhds h3))).and
      ((continuous_snd.snd).continuousAt.eventually
        ((isOpen_extChartAt_target x₀).eventually_mem h4))).and
      ((hQc.snd.eventually_ne h5).and ((hQc.snd.prodMk hQc.fst).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (x := (φ.symm q.2.2,
          e (q.1 • q.2.1))) h6)))
  refine hd.hasBoundaryValue ?_ (fun q hq _ => hq.1) ?_ ?_ ?_ ?_ ?_
  · rintro q ⟨h1, h2, h3, h4, h5, h6⟩
    have hlim : Tendsto (fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hev q h2 h3 h4 h5 h6), self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < (q + s • ((1, 0, 0) : ℝ × E₃ × E₃)).1 := by
      have : (0 : ℝ) < s := hs0
      simp
      linarith
    exact ⟨⟨hpos.le, hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩, fun _ => hpos⟩
  · rintro q ⟨-, h2, h3, h4, h5, h6⟩
    exact (hev q h2 h3 h4 h5 h6).mono fun x hx => hes x hx.1.1.2 hx.1.2
  · rintro q ⟨-, h2, h3, h4, h5, h6⟩ hpos
    refine ⟨Ne.symm h6, fun he => ?_, h5⟩
    have := h.1.2.1 (h.mem_ball h3) (mem_ball_self one_pos) he
    exact (smul_ne_zero (hpos 0).ne' h2) this
  · intro q hq i hi
    exact Or.inr (Or.inl (congrArg e (by rw [show q.1 = 0 from hi, zero_smul])))
  · rintro q ⟨-, h2, h3, h4, h5, h6⟩ i hi
    have hq0 : q.1 = 0 := hi
    have hsmall : ∀ᶠ x in 𝓝 q, ‖x.1 • x.2.1‖ < r / 16 := by
      refine hm.norm.continuousAt.eventually (gt_mem_nhds ?_)
      simp [hq0]
      linarith
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1 (hsmall.and (hev q h2 h3 h4 h5 h6))
    refine ⟨U, fun x => (x.1 * ‖x.2.1‖ ^ 2) • invertedEndField e r (φ.symm x.2.2) - x.2.1,
      fun x => (x.1 * ‖x.2.1‖ ^ 2)⁻¹, hUo, hqU, fun x hx => ?_, ?_, ?_,
      contDiff_snd.fst.neg.contDiffAt.differentiableAt (n := ∞) (by simp), ?_⟩
    · obtain ⟨-, ⟨⟨-, -⟩, hxt⟩, hx0, -⟩ := hU x hx
      have hJ : ContDiffAt ℝ ∞ (fun y : ℝ × E₃ × E₃ => invertedEndField e r (φ.symm y.2.2)) x :=
        contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_invertedEndField hx0).comp x
          (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hxt)).comp x
              contDiff_snd.snd.contMDiff.contMDiffAt))
      exact
        (((contDiff_fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.fst)).contDiffAt.smul hJ).sub
        contDiff_snd.fst.contDiffAt).contDiffWithinAt
    · simp [hq0, h2]
    · intro x hx hxd hpos
      have hx0 : 0 < x.1 := hpos 0
      obtain ⟨-, ⟨⟨hxa, -⟩, -⟩, -⟩ := hU x hx
      have hn : 0 < ‖x.2.1‖ := norm_pos_iff.2 hxa
      refine ⟨by positivity, ?_, ?_⟩
      · exact DifferentiableAt.inv ((contDiff_fst.mul ((contDiff_norm_sq ℝ).comp
          contDiff_snd.fst)).differentiable
            (n := ∞) (by simp) x) (by positivity)
      filter_upwards [hUo.mem_nhds hx, continuous_fst.continuousAt.eventually_ne hx0.ne'] with
        y hy hy0
      obtain ⟨hyr, ⟨⟨hya, -⟩, -⟩, -⟩ := hU y hy
      show G (e (y.1 • y.2.1), φ.symm y.2.2) = _
      rw [hd.apply_eq _ _ (Or.inl (mem_image_of_mem e (mem_ball_zero_iff.2 hyr))),
        h.invertedEndField_apply (by linarith), EuclideanGeometry.inversion_def]
      have hyn : ‖y.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hya
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, norm_smul,
        Real.norm_eq_abs, smul_sub, smul_smul, mul_pow, div_pow, one_pow, sq_abs]
      have key : ∀ {a b : ℝ} {v w : E₃} {a' b' : ℝ}, a = a' → b = b' →
          a • v - b • w = a' • v - b' • w := by
        rintro _ _ _ _ _ _ rfl rfl
        rfl
      rw [← one_smul ℝ (invertedEndField e r (φ.symm y.2.2))]
      rw [smul_smul]
      refine key ?_ ?_ <;> field_simp
    · intro j hj
      refine ⟨by simp [hq0], Eventually.of_forall fun x hx => ?_⟩
      have hx0 : x.1 = 0 := hx
      simp [hx0]
  · rintro q ⟨-, h2, h3, h4, h5, h6⟩ i hi a b ha hb
    have hq0 : q.1 = 0 := hi
    have hm0 : q.1 • q.2.1 = 0 := by rw [hq0, zero_smul]
    have hda : ∀ v : ℝ × E₃ × E₃, v.1 = 0 →
        fderiv ℝ (fun x : ℝ × E₃ × E₃ => x.1 • x.2.1) q v = 0 := fun v hv => by
      rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_smul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst).fderiv]
      simp [hq0, hv]
    have hQd : ∀ v : ℝ × E₃ × E₃, v.1 = 0 →
        (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × E₃ × E₃) I₂ Q q v).1 = 0 := by
      intro v hv
      show (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × E₃ × E₃) I₂
        (fun x : ℝ × E₃ × E₃ => (e (x.1 • x.2.1), φ.symm x.2.2)) q v).1 = 0
      rw [mfderiv_pair_apply (m₁ := fun x : ℝ × E₃ × E₃ => x.1 • x.2.1)
        (m₂ := fun x : ℝ × E₃ × E₃ => x.2.2) ((h.1.contMDiffAt (h.mem_ball h3)).mdifferentiableAt
          (by simp))
        (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds h4)).mdifferentiableAt (by simp))
        (hmd.differentiable (by simp) q) (contDiff_snd.snd.contDiffAt.differentiableAt (n := ∞)
        (by simp)), hda v hv]
      exact map_zero _
    show β (e (q.1 • q.2.1), φ.symm q.2.2) _ = 0
    rw [hm0]
    refine hd.apply_left _ _ fun j => ?_
    fin_cases j
    · exact hQd a ha
    · exact hQd b hb

/-- The quotient of the direction map along a parametrisation. -/
theorem exists_directionQuotient [T2Space M] (hd : IsDirectionDecomposition e r τ η G β N)
    {ψ : E₃ → M} {a : E₃} (hψ : ∀ᶠ z in 𝓝 a, ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ ψ z)
    (ha : ψ a ≠ e 0) :
    ∃ (H : E₃ × ℝ × E₃ → E₃) (V : Set E₃), ContDiff ℝ ∞ H ∧ IsOpen V ∧ a ∈ V ∧
      (∀ z t u, z ∈ V → z + t • u ∈ V → G (ψ z, ψ (z + t • u)) = t • H (z, t, u)) ∧
      ∀ z u, z ∈ V → H (z, 0, u) = (τ (ψ z)).symm (mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ z u) := by
  obtain ⟨V₁, hV₁, hV₁o, haV₁⟩ := _root_.eventually_nhds_iff.1
    (hψ.and (hψ.self_of_nhds.continuousAt.eventually_ne ha))
  have hg : ∀ᶠ x in 𝓝 (a, a), ContDiffAt ℝ ∞ (fun q : E₃ × E₃ => G (ψ q.1, ψ q.2)) x := by
    filter_upwards [(hV₁o.prod hV₁o).mem_nhds (⟨haV₁, haV₁⟩ : (a, a) ∈ V₁ ×ˢ V₁)] with x hx
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := G)
      (f := fun q : E₃ × E₃ => (ψ q.1, ψ q.2)) x
      (hd.contMDiffAt _ (hV₁ _ hx.1).2 (hV₁ _ hx.2).2)
      (((hV₁ _ hx.1).1.comp x contDiffAt_fst.contMDiffAt).prodMk
        ((hV₁ _ hx.2).1.comp x contDiffAt_snd.contMDiffAt)))
  obtain ⟨H, W, hH, hWo, haW, hHeq, hH0⟩ := Hadamard.exists_twoPointQuotient hg
  obtain ⟨V₂, V₃, hV₂o, hV₃o, h2, h3, hsub⟩ := isOpen_prod_iff.1 hWo a a haW
  refine ⟨H, V₁ ∩ (V₂ ∩ V₃), hH, hV₁o.inter (hV₂o.inter hV₃o), ⟨haV₁, h2, h3⟩, ?_, ?_⟩
  · intro z t u hz hz'
    rw [hHeq z t u (hsub ⟨hz.2.1, hz.2.2⟩) (hsub ⟨hz.2.1, hz'.2.2⟩)]
    simp [hd.apply_self]
  · intro z u hz
    rw [hH0 z u (hsub ⟨hz.2.1, hz.2.2⟩)]
    obtain ⟨hs, hne⟩ := hV₁ _ hz.1
    exact fderiv_comp_eq_symm_mfderiv (hd.contMDiffAt _ hne hne)
      (hd.mfderiv_diag _ hne) hs u

/-- **The diagonal.** -/
theorem hasDiagonalValue [T2Space M] (hd : IsDirectionDecomposition e r τ η G β N)
    (h : IsStandardAtInfinity o e r τ) (x₀ : M) : HasDiagonalValue η e τ x₀ := by
  set φ := extChartAt (𝓡 3) x₀
  have hψ : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ φ.symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hp : ContDiff ℝ ∞ fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 :=
    contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)
  set O : Set (E₃ × ℝ × E₃) := {q | ((q.1 ∈ φ.target ∧ φ.symm q.1 ≠ e 0) ∧
    q.1 + q.2.1 • q.2.2 ∈ φ.target ∧ φ.symm (q.1 + q.2.1 • q.2.2) ≠ e 0) ∧ q.2.2 ≠ 0}
  have hT : IsOpen {z | z ∈ φ.target ∧ φ.symm z ≠ e 0} :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) isOpen_compl_singleton
  have hO : IsOpen O := ((hT.preimage continuous_fst).inter (hT.preimage hp.continuous)).inter
    (isOpen_compl_singleton.preimage continuous_snd.snd)
  have hdomO : ∀ q : E₃ × ℝ × E₃, q ∈ polarDomain x₀ ∩ {q | φ.symm (polarMap q).1 ≠ e 0 ∧
      φ.symm (polarMap q).2 ≠ e 0} ↔ q ∈ O ∧ 0 ≤ q.2.1 := fun q =>
    ⟨fun ⟨⟨a1, a2, a3, a4⟩, b1, b2⟩ => ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, a3⟩,
      fun ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, a3⟩ => ⟨⟨a1, a2, a3, a4⟩, b1, b2⟩⟩
  set Q : E₃ × ℝ × E₃ → M × M := fun q => (φ.symm q.1, φ.symm (q.1 + q.2.1 • q.2.2))
  refine hd.hasBoundaryValue ?_ (fun q hq _ => ((hdomO q).1 hq).2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqO, hq0⟩ := (hdomO q).1 hq
    have hlim : Tendsto (fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hO.mem_nhds hqO), self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < (q + s • ((0, 1, 0) : E₃ × ℝ × E₃)).2.1 := by
      have : (0 : ℝ) < s := hs0
      simp
      linarith
    exact ⟨(hdomO _).2 ⟨hs, hpos.le⟩, fun _ => hpos⟩
  · intro q hq
    exact (hO.eventually_mem ((hdomO q).1 hq).1).mono fun x hx =>
      ((hψ _ hx.1.1.1).comp x contDiffAt_fst.contMDiffAt).prodMk
        ((hψ _ hx.1.2.1).comp x hp.contMDiff.contMDiffAt)
  · intro q hq hpos
    obtain ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, -⟩ := (hdomO q).1 hq
    refine ⟨fun he => smul_ne_zero (hpos 0).ne' a4 ?_, b1, b2⟩
    exact left_eq_add.1 (φ.symm.injOn a1 a2 he)
  · intro q hq i hi
    refine Or.inl (congrArg φ.symm ?_)
    show q.1 = q.1 + q.2.1 • q.2.2
    rw [show q.2.1 = 0 from hi, zero_smul, add_zero]
  · intro q hq i hi
    obtain ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, -⟩ := (hdomO q).1 hq
    have hq0 : q.2.1 = 0 := hi
    obtain ⟨H, V, hH, hVo, hqV, hHeq, hH0⟩ := hd.exists_directionQuotient (ψ := φ.symm)
      (((isOpen_extChartAt_target x₀).eventually_mem a1).mono hψ) b1
    have hfd : ∀ z u, z ∈ V → z ∈ φ.target → H (z, 0, u) = framedDirection x₀ τ (z, u) := by
      intro z u hz hzt
      rw [hH0 z u hz, framedDirection]
      have hs : φ.symm z ∈ (chartAt E₃ x₀).source := by
        have := φ.map_target hzt
        rwa [extChartAt_source] at this
      have := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hs
      rw [show extChartAt (𝓡 3) x₀ (φ.symm z) = z from φ.right_inv hzt,
        ModelWithCorners.range_eq_univ, mfderivWithin_univ] at this
      rw [this]
      rfl
    have hne : framedDirection x₀ τ (q.1, q.2.2) ≠ 0 := by
      intro h0'
      have h0 : tangentCoordChange (𝓡 3) x₀ (φ.symm q.1) (φ.symm q.1) q.2.2 = 0 :=
        (LinearEquiv.map_eq_zero_iff (τ (φ.symm q.1)).symm).1 h0'
      have hx := φ.map_target a1
      have := tangentCoordChange_comp (I := 𝓡 3) (w := x₀) (x := φ.symm q.1) (y := x₀)
        (z := φ.symm q.1) (v := q.2.2) ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩
      rw [h0, map_zero, tangentCoordChange_self hx] at this
      exact a4 this.symm
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
      (((hVo.preimage continuous_fst).eventually_mem hqV).and
        ((hVo.preimage hp.continuous).eventually_mem
          (show q.1 + q.2.1 • q.2.2 ∈ V by rwa [hq0, zero_smul, add_zero])) |>.and
        ((isOpen_extChartAt_target x₀).preimage continuous_fst |>.eventually_mem a1))
    have hq' : q = (q.1, 0, q.2.2) := Prod.ext rfl (Prod.ext hq0 rfl)
    refine ⟨U, H, fun x => x.2.1, hUo, hqU, hH.contDiffOn, ?_, fun x hx _ hpos => ⟨hpos 0,
      differentiableAt_snd.fst, ?_⟩, ?_, fun j _ => ⟨?_, ?_⟩⟩
    · rw [hq', hfd _ _ hqV a1]
      exact hne
    · filter_upwards [hUo.mem_nhds hx] with y hy
      exact hHeq _ _ _ (hU y hy).1.1 (hU y hy).1.2
    · exact DifferentiableAt.comp (g := framedDirection x₀ τ)
        (f := fun y : E₃ × ℝ × E₃ => (y.1, y.2.2)) q
        ((contDiffAt_framedDirection isOpen_compl_singleton h.2.2.2.1 x₀ (w := (q.1, q.2.2)) a1
          b1).differentiableAt (by simp))
        (differentiableAt_fst.prodMk differentiableAt_snd.snd)
    · conv_lhs => rw [hq']
      exact hfd _ _ hqV a1
    · filter_upwards [hUo.mem_nhds hqU] with x hx hx0
      have hx' : x = (x.1, 0, x.2.2) := Prod.ext rfl (Prod.ext hx0 rfl)
      conv_lhs => rw [hx']
      exact hfd _ _ (hU x hx).1.1 (hU x hx).2
  · intro q hq i hi a b ha hb
    obtain ⟨⟨⟨⟨a1, b1⟩, a2, b2⟩, a4⟩, -⟩ := (hdomO q).1 hq
    have hq0 : q.2.1 = 0 := hi
    have hz : q.1 + q.2.1 • q.2.2 = q.1 := by rw [hq0, zero_smul, add_zero]
    have hQd : ∀ v : E₃ × ℝ × E₃, v.2.1 = 0 →
        (show E₃ × E₃ from mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) I₂ Q q v).1 =
          (show E₃ × E₃ from mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) I₂ Q q v).2 := by
      intro v hv
      show (show E₃ × E₃ from mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) I₂
        (fun x : E₃ × ℝ × E₃ => (φ.symm x.1, φ.symm (x.1 + x.2.1 • x.2.2))) q v).1 = _
      rw [mfderiv_pair_apply (m₁ := fun x : E₃ × ℝ × E₃ => x.1)
        (m₂ := fun x : E₃ × ℝ × E₃ => x.1 + x.2.1 • x.2.2) ((hψ _ a1).mdifferentiableAt (by simp))
        ((hψ _ a2).mdifferentiableAt (by simp)) differentiableAt_fst
        (hp.differentiable (by simp) q)]
      have hdv : fderiv ℝ (fun x : E₃ × ℝ × E₃ => x.1 + x.2.1 • x.2.2) q v = v.1 := by
        rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_add
          (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst).fun_smul
            ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd))).fderiv]
        simp [hq0, hv]
      rw [hdv, hz, fderiv_fst]
      rfl
    show β (φ.symm q.1, φ.symm (q.1 + q.2.1 • q.2.2)) _ = 0
    rw [hz]
    refine hd.apply_diag _ _ fun j => ?_
    fin_cases j
    · exact hQd a ha
    · exact hQd b hb

end IsDirectionDecomposition

end Manifold

end
