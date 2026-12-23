/-
The polar maps of pairs of points of a three-manifold with a point at infinity.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold.Propagator.DirectionFormExists
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Lift
import Canon.Lemmas.Manifold3.KKT.Primitive.Flat

/-!
# Polar maps

The four polar maps of pairs of points are smooth on open sets of parameters, in which their
domains are the points where no depth is negative, and send the points of positive depths to
pairs of distinct finite points.  The same holds after the exchange of the points.

## Main definitions and results

* `Manifold3.KKT.IsPolarMap`: these properties.
* `Manifold3.KKT.diagonalMap`, `Manifold3.KKT.firstMap`, `Manifold3.KKT.infinityMap`,
  `Manifold3.KKT.fasterMap`: the four maps.
* `Manifold3.KKT.IsPolarMap.swap`: the exchange of the points.
* `Manifold3.KKT.IsPolarMap.isFlatAlong`: flatness has to be checked on the faces only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m n : ℕ}

/-- The map `Q` is a polar map of the pairs of distinct finite points: it is smooth on the open
set `O`, in which `dom` is where no depth is negative, some vector increases all depths, and the
points of positive depths go to pairs of distinct finite points. -/
structure IsPolarMap (e : E₃ → M) (Q : P → M × M) (dom : Set P) (depth : Fin m → P →L[ℝ] ℝ)
    (O : Set P) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen O
  /-- The domain in it. -/
  mem_iff : ∀ x, x ∈ dom ↔ x ∈ O ∧ ∀ i, 0 ≤ depth i x
  /-- The map is smooth there. -/
  smooth : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q x
  /-- Some vector increases all depths. -/
  exists_inward : ∃ v, ∀ i, 0 < depth i v
  /-- Positive depths give pairs of distinct finite points. -/
  mapsTo : ∀ x ∈ O, (∀ i, 0 < depth i x) → Q x ∈ finitePairs e

variable {e : E₃ → M} {r : ℝ} {Q : P → M × M} {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ}

namespace IsPolarMap

/-- The depths are not negative on the domain. -/
theorem nonneg (h : IsPolarMap e Q dom depth O) : ∀ y ∈ dom, ∀ j, 0 ≤ depth j y :=
  fun y hy => ((h.mem_iff y).1 hy).2

/-- The map is differentiable on the domain. -/
theorem mdifferentiableAt (h : IsPolarMap e Q dom depth O) :
    ∀ y ∈ dom, (∀ j, 0 < depth j y) → MDifferentiableAt 𝓘(ℝ, P) I₂ Q y :=
  fun y hy _ => (h.smooth y ((h.mem_iff y).1 hy).1).mdifferentiableAt (by simp)

/-- The map is smooth near the points of the domain. -/
theorem eventually_smooth (h : IsPolarMap e Q dom depth O) {q : P} (hq : q ∈ dom) :
    ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q x :=
  eventually_of_mem (h.isOpen.mem_nhds ((h.mem_iff q).1 hq).1) h.smooth

/-- The points of positive depths are dense in the domain. -/
theorem dense (h : IsPolarMap e Q dom depth O) :
    dom ⊆ closure {q | q ∈ dom ∧ ∀ i, 0 < depth i q} := by
  intro q hq
  obtain ⟨v, hv⟩ := h.exists_inward
  have hlim : Tendsto (fun s : ℝ => q + s • v) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun s : ℝ => q + s • v := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hlim.eventually (h.isOpen.eventually_mem ((h.mem_iff q).1 hq).1),
    self_mem_nhdsWithin] with s hs hs0
  have hpos : ∀ i, 0 < depth i (q + s • v) := fun i => by
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (h.nonneg q hq i) (mul_pos hs0 (hv i))
  exact ⟨(h.mem_iff _).2 ⟨hs, fun i => (hpos i).le⟩, hpos⟩

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The exchange of the points. -/
theorem swap (h : IsPolarMap e Q dom depth O) : IsPolarMap e (Prod.swap ∘ Q) dom depth O where
  isOpen := h.isOpen
  mem_iff := h.mem_iff
  smooth x hx := (contMDiff_swap (Q x)).comp x (h.smooth x hx)
  exists_inward := h.exists_inward
  mapsTo x hx hp := swap_mem_finitePairs (h.mapsTo x hx hp)

variable [T2Space M]

/-- **Only the faces matter**: a form smooth at the pairs of distinct finite points is flat along
the map if it is flat at the points of the faces. -/
theorem isFlatAlong (h : IsPolarMap e Q dom depth O)
    {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I₂ (finitePairs e) α)
    (hface : ∀ q ∈ dom, ∀ i, depth i q = 0 → IsFlatAt I₂ α Q dom depth q) :
    IsFlatAlong I₂ α Q dom depth := by
  refine IsFlatAlong.of_isFlatAt h.dense fun q hq => ?_
  by_cases hpos : ∀ i, 0 < depth i q
  · exact IsFlatAt.of_isSmoothFormOn (isOpen_finitePairs e) hα hpos (h.eventually_smooth hq)
      (h.mapsTo q ((h.mem_iff q).1 hq).1 hpos)
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    exact hface q hq i (le_antisymm hi (h.nonneg q hq i))

end IsPolarMap

/-- The value of the pull-back by the exchange. -/
theorem pullback_swap_apply [IsManifold (𝓡 3) ∞ M]
    (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ) (p : M × M) (v : Fin n → E₃ × E₃) :
    pullback I₂ I₂ Prod.swap α p v = α p.swap fun i => ((v i).2, (v i).1) := by
  show α p.swap (fun i => mfderiv I₂ I₂ Prod.swap p (v i)) = _
  exact congrArg (α p.swap) (funext fun i => mfderiv_pairSwap_apply p (v i))

/-- A form whose pull-back by the exchange is flat is flat along the exchanged map, and
conversely. -/
theorem IsPolarMap.isFlatAt_swap_iff [IsManifold (𝓡 3) ∞ M] (h : IsPolarMap e Q dom depth O)
    {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ} {q : P} :
    IsFlatAt I₂ (pullback I₂ I₂ Prod.swap α) Q dom depth q ↔
      IsFlatAt I₂ α (Prod.swap ∘ Q) dom depth q := by
  have key : ∀ x ∈ dom, (∀ i, 0 < depth i x) → pullback 𝓘(ℝ, P) I₂ (Prod.swap ∘ Q) α x =
      pullback 𝓘(ℝ, P) I₂ Q (pullback I₂ I₂ Prod.swap α) x := fun x hx hp => by
    ext v
    rw [pullback_apply, pullback_apply, pullback_apply, mfderiv_comp x
      ((contMDiff_swap (Q x)).mdifferentiableAt (by simp)) (h.mdifferentiableAt x hx hp)]
    rfl
  constructor <;> rintro ⟨U, hUo, hqU, F, hF, hFi, hFf⟩
  · exact ⟨U, hUo, hqU, F, hF, fun x hx hp => (hFi x hx hp).trans (key x hx.1 hp).symm, hFf⟩
  · exact ⟨U, hUo, hqU, F, hF, fun x hx hp => (hFi x hx hp).trans (key x hx.1 hp), hFf⟩

section Maps

/-- The polar map at the diagonal in the chart at `x₀`. -/
def diagonalMap (x₀ : M) (q : E₃ × ℝ × E₃) : M × M :=
  ((extChartAt (𝓡 3) x₀).symm (polarMap q).1, (extChartAt (𝓡 3) x₀).symm (polarMap q).2)

/-- Its domain, off infinity. -/
def diagonalDomain (e : E₃ → M) (x₀ : M) : Set (E₃ × ℝ × E₃) :=
  polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0}

/-- Its depth. -/
def diagonalDepth : Fin 1 → E₃ × ℝ × E₃ →L[ℝ] ℝ :=
  fun _ => (ContinuousLinearMap.fst ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))

/-- The open set of its parameters. -/
def diagonalOpen (e : E₃ → M) (x₀ : M) : Set (E₃ × ℝ × E₃) :=
  {q | (q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ (extChartAt (𝓡 3) x₀).symm q.1 ≠ e 0) ∧
    (q.1 + q.2.1 • q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2) ≠ e 0) ∧ q.2.2 ≠ 0}

/-- The polar map where the first point tends to infinity. -/
def firstMap (e : E₃ → M) (x₀ : M) (q : ℝ × E₃ × E₃) : M × M :=
  (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2)

/-- Its domain. -/
def firstDomain (e : E₃ → M) (r : ℝ) (x₀ : M) : Set (ℝ × E₃ × E₃) :=
  {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}

/-- The open set of its parameters. -/
def firstOpen (e : E₃ → M) (r : ℝ) (x₀ : M) : Set (ℝ × E₃ × E₃) :=
  {q | (q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r) ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}

/-- The polar map where both points tend to infinity. -/
def infinityMap (e : E₃ → M) (q : ℝ × ℝ × E₃ × E₃) : M × M :=
  (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)))

/-- Its domain. -/
def infinityDomain (r : ℝ) : Set (ℝ × ℝ × E₃ × E₃) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
    ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}

/-- The open set of its parameters. -/
def infinityOpen (r : ℝ) : Set (ℝ × ℝ × E₃ × E₃) :=
  {q | (q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0) ∧
    ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}

/-- The polar map where both points tend to infinity, the first one faster. -/
def fasterMap (e : E₃ → M) (q : ℝ × ℝ × E₃ × E₃) : M × M :=
  (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2))

/-- Its domain. -/
def fasterDomain (r : ℝ) : Set (ℝ × ℝ × E₃ × E₃) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
    ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}

/-- The open set of its parameters. -/
def fasterOpen (r : ℝ) : Set (ℝ × ℝ × E₃ × E₃) :=
  {q | (q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2) ∧
    ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [T2Space M] in
/-- The chart, read backwards, at a point of its target. -/
theorem contMDiffAt_chartInverse (x₀ : M) {z : E₃} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm z :=
  (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

/-- **The polar map at the diagonal.** -/
theorem isPolarMap_diagonal (e : E₃ → M) (x₀ : M) :
    IsPolarMap e (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth (diagonalOpen e x₀) := by
  have hc : ContDiff ℝ ∞ fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 := by fun_prop
  refine ⟨?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_, ⟨(0, 1, 0), fun _ => one_pos⟩, fun x hx hp => ?_⟩
  · exact ((isOpen_chartOff x₀ (e 0)).preimage continuous_fst).inter
      (((isOpen_chartOff x₀ (e 0)).preimage hc.continuous).inter
        (isOpen_compl_singleton.preimage continuous_snd.snd))
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    exact ⟨⟨⟨h1, h5⟩, ⟨h2, h6⟩, h4⟩, fun _ => h3⟩
  · rintro ⟨⟨⟨h1, h5⟩, ⟨h2, h6⟩, h4⟩, h3⟩
    exact ⟨⟨h1, h2, h3 0, h4⟩, h5, h6⟩
  · exact ((contMDiffAt_chartInverse x₀ hx.1.1).comp x contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_chartInverse x₀ hx.2.1.1).comp x hc.contMDiff.contMDiffAt)
  · refine ⟨fun he => ?_, hx.1.2, hx.2.1.2⟩
    have := (extChartAt (𝓡 3) x₀).symm.injOn hx.1.1 hx.2.1.1 he
    exact smul_ne_zero (hp 0).ne' hx.2.2 (left_eq_add.1 this)

omit [T2Space M] in
/-- The parametrisation sends only the centre to infinity. -/
theorem apply_ne_infinity (h : IsStandardAtInfinity o e r τ) {w : E₃} (hw : ‖w‖ < r)
    (hw0 : w ≠ 0) : e w ≠ e 0 :=
  fun he => hw0 (h.1.2.1 (h.mem_ball hw) (mem_ball_self one_pos) he)

/-- **The polar map where the first point tends to infinity.** -/
theorem isPolarMap_first (h : IsStandardAtInfinity o e r τ) (x₀ : M) :
    IsPolarMap e (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) (firstOpen e r x₀) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 := by fun_prop
  have hsm : ∀ x : ℝ × E₃ × E₃, ‖x.1 • x.2.1‖ < r → x.2.2 ∈ (extChartAt (𝓡 3) x₀).target →
      ContMDiffAt 𝓘(ℝ, ℝ × E₃ × E₃) I₂ ∞ (firstMap e x₀) x := fun x h1 h2 =>
    ((h.1.contMDiffAt (h.mem_ball h1)).comp x hc.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_chartInverse x₀ h2).comp x contDiff_snd.snd.contMDiff.contMDiffAt)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, fun x => ⟨?_, ?_⟩, fun x hx => hsm x hx.1.2 hx.2.1,
    ⟨(1, 0, 0), fun _ => one_pos⟩, fun x hx hp => ?_⟩
  · rintro q ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hQc : ContinuousAt (firstMap e x₀) q := (hsm q h2 h3).continuousAt
    filter_upwards [continuous_snd.fst.continuousAt.eventually_ne h1,
      hc.continuous.norm.continuousAt.eventually (gt_mem_nhds h2),
      continuous_snd.snd.continuousAt.eventually
        ((isOpen_extChartAt_target x₀).eventually_mem h3),
      hQc.snd.eventually_ne h4, (hQc.snd.prodMk hQc.fst).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
          (x := ((extChartAt (𝓡 3) x₀).symm q.2.2, e (q.1 • q.2.1))) h5)] with x a b c d f
    exact ⟨⟨a, b⟩, c, d, f⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h2, h3⟩, h4⟩, fun _ => h1⟩
  · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩
    exact ⟨h1 0, h2, h3, h4⟩
  · exact ⟨hx.2.2.2.symm, apply_ne_infinity h hx.1.2 (smul_ne_zero (hp 0).ne' hx.1.1), hx.2.2.1⟩

omit [T2Space M] in
/-- A map of the parameters to two points near infinity is smooth. -/
theorem contMDiffAt_endPair (h : IsStandardAtInfinity o e r τ) {f g : P → E₃} {x : P}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hf' : ‖f x‖ < r) (hg' : ‖g x‖ < r) :
    ContMDiffAt 𝓘(ℝ, P) I₂ ∞ (fun y => (e (f y), e (g y))) x :=
  ((h.1.contMDiffAt (h.mem_ball hf')).comp x hf.contMDiffAt).prodMk
    ((h.1.contMDiffAt (h.mem_ball hg')).comp x hg.contMDiffAt)

omit [T2Space M] in
/-- Two small vectors that differ give two points that differ. -/
theorem apply_ne_apply (h : IsStandardAtInfinity o e r τ) {v w : E₃} (hv : ‖v‖ < r)
    (hw : ‖w‖ < r) (hvw : v ≠ w) : e v ≠ e w :=
  fun he => hvw (h.1.2.1 (h.mem_ball hv) (h.mem_ball hw) he)

omit [T2Space M] in
/-- **The polar map where both points tend to infinity.** -/
theorem isPolarMap_infinity (h : IsStandardAtInfinity o e r τ) :
    IsPolarMap e (infinityMap e) (infinityDomain r) (twoDepths _) (infinityOpen r) := by
  have hca : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.1 + q.2.1 • q.2.2.2 := by fun_prop
  have hc₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 := by fun_prop
  have hc₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2) := by
    fun_prop
  refine ⟨?_, fun x => ⟨?_, ?_⟩, fun x hx => contMDiffAt_endPair h hc₁.contDiffAt hc₂.contDiffAt
    hx.2.1 hx.2.2, ⟨(1, 1, 0), fun i => by fin_cases i <;> exact one_pos⟩, fun x hx hp => ?_⟩
  · exact ((isOpen_compl_singleton.preimage continuous_snd.snd.fst).inter
      ((isOpen_compl_singleton.preimage continuous_snd.snd.snd).inter
        (isOpen_compl_singleton.preimage hca.continuous))).inter
      ((isOpen_lt hc₁.continuous.norm continuous_const).inter
        (isOpen_lt hc₂.continuous.norm continuous_const))
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨h3, h4, h5⟩, h6⟩, fun i => by fin_cases i; exacts [h1, h2]⟩
  · rintro ⟨⟨⟨h3, h4, h5⟩, h6⟩, hd⟩
    exact ⟨hd 0, hd 1, h3, h4, h5, h6⟩
  · obtain ⟨⟨h3, h4, h5⟩, h6, h7⟩ := hx
    have h1 : 0 < x.1 := hp 0
    have h2 : 0 < x.2.1 := hp 1
    exact ⟨apply_ne_apply h h6 h7 fun he => smul_ne_zero h2.ne' h4
        (left_eq_add.1 (smul_right_injective E₃ h1.ne' he)),
      apply_ne_infinity h h6 (smul_ne_zero h1.ne' h3),
      apply_ne_infinity h h7 (smul_ne_zero h1.ne' h5)⟩

omit [T2Space M] in
/-- **The polar map where both points tend to infinity, the first one faster.** -/
theorem isPolarMap_faster (h : IsStandardAtInfinity o e r τ) :
    IsPolarMap e (fasterMap e) (fasterDomain r) (twoDepths _) (fasterOpen r) := by
  have hct : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.1 • q.2.2.1 := by fun_prop
  have hc₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => (q.1 * q.2.1) • q.2.2.1 := by fun_prop
  have hc₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.2 := by fun_prop
  refine ⟨?_, fun x => ⟨?_, ?_⟩, fun x hx => contMDiffAt_endPair h hc₁.contDiffAt hc₂.contDiffAt
    hx.2.1 hx.2.2, ⟨(1, 1, 0), fun i => by fin_cases i <;> exact one_pos⟩, fun x hx hp => ?_⟩
  · exact ((isOpen_compl_singleton.preimage continuous_snd.snd.fst).inter
      ((isOpen_compl_singleton.preimage continuous_snd.snd.snd).inter
        (isOpen_ne_fun hct.continuous continuous_snd.snd.snd))).inter
      ((isOpen_lt hc₁.continuous.norm continuous_const).inter
        (isOpen_lt hc₂.continuous.norm continuous_const))
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨h3, h4, h5⟩, h6⟩, fun i => by fin_cases i; exacts [h1, h2]⟩
  · rintro ⟨⟨⟨h3, h4, h5⟩, h6⟩, hd⟩
    exact ⟨hd 0, hd 1, h3, h4, h5, h6⟩
  · obtain ⟨⟨h3, h4, h5⟩, h6, h7⟩ := hx
    have h1 : 0 < x.1 := hp 0
    have h2 : 0 < x.2.1 := hp 1
    exact ⟨apply_ne_apply h h6 h7 fun he => h5 (smul_right_injective E₃ h1.ne'
        ((mul_smul x.1 x.2.1 x.2.2.1).symm.trans he)),
      apply_ne_infinity h h6 (smul_ne_zero (mul_pos h1 h2).ne' h3),
      apply_ne_infinity h h7 (smul_ne_zero h1.ne' h4)⟩

end Maps

end Manifold3.KKT

end
