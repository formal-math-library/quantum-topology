/-
The tangles of Khovanov as proper smooth embeddings of arcs and circles.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Manifold.CircleCompExp
import Canon.Tangle.EvenTangle

/-!
# Even tangles are proper smooth embeddings

An `(m, n)`-tangle is a proper smooth embedding of arcs and circles into `ℝ² × [0, 1]` with
prescribed end points and perpendicular to the boundary near them.  `TangleB.IsEvenTangle` describes
it in a box by curves on the real line.  The two notions agree up to diffeomorphisms
`(x, y, z) ↦ (φ x, r y, z)` that fix the end points and bring the tangle into the box.

## Main results

* `TangleB.exists_isEvenTangle_iff`: the equivalence.
-/

open Filter Function Set
open scoped ContDiff Manifold Real Topology

namespace TangleB

/-- There are diffeomorphisms of the line, the identity from `1` on, that bring a given half-line to
the right of `0`. -/
private theorem exists_squeeze (R : ℝ) : ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
    StrictMono φ ∧ (∀ x, 1 ≤ x → φ x = x) ∧ ∀ x, -R ≤ x → 0 < φ x := by
  wlog hR : 0 ≤ R
  · obtain ⟨φ, h, h1, h0⟩ := this 0 le_rfl
    exact ⟨φ, h, h1, fun x hx => h0 x (by linarith)⟩
  let S : ℝ → ℝ := fun x => Real.smoothTransition (2 * x - 1)
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hSm : Monotone S := Real.smoothTransition.monotone.comp fun x y h => by linarith
  have hS0 : ∀ x, x ≤ 1 / 2 → S x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hS1 : ∀ x, 1 ≤ x → S x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by linarith)
  have hS' : ∀ x, S x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let c : ℝ := (4 * (R + 2))⁻¹
  have hc : 0 < c := by positivity
  have hcR : c * (R + 2) = 1 / 4 := by simp only [c]; field_simp
  have hc8 : c ≤ 1 / 8 := by nlinarith
  let g : ℝ → ℝ := fun x => x * S x + c * (x + R + 1) * (1 - S x)
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hg : ∀ x, HasDerivAt g (S x + c * (1 - S x) + (x - c * (x + R + 1)) * deriv S x) x := by
    intro x
    have h := (hS.differentiable (by simp) x).hasDerivAt
    have h1 := (hasDerivAt_id x).mul h
    have h2 := ((((hasDerivAt_id x).add_const R).add_const 1).const_mul c).mul (h.const_sub 1)
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    ring
  have hpos : ∀ x, 0 < S x + c * (1 - S x) + (x - c * (x + R + 1)) * deriv S x := by
    intro x
    refine add_pos_of_pos_of_nonneg (by nlinarith [(hS' x).1, (hS' x).2]) ?_
    rcases lt_or_ge x (1 / 2) with hx | hx
    · have : S =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy using hS0 y hy.le
      rw [this.deriv_eq, deriv_const, mul_zero]
    · exact mul_nonneg (by nlinarith) hSm.deriv_nonneg
  have hmono : StrictMono g := strictMono_of_deriv_pos fun x => by rw [(hg x).deriv]; exact hpos x
  have hone : ∀ x, 1 ≤ x → g x = x := fun x hx => by simp only [g, hS1 x hx]; ring
  have hhalf : ∀ x, x ≤ 1 / 2 → g x = c * (x + R + 1) := fun x hx => by
    simp only [g, hS0 x hx]; ring
  have hsurj : Surjective g := hgs.continuous.surjective
    (tendsto_id.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with x hx using (hone x hx).symm)
    (((tendsto_atBot_add_const_right _ (R + 1) tendsto_id).const_mul_atBot hc).congr' <| by
      filter_upwards [eventually_le_atBot (1 / 2)] with x hx
      rw [hhalf x hx, id, add_assoc])
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun x => (hpos x).ne') hg hgs
  refine ⟨⟨e.toEquiv, hgs.contMDiff, he.contMDiff⟩, hmono, hone, fun x hx => ?_⟩
  refine lt_of_lt_of_le ?_ (hmono.monotone hx)
  rw [hhalf _ (by linarith)]
  exact mul_pos hc (by linarith)

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The immersed curves on the unit interval are those that extend to a smooth curve on the line
whose velocity does not vanish on the interval. -/
private theorem exists_curve_iff [CompleteSpace E] {f : unitInterval → E} :
    (∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv g t ≠ 0) ∧
      ∀ t : unitInterval, g t = f t) ↔
      ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) ∞ f ∧ ∀ t, mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t ≠ 0 := by
  have key : ∀ g : ℝ → E, ContDiff ℝ ∞ g → (∀ t : unitInterval, g t = f t) →
      ∀ t : unitInterval, mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t ≠ 0 ↔ deriv g t ≠ 0 := by
    intro g hg hgf t
    have hf : f = g ∘ Subtype.val := funext fun t => (hgf t).symm
    have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
      contMDiff_subtypeVal_Icc (n := 1) |>.mdifferentiableAt one_ne_zero
    have hg' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g (t : ℝ) :=
      (hg.differentiable (by simp) t).mdifferentiableAt
    have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t 1 = deriv g t := by
      rw [hf, mfderiv_comp t hg' hv, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      erw [mfderiv_subtypeVal_Icc_one]
      rfl
    refine not_congr ⟨fun h => ?_, fun h => Clasper.mfderiv_Icc_eq_zero_of_apply_one (h1.trans h)⟩
    rw [← h1, h]
    rfl
  constructor
  · rintro ⟨g, hg, hd, hgf⟩
    refine ⟨?_, fun t => (key g hg hgf t).2 (hd t t.2)⟩
    rw [show f = g ∘ Subtype.val from funext fun t => (hgf t).symm]
    exact hg.contMDiff.comp contMDiff_subtypeVal_Icc
  · rintro ⟨hf, hd⟩
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (P := PUnit) convex_univ (by simp) isClosed_univ zero_lt_one
      ((hf.comp_contMDiffOn (contMDiffOn_projIcc (x := 0) (y := 1))).contDiffOn.comp
        contDiff_snd.contDiffOn fun x hx => hx.2)
    rw [univ_prod_univ, contDiffOn_univ] at hg
    have hgf' : ∀ t : unitInterval, g (PUnit.unit, t) = f t := fun t => by
      rw [hgf _ (mem_univ _) t t.2, comp_apply, comp_apply, projIcc_val]
    have hg' : ContDiff ℝ ∞ fun t => g (PUnit.unit, t) := hg.comp (by fun_prop)
    exact ⟨_, hg', fun t ht => (key _ hg' hgf' ⟨t, ht⟩).1 (hd _), hgf'⟩

/-- The immersed closed curves are those whose curve of period `1` is smooth with velocity. -/
private theorem contDiff_circle_iff {f : Circle → E} :
    (ContDiff ℝ ∞ (fun t => f (Circle.exp (2 * π * t))) ∧
      ∀ t, deriv (fun t => f (Circle.exp (2 * π * t))) t ≠ 0) ↔
      ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f ∧ ∀ u, mfderiv (𝓡 1) 𝓘(ℝ, E) f u ≠ 0 := by
  have hπ : 2 * π ≠ 0 := by positivity
  have hs : ContDiff ℝ ∞ (fun t => f (Circle.exp (2 * π * t))) ↔ ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f := by
    refine ⟨fun h => Manifold.contMDiff_circle_of_contDiff_comp_exp ?_, fun h =>
      (h.comp (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)).contDiff⟩
    simpa only [comp_def, mul_inv_cancel_left₀ hπ] using
      h.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t => (2 * π)⁻¹ * t)
  refine and_congr_right_iff.2 (fun h => ?_) |>.trans (and_congr_left' hs)
  have hf := (hs.1 h).mdifferentiable (by simp)
  have hd : ∀ t, deriv (fun t => f (Circle.exp (2 * π * t))) t ≠ 0 ↔
      mfderiv (𝓡 1) 𝓘(ℝ, E) f (Circle.exp (2 * π * t)) ≠ 0 := fun t => by
    rw [Manifold.mfderiv_circle_ne_zero_iff (hf _),
      deriv_comp_mul_left (2 * π) (fun t => f (Circle.exp t)) t, smul_ne_zero_iff_right hπ]
    rfl
  refine ⟨fun h u => ?_, fun h t => (hd t).2 (h _)⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * π * s := ⟨(2 * π)⁻¹ * t, (mul_inv_cancel_left₀ hπ t).symm⟩
  exact (hd s).1 (h s)

end Curves

/-- A curve has velocity where its image under a differentiable map has. -/
private theorem deriv_ne_zero_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ ∞ F) {c c' : ℝ → E} (hc : ContDiff ℝ ∞ c) (h : ∀ t, F (c t) = c' t)
    {t : ℝ} (ht : deriv c' t ≠ 0) : deriv c t ≠ 0 := fun h0 => ht <| by
  rw [show c' = F ∘ c from funext fun t => (h t).symm, fderiv_comp_deriv t
    (hF.differentiable (by simp) _) (hc.differentiable (by simp) _), h0, map_zero]

/-- A smooth curve stands still near the ends of the unit interval exactly if its velocity vanishes
there. -/
private theorem eventually_eq_ends_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, deriv f t = 0) ↔
      ∀ e : unitInterval, e = 0 ∨ e = 1 → ∀ᶠ t : unitInterval in 𝓝 e, f t = f e := by
  have hd := hf.differentiable (by simp)
  constructor
  · rintro ⟨ε, hε, h⟩ e he
    have hc : ∀ {u v : ℝ}, Icc u v ⊆ Icc 0 ε ∪ Icc (1 - ε) 1 → ∀ x ∈ Icc u v, f x = f u :=
      fun hs => constant_of_has_deriv_right_zero hf.continuous.continuousOn fun x hx => by
        rw [← h x (hs (Ico_subset_Icc_self hx))]
        exact (hd x).hasDerivAt.hasDerivWithinAt
    filter_upwards [Metric.ball_mem_nhds e hε] with t ht
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
    have ht' := t.2
    rcases he with rfl | rfl
    · rw [Icc.coe_zero] at ht ⊢
      exact hc subset_union_left _ ⟨ht'.1, by linarith⟩
    · rw [Icc.coe_one] at ht ⊢
      exact (hc subset_union_right _ ⟨by linarith, ht'.2⟩).trans
        (hc subset_union_right _ ⟨by linarith, le_rfl⟩).symm
  · intro h
    obtain ⟨δ, hδ, h0⟩ := Metric.eventually_nhds_iff.1 (h 0 (.inl rfl))
    obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff.1 (h 1 (.inr rfl))
    have key : ∀ {u v : ℝ} {y : E}, u < v → (∀ x ∈ Icc u v, f x = y) →
        ∀ x ∈ Icc u v, deriv f x = 0 := fun huv hy x hx => by
      rw [← (hd x).derivWithin (uniqueDiffOn_Icc huv x hx), derivWithin_congr hy (hy x hx),
        derivWithin_fun_const]
      rfl
    refine ⟨min 1 (min δ δ') / 2, by positivity, fun t ht => ?_⟩
    have hm : 0 < min 1 (min δ δ') := by positivity
    have hm1 : min 1 (min δ δ') ≤ 1 := min_le_left _ _
    have hm2 : min 1 (min δ δ') ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : min 1 (min δ δ') ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
    rcases ht with ht | ht
    · refine key (y := f (0 : unitInterval)) (by linarith) (fun x hx => ?_) t ht
      refine h0 (y := ⟨x, hx.1, by linarith [hx.2]⟩) ?_
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · refine key (y := f (1 : unitInterval)) (by linarith) (fun x hx => ?_) t ht
      refine h1 (y := ⟨x, by linarith [hx.1], hx.2⟩) ?_
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_lt]
      constructor <;> linarith [hx.1, hx.2]

/-- A smooth curve in space is perpendicular to the horizontal planes near the ends of the unit
interval exactly if it runs on vertical lines there. -/
private theorem vertical_ends_iff {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, (deriv c t).1 = 0 ∧ (deriv c t).2.1 = 0) ↔
      ∀ e : unitInterval, e = 0 ∨ e = 1 →
        ∀ᶠ t : unitInterval in 𝓝 e, (c t).1 = (c e).1 ∧ (c t).2.1 = (c e).2.1 := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hd : ∀ t, deriv (fun t => L (c t)) t = L (deriv c t) := fun t =>
    (L.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt).deriv
  have h := eventually_eq_ends_iff (L.contDiff.comp hc)
  simp only [comp_def, hd] at h
  simpa only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero, Prod.mk.injEq]
    using h

/-- **Even tangles are proper smooth embeddings.**  Let `α` and `β` be maps of `a` intervals and `c`
circles to `ℝ³`.  After a diffeomorphism `(x, y, z) ↦ (φ x, r y, z)` that fixes the points over the
positive integers they are the components of an even tangle in a box exactly if they are a proper
smooth embedding into `ℝ² × [0, 1]` which maps the ends of the intervals bijectively to
`{1, …, 2 n} × {0} × {0}` and `{1, …, 2 m} × {0} × {1}`, and in which the intervals are
perpendicular to the boundary near their ends. -/
theorem exists_isEvenTangle_iff {a c m n : ℕ} {α : Fin a → unitInterval → ℝ × ℝ × ℝ}
    {β : Fin c → Circle → ℝ × ℝ × ℝ} :
    (∃ (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (r : ℝ) (T : TangleB a c),
      StrictMono φ ∧ (∀ k : ℕ, 1 ≤ k → φ k = k) ∧ 0 < r ∧ T.IsEvenTangle m n ∧
      (∀ i (t : unitInterval), T.arc i t = (φ (α i t).1, r * (α i t).2.1, (α i t).2.2)) ∧
      ∀ j t, T.circle j t = (φ (β j (Circle.exp (2 * π * t))).1,
        r * (β j (Circle.exp (2 * π * t))).2.1, (β j (Circle.exp (2 * π * t))).2.2)) ↔
    (∀ i, ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (α i) ∧
      ∀ t, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (α i) t ≠ 0) ∧
    (∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (β j) ∧
      ∀ u, mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (β j) u ≠ 0) ∧
    Injective (Sum.elim (fun p : Fin a × unitInterval => α p.1 p.2)
      fun p : Fin c × Circle => β p.1 p.2) ∧
    (∀ i t, t ≠ 0 → t ≠ 1 → (α i t).2.2 ∈ Ioo (0 : ℝ) 1) ∧ (∀ j u, (β j u).2.2 ∈ Ioo (0 : ℝ) 1) ∧
    BijOn (fun p : Fin a × unitInterval => α p.1 p.2) {p | p.2 = 0 ∨ p.2 = 1}
      ((fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m)) ∧
    ∀ i (e : unitInterval), e = 0 ∨ e = 1 →
      ∀ᶠ t in 𝓝 e, (α i t).1 = (α i e).1 ∧ (α i t).2.1 = (α i e).2.1 := by
  -- the diffeomorphism and its inverse are smooth and fix the end points
  let S (φ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (φ p.1, r * p.2.1, p.2.2)
  have hS : ∀ {φ : ℝ → ℝ} (r : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ (S φ r) := fun r h =>
    (h.comp contDiff_fst).prodMk ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hl : ∀ (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {r : ℝ}, 0 < r → ∀ p, S φ.symm r⁻¹ (S φ r p) = p :=
    fun φ r hr p => by simp only [S, φ.symm_apply_apply, inv_mul_cancel_left₀ hr.ne']
  have hr' : ∀ (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {r : ℝ}, 0 < r → ∀ p, S φ r (S φ.symm r⁻¹ p) = p :=
    fun φ r hr p => by simp only [S, φ.apply_symm_apply, mul_inv_cancel_left₀ hr.ne']
  let Z : Set (ℝ × ℝ × ℝ) := (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∪
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m)
  have hZ : ∀ {φ : ℝ → ℝ} (r : ℝ), (∀ k : ℕ, 1 ≤ k → φ k = k) → ∀ p ∈ Z, S φ r p = p := by
    rintro φ r h p (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> simp only [S, h k hk.1, mul_zero]
  constructor
  · rintro ⟨φ, r, T, hφ, hφk, hr, ⟨hh, hends, hvert⟩, hα, hβ⟩
    have hα' : ∀ i (t : unitInterval), S φ.symm r⁻¹ (T.arc i t) = α i t := fun i t => by
      rw [hα]; exact hl φ hr _
    have hβ' : ∀ j t, S φ.symm r⁻¹ (T.circle j t) = β j (Circle.exp (2 * π * t)) := fun j t => by
      rw [hβ]; exact hl φ hr _
    have hs := hS r φ.contMDiff.contDiff
    have hs' := hS r⁻¹ φ.symm.contMDiff.contDiff
    have hinj : ∀ {i i' : Fin a} {t t' : unitInterval}, α i t = α i' t' → i = i' ∧ t = t' := by
      intro i i' t t' h
      obtain ⟨h1, h2⟩ := T.arc_injective i i' t t.2 t' t'.2 (by rw [hα, hα, h])
      exact ⟨h1, Subtype.ext h2⟩
    have hcirc : ∀ u : Circle, ∃ t ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * t) = u := by
      intro u
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      refine ⟨Int.fract (s / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        Circle.exp_eq_exp.2 ⟨-⌊s / (2 * π)⌋, ?_⟩⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    have hZ' : ∀ p ∈ Z, S φ.symm r⁻¹ p = p := hZ _ fun k hk => by
      conv_lhs => rw [← hφk k hk]
      exact φ.symm_apply_apply _
    have hend : ∀ i (e : unitInterval), e = 0 ∨ e = 1 → α i e ∈ Z ∧ α i e = T.arc i e := by
      intro i e he
      have h1 : T.arc i e ∈ Z := by
        rcases he with rfl | rfl
        · exact hends.subset ⟨(i, false), rfl⟩
        · exact hends.subset ⟨(i, true), rfl⟩
      rw [← hα', hZ' _ h1]
      exact ⟨h1, rfl⟩
    refine ⟨fun i => exists_curve_iff.1 ⟨fun t => S φ.symm r⁻¹ (T.arc i t),
      hs'.comp (T.arc_contDiff i), fun t ht => ?_, hα' i⟩, fun j => contDiff_circle_iff.1 ?_, ?_,
      fun i t h0 h1 => ?_, fun j u => ?_, ⟨?_, ?_, ?_⟩, fun i e he => ?_⟩
    · exact deriv_ne_zero_of_comp hs (hs'.comp (T.arc_contDiff i)) (fun t => hr' φ hr _)
        (T.arc_deriv_ne_zero i t ht)
    · simp only [← hβ']
      exact ⟨hs'.comp (T.circle_contDiff j), fun t => deriv_ne_zero_of_comp hs
        (hs'.comp (T.circle_contDiff j)) (fun t => hr' φ hr _) (T.circle_deriv_ne_zero j t)⟩
    · rintro (⟨i, t⟩ | ⟨i, u⟩) (⟨i', t'⟩ | ⟨i', u'⟩) h
      · obtain ⟨rfl, rfl⟩ := hinj h
        rfl
      · obtain ⟨s, -, rfl⟩ := hcirc u'
        exact absurd (by rw [hα, hβ]; exact congrArg (S φ r) h) (T.arc_ne_circle i i' t t.2 s)
      · obtain ⟨s, -, rfl⟩ := hcirc u
        exact absurd (by rw [hα, hβ]; exact congrArg (S φ r) h.symm)
          (T.arc_ne_circle i' i t' t'.2 s)
      · obtain ⟨s, hs, rfl⟩ := hcirc u
        obtain ⟨s', hs', rfl⟩ := hcirc u'
        obtain ⟨rfl, rfl⟩ := T.circle_injective i i' s hs s' hs'
          (by rw [hβ, hβ]; exact congrArg (S φ r) h)
        rfl
    · have h := T.arc_mem_openBox i t ⟨unitInterval.pos_iff_ne_zero.2 h0,
        unitInterval.lt_one_iff_ne_one.2 h1⟩
      rw [hα] at h
      exact ⟨h.2.2.2.2.1, hh ▸ h.2.2.2.2.2⟩
    · obtain ⟨s, -, rfl⟩ := hcirc u
      have h := T.circle_mem_openBox j s
      rw [hβ] at h
      exact ⟨h.2.2.2.2.1, hh ▸ h.2.2.2.2.2⟩
    · exact fun p hp => (hend p.1 p.2 hp).1
    · exact fun p _ q _ h => Prod.ext (hinj h).1 (hinj h).2
    · intro q hq
      obtain ⟨⟨i, b⟩, rfl⟩ := hends.symm ▸ hq
      cases b
      · exact ⟨(i, 0), .inl rfl, (hend i 0 (.inl rfl)).2⟩
      · exact ⟨(i, 1), .inr rfl, (hend i 1 (.inr rfl)).2⟩
    · filter_upwards [(vertical_ends_iff (T.arc_contDiff i)).1 (hvert i) e he] with t ht
      rw [hα, hα] at ht
      exact ⟨φ.injective ht.1, mul_left_cancel₀ hr.ne' ht.2⟩
  · rintro ⟨hα, hβ, hinj, hαz, hβz, hends, hvert⟩
    choose g hg hgd hgα using fun i => exists_curve_iff.2 (hα i)
    have hb := fun j => contDiff_circle_iff.2 (hβ j)
    -- the tangle is bounded, so it can be moved into the box
    obtain ⟨R, hR, hαR, hβR⟩ : ∃ R > 0, (∀ i t, ‖α i t‖ ≤ R) ∧ ∀ j u, ‖β j u‖ ≤ R := by
      have h1 : IsCompact ((⋃ i, range (α i)) ∪ ⋃ j, range (β j)) :=
        (isCompact_iUnion fun i => isCompact_range (hα i).1.continuous).union
          (isCompact_iUnion fun j => isCompact_range (hβ j).1.continuous)
      obtain ⟨R, hR, h⟩ := h1.isBounded.exists_pos_norm_le
      exact ⟨R, hR, fun i t => h _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)),
        fun j u => h _ (.inr (mem_iUnion.2 ⟨j, u, rfl⟩))⟩
    obtain ⟨φ, hφ, hφ1, hφ0⟩ := exists_squeeze R
    have hφk : ∀ k : ℕ, 1 ≤ k → φ k = k := fun k hk => hφ1 k (by exact_mod_cast hk)
    have hr : 0 < (R + 1)⁻¹ := by positivity
    have hbox : ∀ p : ℝ × ℝ × ℝ, ‖p‖ ≤ R → 0 < (S φ (R + 1)⁻¹ p).1 ∧
        (S φ (R + 1)⁻¹ p).1 < φ R + 1 ∧ |(S φ (R + 1)⁻¹ p).2.1| < 1 := by
      intro p hp
      have h1 := abs_le.1 ((norm_fst_le p).trans hp)
      have h2 := ((norm_fst_le p.2).trans (norm_snd_le p)).trans hp
      refine ⟨hφ0 _ h1.1, (hφ.monotone h1.2).trans_lt (lt_add_one _), ?_⟩
      rw [abs_mul, abs_of_pos hr, inv_mul_lt_one₀ (by positivity)]
      exact h2.trans_lt (lt_add_one _)
    have hs := hS (R + 1)⁻¹ φ.contMDiff.contDiff
    have hs' := hS (R + 1)⁻¹⁻¹ φ.symm.contMDiff.contDiff
    have hSi : Injective (S φ (R + 1)⁻¹) := LeftInverse.injective (hl φ hr)
    have hgt : ∀ i {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), g i t = α i ⟨t, ht⟩ := fun i t ht =>
      hgα i ⟨t, ht⟩
    have hZα : ∀ i (e : unitInterval), e = 0 ∨ e = 1 →
        α i e ∈ Z ∧ S φ (R + 1)⁻¹ (g i e) = α i e := fun i e he => by
      have h1 : α i e ∈ Z := hends.mapsTo (x := (i, e)) he
      exact ⟨h1, by rw [hgα, hZ _ hφk _ h1]⟩
    have hline : ∀ i (e : unitInterval), e = 0 ∨ e = 1 →
        S φ (R + 1)⁻¹ (g i e) ∈ endLines (φ R + 1) 1 := by
      intro i e he
      obtain ⟨h1, h2⟩ := hZα i e he
      have h3 := hbox _ (hαR i e)
      rw [← hgα, h2] at h3
      rw [h2]
      refine ⟨h3.1, h3.2.1, ?_⟩
      rcases h1 with ⟨k, -, h⟩ | ⟨k, -, h⟩
      · exact ⟨h ▸ rfl, .inl (h ▸ rfl)⟩
      · exact ⟨h ▸ rfl, .inr (h ▸ rfl)⟩
    let T : TangleB a c :=
      { width := φ R + 1
        height := 1
        width_pos := add_pos (hφ0 R (by linarith)) one_pos
        height_pos := one_pos
        arc i t := S φ (R + 1)⁻¹ (g i t)
        circle j t := S φ (R + 1)⁻¹ (β j (Circle.exp (2 * π * t)))
        arc_contDiff i := hs.comp (hg i)
        circle_contDiff j := hs.comp (hb j).1
        circle_periodic j t := by
          simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
        arc_deriv_ne_zero i t ht := deriv_ne_zero_of_comp hs' (hs.comp (hg i))
          (fun t => hl φ hr _) (hgd i t ht)
        circle_deriv_ne_zero j t := deriv_ne_zero_of_comp hs' (hs.comp (hb j).1)
          (fun t => hl φ hr _) ((hb j).2 t)
        arc_injective i i' t ht t' ht' h := by
          have h1 := hSi h
          rw [hgt i ht, hgt i' ht'] at h1
          have h2 := Sum.inl_injective
            (hinj (a₁ := .inl (i, ⟨t, ht⟩)) (a₂ := .inl (i', ⟨t', ht'⟩)) h1)
          exact ⟨congrArg Prod.fst h2, congrArg (fun p => (p.2 : ℝ)) h2⟩
        circle_injective j j' t ht t' ht' h := by
          have h1 := Sum.inr_injective (hinj (a₁ := .inr (j, Circle.exp (2 * π * t)))
            (a₂ := .inr (j', Circle.exp (2 * π * t'))) (hSi h))
          obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1)
          have h2 : t = t' + k := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
          have h3 : k = 0 := by
            have h4 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
            have h5 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
            have h6 : k < 1 := by exact_mod_cast h4
            have h7 : -1 < k := by exact_mod_cast h5
            omega
          exact ⟨congrArg Prod.fst h1, by rw [h2, h3, Int.cast_zero, add_zero]⟩
        arc_ne_circle i j t ht t' h := by
          have h1 := hSi h
          rw [hgt i ht] at h1
          exact Sum.inl_ne_inr (hinj (a₁ := .inl (i, ⟨t, ht⟩)) (a₂ := .inr (j, _)) h1)
        arc_mem_openBox i t ht := by
          have ht' := Ioo_subset_Icc_self ht
          have h1 := hbox _ (hαR i ⟨t, ht'⟩)
          have h2 := hαz i ⟨t, ht'⟩ (fun h => ht.1.ne' (congrArg Subtype.val h))
            fun h => ht.2.ne (congrArg Subtype.val h)
          rw [hgt i ht']
          exact ⟨h1.1, h1.2.1, (abs_lt.1 h1.2.2).1, (abs_lt.1 h1.2.2).2, h2⟩
        circle_mem_openBox j t := by
          have h1 := hbox _ (hβR j (Circle.exp (2 * π * t)))
          exact ⟨h1.1, h1.2.1, (abs_lt.1 h1.2.2).1, (abs_lt.1 h1.2.2).2, hβz j _⟩
        arc_zero_mem i := hline i 0 (.inl rfl)
        arc_one_mem i := hline i 1 (.inr rfl) }
    refine ⟨φ, (R + 1)⁻¹, T, hφ, hφk, hr, ⟨rfl, ?_, fun i => ?_⟩, fun i t => ?_, fun j t => rfl⟩
    · refine Subset.antisymm ?_ fun q hq => ?_
      · rintro _ ⟨⟨i, b⟩, rfl⟩
        cases b
        · exact mem_of_eq_of_mem (hZα i 0 (.inl rfl)).2 (hZα i 0 (.inl rfl)).1
        · exact mem_of_eq_of_mem (hZα i 1 (.inr rfl)).2 (hZα i 1 (.inr rfl)).1
      · obtain ⟨⟨i, e⟩, he, rfl⟩ := hends.surjOn hq
        rcases he with rfl | rfl
        · exact ⟨(i, false), (hZα i 0 (.inl rfl)).2⟩
        · exact ⟨(i, true), (hZα i 1 (.inr rfl)).2⟩
    · refine (vertical_ends_iff (hs.comp (hg i))).2 fun e he => ?_
      filter_upwards [hvert i e he] with t ht
      simp only [comp_apply, hgα, S, ht.1, ht.2, and_self]
    · exact congrArg (S φ (R + 1)⁻¹) (hgα i t)

end TangleB
