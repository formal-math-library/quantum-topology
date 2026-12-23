/-
Smooth atlases in which a finite graph of a surface is straight.
-/
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Port.Manifold.Surface.Smoothable
import Canon.Lemmas.Surface.ArcPlane

/-!
# Atlases adapted to a graph

Let a closed set of a surface consist of finitely many vertices, each with a chart in which the
set is the real axis or the two axes, and of edges between them.  Then there is a smooth family of
charts covering the surface which near each vertex is the given chart and in which the set is
near each other point an axis.  An edge becomes the real segment of an embedded plane, and near
its two ends this plane is corrected by homeomorphisms that preserve the real line so as to agree
with the charts of the vertices up to affine maps.

## Main results

* `Surface.exists_nhds_inter_subset`: small neighbourhoods of finitely many compact sets.
* `Surface.exists_smoothFamily_straight`: the adapted family of charts.
-/

open Set Metric Topology Filter Function
open scoped ComplexConjugate

namespace Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Finitely many compact sets have open neighbourhoods meeting only near their common points. -/
theorem exists_nhds_inter_subset {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsCompact (A i)) {N : ι → ι → Set X} (hN : ∀ i k, IsOpen (N i k))
    (hAN : ∀ i k, i ≠ k → A i ∩ A k ⊆ N i k) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ A i ⊆ U i) ∧ ∀ i k, i ≠ k → U i ∩ U k ⊆ N i k := by
  have h : ∀ i k, ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ A i ⊆ P ∧ A k ⊆ Q ∧
      (i ≠ k → P ∩ Q ⊆ N i k) := fun i k => by
    by_cases hik : i = k
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hik h⟩
    obtain ⟨P, Q, hP, hQ, hAP, hAQ, hPQ⟩ := SeparatedNhds.of_isCompact_isCompact
      ((hA i).diff (hN i k)) (hA k)
      (disjoint_left.2 fun x hx hxk => hx.2 (hAN i k hik ⟨hx.1, hxk⟩))
    refine ⟨P ∪ N i k, Q, hP.union (hN i k), hQ, ?_, hAQ, ?_⟩
    · exact fun x hx => (em (x ∈ N i k)).elim Or.inr fun h => Or.inl (hAP ⟨hx, h⟩)
    · rintro - x ⟨hx | hx, hxQ⟩
      exacts [absurd hxQ (disjoint_left.1 hPQ hx), hx]
  choose P Q hP hQ hAP hAQ hPQ using h
  refine ⟨fun i => ⋂ k, P i k ∩ Q k i,
    fun i => ⟨isOpen_iInter_of_finite fun k => (hP i k).inter (hQ k i),
      subset_iInter fun k => subset_inter (hAP i k) (hAQ k i)⟩, fun i k hik x hx => ?_⟩
  exact hPQ i k hik ⟨(mem_iInter.1 hx.1 k).1, (mem_iInter.1 hx.2 i).2⟩

/-- Affine maps of the plane are regular. -/
theorem isRegularAt_affine (L : ℂ ≃L[ℝ] ℂ) (p b : ℂ) (z : ℂ) :
    Port.IsRegularAt (fun u => L (u - p) + b) z := by
  refine .of_hasFDerivAt (A := (L : ℂ →L[ℝ] ℂ)) (((L : ℂ →L[ℝ] ℂ).contDiff.comp
    (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt ?_ L.bijective
  simpa using ((L : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)).add_const b

/-- A germ preserving the real line becomes direction and side preserving after a linear map. -/
private theorem exists_normalise {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : ContinuousOn G (closedBall 0 r)) (hi : InjOn G (closedBall 0 r)) (h0 : G 0 = 0)
    (hline : ∀ z ∈ closedBall (0 : ℂ) r, (G z).im = 0 ↔ z.im = 0) :
    ∃ κ : ℂ ≃L[ℝ] ℂ, (∀ z, ‖κ z‖ = ‖z‖) ∧
      (∀ z, (κ z).im = 0 ↔ z.im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (G (κ z)).im) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (G (κ z)).im < 0) ∧
      (G (κ ((-r : ℝ) : ℂ))).re < (G (κ ((r : ℝ) : ℂ))).re := by
  have him : ContinuousOn (fun z => (G z).im) (closedBall 0 r) :=
    Complex.continuous_im.comp_continuousOn hG
  have side : ∀ S : Set ℂ, Convex ℝ S → (∀ z ∈ S, z ∈ closedBall (0 : ℂ) r ∧ z.im ≠ 0) →
      (∀ z ∈ S, 0 < (G z).im) ∨ ∀ z ∈ S, (G z).im < 0 := by
    intro S hS hsub
    by_contra! hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨c, hc, hc'⟩ :=
      hS.isPreconnected.intermediate_value ha hb (him.mono fun z hz => (hsub z hz).1) ⟨ha', hb'⟩
    exact (hsub c hc).2 ((hline c (hsub c hc).1).1 hc')
  have hP := side (closedBall 0 r ∩ {z | 0 < z.im})
    ((convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)) fun z hz => ⟨hz.1, (ne_of_lt hz.2).symm⟩
  have hM := side (closedBall 0 r ∩ {z | z.im < 0})
    ((convex_closedBall _ _).inter (convex_halfSpace_im_lt 0)) fun z hz => ⟨hz.1, ne_of_lt hz.2⟩
  -- the image is a neighbourhood of the origin, so the two sides differ
  have hop : IsOpen (G '' ball 0 r) := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
    (hG.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hop 0 ⟨0, mem_ball_self hr, h0⟩
  have both : ∀ s : ℝ, |s| = 1 → ∃ z ∈ closedBall (0 : ℂ) r, z.im ≠ 0 ∧ 0 < s * (G z).im := by
    intro s hs
    obtain ⟨z, hz, hze⟩ := hεs (show ((s * (ε / 2) : ℝ) : ℂ) * Complex.I ∈ ball 0 ε by
      simp [hs, abs_of_pos hε, hε])
    have hv : (G z).im = s * (ε / 2) := by rw [hze]; simp
    have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    refine ⟨z, ball_subset_closedBall hz, fun h => ?_, by rw [hv, ← mul_assoc, hs2]; linarith⟩
    rw [(hline z (ball_subset_closedBall hz)).2 h] at hv
    rcases mul_eq_zero.1 hv.symm with h' | h'
    · simp [h'] at hs2
    · linarith
  obtain ⟨p, hp, hp0, hp'⟩ := both 1 abs_one
  obtain ⟨q, hq, hq0, hq'⟩ := both (-1) (by simp)
  have hmem : ∀ s : ℝ, |s| = r → (s : ℂ) ∈ closedBall (0 : ℂ) r := fun s hs => by simp [hs]
  have hne : (G ((-r : ℝ) : ℂ)).re ≠ (G ((r : ℝ) : ℂ)).re := fun h => by
    have := hi (hmem _ (by simp [abs_of_pos hr])) (hmem _ (abs_of_pos hr)) (Complex.ext h (by
      rw [(hline _ (hmem _ (by simp [abs_of_pos hr]))).2 (by simp),
        (hline _ (hmem _ (abs_of_pos hr))).2 (by simp)]))
    rw [Complex.ofReal_inj] at this
    linarith
  -- choose the linear map from the sides and the direction
  have key : (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (G z).im) ∧
        (∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (G z).im < 0) ∨
      (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → (G z).im < 0) ∧
        (∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → 0 < (G z).im) := by
    rcases hP with hP | hP <;> rcases hM with hM | hM
    · rcases lt_or_gt_of_ne hq0 with h | h
      · linarith [hM q ⟨hq, h⟩]
      · linarith [hP q ⟨hq, h⟩]
    · exact Or.inl ⟨fun z hz h => hP z ⟨hz, h⟩, fun z hz h => hM z ⟨hz, h⟩⟩
    · exact Or.inr ⟨fun z hz h => hP z ⟨hz, h⟩, fun z hz h => hM z ⟨hz, h⟩⟩
    · rcases lt_or_gt_of_ne hp0 with h | h
      · linarith [hM p ⟨hp, h⟩]
      · linarith [hP p ⟨hp, h⟩]
  rcases key with ⟨hu, hd⟩ | ⟨hu, hd⟩ <;> rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨.refl ℝ ℂ, fun z => rfl, fun z => Iff.rfl, hu, hd, h⟩
  · refine ⟨Complex.conjCLE.trans (.neg ℝ), fun z => by simp, fun z => by simp,
      fun z hz hz' => ?_, fun z hz hz' => ?_, by simpa using h⟩
    · exact hu _ (by simpa using hz) (by simpa using hz')
    · exact hd _ (by simpa using hz) (by simpa using hz')
  · refine ⟨Complex.conjCLE, fun z => by simp, fun z => by simp,
      fun z hz hz' => ?_, fun z hz hz' => ?_, by simpa using h⟩
    · exact hd _ (by simpa using hz) (by simpa using hz')
    · exact hu _ (by simpa using hz) (by simpa using hz')
  · refine ⟨.neg ℝ, fun z => by simp, fun z => by simp,
      fun z hz hz' => ?_, fun z hz hz' => ?_, by simpa using h⟩
    · exact hd _ (by simpa using hz) (by simpa using hz')
    · exact hu _ (by simpa using hz) (by simpa using hz')

variable {K : Set X}

omit [T2Space X] in
/-- An embedded plane in which the set is the real line is corrected near a real point so as to
agree there with a chart in which the set is an axis, up to an affine map. -/
private theorem exists_correction {f : ℂ → X} (hf : IsOpenEmbedding f) {O : Set ℂ} (hO : IsOpen O)
    (hfK : ∀ z ∈ O, f z ∈ K ↔ z.im = 0) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ O)
    (e : OpenPartialHomeomorph X ℂ) (hxe : f x₀ ∈ e.source) (hne : e (f x₀) ≠ 0) {cross : Prop}
    (heK : ∀ z ∈ e.target, e.symm z ∈ K ↔ z.im = 0 ∨ cross ∧ z.re = 0) {R : ℝ} (hR : 0 < R) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (L : ℂ ≃L[ℝ] ℂ) (b : ℂ), Φ 0 = 0 ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      (∀ z, (Φ z).im = 0 ↔ z.im = 0) ∧
      ∀ᶠ z in 𝓝 0, f (x₀ + Φ z) ∈ e.source ∧ e (f (x₀ + Φ z)) = L z + b := by
  set w₀ := e (f x₀) with hw₀
  set a := ‖w₀‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hne
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  set u : ℂ := w₀ / a with hudef
  have hu : u ≠ 0 := div_ne_zero hne hac
  set q : ℂ → ℂ := fun z => u * (z + a) with hq
  have hq0 : q 0 = w₀ := by rw [hq]; simp only [zero_add, hudef, div_mul_cancel₀ _ hac]
  have hqc : Continuous q := by fun_prop
  have hqt : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ e.target :=
    hqc.continuousAt.eventually (e.open_target.mem_nhds (hq0 ▸ e.map_source hxe))
  -- near the crossed point the set is one axis
  have haxis : (w₀.im = 0 ∨ cross ∧ w₀.re = 0) := by
    refine (heK w₀ (e.map_source hxe)).1 ?_
    rw [hw₀, e.left_inv hxe]
    exact (hfK _ hx₀).2 (Complex.ofReal_im x₀)
  have hqK : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ e.target ∧ (e.symm (q z) ∈ K ↔ z.im = 0) := by
    have hre : ∀ᶠ z in 𝓝 (0 : ℂ), (z + (a : ℂ)).re ≠ 0 :=
      ((by fun_prop : Continuous fun z : ℂ => (z + (a : ℂ)).re).continuousAt.eventually_ne (by
        simpa using ha0.ne'))
    filter_upwards [hqt, hre] with z hz hz'
    refine ⟨hz, ?_⟩
    rw [heK _ hz]
    have hu' : u.re = w₀.re / a ∧ u.im = w₀.im / a := by
      rw [hudef, Complex.div_ofReal_re, Complex.div_ofReal_im]
      exact ⟨rfl, rfl⟩
    have hre' : (q z).re = u.re * (z + (a : ℂ)).re - u.im * z.im := by simp [hq]
    have him' : (q z).im = u.re * z.im + u.im * (z + (a : ℂ)).re := by simp [hq]
    simp only [Complex.add_re, Complex.ofReal_re] at hz' hre' him'
    rcases haxis with h | ⟨hc, h⟩
    · have hi : u.im = 0 := by rw [hu'.2, h, zero_div]
      have hr : u.re ≠ 0 := fun hr => hu (Complex.ext hr hi)
      rw [hre', him', hi]
      simp [hr, hz']
    · have hr : u.re = 0 := by rw [hu'.1, h, zero_div]
      have hi : u.im ≠ 0 := fun hi => hu (Complex.ext hr hi)
      rw [hre', him', hr]
      simp [hi, hz', hc]
  set p := hf.toOpenPartialHomeomorph f with hp
  have hpt : p.target = range f := by simp [hp]
  have hpr : ∀ x ∈ range f, f (p.symm x) = x := fun x hx => p.right_inv (hpt.symm ▸ hx)
  set G : ℂ → ℂ := fun z => p.symm (e.symm (q z)) - x₀ with hGdef
  have hG0 : G 0 = 0 := by
    rw [hGdef]
    simp only [hq0, hw₀, e.left_inv hxe]
    have : p.symm (f x₀) = x₀ := p.left_inv (by simp [hp])
    rw [this, sub_self]
  have hes : ContinuousAt (fun z => e.symm (q z)) 0 :=
    (e.continuousAt_symm (hq0 ▸ e.map_source hxe)).comp hqc.continuousAt
  have hrange : ∀ᶠ z in 𝓝 (0 : ℂ), e.symm (q z) ∈ range f := hes.eventually (by
    simp only [hq0, hw₀, e.left_inv hxe]; exact hf.isOpen_range.mem_nhds (mem_range_self _))
  have hO' : ∀ᶠ z in 𝓝 (0 : ℂ), p.symm (e.symm (q z)) ∈ O := by
    refine (ContinuousAt.comp (g := p.symm) (p.continuousAt_symm ?_) hes).eventually ?_
    · rw [hpt, hq0, hw₀, e.left_inv hxe]; exact mem_range_self _
    · have : p.symm (e.symm (q 0)) = x₀ := by
        rw [hq0, hw₀, e.left_inv hxe]; exact p.left_inv (by simp [hp])
      rw [comp_apply, this]; exact hO.mem_nhds hx₀
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hqK.and (hrange.and hO'))
  have hGc : ContinuousOn G (ball 0 r₁) := fun z hz => by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hball z hz
    exact (ContinuousAt.comp (g := p.symm) (p.continuousAt_symm (hpt.symm ▸ h2))
      ((e.continuousAt_symm h1).comp hqc.continuousAt)).continuousWithinAt.sub
        continuousWithinAt_const
  have hGi : InjOn G (ball 0 r₁) := fun z hz z' hz' h => by
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hball z hz
    obtain ⟨⟨h1', -⟩, h2', -⟩ := hball z' hz'
    have h' : p.symm (e.symm (q z)) = p.symm (e.symm (q z')) := sub_left_injective h
    have := e.symm.injOn h1 h1' (by rw [← hpr _ h2, ← hpr _ h2', h'])
    exact add_right_cancel (mul_left_cancel₀ hu this)
  have hGline : ∀ z ∈ ball (0 : ℂ) r₁, (G z).im = 0 ↔ z.im = 0 := fun z hz => by
    obtain ⟨⟨-, h1⟩, h2, h3⟩ := hball z hz
    rw [← h1, hGdef, Complex.sub_im, Complex.ofReal_im, sub_zero, ← hfK _ h3, hpr _ h2]
  obtain ⟨r₂, hr₂, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
    ((hGc.continuousAt (ball_mem_nhds 0 hr₁)).eventually (p := fun w => w ∈ ball (0 : ℂ) R)
      (isOpen_ball.mem_nhds (by rw [hG0]; exact mem_ball_self hR)))
  set r := min (min r₁ r₂) R / 2 with hrdef
  have hr : 0 < r := by have := lt_min (lt_min hr₁ hr₂) hR; positivity
  have hr12 : r < r₁ ∧ r < r₂ ∧ r < R := by
    have h1 := min_le_left (min r₁ r₂) R
    have h2 := min_le_right (min r₁ r₂) R
    exact ⟨by linarith [min_le_left r₁ r₂], by linarith [min_le_right r₁ r₂], by linarith⟩
  have hcb : closedBall (0 : ℂ) r ⊆ ball 0 r₁ := closedBall_subset_ball hr12.1
  obtain ⟨κ, hκn, hκi, hκu, hκd, hκdir⟩ := exists_normalise hr (hGc.mono hcb) (hGi.mono hcb) hG0
    fun z hz => hGline z (hcb hz)
  have hκb : MapsTo κ (closedBall (0 : ℂ) r) (closedBall 0 r) := fun z hz => by
    rw [mem_closedBall_zero_iff, hκn]; exact mem_closedBall_zero_iff.1 hz
  obtain ⟨Φ, hΦG, hΦR, hΦline⟩ := Jordan.exists_homeomorph_extend_lineGerm hr hr12.2.2
    (G := G ∘ κ) ((hGc.mono hcb).comp κ.continuous.continuousOn hκb)
    ((hGi.mono hcb).comp κ.injective.injOn hκb) hκu hκd
    (fun z hz h => (hGline _ (hcb (hκb hz))).2 ((hκi z).2 h))
    (fun z hz => hsmall _ (closedBall_subset_ball hr12.2.1 (hκb hz))) hκdir
  refine ⟨Φ, κ.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 u hu)), w₀, ?_, hΦR, hΦline, ?_⟩
  · rw [hΦG (mem_closedBall_self hr.le), comp_apply, map_zero, hG0]
  · filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hball _ (hcb (hκb hz))
    have he : f (x₀ + Φ z) = e.symm (q (κ z)) := by
      rw [hΦG hz, comp_apply, hGdef, add_sub_cancel, hpr _ h2]
    rw [he]
    refine ⟨e.map_target h1, ?_⟩
    rw [e.right_inv h1]
    show u * (κ z + a) = u • κ z + w₀
    rw [smul_eq_mul, mul_add, hudef, div_mul_cancel₀ _ hac]

/-- The plane of an edge, agreeing near two points of it with the charts of the ends up to affine
maps. -/
private theorem exists_edgePlane (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
    {γ : ℝ → X} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hγK : MapsTo γ (Icc 0 1) K) (hopen : IsClosed (K \ γ '' Ioo 0 1)) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (e₀ e₁ : OpenPartialHomeomorph X ℂ) (h₀ : γ α ∈ e₀.source)
    (hn₀ : e₀ (γ α) ≠ 0) (h₁ : γ β ∈ e₁.source) (hn₁ : e₁ (γ β) ≠ 0) {s₀ s₁ : Prop}
    (hK₀ : ∀ z ∈ e₀.target, e₀.symm z ∈ K ↔ z.im = 0 ∨ s₀ ∧ z.re = 0)
    (hK₁ : ∀ z ∈ e₁.target, e₁.symm z ∈ K ↔ z.im = 0 ∨ s₁ ∧ z.re = 0) :
    ∃ (h : ℂ → X) (O : Set ℂ) (x y : ℝ) (L₀ L₁ : ℂ ≃L[ℝ] ℂ) (b₀ b₁ : ℂ),
      IsOpenEmbedding h ∧ IsOpen O ∧ Complex.ofReal '' Icc x y ⊆ O ∧
      h '' (Complex.ofReal '' Icc x y) = γ '' Icc α β ∧
      (∀ z ∈ O, h z ∈ K ↔ z.im = 0) ∧ (h x = γ α ∧ h y = γ β) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), h z ∈ e₀.source ∧ e₀ (h z) = L₀ (z - x) + b₀) ∧
      ∀ᶠ z in 𝓝 (y : ℂ), h z ∈ e₁.source ∧ e₁ (h z) = L₁ (z - y) + b₁ := by
  set α' := α / 2 with hα'
  set β' := (1 + β) / 2 with hβ'
  have hαβ' : α' < β' := div_lt_div_of_pos_right (lt_add_of_nonneg_of_lt zero_le_one hαβ)
      zero_lt_two
  have hsub : MapsTo (fun t => α' + (β' - α') * t) (Icc 0 1) (Icc α' β') := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hin : Icc α' β' ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo (by linarith) (by linarith)
  have hin' : Icc α' β' ⊆ Icc (0 : ℝ) 1 := hin.trans Ioo_subset_Icc_self
  have hW : IsOpen (K \ γ '' Ioo 0 1)ᶜ := hopen.isOpen_compl
  obtain ⟨f, hf, hfW, hf0, hf1, hseg⟩ := exists_segmentChart hX
    (γ := fun t => γ (α' + (β' - α') * t)) (hc.comp (by fun_prop) fun t ht => hin' (hsub ht))
    (fun a ha b hb h => mul_left_cancel₀ (sub_pos.2 hαβ').ne'
      (add_left_cancel (hi (hin' (hsub ha)) (hin' (hsub hb)) h)))
    hW fun t ht h => h.2 (mem_image_of_mem γ (hin (hsub ht)))
  -- the parameter of a point of the segment
  set τ : ℝ → ℝ := fun s => invFunOn γ (Icc 0 1) (f (s : ℂ)) with hτdef
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc α' β' ∧ γ (τ s) = f (s : ℂ) := fun s hs => by
    obtain ⟨t, ht, hts⟩ : f (s : ℂ) ∈ (fun t => γ (α' + (β' - α') * t)) '' Icc 0 1 :=
      hseg ▸ mem_image_of_mem f (mem_image_of_mem _ hs)
    have he : τ s = α' + (β' - α') * t := by
      rw [hτdef]
      simp only [← hts]
      exact hi.leftInvOn_invFunOn (hin' (hsub ht))
    exact ⟨he ▸ hsub ht, he ▸ hts⟩
  have hτc : ContinuousOn τ (Icc 0 1) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hc hi).comp
      ((hf.continuous.comp Complex.continuous_ofReal).continuousOn)
      fun s hs => ⟨τ s, hin' (hτ s hs).1, (hτ s hs).2⟩
  have hτi : InjOn τ (Icc 0 1) := fun a ha b hb h =>
    Complex.ofReal_injective (hf.injective (by rw [← (hτ a ha).2, ← (hτ b hb).2, h]))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  have hτ0 : τ 0 = α' := hi (hin' (hτ 0 h01.1).1) (hin' (left_mem_Icc.2 hαβ'.le))
    (by rw [(hτ 0 h01.1).2, Complex.ofReal_zero, hf0]; simp)
  have hτ1 : τ 1 = β' := hi (hin' (hτ 1 h01.2).1) (hin' (right_mem_Icc.2 hαβ'.le))
    (by rw [(hτ 1 h01.2).2, Complex.ofReal_one, hf1]; simp)
  have hτm : StrictMonoOn τ (Icc 0 1) :=
    hτc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hτ0, hτ1]; exact hαβ'.le) hτi
  obtain ⟨x₀, hx₀, hτx⟩ := intermediate_value_Icc zero_le_one hτc
    (show α ∈ Icc (τ 0) (τ 1) by rw [hτ0, hτ1]; constructor <;> linarith)
  obtain ⟨y₀, hy₀, hτy⟩ := intermediate_value_Icc zero_le_one hτc
    (show β ∈ Icc (τ 0) (τ 1) by rw [hτ0, hτ1]; constructor <;> linarith)
  have hxy : x₀ < y₀ := (hτm.lt_iff_lt hx₀ hy₀).1 (by rwa [hτx, hτy])
  have hx0 : 0 < x₀ := (hτm.lt_iff_lt h01.1 hx₀).1 (by rw [hτ0, hτx]; exact half_lt_self hα)
  have hy1 : y₀ < 1 := (hτm.lt_iff_lt hy₀ h01.2).1 (by rw [hτ1, hτy]; linarith)
  have hfx : f x₀ = γ α := by rw [← (hτ x₀ hx₀).2, hτx]
  have hfy : f y₀ = γ β := by rw [← (hτ y₀ hy₀).2, hτy]
  have himg : f '' (Complex.ofReal '' Icc x₀ y₀) = γ '' Icc α β := by
    have hsub' : Icc x₀ y₀ ⊆ Icc 0 1 := Icc_subset_Icc hx0.le hy1.le
    rw [image_image, show Icc α β = τ '' Icc x₀ y₀ by
      refine Subset.antisymm ?_ ?_
      · rw [← hτx, ← hτy]
        exact intermediate_value_Icc hxy.le (hτc.mono hsub')
      · rintro _ ⟨s, hs, rfl⟩
        rw [← hτx, ← hτy]
        exact ⟨hτm.monotoneOn hx₀ (hsub' hs) hs.1, hτm.monotoneOn (hsub' hs) hy₀ hs.2⟩,
      image_image]
    exact image_congr fun s hs => ((hτ s (hsub' hs)).2).symm
  -- where the set is the line
  set E : Set ℂ := f ⁻¹' (γ '' (Icc 0 α' ∪ Icc β' 1)) with hEdef
  have hE : IsClosed E := (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hc.mono (union_subset (Icc_subset_Icc le_rfl (by linarith))
      (Icc_subset_Icc (div_nonneg (add_nonneg zero_le_one (hα.le.trans hαβ.le)) zero_le_two)
          le_rfl)))).isClosed).preimage hf.continuous
  set O : Set ℂ := Eᶜ ∩ Complex.re ⁻¹' Ioo 0 1 with hOdef
  have hO : IsOpen O := hE.isOpen_compl.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hOseg : ∀ s ∈ Ioo (0 : ℝ) 1, (s : ℂ) ∈ O := by
    intro s hs
    refine ⟨?_, by simpa using hs⟩
    rintro ⟨t, ht, htx⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
    have hte := hi ht01 (hin' (hτ s (Ioo_subset_Icc_self hs)).1)
      (htx.trans (hτ s (Ioo_subset_Icc_self hs)).2.symm)
    have h1 := hτm h01.1 (Ioo_subset_Icc_self hs) hs.1
    have h2 := hτm (Ioo_subset_Icc_self hs) h01.2 hs.2
    rw [hτ0] at h1
    rw [hτ1] at h2
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  have hfK : ∀ z ∈ O, f z ∈ K ↔ z.im = 0 := by
    intro z hz
    constructor
    · intro hzK
      obtain ⟨t, ht, htz⟩ : f z ∈ γ '' Ioo 0 1 := by
        by_contra h
        exact hfW (mem_range_self z) ⟨hzK, h⟩
      have htI : t ∈ Icc α' β' := by
        by_contra h
        refine hz.1 ⟨t, ?_, htz⟩
        simp only [mem_Icc, not_and_or, not_le] at h
        exact h.imp (fun h => ⟨ht.1.le, h.le⟩) fun h => ⟨h.le, ht.2.le⟩
      obtain ⟨_, ⟨s, -, rfl⟩, hsz⟩ : f z ∈ f '' (Complex.ofReal '' Icc 0 1) := by
        rw [hseg]
        refine ⟨(t - α') / (β' - α'), ⟨div_nonneg (sub_nonneg.2 htI.1) (by linarith),
          (div_le_one (by linarith)).2 (sub_le_sub htI.2 le_rfl)⟩, ?_⟩
        show γ _ = f z
        rw [mul_div_cancel₀ _ (sub_pos.2 hαβ').ne', add_sub_cancel, htz]
      rw [← hf.injective hsz]
      simp
    · intro hz0
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
      rw [hzr, ← (hτ z.re (Ioo_subset_Icc_self hz.2)).2]
      exact hγK (hin' (hτ z.re (Ioo_subset_Icc_self hz.2)).1)
  -- the two corrections
  set R := (y₀ - x₀) / 3 with hR
  have hR0 : 0 < R := by linarith [hR]
  obtain ⟨Φ₀, L₀, b₀, hΦ₀0, hΦ₀R, hΦ₀l, hΦ₀e⟩ := exists_correction hf hO hfK
    (hOseg x₀ ⟨hx0, hxy.trans hy1⟩) e₀ (hfx ▸ h₀) (hfx ▸ hn₀) hK₀ hR0
  obtain ⟨Φ₁, L₁, b₁, hΦ₁0, hΦ₁R, hΦ₁l, hΦ₁e⟩ := exists_correction hf hO hfK
    (hOseg y₀ ⟨hx0.trans hxy, hy1⟩) e₁ (hfy ▸ h₁) (hfy ▸ hn₁) hK₁ hR0
  let P₀ : ℂ ≃ₜ ℂ :=
    (Homeomorph.addLeft (-(x₀ : ℂ))).trans (Φ₀.trans (Homeomorph.addLeft (x₀ : ℂ)))
  let P₁ : ℂ ≃ₜ ℂ :=
    (Homeomorph.addLeft (-(y₀ : ℂ))).trans (Φ₁.trans (Homeomorph.addLeft (y₀ : ℂ)))
  set Ψ : ℂ ≃ₜ ℂ := P₁.trans P₀ with hΨdef
  have hP₀ : ∀ z, P₀ z = x₀ + Φ₀ (z - x₀) := fun z => by simp [P₀, neg_add_eq_sub]
  have hP₁ : ∀ z, P₁ z = y₀ + Φ₁ (z - y₀) := fun z => by simp [P₁, neg_add_eq_sub]
  have hΨ : ∀ z, Ψ z = P₀ (P₁ z) := fun z => rfl
  have hfar : ∀ z : ℂ, ‖z - y₀‖ < R → R ≤ ‖z - x₀‖ ∧ ∀ w : ℂ, ‖w - x₀‖ < R → R ≤ ‖w - y₀‖ := by
    intro z hz
    have hd : ‖(y₀ : ℂ) - x₀‖ = 3 * R := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hxy), hR]
      ring
    refine ⟨?_, fun w hw => ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (y₀ : ℂ) z (x₀ : ℂ)
      rw [norm_sub_rev] at hz
      linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (y₀ : ℂ) w (x₀ : ℂ)
      rw [norm_sub_rev (y₀ : ℂ) w] at this
      linarith
  have hfar₁ := (hfar y₀ (by simpa using hR0)).2
  have hP₀e : ∀ᶠ z in 𝓝 (x₀ : ℂ), Ψ z = x₀ + Φ₀ (z - x₀) := by
    filter_upwards [ball_mem_nhds (x₀ : ℂ) hR0] with z hz
    rw [mem_ball_iff_norm] at hz
    rw [hΨ, hP₁, hΦ₁R _ (hfar₁ z hz), add_sub_cancel, hP₀]
  have hP₁e : ∀ᶠ z in 𝓝 (y₀ : ℂ), Ψ z = y₀ + Φ₁ (z - y₀) := by
    have hc : Continuous fun z : ℂ => ‖Φ₁ (z - y₀)‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show ‖Φ₁ ((y₀ : ℂ) - y₀)‖ < R by rwa [sub_self, hΦ₁0, norm_zero])] with z hz
    rw [hΨ, hP₀, hΦ₀R _ ((hfar _ (by rwa [hP₁, add_sub_cancel_left])).1), add_sub_cancel, hP₁]
  have hΨim : ∀ z, (Ψ z).im = 0 ↔ z.im = 0 := fun z => by
    rw [hΨ, hP₀, Complex.add_im, Complex.ofReal_im, zero_add, hΦ₀l, Complex.sub_im,
      Complex.ofReal_im, sub_zero, hP₁, Complex.add_im, Complex.ofReal_im, zero_add, hΦ₁l,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hΨx : Ψ x₀ = x₀ := by rw [hP₀e.self_of_nhds, sub_self, hΦ₀0, add_zero]
  have hΨy : Ψ y₀ = y₀ := by rw [hP₁e.self_of_nhds, sub_self, hΦ₁0, add_zero]
  -- the segment is carried to itself
  set ψ : ℝ → ℝ := fun s => (Ψ (s : ℂ)).re with hψdef
  have hψ : ∀ s : ℝ, Ψ (s : ℂ) = (ψ s : ℂ) := fun s =>
    Complex.ext (by simp [hψdef]) (by simpa using (hΨim (s : ℂ)).2 (Complex.ofReal_im s))
  have hψc : Continuous ψ := by fun_prop
  have hψi : Injective ψ := fun a b h =>
    Complex.ofReal_injective (Ψ.injective (by rw [hψ, hψ, h]))
  have hψm : StrictMono ψ := by
    refine (hψc.strictMono_of_inj hψi).resolve_right fun h => ?_
    have := h hxy
    simp [hψdef, hΨx, hΨy] at this
    exact hxy.not_ge this.le
  have hψimg : ψ '' Icc x₀ y₀ = Icc x₀ y₀ := by
    have hx' : ψ x₀ = x₀ := by simp [hψdef, hΨx]
    have hy' : ψ y₀ = y₀ := by simp [hψdef, hΨy]
    refine Subset.antisymm (fun _ ⟨s, hs, h⟩ => h ▸ ?_) ?_
    · exact ⟨hx' ▸ hψm.monotone hs.1, hy' ▸ hψm.monotone hs.2⟩
    · have := intermediate_value_Icc hxy.le hψc.continuousOn
      rwa [hx', hy'] at this
  have hΨseg : Ψ '' (Complex.ofReal '' Icc x₀ y₀) = Complex.ofReal '' Icc x₀ y₀ := by
    conv_rhs => rw [← hψimg]
    rw [image_image, image_image]
    exact image_congr fun s _ => hψ s
  refine ⟨f ∘ Ψ, Ψ ⁻¹' O, x₀, y₀, L₀, L₁, b₀, b₁, hf.comp Ψ.isOpenEmbedding,
    hO.preimage Ψ.continuous, ?_, by rw [image_comp, hΨseg, himg],
    fun z hz => (hfK _ hz).trans (hΨim z), ⟨by simp [hΨx, hfx], by simp [hΨy, hfy]⟩, ?_, ?_⟩
  · rintro z hz
    obtain ⟨s, hs, hse⟩ : Ψ z ∈ Complex.ofReal '' Icc x₀ y₀ := hΨseg ▸ mem_image_of_mem Ψ hz
    rw [mem_preimage, ← hse]
    exact hOseg s ⟨hx0.trans_le hs.1, hs.2.trans_lt hy1⟩
  · have ht : Tendsto (fun z => z - (x₀ : ℂ)) (𝓝 (x₀ : ℂ)) (𝓝 0) :=
      sub_self (x₀ : ℂ) ▸ (continuous_id.sub continuous_const).tendsto (x₀ : ℂ)
    filter_upwards [hP₀e, ht.eventually hΦ₀e] with z h1 h2
    rw [comp_apply, h1]
    exact h2
  · have ht : Tendsto (fun z => z - (y₀ : ℂ)) (𝓝 (y₀ : ℂ)) (𝓝 0) :=
      sub_self (y₀ : ℂ) ▸ (continuous_id.sub continuous_const).tendsto (y₀ : ℂ)
    filter_upwards [hP₁e, ht.eventually hΦ₁e] with z h1 h2
    rw [comp_apply, h1]
    exact h2

/-- **Straight graphs.** Let the vertices `v` of a closed set `K` have charts `c v`, centred at
them, in which `K` is the real axis, or both axes at the crossings, and let the rest of `K`
consist of disjoint open edges between vertices.  Then a smooth family of charts covers the
surface, restricts to `c v` at each vertex, and near every other point of `K` shows `K` as an
axis. -/
theorem exists_smoothFamily_straight [CompactSpace X] (hX : Port.HasPlaneCharts X)
    (hK : IsClosed K) {V : Type*} [Finite V] {J : Type*} [Finite J] (pt : V → X)
    (hpt : Injective pt) (cross : V → Prop) (c : V → OpenPartialHomeomorph X ℂ)
    (hcs : ∀ v, pt v ∈ (c v).source) (hc0 : ∀ v, c v (pt v) = 0)
    (hcK : ∀ v, ∀ z ∈ (c v).target, (c v).symm z ∈ K ↔ z.im = 0 ∨ cross v ∧ z.re = 0)
    (γ : J → ℝ → X) (src tgt : J → V) (hγc : ∀ j, ContinuousOn (γ j) (Icc 0 1))
    (hγi : ∀ j, InjOn (γ j) (Icc 0 1)) (hγK : ∀ j, MapsTo (γ j) (Icc 0 1) K)
    (hγ0 : ∀ j, γ j 0 = pt (src j)) (hγ1 : ∀ j, γ j 1 = pt (tgt j))
    (hopen : ∀ j, IsClosed (K \ γ j '' Ioo 0 1))
    (hdisj : Pairwise fun j j' => Disjoint (γ j '' Ioo 0 1) (γ j' '' Ioo 0 1))
    (hoff : ∀ j v, pt v ∉ γ j '' Ioo 0 1)
    (hcov : K ⊆ range pt ∪ ⋃ j, γ j '' Ioo 0 1) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), Port.IsSmoothFamily 𝒜 ∧
      (∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) ∧
      (∀ v, ∃ χ ∈ 𝒜, pt v ∈ χ.source ∧ χ.source ⊆ (c v).source ∧ EqOn χ (c v) χ.source) ∧
      ∀ q ∈ K, q ∉ range pt → ∃ χ ∈ 𝒜, q ∈ χ.source ∧
        ((∀ᶠ y in 𝓝 q, y ∈ K ↔ (χ y).im = 0) ∨ ∀ᶠ y in 𝓝 q, y ∈ K ↔ (χ y).re = 0) := by
  classical
  -- short ends of the edges in the charts of their vertices
  have hend : ∀ j, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 4 ∧
      (∀ t ∈ Icc 0 τ, γ j t ∈ (c (src j)).source) ∧
      ∀ t ∈ Icc (1 - τ) 1, γ j t ∈ (c (tgt j)).source := fun j => by
    have key : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ v, γ j t₀ = pt v → ∃ τ : ℝ, 0 < τ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ τ → γ j t ∈ (c v).source := by
      intro t₀ ht₀ v hv
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
        ((hγc j t₀ ht₀).preimage_mem_nhdsWithin ((c v).open_source.mem_nhds (hv ▸ hcs v)))
      exact ⟨ε / 2, by positivity, fun t ht htt =>
        hεs ⟨mem_ball.2 (by rw [Real.dist_eq]; exact htt.trans_lt (half_lt_self hε)), ht⟩⟩
    obtain ⟨τ₀, hτ₀, h₀⟩ := key 0 (left_mem_Icc.2 zero_le_one) _ (hγ0 j)
    obtain ⟨τ₁, hτ₁, h₁⟩ := key 1 (right_mem_Icc.2 zero_le_one) _ (hγ1 j)
    have hm := min_le_left (min τ₀ τ₁) (1 / 5)
    have hm' := min_le_right (min τ₀ τ₁) (1 / 5 : ℝ)
    refine ⟨min (min τ₀ τ₁) (1 / 5), lt_min (lt_min hτ₀ hτ₁) (by norm_num), by linarith,
      fun t ht => h₀ t ⟨ht.1, ht.2.trans (hm'.trans (by norm_num))⟩ ?_, fun t ht => h₁ t
          ⟨by linarith [ht.1], ht.2⟩ ?_⟩
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans (hm.trans (min_le_left τ₀ τ₁))
    · rw [abs_of_nonpos (sub_nonpos.2 ht.2)]
      linarith [ht.1, min_le_right τ₀ τ₁]
  choose τ hτ hτ4 hsrc htgt using hend
  have hzero : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v, γ j t ∈ (c v).source → c v (γ j t) ≠ 0 :=
    fun j t ht v hs h => hoff j v ⟨t, ht, (c v).injOn hs (hcs v) (h.trans (hc0 v).symm)⟩
  have hplane : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source := hX
  have hedge := fun j => exists_edgePlane hplane (hγc j) (hγi j) (hγK j) (hopen j)
    (α := τ j / 2) (β := 1 - τ j / 2) (div_pos (hτ j) zero_lt_two) (by linarith [hτ4 j])
    (sub_lt_self _ (div_pos (hτ j) zero_lt_two)) (c (src j)) (c (tgt j))
    (hsrc j _ ⟨div_nonneg (hτ j).le zero_le_two, half_le_self (hτ j).le⟩)
    (hzero j _
        ⟨div_pos (hτ j) zero_lt_two, (div_lt_iff₀ zero_lt_two).2 ((hτ4 j).trans_le (by norm_num))⟩ _
      (hsrc j _ ⟨div_nonneg (hτ j).le zero_le_two, half_le_self (hτ j).le⟩))
    (htgt j _ ⟨by linarith [hτ j], sub_le_self _ (div_nonneg (hτ j).le zero_le_two)⟩)
    (hzero j _ ⟨by linarith [hτ4 j], sub_lt_self _ (div_pos (hτ j) zero_lt_two)⟩ _
      (htgt j _ ⟨by linarith [hτ j], sub_le_self _ (div_nonneg (hτ j).le zero_le_two)⟩))
    (hcK _) (hcK _)
  choose h O x y L₀ L₁ b₀ b₁ hh hO hOseg himg hOK hxy' he₀ he₁ using hedge
  choose r₀ hr₀ hball₀ using fun j => Metric.eventually_nhds_iff_ball.1 (he₀ j)
  choose r₁ hr₁ hball₁ using fun j => Metric.eventually_nhds_iff_ball.1 (he₁ j)
  set S : V → Set X := fun v => insert (pt v)
    ((⋃ j ∈ {j | src j = v}, γ j '' Icc 0 (τ j / 2)) ∪
      ⋃ j ∈ {j | tgt j = v}, γ j '' Icc (1 - τ j / 2) 1) with hSdef
  set A : J ⊕ V → Set X := Sum.elim (fun j => γ j '' Icc (τ j / 2) (1 - τ j / 2)) S with hAdef
  set M : J → V → Set X := fun j v => {x' | (src j = v ∧ x' ∈ h j '' ball (x j : ℂ) (r₀ j)) ∨
    (tgt j = v ∧ x' ∈ h j '' ball (y j : ℂ) (r₁ j))} with hMdef
  have hM : ∀ j v, IsOpen (M j v) := fun j v => by
    have e0 : M j v = (if src j = v then h j '' ball (x j : ℂ) (r₀ j) else ∅) ∪
        if tgt j = v then h j '' ball (y j : ℂ) (r₁ j) else ∅ := by
      ext z; by_cases h1 : src j = v <;> by_cases h2 : tgt j = v <;> simp [hMdef, h1, h2]
    rw [e0]
    refine IsOpen.union ?_ ?_ <;> split_ifs <;>
      first | exact (hh j).isOpenMap _ isOpen_ball | exact isOpen_empty
  set N : J ⊕ V → J ⊕ V → Set X := fun i k =>
    Sum.elim (fun j => Sum.elim (fun _ => ∅) (fun v => M j v) k)
      (fun v => Sum.elim (fun j => M j v) (fun _ => ∅) k) i with hNdef
  have hsubI : ∀ j, Icc 0 (τ j / 2) ⊆ Icc (0 : ℝ) 1 ∧ Icc (1 - τ j / 2) 1 ⊆ Icc (0 : ℝ) 1 ∧
      Icc (τ j / 2) (1 - τ j / 2) ⊆ Ioo (0 : ℝ) 1 := fun j =>
    ⟨Icc_subset_Icc le_rfl (by linarith [hτ4 j]), Icc_subset_Icc (by linarith [hτ4 j]) le_rfl,
      Icc_subset_Ioo (div_pos (hτ j) zero_lt_two) (sub_lt_self _ (div_pos (hτ j) zero_lt_two))⟩
  have hAc : ∀ i, IsCompact (A i) := by
    rintro (j | v)
    · exact isCompact_Icc.image_of_continuousOn
        ((hγc j).mono ((hsubI j).2.2.trans Ioo_subset_Icc_self))
    · refine IsCompact.insert (((Set.toFinite _).isCompact_biUnion fun j _ => ?_).union
        ((Set.toFinite _).isCompact_biUnion fun j _ => ?_)) _
      · exact isCompact_Icc.image_of_continuousOn ((hγc j).mono (hsubI j).1)
      · exact isCompact_Icc.image_of_continuousOn ((hγc j).mono (hsubI j).2.1)
  -- the points of a star: the vertex, or inner points of edges ending there
  have hS : ∀ v, ∀ z ∈ S v, z = pt v ∨ ∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, γ j t = z ∧
      (src j = v ∧ t ≤ τ j / 2 ∨ tgt j = v ∧ 1 - τ j / 2 ≤ t) := by
    intro v z hz
    simp only [hSdef, mem_insert_iff, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop] at hz
    rcases hz with hz | ⟨j, hj, t, ht, hz⟩ | ⟨j, hj, t, ht, hz⟩
    · exact Or.inl hz
    · rcases ht.1.eq_or_lt with h0 | h0
      · exact Or.inl (by rw [← hz, ← h0, hγ0, hj])
      · exact Or.inr ⟨j, t, ⟨h0, by linarith [ht.2, hτ4 j]⟩, hz, Or.inl ⟨hj, ht.2⟩⟩
    · rcases ht.2.eq_or_lt with h0 | h0
      · exact Or.inl (by rw [← hz, h0, hγ1, hj])
      · exact Or.inr ⟨j, t, ⟨by linarith [ht.1, hτ4 j], h0⟩, hz, Or.inr ⟨hj, ht.1⟩⟩
  have hsame : ∀ {j j' t t'}, t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → γ j t = γ j' t' →
      j = j' ∧ t = t' := by
    intro j j' t t' ht ht' he
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (mem_image_of_mem _ ht) ⟨t', ht', he.symm⟩
    exact ⟨rfl, hγi j (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') he⟩
  have hAS : ∀ j v, ∀ z ∈ γ j '' Icc (τ j / 2) (1 - τ j / 2), z ∈ S v → z ∈ M j v := by
    rintro j v _ ⟨t, ht, rfl⟩ hzS
    obtain hz | ⟨j', t', ht', he, hd⟩ := hS v _ hzS
    · exact absurd ⟨t, (hsubI j).2.2 ht, hz⟩ (hoff j v)
    obtain ⟨rfl, rfl⟩ := hsame ht' ((hsubI j).2.2 ht) he
    rcases hd with ⟨hj, hle⟩ | ⟨hj, hle⟩
    · refine Or.inl ⟨hj, ⟨(x j' : ℂ), mem_ball_self (hr₀ j'), ?_⟩⟩
      rw [(hxy' j').1, le_antisymm hle ht.1]
    · refine Or.inr ⟨hj, ⟨(y j' : ℂ), mem_ball_self (hr₁ j'), ?_⟩⟩
      rw [(hxy' j').2, le_antisymm ht.2 hle]
  have hAN : ∀ i k, i ≠ k → A i ∩ A k ⊆ N i k := by
    rintro (j | v) (k | w) hne z ⟨hz, hz'⟩ <;> simp only [hAdef, Sum.elim_inl, Sum.elim_inr] at hz hz'
    · obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨t', ht', he⟩ := hz'
      exact absurd (hsame ((hsubI j).2.2 ht) ((hsubI k).2.2 ht') he.symm).1
        fun h => hne (congrArg Sum.inl h)
    · exact hAS j w z hz hz'
    · exact hAS k v z hz' hz
    · have hvw : v ≠ w := fun h => hne (congrArg Sum.inr h)
      obtain hz | ⟨j, t, ht, he, hd⟩ := hS v z hz <;>
        obtain hz' | ⟨j', t', ht', he', hd'⟩ := hS w z hz'
      · exact absurd (hpt (hz.symm.trans hz')) hvw
      · exact absurd ⟨t', ht', he'.trans hz⟩ (hoff j' v)
      · exact absurd ⟨t, ht, he.trans hz'⟩ (hoff j w)
      · obtain ⟨rfl, rfl⟩ := hsame ht ht' (he.trans he'.symm)
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact absurd (h1.symm.trans h3) hvw
        · linarith [hτ4 j]
        · linarith [hτ4 j]
        · exact absurd (h1.symm.trans h3) hvw
  obtain ⟨U, hU, hUN⟩ := exists_nhds_inter_subset hAc (N := N) (by
    rintro (j | v) (k | w) <;> simp [hNdef, hM]) hAN
  -- the charts of the graph
  set p : J → OpenPartialHomeomorph X ℂ := fun j =>
    ((hh j).toOpenPartialHomeomorph (h j)).symm.restrOpen (U (.inl j) ∩ h j '' O j)
      ((hU (.inl j)).1.inter ((hh j).isOpenMap _ (hO j))) with hpdef
  set q : V → OpenPartialHomeomorph X ℂ := fun v =>
    (c v).restrOpen (U (.inr v)) (hU (.inr v)).1 with hqdef
  have hps : ∀ j z, z ∈ (p j).source → z ∈ U (.inl j) ∧ ∃ u ∈ O j, h j u = z ∧ p j z = u := by
    intro j z hz
    obtain ⟨-, hz1, u, hu, rfl⟩ := hz
    exact ⟨hz1, u, hu, rfl, ((hh j).toOpenPartialHomeomorph (h j)).left_inv (by simp)⟩
  have hps' : ∀ j, ∀ u ∈ O j, h j u ∈ U (.inl j) → h j u ∈ (p j).source ∧ p j (h j u) = u :=
    fun j u hu huU => ⟨⟨by simp, huU, u, hu, rfl⟩,
      ((hh j).toOpenPartialHomeomorph (h j)).left_inv (by simp)⟩
  have hqs : ∀ v z, z ∈ (q v).source ↔ z ∈ (c v).source ∧ z ∈ U (.inr v) := fun v z => Iff.rfl
  have haff : ∀ j v z, z ∈ (p j).source → z ∈ (q v).source →
      ∃ (L : ℂ ≃L[ℝ] ℂ) (a b : ℂ), ∀ᶠ z' in 𝓝 z, q v z' = L (p j z' - a) + b := by
    intro j v z hzp hzq
    have hne : (Sum.inl j : J ⊕ V) ≠ Sum.inr v := Sum.inl_ne_inr
    have hzM : z ∈ M j v := hUN _ _ hne ⟨(hps j z hzp).1, ((hqs v z).1 hzq).2⟩
    have key : ∀ {s : ℝ} {ρ : ℝ} {L : ℂ ≃L[ℝ] ℂ} {b : ℂ},
        (∀ u ∈ ball (s : ℂ) ρ, h j u ∈ (c v).source ∧ c v (h j u) = L (u - s) + b) →
        z ∈ h j '' ball (s : ℂ) ρ →
        ∃ (L : ℂ ≃L[ℝ] ℂ) (a b : ℂ), ∀ᶠ z' in 𝓝 z, q v z' = L (p j z' - a) + b := by
      intro s ρ L b hb hz'
      refine ⟨L, s, b, ?_⟩
      filter_upwards [((hh j).isOpenMap _ isOpen_ball).mem_nhds hz',
        (p j).open_source.mem_nhds hzp] with z' ⟨u, hu, hu'⟩ hz''
      obtain ⟨-, u', -, hu'', hpu⟩ := hps j z' hz''
      rw [hpu, ← (hh j).injective (hu'.trans hu''.symm), ← hu']
      exact (hb u hu).2
    rcases hzM with ⟨hj, hz'⟩ | ⟨hj, hz'⟩
    · exact key (fun u hu => hj ▸ hball₀ j u hu) hz'
    · exact key (fun u hu => hj ▸ hball₁ j u hu) hz'
  set 𝒜₀ := range p ∪ range q with h𝒜₀
  have hreg : ∀ {e e' : OpenPartialHomeomorph X ℂ} {z : X}, z ∈ e'.source →
      (∃ T : ℂ → ℂ, (∀ u, Port.IsRegularAt T u) ∧ ∀ᶠ z' in 𝓝 z, e z' = T (e' z')) →
      Port.IsRegularAt (e ∘ e'.symm) (e' z) := by
    rintro e e' z hz ⟨T, hT, hev⟩
    refine (hT _).congr_of_eventuallyEq ?_
    have h1 : Tendsto e'.symm (𝓝 (e' z)) (𝓝 z) := by
      have := e'.continuousAt_symm (e'.map_source hz)
      rwa [ContinuousAt, e'.left_inv hz] at this
    filter_upwards [h1.eventually hev, e'.open_target.mem_nhds (e'.map_source hz)] with u hu hut
    rw [comp_apply, hu, e'.right_inv hut]
  have hsmooth : Port.IsSmoothFamily 𝒜₀ := by
    have hid : ∀ (e : OpenPartialHomeomorph X ℂ) (z : X),
        ∃ T : ℂ → ℂ, (∀ u, Port.IsRegularAt T u) ∧ ∀ᶠ z' in 𝓝 z, e z' = T (e z') :=
      fun e z => ⟨id, fun u => .id, Eventually.of_forall fun _ => rfl⟩
    rintro e he z hze e' he' hze'
    refine hreg hze' ?_
    rcases he with ⟨j, rfl⟩ | ⟨v, rfl⟩ <;> rcases he' with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · by_cases hjk : j = k
      · subst hjk; exact hid _ _
      · exact absurd (hUN _ _ (fun hh' => hjk (Sum.inl_injective hh'))
          ⟨(hps j z hze).1, (hps k z hze').1⟩) (by simp [hNdef])
    · obtain ⟨L, a, b, hev⟩ := haff j w z hze hze'
      refine ⟨fun u => L.symm (u - b) + a, isRegularAt_affine L.symm b a, ?_⟩
      filter_upwards [hev] with z' hz'
      simp [hz']
    · obtain ⟨L, a, b, hev⟩ := haff k v z hze' hze
      exact ⟨fun u => L (u - a) + b, isRegularAt_affine L a b, hev⟩
    · by_cases hvw : v = w
      · subst hvw; exact hid _ _
      · exact absurd (hUN _ _ (fun hh' => hvw (Sum.inr_injective hh'))
          ⟨((hqs v z).1 hze).2, ((hqs w z).1 hze').2⟩) (by simp [hNdef])
  have hqv : ∀ v, pt v ∈ (q v).source := fun v =>
    ⟨hcs v, (hU (.inr v)).2 (mem_insert _ _)⟩
  -- every point of the set has a chart of the graph in which it is an axis
  have hKpt : ∀ z ∈ K, z ∈ range pt ∨ ∃ χ ∈ 𝒜₀, z ∈ χ.source ∧
      ((∀ᶠ z' in 𝓝 z, z' ∈ K ↔ (χ z').im = 0) ∨ ∀ᶠ z' in 𝓝 z, z' ∈ K ↔ (χ z').re = 0) := by
    intro z hz
    refine (hcov hz).imp_right fun hz' => ?_
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz'
    have star : ∀ v, γ j t ∈ S v → γ j t ∈ (c v).source → ∃ χ ∈ 𝒜₀, γ j t ∈ χ.source ∧
        ((∀ᶠ z' in 𝓝 (γ j t), z' ∈ K ↔ (χ z').im = 0) ∨
          ∀ᶠ z' in 𝓝 (γ j t), z' ∈ K ↔ (χ z').re = 0) := by
      intro v hvS hvc
      have hKs : ∀ z' ∈ (c v).source, (z' ∈ K ↔ (c v z').im = 0 ∨ cross v ∧ (c v z').re = 0) :=
        fun z' hz' => by
          have := hcK v _ ((c v).map_source hz')
          rwa [(c v).left_inv hz'] at this
      refine ⟨q v, Or.inr (mem_range_self v), ⟨hvc, (hU (.inr v)).2 hvS⟩, ?_⟩
      have hne := hzero j t ht v hvc
      rcases (hKs _ hvc).1 hz with h0 | ⟨hcr, h0⟩
      · left
        filter_upwards [(c v).open_source.mem_nhds hvc,
          ((Complex.continuous_re.continuousAt).comp ((c v).continuousAt hvc)).eventually_ne
            (show (c v (γ j t)).re ≠ 0 from fun h => hne (Complex.ext h h0))] with z' hz' hre
        rw [hKs z' hz']
        exact ⟨fun h => h.resolve_right fun h' => hre h'.2, Or.inl⟩
      · right
        filter_upwards [(c v).open_source.mem_nhds hvc,
          ((Complex.continuous_im.continuousAt).comp ((c v).continuousAt hvc)).eventually_ne
            (show (c v (γ j t)).im ≠ 0 from fun h => hne (Complex.ext h0 h))] with z' hz' him
        rw [hKs z' hz']
        exact ⟨fun h => (h.resolve_left him).2, fun h => Or.inr ⟨hcr, h⟩⟩
    rcases le_total t (τ j / 2) with h1 | h1
    · exact star _ (Or.inr (Or.inl (mem_biUnion (x := j) rfl (mem_image_of_mem _ ⟨ht.1.le, h1⟩))))
        (hsrc j t ⟨ht.1.le, h1.trans (half_le_self (hτ j).le)⟩)
    rcases le_total (1 - τ j / 2) t with h2 | h2
    · exact star _ (Or.inr (Or.inr (mem_biUnion (x := j) rfl (mem_image_of_mem _ ⟨h2, ht.2.le⟩))))
        (htgt j t ⟨by linarith [hτ j], ht.2.le⟩)
    · have htA : γ j t ∈ γ j '' Icc (τ j / 2) (1 - τ j / 2) := mem_image_of_mem _ ⟨h1, h2⟩
      rw [← himg j] at htA
      obtain ⟨u, hu, hue⟩ := htA
      obtain ⟨hs, -⟩ := hps' j u (hOseg j hu)
        (hue ▸ (hU (.inl j)).2 (mem_image_of_mem _ ⟨h1, h2⟩))
      refine ⟨p j, Or.inl (mem_range_self j), hue ▸ hs, Or.inl ?_⟩
      filter_upwards [(p j).open_source.mem_nhds (hue ▸ hs)] with z' hz'
      obtain ⟨-, u', hu', hz'', hpu⟩ := hps j z' hz'
      rw [hpu, ← hz'']
      exact hOK j u' hu'
  obtain ⟨𝒜, h1, h2, h3⟩ := Port.exists_isSmoothFamily_extend hX hsmooth hK.isCompact (by
    intro z hz
    rcases hKpt z hz with ⟨v, rfl⟩ | ⟨χ, hχ, hzχ, -⟩
    · exact ⟨q v, Or.inr (mem_range_self v), hqv v⟩
    · exact ⟨χ, hχ, hzχ⟩) isCompact_univ
  refine ⟨𝒜, h1, fun z => h2 z (Or.inr (mem_univ z)), fun v => ?_, fun z hz hzV => ?_⟩
  · have hvK : pt v ∈ K := by
      rw [← (c v).left_inv (hcs v), hc0]
      exact (hcK v 0 (hc0 v ▸ (c v).map_source (hcs v))).2 (Or.inl rfl)
    obtain ⟨χ, hχ, hv, hs, he⟩ := h3 _ hvK _ (Or.inr (mem_range_self v)) (hqv v)
    exact ⟨χ, hχ, hv, hs.trans fun z hz => hz.1, he⟩
  · obtain ⟨χ₀, hχ₀, hz₀, hax⟩ := (hKpt z hz).resolve_left hzV
    obtain ⟨χ, hχ, hzχ, -, he⟩ := h3 z hz χ₀ hχ₀ hz₀
    refine ⟨χ, hχ, hzχ, hax.imp ?_ ?_⟩ <;>
    · intro hev
      filter_upwards [hev, χ.open_source.mem_nhds hzχ] with z' h4 h5
      rw [he h5]
      exact h4

end Surface
