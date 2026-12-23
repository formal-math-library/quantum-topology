/-
Colours that obey the rules of a broken surface diagram are germs of colours at branch points too.
-/
import Canon.Lemmas.SurfaceKnot.GermRules
import Canon.Lemmas.SurfaceKnot.Isolated

/-!
# The rules of a diagram near a branch point

Near a nondegenerate branch point one function separates the under points of the crossing sheet
from the over points: it is positive on the over points and negative on the under points.  The
points where it is positive form, with the branch point, a connected piece with nothing above, so
they all have the colour of the branch point, and with them all nearby points.

## Main results

* `SurfaceKnot.Family.ObeysRules.isGermColouring`: the rules give a germ colouring.
-/

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Set Filter Topology Metric Quandles

namespace SurfaceKnot

/-- A square without its centre is connected. -/
theorem isPreconnected_ball_diff_zero {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : ℝ × ℝ) r \ {0}) := by
  set B := ball (0 : ℝ × ℝ) r
  set T₁ : Set (ℝ × ℝ) := B ∩ {q | 0 < q.1}
  set T₂ : Set (ℝ × ℝ) := B ∩ {q | 0 < q.2}
  set T₃ : Set (ℝ × ℝ) := B ∩ {q | q.1 < 0}
  set T₄ : Set (ℝ × ℝ) := B ∩ {q | q.2 < 0}
  have hl1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.1 := (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hl2 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have h1 : IsPreconnected T₁ :=
    ((convex_ball _ _).inter (convex_halfSpace_gt hl1 0)).isPreconnected
  have h2 : IsPreconnected T₂ :=
    ((convex_ball _ _).inter (convex_halfSpace_gt hl2 0)).isPreconnected
  have h3 : IsPreconnected T₃ :=
    ((convex_ball _ _).inter (convex_halfSpace_lt hl1 0)).isPreconnected
  have h4 : IsPreconnected T₄ :=
    ((convex_ball _ _).inter (convex_halfSpace_lt hl2 0)).isPreconnected
  have hB : ∀ u v : ℝ, |u| ≤ r / 2 → |v| ≤ r / 2 → ((u, v) : ℝ × ℝ) ∈ B := fun u v hu hv => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)
  have hr2 : |r / 2| ≤ r / 2 := le_of_eq (abs_of_pos (half_pos hr))
  have hr2' : |-(r / 2)| ≤ r / 2 := by rwa [abs_neg]
  have h12 := IsPreconnected.union' (s := T₁) (t := T₂) ⟨(r / 2, r / 2),
    ⟨hB _ _ hr2 hr2, half_pos hr⟩, hB _ _ hr2 hr2, half_pos hr⟩ h1 h2
  have h34 := IsPreconnected.union' (s := T₃) (t := T₄) ⟨(-(r / 2), -(r / 2)),
    ⟨hB _ _ hr2' hr2', show -(r / 2) < 0 by linarith⟩, hB _ _ hr2' hr2',
    show -(r / 2) < 0 by linarith⟩ h3 h4
  have h := IsPreconnected.union' (s := T₁ ∪ T₂) (t := T₃ ∪ T₄) ⟨(-(r / 2), r / 2),
    Or.inr ⟨hB _ _ hr2' hr2, half_pos hr⟩, Or.inl ⟨hB _ _ hr2' hr2,
      show -(r / 2) < 0 by linarith⟩⟩ h12 h34
  refine (show (T₁ ∪ T₂) ∪ (T₃ ∪ T₄) = B \ {0} from ?_) ▸ h
  ext q
  constructor
  · rintro ((⟨hq, h'⟩ | ⟨hq, h'⟩) | (⟨hq, h'⟩ | ⟨hq, h'⟩)) <;>
      refine ⟨hq, fun h0 => ?_⟩ <;> rw [mem_singleton_iff.1 h0] at h' <;> simp at h'
  · rintro ⟨hq, h0⟩
    rcases lt_trichotomy q.1 0 with h' | h' | h'
    · exact Or.inr (Or.inl ⟨hq, h'⟩)
    · rcases lt_trichotomy q.2 0 with h'' | h'' | h''
      · exact Or.inr (Or.inr ⟨hq, h''⟩)
      · exact absurd (Prod.ext h' h'') h0
      · exact Or.inl (Or.inr ⟨hq, h''⟩)
    · exact Or.inl (Or.inl ⟨hq, h'⟩)

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}
  {X : Type*} [Quandle X]

/-- At a nondegenerate branch point one function with non-zero differential separates the lower
from the higher of two nearby points over each other. -/
theorem exists_overFunction {b : M} (hb : ¬ e.IsImmersedAt t b)
    (hbr : e.HasNondegenerateBranches t) :
    ∃ (ψ : M → ℝ × ℝ) (L : E2 →L[ℝ] ℝ × ℝ), Function.Injective L ∧ ψ b = 0 ∧
      HasStrictFDerivAt (ψ ∘ (A.chart b).symm) L (A.chart b b) ∧
      ∀ᶠ z : M × M in 𝓝 (b, b), e.shadow t z.1 = e.shadow t z.2 → e.level t z.1 < e.level t z.2 →
        (ψ z.1).1 < 0 ∧ 0 < (ψ z.2).1 := by
  set f : ℝ × E2 → E3 := e.chartShadow b
  set x₀ := A.chart b b with hx₀
  have hx : x₀ ∈ (A.chart b).target := (A.chart b).map_source (A.mem_source b)
  have hf : ContDiffAt ℝ 2 f (t, x₀) :=
    (e.contDiffAt_chartShadow (p := (t, x₀)) hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hG : derivSnd f (t, x₀) = e.shadowDeriv t b := (e.shadowDeriv_eq t b).symm
  obtain ⟨hne, hsec⟩ := hbr b hb
  obtain ⟨v, φ, hv, hGv, hφ0, hφ, hφv, hpair⟩ :=
    exists_kernelSign hf (by rwa [hG]) (by rwa [hG]) fun u hu hu0 z => by
      rw [hG] at hu0 ⊢
      rw [derivSndSnd_eq hf]
      have := hsec u hu hu0 z
      rwa [shadowSecond_eq] at this
  -- the height grows or falls along the kernel
  set g : E2 → ℝ := fun x => lastCoord (e.chartMap b (t, x)) with hg
  have hF : HasStrictFDerivAt (e.toFun t ∘ (A.chart b).symm)
      (fderiv ℝ (e.toFun t ∘ (A.chart b).symm) x₀) x₀ := by
    refine ContDiffAt.hasStrictFDerivAt ?_ (n := ∞) (by simp)
    exact (e.contDiffAt_chartMap (p := (t, x₀)) hx).comp x₀ (f := fun x => (t, x))
      (contDiffAt_const.prodMk contDiffAt_id)
  set D₄ := fderiv ℝ (e.toFun t ∘ (A.chart b).symm) x₀ with hD₄
  have hgd : HasStrictFDerivAt g (lastCoord.comp D₄) x₀ := lastCoord.hasStrictFDerivAt.comp x₀ hF
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  have hgv : lastCoord.comp D₄ v ≠ 0 := by
    intro h0
    have hproj : proj (D₄ v) = 0 := by
      have h' : e.shadowDeriv t b = proj.comp D₄ :=
        (proj.hasFDerivAt.comp x₀ hF.hasFDerivAt).fderiv
      rw [← hGv, hG, h']
      rfl
    have hD : D₄ v = 0 := eq_of_proj_lastCoord (by rw [hproj, map_zero])
      (by simpa using h0)
    rw [E2.eq_sum_single v, map_add, map_smul, map_smul] at hD
    obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.1
      ((show ![A.tangent (e.toFun t) b 0, A.tangent (e.toFun t) b 1] = A.tangent (e.toFun t) b by
        funext i; fin_cases i <;> rfl) ▸ e.immersion t b) (v 0) (v 1) hD
    exact hv0 (by rw [E2.eq_sum_single v, e0, e1, zero_smul, zero_smul, add_zero])
  set k := lastCoord.comp D₄ v with hk
  obtain ⟨w, hw, hframe⟩ := exists_quarterTurn hv
  -- the coordinates
  let ψ : M → ℝ × ℝ := fun p =>
    (k * φ (t, A.chart b p), ⟪w, A.chart b p - x₀⟫)
  set P := fderiv ℝ φ (t, x₀) with hP
  let L : E2 →L[ℝ] ℝ × ℝ :=
    (k • P.comp (ContinuousLinearMap.inr ℝ ℝ E2)).prod (innerSL ℝ w)
  refine ⟨ψ, L, (injective_iff_map_eq_zero L).2 fun u hu => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hu
    change k • P (0, u) = 0 at h1
    change ⟪w, u⟫ = 0 at h2
    have hu' : u = ⟪v, u⟫ • v := by simpa [h2] using (hframe u).1
    rw [hu', show ((0 : ℝ), ⟪v, u⟫ • v) = ⟪v, u⟫ • ((0 : ℝ), v) by simp, map_smul, hφv] at h1
    have : ⟪v, u⟫ = 0 := by simpa [hgv] using h1
    rw [hu', this, zero_smul]
  · show (k * φ (t, x₀), ⟪w, x₀ - x₀⟫) = 0
    simp [hφ0]
  · have h1 : HasStrictFDerivAt (fun x => k * φ (t, x))
        (k • P.comp (ContinuousLinearMap.inr ℝ ℝ E2)) x₀ := by
      have h := ((hφ.hasStrictFDerivAt one_ne_zero).comp x₀
        (f := fun x : E2 => (t, x)) ((hasStrictFDerivAt_const t _).prodMk
          (hasStrictFDerivAt_id x₀))).const_mul k
      exact h.congr_fderiv (by ext; rfl)
    have h2 : HasStrictFDerivAt (fun x => ⟪w, x - x₀⟫) (innerSL ℝ w) x₀ :=
      ((innerSL ℝ w).hasStrictFDerivAt.comp x₀
        ((hasStrictFDerivAt_id x₀).sub_const x₀)).congr_fderiv (by ext; simp)
    refine (h1.prodMk h2).congr_of_eventuallyEq ?_
    filter_upwards [(A.chart b).open_target.mem_nhds hx] with x hx
    simp [ψ, (A.chart b).right_inv hx]
  · have hc : ∀ i : M × M → M, Continuous i → i (b, b) = b →
        Tendsto (fun z => A.chart b (i z)) (𝓝 (b, b)) (𝓝 x₀) := fun i hi h0 =>
      ((A.chart b).continuousAt (A.mem_source b)).tendsto.comp
        (by simpa only [h0] using hi.tendsto (b, b))
    have hc1 := hc Prod.fst continuous_fst rfl
    have hc2 := hc Prod.snd continuous_snd rfl
    have hp1 := ((tendsto_const_nhds (x := t)).prodMk_nhds hc1).prodMk_nhds hc2
    have hp2 := ((tendsto_const_nhds (x := t)).prodMk_nhds hc2).prodMk_nhds hc1
    have hgev := eventually_inner_mul_pos hf (by rwa [hG]) hv hGv hgd hgv
    have hsrc := fun (i : M × M → M) (hi : Continuous i) (h0 : i (b, b) = b) =>
      (show Tendsto i (𝓝 (b, b)) (𝓝 b) by simpa only [h0] using hi.tendsto (b, b)).eventually
        ((A.chart b).open_source.mem_nhds (A.mem_source b))
    filter_upwards [hp1.eventually hpair, hp2.eventually hpair,
      (hc1.prodMk_nhds hc2).eventually hgev, hsrc Prod.fst continuous_fst rfl,
      hsrc Prod.snd continuous_snd rfl] with z h12 h21 hg' hs1 hs2 hsh hlev
    have hval : ∀ p ∈ (A.chart b).source,
        f (t, A.chart b p) = e.shadow t p ∧ g (A.chart b p) = e.level t p := fun p hp => by
      constructor <;> simp [f, g, chartShadow, chartMap, shadow, level, (A.chart b).left_inv hp]
    have heq : f (t, A.chart b z.2) = f (t, A.chart b z.1) := by
      rw [(hval _ hs1).1, (hval _ hs2).1, hsh]
    have hne' : A.chart b z.2 ≠ A.chart b z.1 := fun h0 =>
      hlev.ne (congrArg (e.level t) ((A.chart b).injOn hs2 hs1 h0).symm)
    have a12 := h12 heq hne'
    have a21 := h21 heq.symm hne'.symm
    have ag := hg' heq hne'
    rw [← neg_sub (A.chart b z.2), inner_neg_right] at a21
    rw [(hval _ hs1).2, (hval _ hs2).2] at ag
    set α := ⟪v, A.chart b z.2 - A.chart b z.1⟫
    have hαk : 0 < α * k :=
      (pos_iff_pos_of_mul_pos (show 0 < (α * k) * (e.level t z.2 - e.level t z.1) by
        linarith [show α * (e.level t z.2 - e.level t z.1) * k =
          α * k * (e.level t z.2 - e.level t z.1) by ring])).2 (sub_pos.2 hlev)
    constructor
    · show k * φ (t, A.chart b z.1) < 0
      by_contra hcon
      nlinarith [mul_nonneg hαk.le (not_lt.1 hcon),
        mul_neg_of_pos_of_neg (mul_self_pos.2 hgv) a12]
    · show 0 < k * φ (t, A.chart b z.2)
      by_contra hcon
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hαk.le (not_lt.1 hcon),
        mul_neg_of_pos_of_neg (mul_self_pos.2 hgv) a21]

variable [CompactSpace M] [T2Space M]

/-- **The rules give a germ colouring.** -/
theorem ObeysRules.isGermColouring {c : M → X} (hc : e.ObeysRules t c) (h : e.IsRegularAt t)
    (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) : e.IsGermColouring t c := by
  intro b
  by_cases hb : e.IsImmersedAt t b
  · exact hc.eventually_eq_sheetFlip h hb
  have hnil : e.sheetsAbove t (e.toFun t b) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun d hd => by
      obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
      rw [h.branch_alone b d hb h1] at h2
      exact lt_irrefl _ h2
  suffices hgoal : ∀ᶠ p in 𝓝 b, c p = c b by
    refine hgoal.mono fun p hp => ?_
    rw [hp, sheetFlip, hnil]
    rfl
  obtain ⟨ψ, L, hL, hψb, hψ, hpair⟩ := exists_overFunction hb h.branch
  rw [nhds_prod_eq] at hpair
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := eventually_prod_iff.1 hpair
  obtain ⟨V, hV, hVpair⟩ : ∃ V ∈ 𝓝 b, ∀ x ∈ V, ∀ y ∈ V, e.shadow t x = e.shadow t y →
      e.level t x < e.level t y → (ψ x).1 < 0 ∧ 0 < (ψ y).1 :=
    ⟨{x | V₁ x ∧ V₂ x}, hV₁.and hV₂, fun x hx y hy => hVV hx.1 hy.2⟩
  have hfib : ∀ {V' : Set M}, V' ∈ 𝓝 b → ∀ᶠ p in 𝓝 b,
      ∀ d, e.shadow t d = e.shadow t p → d ∈ V' := fun {V'} hV' =>
    ((proj.continuous.comp (e.continuous_toFun t)).tendsto b).eventually
      (eventually_fibre_subset (e := e) (t := t) fun d hd => by
        rwa [h.branch_alone b d hb hd])
  have himm : ∀ᶠ p in 𝓝 b, p ≠ b → e.IsImmersedAt t p :=
    (((hfin.subset sdiff_subset).isClosed (s := _ \ {b})).isOpen_compl.eventually_mem
      (fun hmem => hmem.2 rfl)).mono fun p hp hne => by_contra fun h' => hp ⟨h', hne⟩
  -- a first square: where the function is positive the colour is that of the branch point
  obtain ⟨r, hr, ι, hι0, hιc, hι, hU⟩ := A.exists_boxCoords hL hψ
    (inter_mem hV (hfib hV))
  rw [hψb] at hι0 hιc hι hU
  have hfree : ∀ q ∈ ball (0 : ℝ × ℝ) r, 0 ≤ q.1 → e.sheetsAbove t (e.toFun t (ι q)) = [] := by
    intro q hq hq0
    refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    have := (hVpair (ι q) (hι q hq).1.1 d ((hι q hq).1.2 d h1) h1.symm h2).1
    rw [(hι q hq).2] at this
    exact this.not_ge hq0
  set S : Set (ℝ × ℝ) := ball 0 r ∩ {q | 0 < q.1} with hS
  have hS0 : IsPreconnected (insert 0 S) := by
    refine (((convex_ball (0 : ℝ × ℝ) r).inter
      (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)).isPreconnected).subset_closure
      (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine mem_closure_iff_seq_limit.2 ⟨fun n => (r / (n + 2), 0), fun n => ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact div_pos hr (by positivity)
    · have h0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact h0.prodMk_nhds tendsto_const_nhds
  have hpos : ∀ p ∈ ι '' ball (0 : ℝ × ℝ) r, 0 < (ψ p).1 → c p = c b := by
    rintro _ ⟨q, hq, rfl⟩ hq0
    rw [(hι q hq).2] at hq0
    have hsub : insert 0 S ⊆ ball 0 r := insert_subset (mem_ball_self hr) inter_subset_left
    refine hc.sheet _ (hS0.image ι (hιc.mono hsub)) ?_ _ ⟨q, Or.inr ⟨hq, hq0⟩, rfl⟩ b
      ⟨0, mem_insert _ _, hι0⟩
    rintro _ ⟨x, hx, rfl⟩
    refine hfree x (hsub hx) ?_
    rcases hx with rfl | hx
    exacts [le_rfl, le_of_lt hx.2]
  -- a second square, whose over points are in the first
  obtain ⟨r', hr', ι', hι0', hιc', hι', hU'⟩ := A.exists_boxCoords hL hψ
    (inter_mem (inter_mem hV hU) (inter_mem (hfib (inter_mem hV hU)) himm))
  rw [hψb] at hι0' hιc' hι' hU'
  set S' := ball (0 : ℝ × ℝ) r' \ {0} with hS'
  have hstep : ∀ x ∈ S', ∀ᶠ y in 𝓝[S'] x, (c (ι' x) = c b ↔ c (ι' y) = c b) := by
    rintro x ⟨hx, hx0⟩
    obtain ⟨⟨hpV, -⟩, hfibp, hp⟩ := (hι' x hx).1
    have hne : ι' x ≠ b := fun h0 => hx0 (by
      rw [mem_singleton_iff, ← (hι' x hx).2, h0, hψb])
    have hover : ∀ d ∈ e.sheetsAbove t (e.toFun t (ι' x)), c d = c b := fun d hd => by
      obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
      obtain ⟨hdV, hdU⟩ := hfibp d h1
      exact hpos d hdU (hVpair _ hpV d hdV h1.symm h2).2
    have hev := ((hιc'.continuousWithinAt hx).mono (s := S') sdiff_subset).tendsto.eventually
      (hc.eventually_eq_sheetFlip h (hp hne))
    filter_upwards [hev] with y hy
    rw [hy]
    have key : ∀ (l : List M) (s : M → Bool), (∀ d ∈ l, c d = c b) →
        Quandle.flipProduct l s c (c b) = c b := by
      intro l s hl
      induction l with
      | nil => rfl
      | cons i l ih =>
        obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 hl
        rw [← hi, Quandle.flipProduct_cons_apply_self, hi]
        exact ih hl
    have hk : e.sheetFlip t c (e.toFun t (ι' x)) (e.shadow t (ι' y)) (c b) = c b :=
      key _ _ hover
    exact ⟨fun he => by rw [he, hk], fun he =>
      (e.sheetFlip t c (e.toFun t (ι' x)) (e.shadow t (ι' y))).injective (he.trans hk.symm)⟩
  filter_upwards [hU'] with p hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [hι0']
  -- compare with a point of the positive half
  have hr2 : ((r' / 2, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r' := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (half_pos hr')]
    linarith
  have hiff := (isPreconnected_ball_diff_zero hr').induction₂
    (fun x y => c (ι' x) = c b ↔ c (ι' y) = c b) hstep (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (show (r' / 2, (0 : ℝ)) ∈ S' from
      ⟨hr2, fun h0 => (half_pos hr').ne' (congrArg Prod.fst h0)⟩) (show q ∈ S' from ⟨hq, hq0⟩)
  refine hiff.1 (hpos _ (hι' _ hr2).1.1.2 ?_)
  rw [(hι' _ hr2).2]
  exact half_pos hr'

end Family

end SurfaceKnot
