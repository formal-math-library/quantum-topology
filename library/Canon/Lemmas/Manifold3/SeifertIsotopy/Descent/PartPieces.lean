/-
Pieces of curves in the two parts of a level cut by the dividing circle.
-/
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.GroupTheory.TrivialSyllables
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Canon.Lemmas.Jordan.TorusCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartTorus

/-!
# Pieces in the parts

A circle that bounds a disc in the top side and crosses the dividing circle transversally changes
parts at each crossing, so its windings spell an alternating word of the free product of two
infinite cyclic groups that is trivial: two pieces have winding zero. In the torus of a part a
simple essential piece of winding zero runs once along the vector `(β, -α)`, so every other piece
meets it at least as often as its winding, less one.

## Main definitions

* `Manifold3.SeifertIsotopy.HasWinding`: the winding of a map to the circle along a segment.
* `Manifold3.SeifertIsotopy.LevelFrame.IsPiece`: a segment cut out by the dividing circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_zero_pieces`
* `Manifold3.SeifertIsotopy.LevelFrame.natAbs_winding_le_encard_inter_add_one`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The map `W` turns `n` times along the curve on `[a, b]`. -/
def HasWinding {X : Type*} (W : X → Circle) (γ : ℝ → X) (a b : ℝ) (n : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
    (∀ t ∈ Icc a b, W (γ t) = Circle.exp (2 * π * θ t)) ∧ θ b - θ a = n

/-- A map to the circle on a segment has a lift. -/
theorem exists_real_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ ∀ t ∈ Icc a b, f t = Circle.exp (2 * π * θ t) := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (f a)
  obtain ⟨r, hr, -, he⟩ := exists_lift_rectangle hab le_rfl (F := fun q : ℝ × ℝ => f q.1)
    (hf.comp continuous_fst.continuousOn fun q hq => hq.1)
    (q₀ := (a, (0 : ℝ))) ⟨left_mem_Icc.2 hab, left_mem_Icc.2 le_rfl⟩ (t₀ := s / (2 * π))
    (by rw [mul_div_cancel₀ _ two_pi_pos.ne', hs])
  exact ⟨fun t => r (t, 0), (hr.comp (continuous_id.prodMk continuous_const)).continuousOn,
    fun t ht => (he (t, 0) ⟨ht, left_mem_Icc.2 le_rfl⟩).symm⟩

/-- A segment between points of value `1` has a winding. -/
theorem exists_hasWinding {X : Type*} {W : X → Circle} {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hW : ContinuousOn (W ∘ γ) (Icc a b)) (ha : W (γ a) = 1) (hb : W (γ b) = 1) :
    ∃ n, HasWinding W γ a b n := by
  obtain ⟨θ, hθ, he⟩ := exists_real_lift hab hW
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq
    (((he b (right_mem_Icc.2 hab)).symm.trans hb).trans
      (ha.symm.trans (he a (left_mem_Icc.2 hab))))
  exact ⟨n, θ, hθ, he, by linarith⟩

/-- The winding is unique. -/
theorem HasWinding.unique {X : Type*} {W : X → Circle} {γ : ℝ → X} {a b : ℝ} {n n' : ℤ}
    (hab : a ≤ b) (h : HasWinding W γ a b n) (h' : HasWinding W γ a b n') : n = n' := by
  obtain ⟨θ, hθ, he, hn⟩ := h
  obtain ⟨θ', hθ', he', hn'⟩ := h'
  have hd := eq_of_intValued isPreconnected_Icc (f := fun t => θ t - θ' t) (hθ.sub hθ')
    (fun t ht => by
      obtain ⟨m, hm⟩ := exists_int_of_exp_eq ((he t ht).symm.trans (he' t ht))
      exact ⟨m, by linarith⟩) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  exact_mod_cast (show (n : ℝ) = n' by linarith)

/-- A real function injective around one of its zeros changes sign there. -/
theorem mul_neg_of_injOn {h : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn h (Icc (a - δ) (a + δ))) (hinj : InjOn h (Icc (a - δ) (a + δ)))
    (h0 : h a = 0) : h (a - δ) * h (a + δ) < 0 := by
  rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
  · have h1 := hm (left_mem_Icc.2 (by linarith)) (show a ∈ Icc (a - δ) (a + δ) by
      constructor <;> linarith) (by linarith)
    have h2 := hm (show a ∈ Icc (a - δ) (a + δ) by constructor <;> linarith)
      (right_mem_Icc.2 (by linarith)) (by linarith)
    rw [h0] at h1 h2
    exact mul_neg_of_neg_of_pos h1 h2
  · have h1 := hm (left_mem_Icc.2 (by linarith)) (show a ∈ Icc (a - δ) (a + δ) by
      constructor <;> linarith) (by linarith)
    have h2 := hm (show a ∈ Icc (a - δ) (a + δ) by constructor <;> linarith)
      (right_mem_Icc.2 (by linarith)) (by linarith)
    rw [h0] at h1 h2
    exact mul_neg_of_pos_of_neg h1 h2

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- A segment of a curve in a part, between two points of the dividing disc and off it inside. -/
structure IsPiece (γ : ℝ → M) (i : Fin 3) (a b : ℝ) : Prop where
  lt : a < b
  continuousOn : ContinuousOn γ (Icc a b)
  mapsTo : MapsTo γ (Icc a b) (F.part i ∩ L)
  start_mem : γ a ∈ D'
  end_mem : γ b ∈ D'
  notMem : ∀ t ∈ Ioo a b, γ t ∉ D'

/-- A point of a part off the dividing disc is not in the other part. -/
theorem eq_of_mem_part {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) {x : M} (hxi : x ∈ F.part i)
    (hxj : x ∈ F.part j) (hx : x ∉ D') : i = j := by
  by_contra hne
  refine hx (?_ : x ∈ A' ∩ D').2
  rw [← F.inter_part]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hne
    | exact ⟨hxi, hxj⟩ | exact ⟨hxj, hxi⟩

/-- The dividing disc lies in both parts. -/
theorem mem_part_of_mem {i : Fin 3} (hi : i ≠ 0) {x : M} (hA : x ∈ A') (hx : x ∈ D') :
    x ∈ F.part i := by
  have h : x ∈ F.part 1 ∩ F.part 2 := F.inter_part.ge ⟨hA, hx⟩
  fin_cases i <;> first | exact absurd rfl hi | exact h.1 | exact h.2

/-- A preconnected set of the top side off the dividing disc lies in one part. -/
theorem exists_part_of_isPreconnected {S : Set M} (hS : IsPreconnected S) (hA : S ⊆ A')
    (hD : Disjoint S D') : ∃ i : Fin 3, i ≠ 0 ∧ S ⊆ F.part i := by
  by_cases h1 : S ⊆ F.part 1
  · exact ⟨1, by decide, h1⟩
  refine ⟨2, by decide, fun x hx => ?_⟩
  by_contra h2
  obtain ⟨y, hy, hy1⟩ := not_subset.1 h1
  have hcov : S ⊆ F.part 1 ∪ F.part 2 := hA.trans F.union_part.ge
  obtain ⟨z, hz, hz12⟩ := isPreconnected_closed_iff.1 hS _ _ (F.isClosed_part 1 (by decide))
    (F.isClosed_part 2 (by decide)) hcov ⟨x, hx, (hcov hx).resolve_right h2⟩
    ⟨y, hy, (hcov hy).resolve_left hy1⟩
  exact disjoint_left.1 hD hz (F.inter_part.le hz12).2

/-- Both parts come up to each point of the dividing circle. -/
theorem mem_closure_part {x : M} (hx : x ∈ D') (hxL : x ∈ L) {i : Fin 3} (hi : i ≠ 0) :
    x ∈ closure ((F.part i ∩ L) \ D') := by
  have hoff : ∀ z : ℂ, (∀ m : ℤ, z.re ≠ m / 2) → z ∉ spots := fun z hz ⟨m, _, hm, _⟩ => hz m hm
  have hin : ∀ (k : ℤ) (z : ℂ), (k : ℝ) / 2 < z.re → z.re < (k + 1) / 2 →
      F.chart z ∈ (F.part (stripPart k) ∩ L) \ D' := by
    intro k z h1 h2
    have hne : ∀ m : ℤ, z.re ≠ m / 2 := fun m hm => by
      rw [hm] at h1 h2
      have a : (k : ℝ) < m := by linarith
      have b : (m : ℝ) < k + 1 := by linarith
      have a' : k < m := by exact_mod_cast a
      have b' : m < k + 1 := by exact_mod_cast b
      omega
    exact ⟨⟨F.image_strip k ⟨z, ⟨⟨h1.le, h2.le⟩, hoff z hne⟩, rfl⟩,
      (F.chart_mem (hoff z hne)).1⟩, fun h =>
        ((F.chart_mem_dividing z (hoff z hne)).1 h).elim hne⟩
  -- one of two neighbouring strips is in the part
  have hnb : ∀ k : ℤ, stripPart k = i ∨ stripPart (k - 1) = i := by
    intro k
    unfold stripPart
    rcases Int.even_or_odd k with e | e
    · rw [if_pos e, if_neg (by simpa [parity_simps] using e)]
      fin_cases i <;> simp_all
    · rw [if_neg (Int.not_even_iff_odd.2 e), if_pos (by simpa [parity_simps] using e)]
      fin_cases i <;> simp_all
  by_cases hD : x ∈ D
  · have h0 : (0 : ℂ) ∈ spots := ⟨0, 0, by simp, by simp⟩
    obtain ⟨u, rfl⟩ : x ∈ range (F.bank 0) := by rw [F.range_bank 0 h0]; exact ⟨hD, hxL⟩
    rw [F.bank_mem_dividing 0 h0] at hx
    set θ := Complex.arg (u : ℂ)
    have hu : Circle.exp θ = u := Circle.exp_arg u
    have hcos : cos θ = 0 := by rw [← re_exp, hu, hx]
    obtain ⟨k, hk, σ, hσ, hlo⟩ : ∃ k, stripPart k = i ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ r ∈ Ioo (0 : ℝ) (1 / 2), (k : ℝ) / 2 < σ * r ∧ σ * r < (k + 1) / 2 := by
      rcases hnb 0 with h | h
      · exact ⟨0, h, 1, Or.inl rfl, fun r hr => by
          obtain ⟨a, b⟩ := hr; push_cast; constructor <;> linarith⟩
      · exact ⟨-1, by simpa using h, -1, Or.inr rfl, fun r hr => by
          obtain ⟨a, b⟩ := hr; push_cast; constructor <;> linarith⟩
    set s := sin θ
    have hs : s = 1 ∨ s = -1 := by
      refine sq_eq_one_iff.1 ?_
      have := sin_sq_add_cos_sq θ
      rw [hcos] at this
      linarith
    set v : ℝ → Circle := fun q => Circle.exp (θ - σ * s * q)
    have hv : Continuous v := Circle.exp.continuous.comp (by fun_prop)
    have hre : ∀ q, (v q : ℂ).re = σ * sin q := fun q => by
      rw [show (v q : ℂ).re = cos θ * cos (σ * s * q) + s * sin (σ * s * q) by
        simp only [v, re_exp, cos_sub, s], hcos, zero_mul, zero_add]
      rcases hσ with rfl | rfl <;> rcases hs with hs | hs <;> rw [hs] <;> simp
    have ht : Tendsto (fun q : ℝ => (q, v q)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 u) :=
      tendsto_id.prodMk ((hv.tendsto' 0 u (by simp [v, hu])).mono_left nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto ((F.tendsto_bank 0 h0 u).comp ht) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    rw [comp_apply, ← hk]
    have hsin : 0 < sin q := sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, pi_gt_three])
    obtain ⟨h1, h2⟩ := hlo (q * sin q)
      ⟨mul_pos hq.1 hsin, by nlinarith [hq.1, hq.2, sin_le_one q]⟩
    refine hin k _ ?_ ?_ <;>
      simp only [zero_add, Complex.re_ofReal_mul, hre] <;> linarith
  · obtain ⟨z, hz, rfl⟩ : x ∈ F.chart '' spotsᶜ := by rw [F.image_chart]; exact ⟨hxL, hD⟩
    obtain ⟨m, hm⟩ := (F.chart_mem_dividing z hz).1 hx
    obtain ⟨k, hk, σ, hlo⟩ : ∃ k, stripPart k = i ∧ ∃ σ : ℝ,
        ∀ r ∈ Ioo (0 : ℝ) (1 / 2), (k : ℝ) / 2 < z.re + σ * r ∧ z.re + σ * r < (k + 1) / 2 := by
      rcases hnb m with h | h
      · exact ⟨m, h, 1, fun r hr => by
          obtain ⟨a, b⟩ := hr; rw [hm]; constructor <;> linarith⟩
      · exact ⟨m - 1, h, -1, fun r hr => by
          obtain ⟨a, b⟩ := hr; rw [hm]; push_cast; constructor <;> linarith⟩
    have ht : Tendsto (fun q : ℝ => z + (σ * q : ℝ)) (𝓝[>] 0) (𝓝 z) :=
      ((continuous_const.add (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ((F.continuousAt_chart hz).tendsto.comp ht) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    rw [comp_apply, ← hk]
    obtain ⟨h1, h2⟩ := hlo q hq
    exact hin k _ (by simpa using h1) (by simpa using h2)

/-- **A transverse curve changes parts at the dividing circle.** -/
theorem part_ne_of_crossing {E : Set M} {γ : ℝ → L} (hγ : Continuous γ) {a η : ℝ} (hη : 0 < η)
    (hinj : InjOn γ (Icc (a - η) (a + η))) (hE : ∀ t, (γ t : M) ∈ E) (ha : (γ a : M) ∈ D')
    (hcross : ∃ c : OpenPartialHomeomorph L ℂ, γ a ∈ c.source ∧ c (γ a) = 0 ∧
      c '' ((Subtype.val ⁻¹' E) ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' ((Subtype.val ⁻¹' D') ∩ c.source) = {z | z.re = 0} ∩ c.target)
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (hbefore : ∀ᶠ t in 𝓝[<] a, (γ t : M) ∈ F.part i)
    (hafter : ∀ᶠ t in 𝓝[>] a, (γ t : M) ∈ F.part j) : i ≠ j := by
  rintro rfl
  obtain ⟨c, hc, hc0, hcE, hcD⟩ := hcross
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target 0 (hc0 ▸ c.map_source hc)
  set U := c.source ∩ c ⁻¹' ball 0 r
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  have hre : ∀ y ∈ c.source, (y : M) ∈ D' ↔ (c y).re = 0 := fun y hy => by
    constructor
    · exact fun h => (hcD.le ⟨y, ⟨h, hy⟩, rfl⟩).1
    · intro h
      obtain ⟨y', ⟨hy', hy's⟩, he⟩ := hcD.ge ⟨h, c.map_source hy⟩
      rw [← c.injOn hy's hy he]
      exact hy'
  -- each half lies in one part
  have hhalf : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ y ∈ U, ∀ y' ∈ U, 0 < σ * (c y).re →
      0 < σ * (c y').re → ∀ l, l ≠ 0 → (y : M) ∈ F.part l → (y' : M) ∈ F.part l := by
    intro σ hσ y hy y' hy' hp hp' l hl hyl
    have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < σ * z.re}) := by
      refine (convex_ball _ _).inter ?_
      rcases hσ with rfl | rfl
      · simpa using convex_halfSpace_re_gt (0 : ℝ)
      · simpa using convex_halfSpace_re_lt (0 : ℝ)
    set S := (fun z => (c.symm z : M)) '' (ball (0 : ℂ) r ∩ {z | 0 < σ * z.re})
    have hS : IsPreconnected S := hconv.isPreconnected.image _
      (continuous_subtype_val.comp_continuousOn (c.symm.continuousOn.mono fun z hz => hrt hz.1))
    obtain ⟨l', hl', hsub⟩ := F.exists_part_of_isPreconnected hS
      (by rintro _ ⟨z, -, rfl⟩; exact (F.level_subset (c.symm z).2).2)
      (disjoint_left.2 (by
        rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩ hmem
        have h0 := (hre _ (c.map_target (hrt hz))).1 hmem
        rw [c.right_inv (hrt hz)] at h0
        have hzp' : 0 < σ * z.re := hzp
        simp [h0] at hzp'))
    have hmem : ∀ w ∈ U, 0 < σ * (c w).re → (w : M) ∈ S := fun w hw hwp =>
      ⟨c w, ⟨hw.2, hwp⟩, by simp [c.left_inv hw.1]⟩
    have hyD : (y : M) ∉ D' := fun h => by simp [(hre y hy.1).1 h] at hp
    rw [F.eq_of_mem_part hl hl' hyl (hsub (hmem y hy hp)) hyD]
    exact hsub (hmem y' hy' hp')
  -- a short interval around the crossing
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1
    (hγ.continuousAt.eventually (hU.mem_nhds ⟨hc, show c (γ a) ∈ ball 0 r by simp [hc0, hr]⟩))
  obtain ⟨ε₁, hε₁, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hbefore
  obtain ⟨ε₂, hε₂, hA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hafter
  obtain ⟨δ, hδ, hδη, hδε, hδ₁, hδ₂⟩ : ∃ δ, 0 < δ ∧ δ ≤ η ∧ δ < ε ∧ δ < a - ε₁ ∧ δ < ε₂ - a := by
    obtain ⟨δ, hδ, hlt⟩ := exists_between
      (lt_min (lt_min hη hε) (lt_min (sub_pos.2 hε₁) (sub_pos.2 hε₂)))
    simp only [lt_min_iff] at hlt
    exact ⟨δ, hδ, hlt.1.1.le, hlt.1.2, hlt.2.1, hlt.2.2⟩
  have hIU : ∀ t ∈ Icc (a - δ) (a + δ), γ t ∈ U := fun t ht => hεU (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hIη : Icc (a - δ) (a + δ) ⊆ Icc (a - η) (a + η) :=
    Icc_subset_Icc (by linarith) (by linarith)
  set h : ℝ → ℝ := fun t => (c (γ t)).re
  have hsign : h (a - δ) * h (a + δ) < 0 := by
    refine mul_neg_of_injOn hδ (Complex.continuous_re.comp_continuousOn (c.continuousOn.comp
      hγ.continuousOn fun t ht => (hIU t ht).1)) (fun s hs t ht he => ?_) (by simp [h, hc0])
    refine hinj (hIη hs) (hIη ht) (c.injOn (hIU s hs).1 (hIU t ht).1 (Complex.ext he ?_))
    rw [(hcE.le ⟨γ s, ⟨hE s, (hIU s hs).1⟩, rfl⟩).1, (hcE.le ⟨γ t, ⟨hE t, (hIU t ht).1⟩, rfl⟩).1]
  have hU1 := hIU (a - δ) ⟨le_rfl, by linarith⟩
  have hU2 := hIU (a + δ) ⟨by linarith, le_rfl⟩
  have hP1 : (γ (a - δ) : M) ∈ F.part i := hb ⟨by linarith, by linarith⟩
  have hP2 : (γ (a + δ) : M) ∈ F.part i := hA ⟨by linarith, by linarith⟩
  -- the other part comes in
  obtain ⟨l, hl, hli⟩ : ∃ l : Fin 3, l ≠ 0 ∧ l ≠ i := by
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  obtain ⟨y, hyW, ⟨hyl, hyL⟩, hyD⟩ := mem_closure_iff.1 (F.mem_closure_part ha (γ a).2 hl) W hW
    (hWU.ge ⟨hc, show c (γ a) ∈ ball 0 r by simp [hc0, hr]⟩)
  have hyU : (⟨y, hyL⟩ : L) ∈ U := hWU.le hyW
  have hyne : (c ⟨y, hyL⟩).re ≠ 0 := fun h => hyD ((hre _ hyU.1).2 h)
  have key : ∀ w ∈ U, 0 < (c w).re * (c ⟨y, hyL⟩).re → (w : M) ∈ F.part i → False := by
    intro w hw hp hwi
    have hwl : (w : M) ∈ F.part l := by
      rcases lt_or_gt_of_ne hyne with hn | hn
      · exact hhalf (-1) (Or.inr rfl) _ hyU _ hw (by linarith) (by nlinarith) l hl hyl
      · exact hhalf 1 (Or.inl rfl) _ hyU _ hw (by linarith) (by nlinarith) l hl hyl
    have hwD : (w : M) ∉ D' := fun h => by simp [(hre w hw.1).1 h] at hp
    exact hli (F.eq_of_mem_part hl hi hwl hwi hwD)
  rcases lt_or_gt_of_ne hyne with hn | hn <;>
    rcases lt_or_gt_of_ne (mul_ne_zero_iff.1 hsign.ne).1 with h1 | h1
  · exact key _ hU1 (mul_pos_of_neg_of_neg h1 hn) hP1
  · exact key _ hU2 (mul_pos_of_neg_of_neg (neg_of_mul_neg_right hsign h1.le) hn) hP2
  · exact key _ hU2 (mul_pos (pos_of_mul_neg_right hsign h1.le) hn) hP2
  · exact key _ hU1 (mul_pos h1 hn) hP1

/-- **Zero pieces.** A circle that bounds in the top side and crosses the dividing circle
transversally has two pieces of winding zero. -/
theorem exists_zero_pieces {E : Set M} (W : Fin 3 → M → Circle)
    (hW : ∀ i, i ≠ 0 → ContinuousOn (W i) (F.part i))
    (hW1 : ∀ i, i ≠ 0 → ∀ x ∈ F.part i ∩ D', W i x = 1)
    (g : C(ℝ, closedBall (0 : ℂ) 1)) (k : C(closedBall (0 : ℂ) 1, M)) (hg : Periodic g 1)
    (hk : ∀ z, k z ∈ A') (hL : ∀ t, k (g t) ∈ L) (hE : ∀ t, k (g t) ∈ E)
    (hinj : InjOn (k ∘ g) (Ico 0 1))
    (hcross : ∀ x : L, (x : M) ∈ E → (x : M) ∈ D' → ∃ c : OpenPartialHomeomorph L ℂ,
      x ∈ c.source ∧ c x = 0 ∧
        c '' ((Subtype.val ⁻¹' E) ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
        c '' ((Subtype.val ⁻¹' D') ∩ c.source) = {z | z.re = 0} ∩ c.target)
    {n : ℕ} {ν : ℕ → ℝ} (hn : 0 < n) (hν : StrictMono ν) (hνn : ∀ i, ν (i + n) = ν i + 1)
    (hνD : ∀ i, k (g (ν i)) ∈ D') (hνoff : ∀ i, ∀ t ∈ Ioo (ν i) (ν (i + 1)), k (g t) ∉ D') :
    ∃ j j', j < n ∧ j' < n ∧ j ≠ j' ∧ ∀ q, q = j ∨ q = j' → ∃ i : Fin 3, i ≠ 0 ∧
      F.IsPiece (k ∘ g) i (ν q) (ν (q + 1)) ∧
      HasWinding (W i) (k ∘ g) (ν q) (ν (q + 1)) 0 := by
  classical
  have h12 : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 := by decide
  have hperk : Periodic (k ∘ g) 1 := fun t => congrArg k (hg t)
  set γ : ℝ → L := fun t => ⟨k (g t), hL t⟩
  have hγ : Continuous γ := (k.continuous.comp g.continuous).subtype_mk _
  -- the part of a segment
  set σ : ℕ → Bool := fun q => decide (k (g ((ν q + ν (q + 1)) / 2)) ∈ F.part 1)
  set p : Bool → Fin 3 := fun b => bif b then 1 else 2
  have hp0 : ∀ b, p b ≠ 0 := by decide
  have hσper : Periodic σ n := fun q => by
    simp only [σ]
    rw [show q + n + 1 = q + 1 + n by omega, hνn, hνn,
      show (ν q + 1 + (ν (q + 1) + 1)) / 2 = (ν q + ν (q + 1)) / 2 + 1 by ring, hg]
  have hseg : ∀ q, ∀ t ∈ Ioo (ν q) (ν (q + 1)), k (g t) ∈ F.part (p (σ q)) := by
    intro q
    obtain ⟨i, hi, hsub⟩ := F.exists_part_of_isPreconnected
      (isPreconnected_Ioo.image _ (k.continuous.comp g.continuous).continuousOn)
      (by rintro _ ⟨t, -, rfl⟩; exact hk _ : (fun t => k (g t)) '' Ioo (ν q) (ν (q + 1)) ⊆ A')
      (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hνoff q t ht))
    have hlt := hν (Nat.lt_succ_self q)
    have hmid : (ν q + ν (q + 1)) / 2 ∈ Ioo (ν q) (ν (q + 1)) := by constructor <;> linarith
    suffices p (σ q) = i by rw [this]; exact fun t ht => hsub ⟨t, ht, rfl⟩
    rcases h12 i hi with rfl | rfl
    · have h1 : k (g ((ν q + ν (q + 1)) / 2)) ∈ F.part 1 := hsub ⟨_, hmid, rfl⟩
      simp [σ, p, h1]
    · have : k (g ((ν q + ν (q + 1)) / 2)) ∉ F.part 1 := fun h1 =>
        absurd (F.eq_of_mem_part (by decide) hi h1 (hsub ⟨_, hmid, rfl⟩) (hνoff q _ hmid))
          (by decide)
      simp [σ, p, this]
  have hlocinj : ∀ a : ℝ, InjOn γ (Icc (a - 1 / 4) (a + 1 / 4)) := by
    intro a x hx y hy h
    have hfr : ∀ t, k (g (Int.fract t)) = k (g t) := fun t => by
      have := hperk.sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one, Int.self_sub_floor] at this
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      (show k (g (Int.fract x)) = k (g (Int.fract y)) by
        rw [hfr, hfr]; exact congrArg Subtype.val h))
    have hz1 : |(z : ℝ)| < 1 := by
      rw [← hz, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hz0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz1)
    rw [hz0, Int.cast_zero] at hz
    linarith
  have halt : ∀ q, σ q ≠ σ (q + 1) := by
    intro q he
    have h1 := hν (Nat.lt_succ_self q)
    have h2 := hν (Nat.lt_succ_self (q + 1))
    refine F.part_ne_of_crossing hγ (by norm_num : (0 : ℝ) < 1 / 4) (hlocinj _) hE (hνD (q + 1))
      (hcross _ (hE _) (hνD (q + 1))) (hp0 (σ q)) (hp0 (σ (q + 1))) ?_ ?_ (congrArg p he)
    · filter_upwards [Ioo_mem_nhdsLT h1] with t ht using hseg q t ht
    · filter_upwards [Ioo_mem_nhdsGT h2] with t ht using hseg (q + 1) t ht
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    exact halt 0 (hσper 0).symm
  -- the pieces
  have hpiece : ∀ q, F.IsPiece (k ∘ g) (p (σ q)) (ν q) (ν (q + 1)) := fun q =>
    ⟨hν (Nat.lt_succ_self q), (k.continuous.comp g.continuous).continuousOn, fun t ht => by
      refine ⟨?_, hL t⟩
      rcases ht.1.eq_or_lt with e | e
      · exact F.mem_part_of_mem (hp0 _) (hk _) (e ▸ hνD q)
      rcases ht.2.eq_or_lt with e' | e'
      · exact F.mem_part_of_mem (hp0 _) (hk _) (e' ▸ hνD (q + 1))
      · exact hseg q t ⟨e, e'⟩, hνD q, hνD (q + 1), hνoff q⟩
  choose w hw using fun q => exists_hasWinding (W := W (p (σ q))) (hpiece q).lt.le
    ((hW _ (hp0 _)).comp (hpiece q).continuousOn fun t ht => ((hpiece q).mapsTo ht).1)
    (hW1 _ (hp0 _) _ ⟨((hpiece q).mapsTo (left_mem_Icc.2 (hpiece q).lt.le)).1, hνD q⟩)
    (hW1 _ (hp0 _) _ ⟨((hpiece q).mapsTo (right_mem_Icc.2 (hpiece q).lt.le)).1, hνD (q + 1)⟩)
  -- the word
  let s : ℕ → Σ _ : Bool, Multiplicative ℤ := fun q => ⟨σ q, Multiplicative.ofAdd (w (q % n))⟩
  have hsper : Periodic s n := fun q => by simp only [s, hσper q, Nat.add_mod_right]
  let kA : C(closedBall (0 : ℂ) 1, A') := ⟨fun z => ⟨k z, hk z⟩, k.continuous.subtype_mk _⟩
  let eA : C(ℝ, A') := kA.comp g
  let ofB : Bool → Multiplicative ℤ →* Monoid.CoprodI (fun _ : Bool => Multiplicative ℤ) :=
    fun b => Monoid.CoprodI.of (M := fun _ : Bool => Multiplicative ℤ) (i := b)
  obtain ⟨Φ, hΦ, hval⟩ := VanKampen.exists_isCocycleOn_pieces
    (P := (Subtype.val : A' → M) ⁻¹' F.part 1) (Q := Subtype.val ⁻¹' F.part 2)
    (W := W 1 ∘ Subtype.val) (W' := W 2 ∘ Subtype.val)
    ((F.isClosed_part 1 (by decide)).preimage continuous_subtype_val)
    ((F.isClosed_part 2 (by decide)).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => F.union_part.ge x.2)
    ((hW 1 (by decide)).comp continuous_subtype_val.continuousOn fun x hx => hx)
    ((hW 2 (by decide)).comp continuous_subtype_val.continuousOn fun x hx => hx)
    (fun x hx => hW1 1 (by decide) _ ⟨hx.1, (F.inter_part.le hx).2⟩)
    (fun x hx => hW1 2 (by decide) _ ⟨hx.2, (F.inter_part.le hx).2⟩)
    (ofB true (Multiplicative.ofAdd 1)) (ofB false (Multiplicative.ofAdd 1))
  have hzpow : ∀ (b : Bool) (m : ℤ), ofB b (Multiplicative.ofAdd 1) ^ m =
      ofB b (Multiplicative.ofAdd m) := fun b m => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hblock : ∀ q < n, Φ _ _ ((Path.segment (ν q) (ν (q + 1))).map eA.continuous) =
      ofB (s q).1 (s q).2 := by
    intro q hq
    obtain ⟨θ, hθ, hθW, hθn⟩ := hw q
    have hline : ∀ r : unitInterval, Path.segment (ν q) (ν (q + 1)) r ∈ Icc (ν q) (ν (q + 1)) :=
      fun r => by
        rw [← segment_eq_Icc (hpiece q).lt.le (𝕜 := ℝ), ← Path.range_segment]
        exact mem_range_self r
    have hboth : ∀ m, (eA (ν m) : A') ∈
        (Subtype.val : A' → M) ⁻¹' F.part 1 ∩ Subtype.val ⁻¹' F.part 2 := fun m =>
      ⟨F.mem_part_of_mem (by decide) (hk _) (hνD m), F.mem_part_of_mem (by decide) (hk _) (hνD m)⟩
    obtain ⟨hPv, hQv⟩ := hval ((Path.segment (ν q) (ν (q + 1))).map eA.continuous)
      (fun r => θ (Path.segment (ν q) (ν (q + 1)) r)) (w q)
      (hθ.comp_continuous (Path.segment _ _).continuous hline) (hboth q) (hboth (q + 1))
      (by simpa using hθn)
    show _ = ofB (σ q) (Multiplicative.ofAdd (w (q % n)))
    rw [Nat.mod_eq_of_lt hq]
    have hmem := (hpiece q).mapsTo
    cases hb : σ q <;> rw [hb] at hθW hmem
    · exact (hQv (fun r => (hmem (hline r)).1) fun r => hθW _ (hline r)).trans (hzpow _ _)
    · exact (hPv (fun r => (hmem (hline r)).1) fun r => hθW _ (hline r)).trans (hzpow _ _)
  have hword : ((List.range n).map fun q => ofB (s q).1 (s q).2).prod = 1 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    rw [List.map_congr_left fun q hq => (hblock q (List.mem_range.1 hq)).symm,
      hΦ.prod_segments eA ν n]
    refine hΦ.segment_of_factor g kA ?_
    have := hνn 0
    rw [zero_add] at this
    rw [this, hg]
  obtain ⟨j, j', hj, hj', hne, h1, h2⟩ :=
    Monoid.CoprodI.exists_two_syllables_eq_one hn2 s hsper halt hword
  refine ⟨j, j', hj, hj', hne, fun q hq => ⟨p (σ q), hp0 _, hpiece q, ?_⟩⟩
  have hz : w q = 0 := by
    rcases hq with rfl | rfl
    · simpa [s, Nat.mod_eq_of_lt hj] using h1
    · simpa [s, Nat.mod_eq_of_lt hj'] using h2
  exact hz ▸ hw q

/-- **The intersection bound.** A simple essential piece of winding zero is met by every piece
of winding `k` at least `|k| - 1` times. -/
theorem natAbs_winding_le_encard_inter_add_one {i : Fin 3} {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hG : ContinuousOn G (F.part i ∩ L))
    (hG1 : ∀ x ∈ F.part i ∩ L, G x = 1 ↔ x ∈ D') (hGinj : InjOn G ((F.part i ∩ L) \ D'))
    (hR : ContinuousOn R (F.part i ∩ L)) (hR0 : ∀ x ∈ F.part i ∩ D' ∩ L, R x = 0)
    (hWG : ∀ x ∈ F.part i ∩ L,
      W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i)
    (hcop : IsCoprime (α i) (β i)) {γ : ℝ → M} {a b : ℝ} (h : F.IsPiece γ i a b)
    (hinj : InjOn γ (Ioo a b)) (h0 : HasWinding W γ a b 0) {θ : ℝ → ℂ}
    (hθ : ContinuousOn θ (Icc a b))
    (hθG : ∀ t ∈ Icc a b,
      G (γ t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)))
    (hne : θ a ≠ θ b) {γ' : ℝ → M} {a' b' : ℝ} (h' : F.IsPiece γ' i a' b')
    (hinj' : InjOn γ' (Ioo a' b')) {k : ℤ} (hk : HasWinding W γ' a' b' k) :
    (k.natAbs : ℕ∞) ≤ (γ '' Ioo a b ∩ γ' '' Ioo a' b').encard + 1 := by
  have hexp : ∀ (t : ℝ) (n : ℤ), Circle.exp t ^ n = Circle.exp (n * t) := fun t n => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  set T : ℂ → Circle × Circle := fun z => (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))
  have hT : ∀ (z : ℂ) (m n : ℤ), T (z + (m + n * Complex.I)) = T z := fun z m n => by
    simp [T, exp_two_pi_add_intCast]
  -- the lattice vector and the winding of a lifted piece
  have hvec : ∀ {e : ℝ → M} {u v : ℝ}, F.IsPiece e i u v → ∀ {φ : ℝ → ℂ},
      ContinuousOn φ (Icc u v) → (∀ t ∈ Icc u v, G (e t) = T (φ t)) →
      ∃ m n : ℤ, φ v = φ u + (m + n * Complex.I) ∧
        ∀ k, HasWinding W e u v k → k = α i * m + β i * n := by
    intro e u v he φ hφ hφG
    have hu := left_mem_Icc.2 he.lt.le
    have hv := right_mem_Icc.2 he.lt.le
    have huv : T (φ v) = T (φ u) := by
      rw [← hφG v hv, ← hφG u hu, (hG1 _ (he.mapsTo hv)).2 he.end_mem,
        (hG1 _ (he.mapsTo hu)).2 he.start_mem]
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (congrArg Prod.fst huv)
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (congrArg Prod.snd huv)
    refine ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn]), fun k hk => hk.unique he.lt.le
      ⟨fun t => R (e t) + α i * (φ t).re + β i * (φ t).im, ?_, fun t ht => ?_, ?_⟩⟩
    · exact ((hR.comp he.continuousOn he.mapsTo).add
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hφ))).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hφ))
    · rw [hWG _ (he.mapsTo ht), hφG t ht, hexp, hexp, ← Circle.exp_add, ← Circle.exp_add]
      congr 1
      ring
    · dsimp only
      rw [hR0 _ ⟨⟨(he.mapsTo hu).1, he.start_mem⟩, (he.mapsTo hu).2⟩,
        hR0 _ ⟨⟨(he.mapsTo hv).1, he.end_mem⟩, (he.mapsTo hv).2⟩]
      push_cast
      rw [hm, hn]
      ring
  obtain ⟨m, n, hmn, hwin⟩ := hvec h hθ hθG
  obtain ⟨θ₁, hθ₁, hθ₁e⟩ := exists_real_lift h'.lt.le (f := fun t => (G (γ' t)).1)
    (continuous_fst.comp_continuousOn (hG.comp h'.continuousOn h'.mapsTo))
  obtain ⟨θ₂, hθ₂, hθ₂e⟩ := exists_real_lift h'.lt.le (f := fun t => (G (γ' t)).2)
    (continuous_snd.comp_continuousOn (hG.comp h'.continuousOn h'.mapsTo))
  set θ' : ℝ → ℂ := fun t => θ₁ t + θ₂ t * Complex.I
  have hθ' : ContinuousOn θ' (Icc a' b') := by fun_prop
  have hθ'G : ∀ t ∈ Icc a' b', G (γ' t) = T (θ' t) := fun t ht => by
    refine Prod.ext ?_ ?_
    · simpa [T, θ'] using hθ₁e t ht
    · simpa [T, θ'] using hθ₂e t ht
  obtain ⟨m', n', hmn', hwin'⟩ := hvec h' hθ' hθ'G
  have hk' := hwin' k hk
  have hz := hwin 0 h0
  obtain ⟨u, v, huv⟩ := hcop
  set j : ℤ := v * m - u * n
  have hm : m = j * β i := by simp only [j]; linear_combination (-m) * huv - u * hz
  have hn : n = j * -α i := by simp only [j]; linear_combination (-n) * huv - v * hz
  have hj0 : j ≠ 0 := fun e => hne (by rw [hmn, hm, hn, e]; simp)
  -- the reparametrised lifts and where they meet the lattice
  have hpar : ∀ {p q : ℝ}, p < q → ∀ t ∈ Icc (0 : ℝ) 1, p + (q - p) * t ∈ Icc p q :=
    fun hpq t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hparo : ∀ {p q : ℝ}, p < q → ∀ t ∈ Ioo (0 : ℝ) 1, p + (q - p) * t ∈ Ioo p q :=
    fun hpq t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  set c : ℝ → ℂ := fun t => θ (a + (b - a) * t) - θ a
  set c' : ℝ → ℂ := fun t => θ' (a' + (b' - a') * t) - θ' a'
  have hc : ContinuousOn c (Icc 0 1) :=
    (hθ.comp (by fun_prop) (hpar h.lt)).sub continuousOn_const
  have hc' : ContinuousOn c' (Icc 0 1) :=
    (hθ'.comp (by fun_prop) (hpar h'.lt)).sub continuousOn_const
  have hTsub : ∀ {z p : ℂ}, T p = 1 → T (z - p) = T z := fun {z p} hp => by
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [T, Prod.fst_one, Prod.snd_one] at h1 h2
    simp [T, mul_sub, Circle.exp_sub, h1, h2]
  have hGc : ∀ {e : ℝ → M} {p q : ℝ}, F.IsPiece e i p q → ∀ {φ : ℝ → ℂ},
      (∀ t ∈ Icc p q, G (e t) = T (φ t)) → ∀ t ∈ Icc (0 : ℝ) 1,
        T (φ (p + (q - p) * t) - φ p) = G (e (p + (q - p) * t)) := by
    intro e p q he φ hφ t ht
    have hp := left_mem_Icc.2 he.lt.le
    rw [hTsub (by rw [← hφ p hp, (hG1 _ (he.mapsTo hp)).2 he.start_mem]),
      hφ _ (hpar he.lt t ht)]
  have hout : ∀ {e : ℝ → M} {p q : ℝ}, F.IsPiece e i p q → ∀ t ∈ Ioo (0 : ℝ) 1,
      e (p + (q - p) * t) ∈ (F.part i ∩ L) \ D' ∧ G (e (p + (q - p) * t)) ≠ 1 := by
    intro e p q he t ht
    have hin := he.mapsTo (hpar he.lt t (Ioo_subset_Icc_self ht))
    have hoff := he.notMem _ (hparo he.lt t ht)
    exact ⟨⟨hin, hoff⟩, fun h1 => hoff ((hG1 _ hin).1 h1)⟩
  have hT0 : ∀ m n : ℤ, T ((m : ℂ) + n * Complex.I) = 1 := fun m n => by
    rw [← zero_add ((m : ℂ) + _), hT]
    ext1 <;> simp [T]
  have hj : j = 1 ∨ j = -1 := by
    refine Jordan.eq_one_or_neg_one_of_simple_loop hc (p := β i) (q := -α i) rfl ?_ hj0 ?_ ?_
    · intro e
      have h1 := congrArg Complex.re e
      have h2 := congrArg Complex.im e
      simp at h1 h2
      simp [h1, h2] at huv
    · simp only [c, mul_one, add_sub_cancel, mul_zero, add_zero, sub_self, zero_add, hmn,
        add_sub_cancel_left, hm, hn]
      push_cast
      ring
    intro s hs t ht p q hst
    have hTst : T (c s) = T (c t) := by rw [hst, hT]
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · refine absurd ?_ (hout h t ⟨ht0, ht.2⟩).2
      rw [← hGc h hθG t (Ico_subset_Icc_self ht), ← hTst]
      simp [c, T]
    · refine absurd ?_ (hout h s ⟨hs0, hs.2⟩).2
      rw [← hGc h hθG s (Ico_subset_Icc_self hs), hTst]
      simp [c, T]
    · rw [hGc h hθG s (Ico_subset_Icc_self hs), hGc h hθG t (Ico_subset_Icc_self ht)] at hTst
      have := hinj (hparo h.lt s ⟨hs0, hs.2⟩) (hparo h.lt t ⟨ht0, ht.2⟩)
        (hGinj (hout h s ⟨hs0, hs.2⟩).1 (hout h t ⟨ht0, ht.2⟩).1 hTst)
      exact mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (add_left_cancel this)
  have hbound := Jordan.natAbs_det_le_encard_interior_add_one hc hc' (a := (m, n)) (b := (m', n'))
    (by simp [c]) (by simp [c']) (by simp [c, hmn]) (by simp [c', hmn'])
    (by
      rw [hm, hn]
      rcases hj with e | e <;> rw [e]
      · simpa using (IsCoprime.symm ⟨u, v, huv⟩).neg_right
      · simpa using (IsCoprime.symm ⟨u, v, huv⟩).neg_left)
    (fun t ht p q e => (hout h t ht).2 (by
      rw [← hGc h hθG t (Ioo_subset_Icc_self ht)]; exact (congrArg T e).trans (hT0 p q)))
    (fun t ht p q e => (hout h' t ht).2 (by
      rw [← hGc h' hθ'G t (Ioo_subset_Icc_self ht)]; exact (congrArg T e).trans (hT0 p q)))
  have hdet : (m * n' - n * m').natAbs = k.natAbs := by
    rw [show m * n' - n * m' = j * k by rw [hk', hm, hn]; ring, Int.natAbs_mul]
    rcases hj with e | e <;> simp [e]
  rw [hdet] at hbound
  refine hbound.trans (add_le_add ?_ le_rfl)
  set S := {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
    ∃ p r : ℤ, c q.1 = c' q.2 + (p + r * Complex.I)}
  have hmeet : ∀ q ∈ S, γ (a + (b - a) * q.1) = γ' (a' + (b' - a') * q.2) := by
    rintro q ⟨h1, h2, p, r, e⟩
    refine hGinj (hout h _ h1).1 (hout h' _ h2).1 ?_
    rw [← hGc h hθG _ (Ioo_subset_Icc_self h1), ← hGc h' hθ'G _ (Ioo_subset_Icc_self h2)]
    exact (congrArg T e).trans (hT _ p r)
  have hin : InjOn (fun q : ℝ × ℝ => γ (a + (b - a) * q.1)) S := by
    intro q hq q' hq' e
    have e1 := hinj (hparo h.lt _ hq.1) (hparo h.lt _ hq'.1) e
    have e2 := hinj' (hparo h'.lt _ hq.2.1) (hparo h'.lt _ hq'.2.1)
      ((hmeet q hq).symm.trans (e.trans (hmeet q' hq')))
    exact Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (add_left_cancel e1))
      (mul_left_cancel₀ (sub_ne_zero.2 h'.lt.ne') (add_left_cancel e2))
  rw [← hin.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨_, hparo h.lt _ hq.1, rfl⟩, ⟨_, hparo h'.lt _ hq.2.1, (hmeet q hq).symm⟩⟩

end LevelFrame

end Manifold3.SeifertIsotopy
