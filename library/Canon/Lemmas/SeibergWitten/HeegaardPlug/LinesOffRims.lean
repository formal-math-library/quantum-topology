/-
The lines of the fields of a plug off the lines of the Heegaard curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallBalls

/-!
# The lines off the rims

The handles of a thinning sequence of fields shrink to the zeros. So the lines of these fields are
the lines of the pages, unless they come near a zero. Those that stay off the first parts of the
lines that begin at a zero, and off the last parts of those that end at one, leave the plug.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.eventually_exists_mem_outside`: the lines off the rims.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A time behind the pages has a distance from their ends. -/
private theorem exists_mem_Ioo {T t : ℝ} (ht : t ∈ Ioo 2 (T + 1)) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, t ∈ Ioo (2 + ε) (T + 1 - ε) := by
  obtain ⟨ε, hε, h⟩ := exists_between (lt_min one_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  exact ⟨ε, ⟨hε, h1⟩, by linarith, by linarith⟩

/-- The exponential of a complex time does not change with multiples of `T`. -/
private theorem exp_add_mul {T : ℝ} (hT : T ≠ 0) (h t : ℝ) (k : ℤ) :
    exp (2 * π / T * (h + (t + k * T : ℝ) * I)) = exp (2 * π / T * (h + t * I)) := by
  refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  have h1 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  push_cast
  field_simp
  ring

/-- Each number but zero is the exponential of a complex time. -/
private theorem exists_eq_exp {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    ∃ h : ℝ, ∃ t ∈ Ico 1 (T + 1), z = exp (2 * π / T * (h + t * I)) := by
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  set w : ℂ := T / (2 * π) * log z with hw
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hT w.im 1
  rw [zsmul_eq_mul] at hk
  refine ⟨w.re, w.im + k * T, by rwa [add_comm T], ?_⟩
  have h1 : 2 * π / T * w = log z := by
    rw [hw]
    field_simp
  rw [exp_add_mul hT.ne', re_add_im, h1, exp_log hz]

/-- The points with a complex time in an interval form an open set. -/
private theorem eventually_exists_eq_exp {M : Type*} [TopologicalSpace M] {T : ℝ} (hT : 0 < T)
    {W : M → ℂ} (hW : Continuous W) {x : M} {h t α β : ℝ} (ht : t ∈ Ioo α β)
    (hx : W x = exp (2 * π / T * (h + t * I))) :
    ∀ᶠ y in 𝓝 x, ∃ h : ℝ, ∃ t ∈ Ioo α β, W y = exp (2 * π / T * (h + t * I)) := by
  have h1 : (2 * π / T : ℂ) ≠ 0 := by
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    have := Real.pi_ne_zero
    simp [this, hT']
  have h2 := (isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ h1).isOpenMap) _
    ((isOpen_Ioo (a := α) (b := β)).preimage continuous_im)
  have h3 := hW.continuousAt.eventually_mem (h2.mem_nhds ⟨h + t * I, by simpa using ht, hx.symm⟩)
  filter_upwards [h3] with y ⟨w, hw, hy⟩
  exact ⟨w.re, w.im, hw, by rw [re_add_im]; exact hy.symm⟩

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- Fields that are equal off a set have the same trajectories there. -/
private theorem eqOn_of_notMem [T2Space M] {F G : ExactField o} {A : Set M}
    (h : ∀ x ∉ A, (∀ k, G.frame k x = F.frame k x) ∧ G.field x = F.field x) {γ δ : ℝ → M}
    (hγ : G.IsTrajectory γ) {α β t₀ : ℝ} (ht₀ : t₀ ∈ Ioo α β)
    (hδ : IsMIntegralCurveOn δ (fun x => F.vector (F.field x) x) (Ioo α β))
    (hA : ∀ t ∈ Ioo α β, δ t ∉ A) (h0 : γ t₀ = δ t₀) : EqOn γ δ (Ioo α β) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀
    (G.contMDiff_vector.of_le (by norm_num)) (hγ.isMIntegralCurveOn _) (fun t ht => ?_) h0
  have h1 : G.vector (G.field (δ t)) (δ t) = F.vector (F.field (δ t)) (δ t) := by
    simp only [ExactField.vector, (h _ (hA t ht)).1, (h _ (hA t ht)).2]
  rw [h1]
  exact hδ t ht

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- The sets that shrink with the handles do not meet the pages behind the plug. -/
private theorem IsShrinking.eventually_disjoint_slice (hA : IsShrinking F A) (hT : 6 < T) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo (2 + ε) (T + 1 - ε), Disjoint (A n) ((F 0).slice t) := by
  filter_upwards [hA.eventually_time ε hε] with n hn t ht
  refine disjoint_left.2 fun x hx hxt => ?_
  obtain ⟨t₁, ht₁, h1⟩ := hn x hx
  obtain ⟨h, t₂, ht₂, h2⟩ := (F 0).exists_winding_eq (by linarith) (s := t) (t := t)
    (mem_iUnion₂.2 ⟨t, ⟨le_rfl, le_rfl⟩, hxt⟩) (h1 ▸ exp_ne_zero _)
  have h3 : t₁ < t ∧ t - t₁ < T := by
    rcases ht₁ with h3 | h3 <;> rw [abs_lt] at h3 <;> constructor <;>
      linarith [ht.1, ht.2, h3.1, h3.2]
  rw [ht₂.2.antisymm ht₂.1] at h2
  refine h3.1.ne (eq_of_exp_eq (h := 0) (by linarith) ?_
    ((by rw [h1, ofReal_zero, zero_add] : _ = _).symm.trans h2))
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 h3.1)]
  exact h3.2

/-- The lines behind the pages leave the plug. -/
private theorem IsShrinking.eventually_exists_mem_outside [T2Space M] [CompactSpace M]
    (hA : IsShrinking F A) (hF : IsThinning F) (hT : 6 < T) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∀ᶠ n in atTop, ∀ G : ExactField o, (∀ x ∉ A n, (∀ k, G.frame k x = (F n).frame k x) ∧
      G.field x = (F n).field x) → ∀ γ, G.IsTrajectory γ → ∀ s h : ℝ, ∀ t ∈ Ioo (2 + ε) (T + 1 - ε),
        (F 0).winding (γ s) = exp (2 * π / T * (h + t * I)) → ∃ s, γ s ∈ (F 0).outside := by
  filter_upwards [hA.eventually_disjoint_slice hT hε.1] with n hn G hG γ hγ s h t ht hs
  obtain ⟨δ, hδ, hδ0⟩ := (F n).exists_isTrajectory (γ s)
  have hW : (F n).winding = (F 0).winding := hF.winding_eq n
  have hsl (t : ℝ) : (F n).slice t = (F 0).slice t := by rw [PlugField.slice, hW, PlugField.slice]
  have h1 (r : ℝ) (hr : t + r ∈ Ioo (2 + ε) (T + 1 - ε)) :
      (F 0).winding (δ r) = exp (2 * π / T * (h + (t + r : ℝ) * I)) := by
    have h1 := (F n).winding_flow (hA.isClosed n) ((hA.handles_subset n).trans interior_subset)
      (fun t ht => hsl t ▸ hn t ht) hδ ht hr (by rw [hδ0, hsl]; exact PlugField.mem_slice hs)
    rw [hW, hδ0, hs, ← exp_add] at h1
    rw [h1]
    push_cast
    ring_nf
  have h2 : ∀ r ∈ Ioo (2 + ε - t) (T + 1 - ε - t), t + r ∈ Ioo (2 + ε) (T + 1 - ε) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h3 := eqOn_of_notMem hG (hγ.comp_add s) (α := 2 + ε - t) (β := T + 1 - ε - t) (t₀ := 0)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hδ.isMIntegralCurveOn _)
    (fun r hr h => disjoint_left.1 (hn _ (h2 r hr)) h (PlugField.mem_slice (h1 r (h2 r hr))))
    (by simp [hδ0])
  have h4 : 3 - t ∈ Ioo (2 + ε - t) (T + 1 - ε - t) := ⟨by linarith [hε.2], by linarith [hε.2]⟩
  refine ⟨3 - t + s, ?_⟩
  have h5 := h1 _ (h2 _ h4)
  rw [← h3 h4, add_sub_cancel] at h5
  obtain ⟨q, hq, hq3, h6⟩ := (F 0).exists_back_eq hT (s := 3) (t := 3) (by norm_num) (by linarith)
    ((F 0).mem_slab ⟨le_rfl, le_rfl⟩ h5) (h5 ▸ exp_ne_zero _)
  exact ⟨q, ⟨trivial, by linarith [hq3.1], by linarith [hq3.2]⟩, h6⟩

/-- The trajectories near a part of a line of the pages run along lines of the pages. -/
private theorem IsShrinking.eventually_apply_add_eq_page [T2Space M] (hA : IsShrinking F A)
    (hF : IsThinning F) (hT : 0 < T) {p : S} {u₁ u₂ : ℝ}
    (h : ∀ u ∈ Icc u₁ u₂, (p, u) ∈ (F 0).page.source) :
    ∀ᶠ r in atTop ×ˢ 𝓝 p, ∀ G : ExactField o, (∀ x ∉ A r.1, (∀ k, G.frame k x = (F r.1).frame k x) ∧
      G.field x = (F r.1).field x) → ∀ γ, G.IsTrajectory γ → ∀ s, ∀ t ∈ Ioo u₁ u₂,
        γ s = (F 0).page (r.2, t) → ∀ u ∈ Ioo u₁ u₂,
          (r.2, u) ∈ (F 0).page.source ∧ γ (s + (u - t)) = (F 0).page (r.2, u) := by
  have h1 : ∀ᶠ r in atTop ×ˢ 𝓝 p, ∀ u ∈ Icc u₁ u₂,
      (r.2, u) ∈ (F 0).page.source ∧ (F 0).page (r.2, u) ∉ A r.1 := by
    have h1 := isCompact_Icc.mem_prod_nhdsSet_of_forall (K := Icc u₁ u₂) (l := atTop ×ˢ 𝓝 p)
      (s := {x | (x.1.2, x.2) ∈ (F 0).page.source ∧ (F 0).page (x.1.2, x.2) ∉ A x.1.1})
      fun u hu => by
        have h2 : Tendsto (fun x : (ℕ × S) × ℝ => (x.1.2, x.2)) ((atTop ×ˢ 𝓝 p) ×ˢ 𝓝 u)
          (𝓝 (p, u)) := (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
        exact (h2.eventually ((F 0).page.open_source.mem_nhds (h u hu))).and
          (((tendsto_fst.comp tendsto_fst).prodMk
            (((F 0).page.continuousAt (h u hu)).tendsto.comp h2)).eventually
              (hA.eventually_notMem _ (.inl (.inl ((F 0).page.map_source (h u hu))))))
    exact (Filter.Eventually.curry h1).mono fun r hr => hr.self_of_nhdsSet
  filter_upwards [h1] with r hr G hG γ hγ s t ht hs u hu
  refine ⟨(hr u (Ioo_subset_Icc_self hu)).1, ?_⟩
  have hp : (F r.1).page = (F 0).page := hF.page_eq r.1
  have h2 : IsMIntegralCurveOn (fun v => (F 0).page (r.2, v))
      (fun x => (F r.1).vector ((F r.1).field x) x) (Ioo u₁ u₂) := fun v hv => by
    obtain ⟨h3, h4⟩ := hr v (Ioo_subset_Icc_self hv)
    have h5 := PlugField.mfderiv_page (F := F r.1) hT (hp ▸ h3) fun h5 =>
      h4 (interior_subset (hA.handles_subset _ (hp ▸ h5)))
    rw [hp] at h5
    have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (r.2, s)) v
        ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) := (hasMFDerivAt_const r.2 v).prodMk (hasMFDerivAt_id v)
    exact (((F 0).isSmoothChart_page.mdifferentiable.mdifferentiableAt h3).hasMFDerivAt.comp v
      h6).hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring
        (h5.trans (one_smul ℝ _).symm))
  have h3 := eqOn_of_notMem hG (hγ.comp_add (s - t)) ht h2
    (fun v hv => (hr v (Ioo_subset_Icc_self hv)).2) (by simpa using hs)
  exact (congrArg γ (by ring)).trans (h3 hu)

/-- The trajectories near a part of a line of the pages that leads behind them leave the plug. -/
private theorem IsShrinking.eventually_exists_mem_outside_of_page [T2Space M] [CompactSpace M]
    (hA : IsShrinking F A) (hF : IsThinning F) (hT : 6 < T) {q : S × ℝ} {u₁ u₂ u : ℝ} (k : ℤ)
    (h : ∀ u ∈ Icc u₁ u₂, (q.1, u) ∈ (F 0).page.source) (hq : q.2 ∈ Ioo u₁ u₂)
    (hu : u ∈ Ioo u₁ u₂) (hk : u + k * T ∈ Ioo 2 (T + 1)) :
    ∀ᶠ r in atTop ×ˢ 𝓝 ((F 0).page q), ∀ G : ExactField o, (∀ x ∉ A r.1,
      (∀ k, G.frame k x = (F r.1).frame k x) ∧ G.field x = (F r.1).field x) →
        ∀ γ, G.IsTrajectory γ → γ 0 = r.2 → ∃ t, γ t ∈ (F 0).outside := by
  obtain ⟨ε, hε, hk⟩ := exists_mem_Ioo hk
  have hqs : q ∈ (F 0).page.source := h q.2 (Ioo_subset_Icc_self hq)
  have h1 := (F 0).page.map_source hqs
  have h2 := ((F 0).page.continuousAt_symm h1).tendsto
  rw [(F 0).page.left_inv hqs] at h2
  have h3 : Tendsto (fun r : ℕ × M => (r.1, ((F 0).page.symm r.2).1))
      (atTop ×ˢ 𝓝 ((F 0).page q)) (atTop ×ˢ 𝓝 q.1) :=
    tendsto_fst.prodMk (((continuous_fst.tendsto q).comp h2).comp tendsto_snd)
  filter_upwards [(hA.eventually_exists_mem_outside hF hT hε).prod_inl _,
    h3.eventually (hA.eventually_apply_add_eq_page hF (by linarith) h),
    (((continuous_snd.tendsto q).comp h2).eventually (isOpen_Ioo.mem_nhds hq)).prod_inr _,
    Filter.Eventually.prod_inr ((F 0).page.open_target.mem_nhds h1) _]
    with r h4 h5 (h6 : ((F 0).page.symm r.2).2 ∈ Ioo u₁ u₂) h7 G hG γ hγ h0
  obtain ⟨h8, h9⟩ := h5 G hG γ hγ 0 _ h6 (h0.trans ((F 0).page.right_inv h7).symm) u hu
  refine h4 G hG γ hγ (0 + (u - ((F 0).page.symm r.2).2)) ((F 0).height ((F 0).page.symm r.2).1) _
    hk ?_
  rw [h9, (F 0).winding_page _ h8, exp_add_mul (by linarith)]

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} (hF : IsThinning F)
  (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime) (hA : IsShrinking F A) {V : Set M}
  (hV : IsOpen V) (h0 : ∀ x, (F 0).field x = 0 → x ∈ V)

include hF hD ht hA in
/-- The trajectories near one point off the rims. -/
private theorem IsThinning.eventually_mem_page_or {z : M} (hz : (F 0).field z ≠ 0)
    (hzW : (F 0).winding z ≠ 0) (hzr : z ∉ (F 0).rims) : ∀ᶠ r in atTop ×ˢ 𝓝 z,
      r.2 ∈ (F 0).page '' ((F 0).page.source ∩ {q | q.2 ∈ Ioo (5 / 4) (7 / 4)}) ∨
        ∀ G : ExactField o, (∀ x ∉ A r.1, (∀ k, G.frame k x = (F r.1).frame k x) ∧
          G.field x = (F r.1).field x) → ∀ γ, G.IsTrajectory γ → γ 0 = r.2 →
            ∃ t, γ t ∈ (F 0).outside := by
  have hT := hD.lt
  obtain ⟨h, t, ht1, h1⟩ := exists_eq_exp (by linarith : 0 < T) hzW
  rcases lt_or_ge 2 t with h2 | h2
  · obtain ⟨ε, hε, h3⟩ := exists_mem_Ioo ⟨h2, ht1.2⟩
    exact ((hA.eventually_exists_mem_outside hF hT hε).prod_mk (eventually_exists_eq_exp
      (by linarith) (F 0).contMDiff_winding.continuous h3 h1)).mono
        fun r ⟨h4, h, t, ht, h5⟩ => .inr fun G hG γ hγ h0 => h4 G hG γ hγ 0 h t ht (h0 ▸ h5)
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (F 0).page.source, (F 0).page q = z :=
    have h3 := ht.mem_page_target hT hz ⟨ht1.1, h2⟩ h1
    ⟨_, (F 0).page.map_target h3, (F 0).page.right_inv h3⟩
  have hqs := (F 0).page_source ▸ hq
  obtain rfl : q.2 = t := by
    refine eq_of_exp_eq (by linarith) ?_ (((F 0).winding_page q hq).symm.trans h1)
    rw [abs_lt]
    constructor <;> linarith [hqs.2.1.1, hqs.2.1.2, ht1.1]
  rcases le_or_gt q.2 (5 / 4) with h3 | h3
  · refine (hA.eventually_exists_mem_outside_of_page hF hT (u₁ := 7 / 8) (u₂ := 3 / 2)
      (u := 15 / 16) 1 (fun u hu => ?_) ⟨by linarith [ht1.1], by linarith⟩ (by norm_num)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).mono fun r => .inr
    rw [(F 0).page_source]
    refine ⟨hqs.1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun _ i hi => ?_,
      fun h => by linarith [hu.2]⟩
    rcases ht1.1.eq_or_lt with h4 | h4
    · exact hqs.2.2.1 h4.ge i hi
    · exact hzr (.inl ⟨q, ⟨⟨i, hi⟩, h4, h3⟩, rfl⟩)
  rcases lt_or_ge q.2 (7 / 4) with h4 | h4
  · exact (Filter.Eventually.prod_inr (((F 0).page.isOpen_image_source_inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨q, ⟨hq, h3, h4⟩, rfl⟩) _).mono fun r => .inl
  · refine (hA.eventually_exists_mem_outside_of_page hF hT (u₁ := 3 / 2) (u₂ := 17 / 8)
      (u := 33 / 16) 0 (fun u hu => ?_) ⟨by linarith, by linarith⟩ (by norm_num)
      ⟨by norm_num, by norm_num; linarith⟩).mono fun r => .inr
    rw [(F 0).page_source]
    refine ⟨hqs.1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun h => by linarith [hu.1],
      fun _ i hi => ?_⟩
    rcases h2.eq_or_lt with h5 | h5
    · exact hqs.2.2.2 h5.ge i hi
    · exact hzr (.inr ⟨q, ⟨⟨i, hi⟩, h4, h5⟩, rfl⟩)

include hF hD ht hA hV h0 in
/-- **The lines off the rims** leave the plug, or are in the pages in its middle. -/
theorem IsThinning.eventually_exists_mem_outside (hr : (F 0).rims ⊆ V) : ∀ᶠ n in atTop, ∀ z ∉ V,
    1 ≤ ‖(F n).winding z‖ → z ∉ A n ∧
      (z ∈ (F n).page '' ((F n).page.source ∩ {q | q.2 ∈ Ioo (5 / 4) (7 / 4)}) ∨
        ∀ G : ExactField o, (∀ x ∉ A n, (∀ k, G.frame k x = (F n).frame k x) ∧
          G.field x = (F n).field x) → ∀ γ, G.IsTrajectory γ → γ 0 = z →
            ∃ t, γ t ∈ (F n).outside) := by
  have h1 := (hV.isClosed_compl.inter (isClosed_le (f := fun _ => (1 : ℝ)) continuous_const
    (F 0).contMDiff_winding.continuous.norm)).isCompact.mem_prod_nhdsSet_of_forall fun z hz =>
      hF.eventually_mem_page_or hD ht hA (fun h => hz.1 (h0 z h))
        (norm_pos_iff.1 (one_pos.trans_le hz.2)) fun h => hz.1 (hr h)
  filter_upwards [hA.eventually_subset hD ht hV h0, Filter.Eventually.curry h1]
    with n hn h2 z hz hz1
  have h3 : (F n).outside = (F 0).outside := by
    rw [PlugField.outside, hF.back_eq n, PlugField.outside]
  rw [hF.page_eq n, h3]
  exact ⟨fun h => hz (hn h), h2.self_of_nhdsSet z ⟨hz, (hF.winding_eq n ▸ hz1 : _ ≤ _)⟩⟩

end SeibergWitten.HeegaardPlug
