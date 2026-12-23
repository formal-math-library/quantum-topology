/-
Barriers in balls of any size.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLine

/-!
# The size of the balls with barriers

Fine fields have barriers in small balls about the zeros. The pages near the curves of the diagram
end in all neighbourhoods of the zeros, so a barrier in some balls gives one in smaller balls. So it
does not matter whether the balls are chosen before or after the other data.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasTime.eventually_page_mem`: the pages near the curves.
* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.mono`: barriers in smaller balls.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.holdsInBalls`: the size of the balls.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}

section Barrier

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {d : ℝ}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- A barrier in flat balls is one in smaller balls, if the pages near the curves end in these. -/
theorem AlignedField.IsBarrier.mono {r r' δ₁ δ₁' ℓ ℓ' κ K C : ℝ} {e : ℝ → ℝ}
    {m : Fin g ⊕ Fin g → ℝ → ℝ} {f : M → ℝ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : N.IsBarrier r δ₁ ℓ φ κ K C e m f α) (hr : r' ^ 2 ≤ r ^ 2) (hδ : δ₁' ≤ δ₁) (hℓ : ℓ' ≤ ℓ)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₁' → ∀ t ∈ Icc (-ℓ') (μ / 64), ∃ i, ∃ q : ℂ × ℝ,
      ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ (r' / 2) ^ 2 ∧ φ i q = F.page (N.edgePoint j (P j z) t)) :
    N.IsBarrier r' δ₁' ℓ' φ κ K C e m f α := by
  have h1 {x : M} (hx : x ∈ N.back r' ℓ' φ) : x ∈ N.back r ℓ φ := by
    obtain ⟨⟨j, q, hq, hqx⟩, hx⟩ := hx
    exact ⟨⟨j, q, hq.trans hr, hqx⟩, fun p hp ht =>
      hx p hp ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have h2 {x : ℝ} : lineDomain δ μ (-ℓ') x ⊆ lineDomain δ μ (-ℓ) x :=
    fun _ hp => ⟨⟨(neg_le_neg hℓ).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
  have h3 {t : ℝ} (ht : t ∈ Icc (-ℓ') (μ / 64)) : t ∈ Icc (-ℓ) (μ / 64) :=
    ⟨(neg_le_neg hℓ).trans ht.1, ht.2⟩
  obtain ⟨C₁, hC₁⟩ := h.exists_isPositiveAt
  exact
    { h with
      function_line := fun j p hp => h.function_line j p (h2 hp)
      form_line := fun j p hp => h.form_line j p (h2 hp)
      turn_mul_le := fun j p hp => h.turn_mul_le j p (h2 hp)
      page_mem_back := fun j z hz t ht => by
        have h4 := (h.page_mem_back j z (hz.trans_le hδ) t (h3 ht)).1
        refine ⟨h4, hP j z hz t ht, fun q hq hqt hqx => ?_⟩
        rw [F.page.injOn hq h4 hqx] at hqt
        have h5 : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
        rcases h5 with h5 | h5 <;> simp only [edgePoint, h5, mem_Ioo] at hqt <;> linarith [ht.1]
      function_page := fun j z hz t ht => h.function_page j z (hz.trans_le hδ) t (h3 ht)
      form_page := fun j z hz t ht => h.form_page j z (hz.trans_le hδ) t (h3 ht)
      isPositiveAt := fun x hx => h.isPositiveAt x (h1 hx)
      dotProduct_pos := fun x hx => h.dotProduct_pos x (h1 hx)
      exists_eq_of_eq_zero := fun x hx => h.exists_eq_of_eq_zero x (h1 hx)
      exists_isPositiveAt := ⟨C₁, fun x hx => hC₁ x (h1 hx)⟩ }

end Barrier

variable [RiemannSurface S] [T2Space M] [CompactSpace M]

/-- The pages near the curves end in each neighbourhood of the zeros. -/
theorem PlugField.HasTime.eventually_page_mem {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (hF : F.HasTime) (hD : IsPlugDiagram a b c T) {V : Set M}
    (hV : IsOpen V) (h0 : ∀ x, F.field x = 0 → x ∈ V) (j : Fin g ⊕ Fin g) :
    ∀ᶠ q in 𝓝ˢ (range (Sum.elim a b j)) ×ˢ 𝓝 ((3 - zeroSign j) / 2),
      q ∈ F.page.source → F.page q ∈ V := by
  have hC : IsCompact (range (Sum.elim a b j)) := by
    cases j
    exacts [isCompact_range (hD.isCurveFamily_lower.continuous _),
      isCompact_range (hD.isCurveFamily_upper.continuous _)]
  have hd : Disjoint (range (Sum.elim a b j)) (c.symm '' closedBall 0 2) := by
    cases j
    exacts [hD.disjoint_lower _, hD.disjoint_upper _]
  have ht : (3 - zeroSign j) / 2 ∈ Icc (1 : ℝ) 2 := by cases j <;> norm_num [zeroSign]
  have hs (p : S) (hp : p ∈ range (Sum.elim a b j)) :
      (p, (3 - zeroSign j) / 2) ∉ F.page.source := by
    rw [F.page_source]
    rintro ⟨-, -, h1, h2⟩
    cases j
    exacts [h1 (by norm_num [zeroSign]) _ hp, h2 (by norm_num [zeroSign]) _ hp]
  generalize range (Sum.elim a b j) = C at hC hd hs ⊢
  generalize (3 - zeroSign j) / 2 = t at ht hs ⊢
  -- the height vanishes near the curve
  have h1 : ∀ᶠ p in 𝓝ˢ C, F.height p = 0 := by
    have h1 : IsCompact (c.symm '' closedBall 0 2) :=
      (isCompact_closedBall 0 2).image_of_continuousOn
        (c.continuousOn_symm.mono hD.closedBall_subset)
    filter_upwards [h1.isClosed.isOpen_compl.mem_nhdsSet.2 fun p hp => disjoint_left.1 hd hp]
      with p hp
    exact F.height_eq_zero p fun h => hp (image_mono (closedBall_subset_closedBall one_le_two) h)
  have h2 := hV.isClosed_compl.isCompact.mem_prod_nhdsSet_of_forall (l := 𝓝ˢ C ×ˢ 𝓝 t)
    (s := {p : (S × ℝ) × M | p.1 ∈ F.page.source → F.page p.1 ≠ p.2}) fun x hx => ?_
  · exact (Filter.Eventually.curry h2).mono fun q hq hqs =>
      not_not.1 fun hqV => hq.self_of_nhdsSet _ hqV hqs rfl
  by_cases hxp : x ∈ F.page.target
  · have h3 : F.page.symm x ∉ C ×ˢ {t} := fun h3 => hs _ h3.1 (by
      rw [← mem_singleton_iff.1 h3.2]
      exact F.page.map_target hxp)
    have h4 := (hC.prod isCompact_singleton).disjoint_nhdsSet_nhds h3
    rw [hC.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at h4
    obtain ⟨U, hU, W, hW, hUW⟩ := Filter.disjoint_iff.1 h4
    filter_upwards [prod_mem_prod hU ((F.page.continuousAt_symm hxp).eventually hW)]
      with p hp hps hpx
    refine disjoint_left.1 hUW hp.1 ?_
    rw [← F.page.left_inv hps, hpx]
    exact hp.2
  · have h3 : F.winding x ≠ exp (2 * π / T * (t * I)) := fun h3 =>
      hxp (hF.mem_page_target hD.lt (fun h => hx (h0 x h)) ht (h := 0) (by simpa using h3))
    have h4 : Continuous fun s : ℝ => exp (2 * π / T * (s * I)) := by fun_prop
    filter_upwards [(((F.contMDiff_winding.continuous.tendsto x).comp tendsto_snd).sub
      ((h4.tendsto t).comp (tendsto_snd.comp tendsto_fst))).eventually_ne (sub_ne_zero.2 h3),
      tendsto_fst.eventually (tendsto_fst.eventually h1)] with p hp hp' hps hpx
    refine hp (sub_eq_zero.2 ?_)
    rw [Function.comp_apply, ← hpx, F.winding_page _ hps, hp', ofReal_zero, zero_add]
    rfl

variable {δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
  {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The size of the balls does not matter**: what holds for all fine fields holds for those with
barriers in any given balls. -/
theorem HoldsForFineFields.holdsInBalls (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime) (hw : 0 < w)
    {Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : HoldsForFineFields F w A P ν ε δ Q) {r δ₁ : ℝ} (hr : 0 < r) (hδ₁ : 0 < δ₁) :
    HoldsInBalls F w A P ν ε δ r δ₁ Q := by
  obtain ⟨r', h, hr'⟩ := (Eventually.and h (Ioc_mem_nhdsGT (lt_min hr one_pos))).exists
  obtain ⟨hr'r, hr'1⟩ := le_min_iff.1 hr'.2
  have hr'0 : 0 < r' := hr'.1
  set φ := Sum.elim (F 0).lower (F 0).upper
  -- the pages near the curves
  set V := ⋃ j, φ j '' {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 < (r' / 2) ^ 2}
  have hV : IsOpen V := isOpen_iUnion fun j =>
    (φ j).isOpen_image_of_subset_source (isOpen_lt (by fun_prop) continuous_const) fun q hq => by
      rw [((F 0).isFlatZero j).source_eq]
      have hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < (r' / 2) ^ 2 := hq
      exact hq.trans_le (pow_le_one₀ (half_pos hr'0).le (by linarith))
  have h0 (x : M) (hx : (F 0).field x = 0) : x ∈ V := by
    have h0 : (0 : ℂ × ℝ) ∈ {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 < (r' / 2) ^ 2} := by
      simpa using pow_pos (half_pos hr'0) 2
    obtain ⟨i, h1 | h1⟩ := (F 0).eq_of_field_eq_zero x hx
    exacts [mem_iUnion.2 ⟨.inl i, 0, h0, h1.symm⟩, mem_iUnion.2 ⟨.inr i, 0, h0, h1.symm⟩]
  choose U hU W hW hUW using fun j =>
    Filter.eventually_prod_iff.1 (ht.eventually_page_mem hD hV h0 j)
  choose κ hκ hW using fun j => Metric.eventually_nhds_iff.1 (hW j)
  obtain ⟨⟨κ₀, hκ₀⟩, hκκ⟩ := Finite.exists_ge fun j => (⟨κ j, hκ j⟩ : Ioi (0 : ℝ))
  replace hκκ (j) : κ₀ ≤ κ j := hκκ j
  have hκ₀ : 0 < κ₀ := hκ₀
  obtain ⟨δ', ⟨l₀, d₀, ε₀, hε₀, h⟩, hδ', hP⟩ := (Eventually.and h
    (((eventually_le_nhds hδ₁).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun j =>
      (hA.isCollar j).eventually_image_subset hw hA.pos (hU j)))).exists
  refine ⟨l₀, d₀, ε₀, hε₀, fun l d H a₀ a₁ b₁ hl hd hH hH' hs => ?_⟩
  filter_upwards [h l d H a₀ a₁ b₁ hl hd hH hH' hs,
    hA.tendsto.eventually_lt_const (by positivity : 0 < κ₀ / 4)] with n h hn
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ hℓ K hK k hk
  filter_upwards [h (min ℓ (κ₀ / 4)) (by positivity) K hK k hk] with η h
  filter_upwards [h] with C h
  filter_upwards [h, Ioo_mem_nhdsGT (by positivity : 0 < κ₀ / 4)] with μ h hμ N hN
  obtain ⟨hN, ⟨e, m, f, β, hB⟩, hNv⟩ := hN
  refine h N ⟨hN, ⟨e, m, f, β, hB.mono (pow_le_pow_left₀ hr'0.le hr'r 2) hδ' (min_le_left _ _)
    fun j z hz t ht => ?_⟩, hNv⟩
  have h1 := (hB.page_mem_back j z (hz.trans_le hδ') t
    ⟨(neg_le_neg (min_le_left _ _)).trans ht.1, ht.2⟩).1
  rw [hF.page_eq] at h1 ⊢
  have h2 : dist (N.edgePoint j (P j z) t).2 ((3 - zeroSign j) / 2) < κ j := by
    have h2 : (N.edgePoint j (P j z) t).2 - (3 - zeroSign j) / 2 = zeroSign j * (ε n - t) := by
      simp only [AlignedField.edgePoint]
      ring
    have h3 : |zeroSign j| = 1 := by cases j <;> simp [zeroSign]
    rw [Real.dist_eq, h2, abs_mul, h3, one_mul, abs_lt]
    have h4 := min_le_right ℓ (κ₀ / 4)
    constructor <;> linarith [ht.1, ht.2, hμ.1, hμ.2, hκκ j, hA.pos_left n]
  obtain ⟨i, q, hq, hqx⟩ := mem_iUnion.1 (hUW j (hP j ⟨z, hz, rfl⟩) (hW j h2) h1)
  exact ⟨i, q, le_of_lt hq, hqx⟩

end SeibergWitten.HeegaardPlug
