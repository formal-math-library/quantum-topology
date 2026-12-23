/-
Sections and folds of a moving set of points.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Moving sets of points

Let `m t` be a set of points of a space for each time `t`.  Near a continuous section the pairs of a
time and a point of its set form a line that runs forwards in time, and near a fold, where two
points are born or die, a line that runs forwards on one side and backwards on the other.

## Main results

* `SkeinsOnBranes.exists_line_of_section`, `SkeinsOnBranes.exists_line_of_fold`.
* `SkeinsOnBranes.isLocalHomeomorphOn_of_section`.
* `SkeinsOnBranes.isCoveringMap_of_sections`: finitely many disjoint sections form a covering.
-/

open Set Filter Topology

namespace SkeinsOnBranes

variable {Ω : Type*} [TopologicalSpace Ω] {m : ℝ → Set Ω}

/-- The line runs through any interval. -/
theorem exists_strictMono_range_eq_Ioo (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ → ℝ, StrictMono e ∧ Continuous e ∧ e 0 = t ∧ (∀ r, e (-r) + e r = 2 * t) ∧
      range e = Ioo (t - ε) (t + ε) := by
  have hc : 0 < 2 * ε / Real.pi := by positivity
  refine ⟨fun r => t + 2 * ε / Real.pi * Real.arctan r,
    fun r s h => by have := mul_lt_mul_of_pos_left (Real.arctan_strictMono h) hc; simpa using this,
    by fun_prop, by simp, fun r => by simp only [Real.arctan_neg]; ring,
    Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨r, rfl⟩
    have h₁ := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan r) hc
    have h₂ := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two r) hc
    have h₃ : 2 * ε / Real.pi * (Real.pi / 2) = ε := by field_simp
    constructor <;> simp only <;> linarith
  · have : (x - t) / (2 * ε / Real.pi) ∈ range Real.arctan := by
      have h₃ : Real.pi / 2 * (2 * ε / Real.pi) = ε := by field_simp
      rw [Real.range_arctan, mem_Ioo, lt_div_iff₀ hc, div_lt_iff₀ hc, neg_mul, h₃]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨r, hr⟩ := this
    refine ⟨r, ?_⟩
    show t + _ * Real.arctan r = x
    rw [hr, mul_div_cancel₀ _ hc.ne']
    ring

/-- Near a continuous section, the line runs through the moving points. -/
theorem exists_line_of_section {a : ℝ → Ω} {T : Set ℝ} {O : Set Ω} (hT : IsOpen T)
    (ha : ContinuousOn a T) (hO : IsOpen O) (h : ∀ t ∈ T, O ∩ m t = {a t})
    {q : {q : ℝ × Ω | q.2 ∈ m q.1}} (hq : q.1.1 ∈ T) (hqa : q.1.2 = a q.1.1) :
    ∃ δ : ℝ → {q : ℝ × Ω | q.2 ∈ m q.1}, IsOpenEmbedding δ ∧ δ 0 = q ∧
      StrictMono (fun r => (δ r).1.1) ∧ IsOpenEmbedding (fun r => (δ r).1.1) ∧
      ∀ r, (δ r).1.1 ∈ T ∧ (δ r).1.2 = a (δ r).1.1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT _ hq
  obtain ⟨e, he, hec, he0, -, her⟩ := exists_strictMono_range_eq_Ioo q.1.1 hε
  have heT : ∀ r, e r ∈ T := fun r => hball (by
    rw [Real.ball_eq_Ioo, ← her]
    exact mem_range_self r)
  have hemb : IsEmbedding e :=
    @StrictMono.isEmbedding_of_ordConnected _ _ _ _ _ _ _ _ _ he (her ▸ ordConnected_Ioo)
  have hmem : ∀ t ∈ T, a t ∈ O ∩ m t := fun t ht => (h t ht).symm.subset rfl
  let δ : ℝ → {q : ℝ × Ω | q.2 ∈ m q.1} := fun r => ⟨(e r, a (e r)), (hmem _ (heT r)).2⟩
  have hδ : Continuous δ :=
    (hec.prodMk (ha.comp_continuous hec heT)).subtype_mk _
  have hrange : range δ = {q' | q'.1.1 ∈ range e ∧ q'.1.2 ∈ O} := by
    refine Set.ext fun q' => ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      exact ⟨mem_range_self r, (hmem _ (heT r)).1⟩
    · rintro ⟨⟨r, hr⟩, hq'⟩
      refine ⟨r, Subtype.ext (Prod.ext hr ?_)⟩
      have h1 : q'.1.2 = a q'.1.1 := (h _ (hr ▸ heT r)).subset ⟨hq', q'.2⟩
      exact (congrArg a hr).trans h1.symm
  refine ⟨δ, ⟨.of_comp hδ (continuous_fst.comp continuous_subtype_val) hemb, ?_⟩, ?_, he,
    ⟨hemb, her ▸ isOpen_Ioo⟩, fun r => ⟨heT r, rfl⟩⟩
  · rw [hrange, her]
    exact (isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hO.preimage (continuous_snd.comp continuous_subtype_val))
  · exact Subtype.ext (Prod.ext he0 ((congrArg a he0).trans hqa.symm))

/-- At a continuous section the time is a local homeomorphism. -/
theorem isLocalHomeomorphOn_of_section {a : ℝ → Ω} {T : Set ℝ} {O : Set Ω} (hT : IsOpen T)
    (ha : ContinuousOn a T) (hO : IsOpen O) (h : ∀ t ∈ T, O ∩ m t = {a t})
    {q : {q : ℝ × Ω | q.2 ∈ m q.1}} (hq : q.1.1 ∈ T) (hqa : q.1.2 = a q.1.1) :
    IsLocalHomeomorphOn (fun q : {q : ℝ × Ω | q.2 ∈ m q.1} => q.1.1) {q} := by
  obtain ⟨δ, hδ, hδ0, -, hemb, -⟩ := exists_line_of_section hT ha hO h hq hqa
  rw [← hδ0, ← image_singleton]
  exact IsLocalHomeomorphOn.of_comp_right (g := fun q : {q : ℝ × Ω | q.2 ∈ m q.1} => q.1.1)
    hemb.isLocalHomeomorph.isLocalHomeomorphOn hδ.isLocalHomeomorph.isLocalHomeomorphOn

/-- An even function, strictly monotone on each half-line, is proper onto its image. -/
theorem isProperMap_rangeFactorization_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x) (h : StrictMonoOn f (Ici 0) ∨ StrictAntiOn f (Ici 0)) :
    IsProperMap (rangeFactorization f) := by
  wlog hm : StrictMonoOn f (Ici 0) generalizing f
  · have h' := this (f := fun x => -f x) hf.neg (fun x => congrArg _ (heven x))
      (Or.inl (h.resolve_left hm).neg) (h.resolve_left hm).neg
    let g : range f → range fun x => -f x := fun y => ⟨-y.1, y.2.imp fun x hx => congrArg _ hx⟩
    exact isProperMap_of_comp_of_inj (g := g) hf.rangeFactorization
      ((continuous_neg.comp continuous_subtype_val).subtype_mk _) h'
      fun y y' h => Subtype.ext (neg_injective (congrArg Subtype.val h))
  have habs : ∀ x, f |x| = f x := fun x => by
    rcases abs_choice x with h | h <;> rw [h]
    exact heven x
  let F : Ici (0 : ℝ) → ℝ := fun x => f x
  have hF : StrictMono F := fun x y hxy => hm x.2 y.2 hxy
  have hrange : range F = range f := by
    refine Subset.antisymm (fun _ ⟨x, hx⟩ => ⟨x, hx⟩) fun _ ⟨x, hx⟩ => ⟨⟨|x|, abs_nonneg x⟩, ?_⟩
    exact (habs x).trans hx
  have hconn : (range F).OrdConnected := by
    rw [hrange]
    exact (isPreconnected_range hf).ordConnected
  have hemb : IsEmbedding F := @StrictMono.isEmbedding_of_ordConnected _ _ _ _ _ _ _ _ _ hF hconn
  have hp : IsProperMap fun x : ℝ => (⟨|x|, abs_nonneg x⟩ : Ici (0 : ℝ)) := by
    refine isProperMap_of_comp_of_inj (g := Subtype.val) (by fun_prop) continuous_subtype_val ?_
      Subtype.val_injective
    convert isProperMap_dist (0 : ℝ) using 1
    exact funext fun x => by simp [Real.dist_eq]
  have := ((Homeomorph.setCongr hrange).isProperMap.comp hemb.toHomeomorph.isProperMap).comp hp
  convert this using 1
  exact funext fun x => Subtype.ext (habs x).symm

/-- Near a fold, where the points `c x` with `x² = (t - t₀) / k` are born or die, the line runs
through the moving points. -/
theorem exists_line_of_fold {c : ℝ → Ω} (hc : IsOpenEmbedding c) {T : Set ℝ} (hT : IsOpen T)
    {q : {q : ℝ × Ω | q.2 ∈ m q.1}} (hq : q.1.1 ∈ T) (hq0 : q.1.2 = c 0) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ t ∈ T, ∀ x, c x ∈ m t ↔ t = q.1.1 + k * x ^ 2) :
    ∃ (δ : ℝ → {q : ℝ × Ω | q.2 ∈ m q.1}) (e : ℝ → ℝ), IsOpenEmbedding δ ∧ δ 0 = q ∧
      IsProperMap (rangeFactorization fun r => (δ r).1.1) ∧ StrictMono e ∧ e 0 = 0 ∧
      (∀ r, (δ r).1.1 ∈ T ∧ (δ r).1.1 = q.1.1 + k * e r ^ 2 ∧ (δ r).1.2 = c (e r)) ∧
      if 0 < k then StrictAntiOn (fun r => (δ r).1.1) (Iic 0) ∧
        StrictMonoOn (fun r => (δ r).1.1) (Ici 0) else
        StrictMonoOn (fun r => (δ r).1.1) (Iic 0) ∧ StrictAntiOn (fun r => (δ r).1.1) (Ici 0) := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ x, |x| < ε → q.1.1 + k * x ^ 2 ∈ T := by
    have hcont : ContinuousAt (fun x : ℝ => q.1.1 + k * x ^ 2) 0 := by fun_prop
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      (hT.mem_nhds (by simpa using hq)))
    exact ⟨ε, hε, fun x hx => h (by simpa [Real.dist_eq] using hx)⟩
  obtain ⟨e, he, hec, he0, heo, her⟩ := exists_strictMono_range_eq_Ioo 0 hε
  have heε : ∀ r, |e r| < ε := fun r => by
    have : e r ∈ range e := mem_range_self r
    rw [her] at this
    exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hodd : ∀ r, e (-r) = -e r := fun r => by linarith [heo r]
  have hemb : IsOpenEmbedding e := ⟨@StrictMono.isEmbedding_of_ordConnected _ _ _ _ _ _ _ _ _ he
    (her ▸ ordConnected_Ioo), her ▸ isOpen_Ioo⟩
  let p : ℝ → ℝ := fun r => q.1.1 + k * e r ^ 2
  have hp : Continuous p := by fun_prop
  let δ : ℝ → {q : ℝ × Ω | q.2 ∈ m q.1} := fun r =>
    ⟨(p r, c (e r)), (h _ (hball _ (heε r)) _).2 rfl⟩
  have hδ : Continuous δ := (hp.prodMk (hc.continuous.comp hec)).subtype_mk _
  have hsq : StrictMonoOn (fun r => e r ^ 2) (Ici 0) := fun x hx y hy hxy =>
    pow_lt_pow_left₀ (he hxy) (he0 ▸ he.monotone hx) two_ne_zero
  have hsq' : StrictAntiOn (fun r => e r ^ 2) (Iic 0) := fun x hx y hy hxy => by
    have := hsq (mem_Ici.2 (neg_nonneg.2 hy)) (mem_Ici.2 (neg_nonneg.2 hx)) (neg_lt_neg hxy)
    simpa [hodd] using this
  refine ⟨δ, e, ⟨.of_comp hδ (continuous_snd.comp continuous_subtype_val)
    (hc.comp hemb).isEmbedding, ?_⟩, ?_, ?_, he, he0, fun r => ⟨hball _ (heε r), rfl, rfl⟩, ?_⟩
  · have hrange : range δ = {q' | q'.1.1 ∈ T ∧ q'.1.2 ∈ c '' range e} := by
      refine Set.ext fun q' => ⟨?_, ?_⟩
      · rintro ⟨r, rfl⟩
        exact ⟨hball _ (heε r), mem_image_of_mem _ (mem_range_self r)⟩
      · rintro ⟨hq', _, ⟨r, rfl⟩, hr⟩
        exact ⟨r, Subtype.ext (Prod.ext ((h _ hq' _).1 (hr ▸ q'.2)).symm hr)⟩
    rw [hrange]
    exact (hT.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((hc.isOpenMap _ hemb.isOpen_range).preimage (continuous_snd.comp continuous_subtype_val))
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show q.1.1 + k * e 0 ^ 2 = q.1.1
      rw [he0]
      ring
    · exact (congrArg c he0).trans hq0.symm
  · refine isProperMap_rangeFactorization_of_even hp (fun x => ?_) ?_
    · show q.1.1 + k * e (-x) ^ 2 = q.1.1 + k * e x ^ 2
      rw [hodd, neg_sq]
    · rcases hk.lt_or_gt with hk | hk
      · exact Or.inr fun x hx y hy hxy =>
          add_lt_add_right (mul_lt_mul_of_neg_left (hsq hx hy hxy) hk) _
      · exact Or.inl fun x hx y hy hxy =>
          add_lt_add_right (mul_lt_mul_of_pos_left (hsq hx hy hxy) hk) _
  · split_ifs with hk'
    · exact ⟨fun x hx y hy hxy => add_lt_add_right (mul_lt_mul_of_pos_left (hsq' hx hy hxy) hk') _,
        fun x hx y hy hxy => add_lt_add_right (mul_lt_mul_of_pos_left (hsq hx hy hxy) hk') _⟩
    · have hk'' := lt_of_le_of_ne (not_lt.1 hk') hk
      exact ⟨fun x hx y hy hxy => add_lt_add_right (mul_lt_mul_of_neg_left (hsq' hx hy hxy) hk'') _,
        fun x hx y hy hxy => add_lt_add_right (mul_lt_mul_of_neg_left (hsq hx hy hxy) hk'') _⟩

/-- Points moving over an interval which are finitely many disjoint sections cover it. -/
theorem isCoveringMap_of_sections [T2Space Ω] {m : unitInterval → Set Ω} {ι : Type} [Finite ι]
    {a : ι → unitInterval → Ω} (ha : ∀ i, Continuous (a i))
    (hinj : ∀ i j t, a i t = a j t → i = j) (h : ∀ t, m t = range fun i => a i t) :
    IsCoveringMap fun q : {q : unitInterval × Ω | q.2 ∈ m q.1} => q.1.1 := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let f : unitInterval × ι → {q : unitInterval × Ω | q.2 ∈ m q.1} := fun p =>
    ⟨(p.1, a p.2 p.1), (h p.1).symm.subset (mem_range_self p.2)⟩
  have hf : Continuous f := (continuous_fst.prodMk
    (continuous_prod_of_discrete_right.2 ha)).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun p p' hp => ?_, fun q => ?_⟩
    · have h₁ : p.1 = p'.1 := congrArg (fun q : {q : unitInterval × Ω | q.2 ∈ m q.1} => q.1.1) hp
      have h₂ : a p.2 p.1 = a p'.2 p'.1 :=
        congrArg (fun q : {q : unitInterval × Ω | q.2 ∈ m q.1} => q.1.2) hp
      exact Prod.ext h₁ (hinj _ _ p'.1 (by rwa [h₁] at h₂))
    · obtain ⟨i, hi⟩ := (h q.1.1).subset q.2
      exact ⟨(q.1.1, i), Subtype.ext (Prod.ext rfl hi)⟩
  let e : {q : unitInterval × Ω | q.2 ∈ m q.1} ≃ₜ unitInterval × ι :=
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)).symm
  have he : ∀ q, (e q).1 = q.1.1 := fun q => by
    have := congrArg (fun q : {q : unitInterval × Ω | q.2 ∈ m q.1} => q.1.1) (e.symm_apply_apply q)
    exact this
  exact IsFiberBundle.isCoveringMap fun t => ⟨{ e.toOpenPartialHomeomorph with
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := univ_prod_univ.symm
    proj_toFun := fun q _ => he q }, mem_univ t⟩

end SkeinsOnBranes
