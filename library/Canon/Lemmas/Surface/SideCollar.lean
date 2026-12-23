/-
A two-sided collar of a simple closed curve that is the frontier of both of its sides.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.BoundaryCharts

/-!
# Collars of separating curves

In a compact space with plane charts let the frontier of an open set be a simple closed curve
that is also in the closure of the outside.  In a chart at a point of the curve the open set is
one half plane, so both closed sides are surfaces with the curve as boundary, and their collars
together are an open annulus about the curve, which it divides into the two sides.

## Main results

* `Surface.exists_sideChart`: the chart at a point of the frontier.
* `Surface.isTopologicalManifold_closedSide`: a closed side is a surface with boundary.
* `Surface.exists_sideCollar`: the annulus.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Surface

variable {B : Type*} [TopologicalSpace B] [T2Space B]

/-- At a point of a curve that is the frontier of an open set and of its outside there is a chart
in which the set and its closure are the open and the closed half plane. -/
theorem exists_sideChart (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source)
    {U : Set B} (hU : IsOpen U) (hK : IsSimpleClosedCurve (frontier U))
    (hout : frontier U ⊆ closure (closure U)ᶜ) {p : B} (hp : p ∈ frontier U) :
    ∃ (e : OpenPartialHomeomorph B ℂ) (s : ℝ), s ≠ 0 ∧ p ∈ e.source ∧ (e p).im = 0 ∧
      ∀ y ∈ e.source, (y ∈ U ↔ 0 < s * (e y).im) ∧ (y ∈ closure U ↔ 0 ≤ s * (e y).im) := by
  obtain ⟨e₀, hpe, hp0, himg⟩ := hK.planarAt hB hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e₀.open_target 0 (hp0 ▸ e₀.map_source hpe)
  let e := e₀.restrOpen (e₀.source ∩ e₀ ⁻¹' ball 0 ε) (e₀.isOpen_inter_preimage isOpen_ball)
  have hes : ∀ {y}, y ∈ e.source ↔ y ∈ e₀.source ∧ ‖e₀ y‖ < ε := fun {y} => by
    simp [e]
  have hline : ∀ y ∈ e₀.source, (y ∈ frontier U ↔ (e₀ y).im = 0) := fun y hy => by
    constructor
    · intro hyK
      exact (himg.subset ⟨y, ⟨hyK, hy⟩, rfl⟩).1
    · intro h0
      obtain ⟨y', ⟨hy'K, hy's⟩, he⟩ := himg.symm.subset ⟨h0, e₀.map_source hy⟩
      rwa [← e₀.injOn hy's hy he]
  -- each half lies on one side
  have hhalf : ∀ s : ℝ, (∀ z ∈ ball (0 : ℂ) ε ∩ {z | 0 < s * z.im}, e₀.symm z ∈ U) ∨
      ∀ z ∈ ball (0 : ℂ) ε ∩ {z | 0 < s * z.im}, e₀.symm z ∈ (closure U)ᶜ := by
    intro s
    have hconv : Convex ℝ (ball (0 : ℂ) ε ∩ {z | 0 < s * z.im}) := by
      refine (convex_ball 0 ε).inter ?_
      exact convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0
    have hsub : e₀.symm '' (ball (0 : ℂ) ε ∩ {z | 0 < s * z.im}) ⊆ U ∪ (closure U)ᶜ := by
      rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
      have hzK : e₀.symm z ∈ frontier U := hU.frontier_eq ▸ ⟨hcon.2, hcon.1⟩
      have := (hline _ (e₀.map_target (hball hz))).1 hzK
      rw [e₀.right_inv (hball hz)] at this
      simp [this] at hzs
    have hpre := hconv.isPreconnected.image e₀.symm
      (e₀.continuousOn_symm.mono fun z hz => hball hz.1)
    refine (isPreconnected_iff_subset_of_disjoint.1 hpre U (closure U)ᶜ hU
      isClosed_closure.isOpen_compl hsub ?_).imp ?_ ?_
    · rw [show U ∩ (closure U)ᶜ = ∅ from
        eq_empty_of_forall_notMem fun x hx => hx.2 (subset_closure hx.1), inter_empty]
    all_goals exact fun h z hz => h ⟨z, hz, rfl⟩
  -- both sides occur
  have hnhd : ∀ V : Set B, IsOpen V → p ∈ closure V → (∀ y ∈ V, y ∉ frontier U) →
      ∃ y ∈ V ∩ e.source, (e₀ y).im ≠ 0 := fun V hV hpV hVK => by
    obtain ⟨y, hye, hyV⟩ := mem_closure_iff.1 hpV e.source e.open_source
      (hes.2 ⟨hpe, by simp [hp0, hε]⟩)
    exact ⟨y, ⟨hyV, hye⟩, fun h0 => hVK y hyV ((hline y (hes.1 hye).1).2 h0)⟩
  obtain ⟨y₁, ⟨hy₁, hy₁e⟩, hy₁0⟩ := hnhd U hU (frontier_subset_closure hp) fun y hy hyK =>
    (hU.frontier_eq ▸ hyK).2 hy
  obtain ⟨y₂, ⟨hy₂, hy₂e⟩, hy₂0⟩ := hnhd (closure U)ᶜ isClosed_closure.isOpen_compl (hout hp)
    fun y hy hyK => hy (frontier_subset_closure hyK)
  refine ⟨e, (e₀ y₁).im, hy₁0, hes.2 ⟨hpe, by simp [hp0, hε]⟩, by simp [e, hp0], fun y hy => ?_⟩
  show (y ∈ U ↔ 0 < _ * (e₀ y).im) ∧ (y ∈ closure U ↔ 0 ≤ _ * (e₀ y).im)
  have hmem : ∀ {s : ℝ} {y}, y ∈ e.source → 0 < s * (e₀ y).im →
      e₀ y ∈ ball (0 : ℂ) ε ∩ {z | 0 < s * z.im} := fun hy h =>
    ⟨mem_ball_zero_iff.2 (hes.1 hy).2, h⟩
  have hpos : ∀ {y}, y ∈ e.source → 0 < (e₀ y₁).im * (e₀ y).im → y ∈ U := by
    intro y hy h
    rcases hhalf (e₀ y₁).im with hl | hl
    · have := hl _ (hmem hy h)
      rwa [e₀.left_inv (hes.1 hy).1] at this
    · have := hl _ (hmem hy₁e (mul_self_pos.2 hy₁0))
      rw [e₀.left_inv (hes.1 hy₁e).1] at this
      exact absurd (subset_closure hy₁) this
  have hneg : ∀ {y}, y ∈ e.source → (e₀ y₁).im * (e₀ y).im < 0 → y ∉ closure U := by
    intro y hy h
    have h2 : (e₀ y₁).im * (e₀ y₂).im < 0 := lt_of_le_of_ne
      (not_lt.1 fun h2 => hy₂ (subset_closure (hpos hy₂e h2))) (mul_ne_zero hy₁0 hy₂0)
    rcases hhalf (-(e₀ y₁).im) with hl | hl
    · have := hl _ (hmem hy₂e (by linarith))
      rw [e₀.left_inv (hes.1 hy₂e).1] at this
      exact absurd (subset_closure this) hy₂
    · have := hl _ (hmem hy (by linarith))
      rwa [e₀.left_inv (hes.1 hy).1] at this
  rcases lt_trichotomy ((e₀ y₁).im * (e₀ y).im) 0 with h | h | h
  · exact ⟨iff_of_false (fun hU' => hneg hy h (subset_closure hU')) h.not_gt,
      iff_of_false (hneg hy h) h.not_ge⟩
  · have hK' : y ∈ frontier U :=
      (hline y (hes.1 hy).1).2 ((mul_eq_zero.1 h).resolve_left hy₁0)
    exact ⟨iff_of_false (fun hy' => (hU.frontier_eq ▸ hK').2 hy') h.symm.not_lt,
      iff_of_true (frontier_subset_closure hK') h.ge⟩
  · exact ⟨iff_of_true (hpos hy h) h, iff_of_true (subset_closure (hpos hy h)) h.le⟩

/-- A closed set that is a closed half plane in charts at the points outside its interior is a
surface, with these points as boundary. -/
theorem isTopologicalManifold_closedSide [CompactSpace B]
    (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source) {C K : Set B} (hC : IsClosed C)
    (hKC : ∀ y ∈ C, y ∈ interior C ∨ y ∈ K)
    (hchart : ∀ p ∈ K, ∃ (e : OpenPartialHomeomorph B ℂ) (s : ℝ), s ≠ 0 ∧ p ∈ e.source ∧
      (e p).im = 0 ∧ ∀ y ∈ e.source, (y ∈ C ↔ 0 ≤ s * (e y).im)) :
    TopManifold.IsTopologicalManifold 2 C ∧
      TopManifold.boundary 2 C = {x : C | (x : B) ∈ K} := by
  let R := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hint : ∀ x : C, (x : B) ∈ interior C →
      ∃ Ψ : OpenPartialHomeomorph C (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source := by
    intro x hx
    obtain ⟨e, he⟩ := hB x
    have : Nonempty (interior C) := ⟨⟨x, hx⟩⟩
    have hj : IsOpenEmbedding (inclusion (interior_subset : interior C ⊆ C)) :=
      IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
    refine ⟨((hj.toOpenPartialHomeomorph _).symm.trans
      (isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans
        (e.trans R.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
    have h1 : (hj.toOpenPartialHomeomorph _).symm x = (⟨x, hx⟩ : interior C) :=
      hj.toOpenPartialHomeomorph_left_inv (x := (⟨x, hx⟩ : interior C))
    simp [h1, he]
    exact hx
  have hbd : ∀ x : C, (x : B) ∈ K → ∃ Φ : OpenPartialHomeomorph C (EuclideanHalfSpace 2),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 := by
    intro x hx
    obtain ⟨e, s, hs, hxe, hx0, hiff⟩ := hchart _ hx
    let T : C → EuclideanHalfSpace 2 := fun y => ⟨!₂[max (s * (e y).im) 0, (e y).re], by simp⟩
    let w : EuclideanHalfSpace 2 → ℂ := fun v => ⟨v.1 1, v.1 0 / s⟩
    have hw : ∀ v, 0 ≤ s * (w v).im := fun v => by
      simp only [w, mul_div_cancel₀ _ hs]
      exact v.2
    have hwT : ∀ y : C, (y : B) ∈ e.source → w (T y) = e y := fun y hy => by
      refine Complex.ext (by simp [w, T]) ?_
      simp [w, T, max_eq_left ((hiff _ hy).1 y.2), hs]
    have hwc : Continuous w := by
      have : Continuous fun v : EuclideanHalfSpace 2 =>
          ((v.1 1 : ℂ) + (v.1 0 / s : ℝ) * Complex.I) := by fun_prop
      exact this.congr fun v => Complex.ext (by simp [w]) (by simp [w])
    have hwC : ∀ v, w v ∈ e.target → e.symm (w v) ∈ C := fun v hv =>
      (hiff _ (e.map_target hv)).2 (by rw [e.right_inv hv]; exact hw v)
    classical
    let Φ : OpenPartialHomeomorph C (EuclideanHalfSpace 2) :=
      { toFun := T
        invFun := fun v => if h : e.symm (w v) ∈ C then ⟨_, h⟩ else x
        source := Subtype.val ⁻¹' e.source
        target := w ⁻¹' e.target
        map_source' := fun y hy => by
          show w (T y) ∈ e.target
          rw [hwT y hy]
          exact e.map_source hy
        map_target' := fun v hv => by
          have h : e.symm (w v) ∈ C := hwC v hv
          simp [h, e.map_target hv]
        left_inv' := fun y hy => by
          have h : e.symm (w (T y)) = y := by rw [hwT y hy, e.left_inv hy]
          simp [h]
        right_inv' := fun v hv => by
          have h : e.symm (w v) ∈ C := hwC v hv
          have hv' : s * (e (e.symm (w v))).im = v.1 0 ∧ (e (e.symm (w v))).re = v.1 1 := by
            simp [e.right_inv hv, w, mul_div_cancel₀ _ hs]
          refine Subtype.ext ?_
          ext j
          fin_cases j <;> simp [T, h, hv'.1, hv'.2, v.2]
        open_source := e.open_source.preimage continuous_subtype_val
        open_target := e.open_target.preimage hwc
        continuousOn_toFun := by
          have hcont : Continuous fun z : ℂ => (!₂[max (s * z.im) 0, z.re] :
            EuclideanSpace ℝ (Fin 2)) := by fun_prop
          exact IsInducing.subtypeVal.continuousOn_iff.2 (hcont.comp_continuousOn
            (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy))
        continuousOn_invFun := by
          refine IsInducing.subtypeVal.continuousOn_iff.2 ((e.continuousOn_symm.comp
            hwc.continuousOn fun _ hv => hv).congr fun v hv => ?_)
          have h : e.symm (w v) ∈ C := hwC v hv
          simp [h] }
    exact ⟨Φ, hxe, by simp [Φ, T, hx0]⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have hhalf : ∀ x : C, ∃ Φ : OpenPartialHomeomorph C (EuclideanHalfSpace 2), x ∈ Φ.source :=
    fun x => (hKC x x.2).elim (fun h => by
      obtain ⟨Ψ, hΨ⟩ := hint x h
      exact ⟨Ψ.trans (EuclideanHalfSpace.expChart 2), by simp [hΨ]⟩)
      fun h => (hbd x h).imp fun _ hΦ => hΦ.1
  refine ⟨TopManifold.isTopologicalManifold_of_compactSpace hhalf, Set.ext fun x =>
    ⟨fun hx => (hKC x x.2).resolve_left fun h => ?_, fun hx => hbd x hx⟩⟩
  obtain ⟨Ψ, hΨ⟩ := hint x h
  exact TopManifold.Charts.notMem_boundary_of_mem_source Ψ hΨ hx

/-- **The annulus about a separating curve.** -/
theorem exists_sideCollar [CompactSpace B]
    (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source) {U : Set B} (hU : IsOpen U)
    (hK : IsSimpleClosedCurve (frontier U)) (hout : frontier U ⊆ closure (closure U)ᶜ) :
    ∃ c : Circle × ℝ → B, IsOpenEmbedding c ∧ range (fun z => c (z, 0)) = frontier U ∧
      ∀ z t, c (z, t) ∈ U ↔ t < 0 := by
  obtain ⟨hD, hDb⟩ := isTopologicalManifold_closedSide hB (C := closure U) (K := frontier U)
    isClosed_closure (fun y hy => by
      by_cases hyU : y ∈ U
      · exact Or.inl (interior_maximal subset_closure hU hyU)
      · exact Or.inr (hU.frontier_eq ▸ ⟨hy, hyU⟩))
    fun p hp => by
      obtain ⟨e, s, hs, hpe, hp0, h⟩ := exists_sideChart hB hU hK hout hp
      exact ⟨e, s, hs, hpe, hp0, fun y hy => (h y hy).2⟩
  obtain ⟨hE, hEb⟩ := isTopologicalManifold_closedSide hB (C := Uᶜ) (K := frontier U)
    hU.isClosed_compl (fun y hy => by
      by_cases hyc : y ∈ closure U
      · exact Or.inr (hU.frontier_eq ▸ ⟨hyc, hy⟩)
      · exact Or.inl (interior_maximal (compl_subset_compl.2 subset_closure)
          isClosed_closure.isOpen_compl hyc))
    fun p hp => by
      obtain ⟨e, s, hs, hpe, hp0, h⟩ := exists_sideChart hB hU hK hout hp
      refine ⟨e, -s, neg_ne_zero.2 hs, hpe, hp0, fun y hy => ?_⟩
      rw [mem_compl_iff, (h y hy).1, not_lt, neg_mul, le_neg, neg_zero]
  have : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : CompactSpace ↥Uᶜ := isCompact_iff_compactSpace.1 hU.isClosed_compl.isCompact
  obtain ⟨kD, hkD, hkD0, hkDb, -⟩ := TopManifold.exists_boundaryCollar hD
  obtain ⟨kE, hkE, hkE0, hkEb, -⟩ := TopManifold.exists_boundaryCollar hE
  obtain ⟨γ, hγ, hγr⟩ := hK
  have hγK : ∀ z, γ z ∈ frontier U := fun z => hγr ▸ mem_range_self z
  let gD : Circle → TopManifold.boundary 2 ↥(closure U) := fun z =>
    ⟨⟨γ z, frontier_subset_closure (hγK z)⟩, hDb ▸ hγK z⟩
  let gE : Circle → TopManifold.boundary 2 ↥Uᶜ := fun z =>
    ⟨⟨γ z, (hU.frontier_eq ▸ hγK z).2⟩, hEb ▸ hγK z⟩
  have hgD : Continuous gD := (hγ.continuous.subtype_mk _).subtype_mk _
  have hgE : Continuous gE := (hγ.continuous.subtype_mk _).subtype_mk _
  let ς : ℝ → I := fun t => ⟨|t| / (1 + |t|), by positivity,
    (div_le_one (by positivity)).2 (by linarith [abs_nonneg t])⟩
  have hςc : Continuous ς :=
    (continuous_abs.div (continuous_const.add continuous_abs)
      fun t => (show (0 : ℝ) < 1 + |t| by positivity).ne').subtype_mk _
  have hς0 : ς 0 = 0 := Subtype.ext (by simp [ς])
  have hςne : ∀ {t}, t ≠ 0 → ς t ≠ 0 := fun {t} ht h => by
    have h' : |t| / (1 + |t|) = 0 := congrArg Subtype.val h
    rcases div_eq_zero_iff.1 h' with h' | h' <;> linarith [abs_pos.2 ht]
  have hςinj : ∀ {s t}, ς s = ς t → |s| = |t| := fun {s t} h => by
    have h' : |s| / (1 + |s|) = |t| / (1 + |t|) := congrArg Subtype.val h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    linarith
  let c : Circle × ℝ → B := fun q => if q.2 ≤ 0 then kD (gD q.1, ς q.2) else kE (gE q.1, ς q.2)
  have hc : Continuous c := by
    refine continuous_if_le continuous_snd continuous_const ?_ ?_ fun q hq => ?_
    · exact (continuous_subtype_val.comp (kD.continuous.comp
        ((hgD.comp continuous_fst).prodMk (hςc.comp continuous_snd)))).continuousOn
    · exact (continuous_subtype_val.comp (kE.continuous.comp
        ((hgE.comp continuous_fst).prodMk (hςc.comp continuous_snd)))).continuousOn
    · rw [hq, hς0, hkD0, hkE0]
  have hneg : ∀ z, ∀ t : ℝ, t < 0 → (kD (gD z, ς t) : B) ∈ U := fun z t ht => by
    by_contra hcon
    refine hςne ht.ne (hkDb (gD z) _ ((Set.ext_iff.1 hDb _).2 ?_))
    exact hU.frontier_eq ▸ ⟨(kD (gD z, ς t)).2, hcon⟩
  have hpos : ∀ z, ∀ t : ℝ, 0 < t → (kE (gE z, ς t) : B) ∉ closure U := fun z t ht hcon => by
    refine hςne ht.ne' (hkEb (gE z) _ ((Set.ext_iff.1 hEb _).2 ?_))
    exact hU.frontier_eq ▸ ⟨hcon, (kE (gE z, ς t)).2⟩
  have hmem : ∀ z t, c (z, t) ∈ U ↔ t < 0 := fun z t => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · simpa [c, h.le, h] using hneg z t h
    · simpa [c, hς0, hkD0, gD] using (hU.frontier_eq ▸ hγK z).2
    · simp only [c, h.not_ge, if_false, h.not_gt, iff_false]
      exact fun hy => hpos z t h (subset_closure hy)
  have hcl : ∀ z t, c (z, t) ∈ closure U ↔ t ≤ 0 := fun z t => by
    rcases le_or_gt t 0 with h | h
    · simp only [c, if_pos h, h, iff_true]
      exact (kD (gD z, ς t)).2
    · simp only [c, h.not_ge, if_false, iff_false]
      exact hpos z t h
  have hinj : Function.Injective c := by
    rintro ⟨z, s⟩ ⟨w, t⟩ h
    have hiff : s ≤ 0 ↔ t ≤ 0 := by rw [← hcl z, h, hcl]
    by_cases hs : s ≤ 0
    · have ht := hiff.1 hs
      simp only [c, if_pos hs, if_pos ht] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hkD.injective (Subtype.ext h))
      exact Prod.ext (hγ.injective (congrArg (fun x : TopManifold.boundary 2 ↥(closure U) =>
        ((x : ↥(closure U)) : B)) h1)) (by
          have h3 := hςinj h2
          rw [abs_of_nonpos hs, abs_of_nonpos ht] at h3
          exact neg_inj.1 h3)
    · have ht : ¬ t ≤ 0 := fun h' => hs (hiff.2 h')
      simp only [c, if_neg hs, if_neg ht] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hkE.injective (Subtype.ext h))
      exact Prod.ext (hγ.injective (congrArg (fun x : TopManifold.boundary 2 ↥Uᶜ =>
        ((x : ↥Uᶜ) : B)) h1)) (by
          have h3 := hςinj h2
          rwa [abs_of_pos (not_le.1 hs), abs_of_pos (not_le.1 ht)] at h3)
  refine ⟨c, .of_continuous_injective_isOpenMap hc hinj ?_, ?_, hmem⟩
  · refine Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × ℝ) (F := ℂ) (by simp)
      continuous_id Function.injective_id (fun q => ?_) hB hc hinj
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective q.1
    obtain ⟨ex, hex, hexe⟩ := isLocalHomeomorph_circleExp θ
    refine ⟨ex.symm.prod (OpenPartialHomeomorph.refl ℝ), ?_⟩
    simp [← hθ, hexe, ex.map_source hex]
  · rw [← hγr]
    exact congrArg range (funext fun z => by simp [c, hς0, hkD0, gD])

end Surface
