/-
The increment round a rectangle of the difference of two paths on a surface.
-/
import Canon.Lemmas.FloerAnalysis.IND.PairDegree
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Increment

/-!
# The pair increment of two paths

For two paths `γ`, `δ` on a Riemann surface the differences `φ (δ t) - φ (γ x)` in the charts glue
to one function on a square of parameters.  When `γ x ≠ δ t` on the edges of a rectangle, the
increment of this function round it does not depend on the gluing: it is the intersection number
of the two pieces of paths, times `-2 π i`, and it is additive, natural in the parameters and
unchanged along homotopies that keep the edges apart.

## Main definitions

* `FloerAnalysis.IND.EndsApart`: the two paths are apart on the edges.
* `FloerAnalysis.IND.pairIncrement`: the increment of a glued difference.

## Main results

* `FloerAnalysis.IND.IsGlued.rectIncrement_eq`: glued functions have equal increments.
* `FloerAnalysis.IND.pairIncrement_comp`: changes of the parameters.
* `FloerAnalysis.IND.pairIncrement_eq_of_homotopy`: invariance.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric SymmetricProductSpace HeegaardFloer.ModelDisk Increment
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ}

/-- The tuple of one point. -/
def single (p : S) : SymmetricProductSpace S 1 := mk fun _ => p

omit [ChartedSpace ℂ S] in
/-- The points of the tuple of one point. -/
theorem mem_points_single {p q : S} : q ∈ points (single p) ↔ q = p := by
  rw [single, mem_points_mk]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

omit [ChartedSpace ℂ S] in
/-- A path of tuples of one point is continuous. -/
theorem continuous_single {X : Type*} [TopologicalSpace X] {γ : X → S} (hγ : Continuous γ) :
    Continuous fun x => single (γ x) :=
  mk.continuous.comp (continuous_pi fun _ => hγ)

variable [RiemannSurface S] [Nonempty S]

/-- Two functions glued from the same local functions differ by a continuous factor without
zeros. -/
theorem IsGlued.exists_unit {E : Type*} [NormedAddCommGroup E] {K : Set E}
    {f : E → SymmetricProductSpace S d} {g : E → SymmetricProductSpace S e}
    {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ} {F F' : E → ℂ} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (hF : IsGlued K f g loc F) (hF' : IsGlued K f g loc F') :
    ∃ u : E → ℂ, ContinuousOn u K ∧ (∀ a ∈ K, u a ≠ 0) ∧ ∀ a ∈ K, F' a = u a * F a := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  obtain ⟨s', hs', hsg', hFs'⟩ := hF'
  have hc := isCocycle_pairSlope hf hg
  have : Nonempty (IsManifold.maximalAtlas 𝓘(ℂ) ω S) :=
    ⟨⟨_, IsManifold.chart_mem_maximalAtlas (Classical.arbitrary S)⟩⟩
  choose! i₀ hi₀ using hc.exists_mem
  refine ⟨fun a => s' (i₀ a) a / s (i₀ a) a, fun a ha => ?_,
    fun a ha => div_ne_zero (hs' _ a ha (hi₀ a ha)).2 (hs _ a ha (hi₀ a ha)).2, fun a ha => ?_⟩
  · refine ((hs' _ a ha (hi₀ a ha)).1.div (hs _ a ha (hi₀ a ha)).1
      (hs _ a ha (hi₀ a ha)).2).congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_mem_nhdsWithin, hc.mem_nhdsWithin _ a ha (hi₀ a ha)] with b hbK hb
    rw [Pi.div_apply, hsg (i₀ b) (i₀ a) b hbK (hi₀ b hbK) hb,
      hsg' (i₀ b) (i₀ a) b hbK (hi₀ b hbK) hb]
    exact mul_div_mul_right _ _ (hc.ne_zero _ _ b hbK (hi₀ b hbK) hb)
  · rw [hFs _ a ha (hi₀ a ha), hFs' _ a ha (hi₀ a ha)]
    have := (hs _ a ha (hi₀ a ha)).2
    field_simp

/-- Glued functions without zeros on the edges of a rectangle have equal increments round it. -/
theorem IsGlued.rectIncrement_eq {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → SymmetricProductSpace S d}
    {g : ℝ × ℝ → SymmetricProductSpace S e} {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → ℝ × ℝ → ℂ}
    {F F' : ℝ × ℝ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hF : IsGlued K f g loc F) (hF' : IsGlued K f g loc F') {a b c d' : ℝ}
    (hK : uIcc a b ×ˢ uIcc c d' ⊆ K) (hFc : ContinuousOn F K)
    (hF0 : ∀ p ∈ rectEdges a b c d', F p ≠ 0) :
    rectIncrement F' a b c d' = rectIncrement F a b c d' := by
  obtain ⟨u, hu, hu0, he⟩ := hF.exists_unit hf hg hF'
  have hsub : rectEdges a b c d' ⊆ K := rectEdges_subset.trans hK
  rw [rectIncrement_congr fun p hp => he p (hsub hp), rectIncrement_mul (hu.mono hsub)
    (fun p hp => hu0 p (hsub hp)) (hFc.mono hsub) hF0,
    rectIncrement_eq_zero (hu.mono hK) fun p hp => hu0 p (hK hp), zero_add]

/-- The square of the parameters up to `R`. -/
def paramSquare (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R

/-- The square is compact. -/
theorem isCompact_paramSquare (R : ℝ) : IsCompact (paramSquare R) :=
  isCompact_Icc.prod isCompact_Icc

/-- The square is star-shaped about zero. -/
theorem smul_mem_paramSquare {R : ℝ} :
    ∀ z ∈ paramSquare R, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ paramSquare R := fun z hz t ht => by
  refine ((convex_Icc (-R) R).prod (convex_Icc (-R) R)).smul_mem_of_zero_mem ?_ hz ht
  have hR : 0 ≤ R := by linarith [hz.1.1, hz.1.2]
  exact ⟨⟨by simpa using hR, by simpa using hR⟩, ⟨by simpa using hR, by simpa using hR⟩⟩

/-- The local functions of a pair of paths. -/
def pairLoc (γ δ : ℝ → S) (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S) (p : ℝ × ℝ) : ℂ :=
  resultant φ.1 (single (γ p.1)) (single (δ p.2))

open Classical in
/-- A glued difference of two paths on the square up to `R`. -/
def pairFunction (γ δ : ℝ → S) (R : ℝ) : ℝ × ℝ → ℂ :=
  if h : ∃ F, ContinuousOn F (paramSquare R) ∧ IsGlued (paramSquare R)
      (fun p => single (γ p.1)) (fun p => single (δ p.2)) (pairLoc γ δ) F
  then h.choose else 0

/-- Its defining property. -/
theorem pairFunction_spec {γ δ : ℝ → S} (hγ : Continuous γ) (hδ : Continuous δ) (R : ℝ) :
    ContinuousOn (pairFunction γ δ R) (paramSquare R) ∧ IsGlued (paramSquare R)
      (fun p => single (γ p.1)) (fun p => single (δ p.2)) (pairLoc γ δ) (pairFunction γ δ R) := by
  have h : ∃ F, ContinuousOn F (paramSquare R) ∧ IsGlued (paramSquare R)
      (fun p => single (γ p.1)) (fun p => single (δ p.2)) (pairLoc γ δ) F :=
    exists_isGlued_resultant (isCompact_paramSquare R) smul_mem_paramSquare
      (continuous_single (hγ.comp continuous_fst)).continuousOn
      (continuous_single (hδ.comp continuous_snd)).continuousOn
  rw [pairFunction, dif_pos h]
  exact h.choose_spec

/-- A bound of four parameters. -/
def cornerBound (a b c d : ℝ) : ℝ := |a| + |b| + |c| + |d|

/-- A larger square holds the rectangle. -/
theorem rect_subset_paramSquare {a b c d R : ℝ} (h : cornerBound a b c d ≤ R) :
    uIcc a b ×ˢ uIcc c d ⊆ paramSquare R := by
  unfold cornerBound at h
  refine prod_mono (uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩) (uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d, le_abs_self a,
      le_abs_self b, le_abs_self c, le_abs_self d, neg_le_abs a, neg_le_abs b, neg_le_abs c,
      neg_le_abs d]

/-- The two paths are apart on the edges of the rectangle. -/
def EndsApart (γ δ : ℝ → S) (a b c d : ℝ) : Prop :=
  ∀ p ∈ rectEdges a b c d, γ p.1 ≠ δ p.2

/-- The increment round the rectangle of a glued difference of the two paths. -/
def pairIncrement (γ δ : ℝ → S) (a b c d : ℝ) : ℂ :=
  rectIncrement (pairFunction γ δ (cornerBound a b c d)) a b c d

variable {γ δ : ℝ → S} {a b c d' : ℝ}

/-- A glued difference does not vanish where the paths are apart. -/
theorem glued_pair_ne_zero {E : Type*} [TopologicalSpace E] {K : Set E} {P Q : E → S}
    {F : E → ℂ}
    (hF : IsGlued K (fun x => single (P x)) (fun x => single (Q x))
      (fun φ x => resultant φ.1 (single (P x)) (single (Q x))) F)
    {x : E} (hx : x ∈ K) (h : P x ≠ Q x) : F x ≠ 0 := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (single (P x)) (single (Q x))
  rw [Ne, hF.eq_zero_iff (φ := ⟨φ, hφ⟩) hx ⟨h₁, h₂⟩]
  exact resultant_ne_zero_of_apart ⟨φ, hφ⟩ h₁ h₂ fun p hp q hq => by
    rwa [mem_points_single.1 hp, mem_points_single.1 hq]

/-- Any glued difference on a set with the rectangle has this increment. -/
theorem pairIncrement_eq (hγ : Continuous γ) (hδ : Continuous δ) (h : EndsApart γ δ a b c d')
    {K : Set (ℝ × ℝ)} (hK : uIcc a b ×ˢ uIcc c d' ⊆ K) {F : ℝ × ℝ → ℂ}
    (hF : IsGlued K (fun p => single (γ p.1)) (fun p => single (δ p.2)) (pairLoc γ δ) F) :
    rectIncrement F a b c d' = pairIncrement γ δ a b c d' := by
  obtain ⟨hc, hg⟩ := pairFunction_spec hγ hδ (cornerBound a b c d')
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d') le_rfl
  have hmono : ∀ {K' : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℂ}, uIcc a b ×ˢ uIcc c d' ⊆ K' →
      IsGlued K' (fun p => single (γ p.1)) (fun p => single (δ p.2)) (pairLoc γ δ) G →
      IsGlued (uIcc a b ×ˢ uIcc c d') (fun p => single (γ p.1)) (fun p => single (δ p.2))
        (pairLoc γ δ) G :=
    fun hK' hG => hG.comp continuousOn_id hK'
  exact IsGlued.rectIncrement_eq (continuous_single (hγ.comp continuous_fst)).continuousOn
    (continuous_single (hδ.comp continuous_snd)).continuousOn (hmono hR hg) (hmono hK hF)
    Subset.rfl (hc.mono hR) fun p hp =>
      glued_pair_ne_zero hg (hR (rectEdges_subset hp)) (h p hp)

/-- The increment over a rectangle computed on a larger square. -/
theorem pairIncrement_eq_square (hγ : Continuous γ) (hδ : Continuous δ)
    (h : EndsApart γ δ a b c d') {R : ℝ} (hR : cornerBound a b c d' ≤ R) :
    rectIncrement (pairFunction γ δ R) a b c d' = pairIncrement γ δ a b c d' :=
  pairIncrement_eq hγ hδ h (rect_subset_paramSquare hR) (pairFunction_spec hγ hδ R).2

/-- **Changes of the parameters.** -/
theorem pairIncrement_comp (hγ : Continuous γ) (hδ : Continuous δ) {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hγc : ∀ x, γ x ≠ δ (β c) ∧ γ x ≠ δ (β d')) (hδc : ∀ t, γ (α a) ≠ δ t ∧ γ (α b) ≠ δ t) :
    pairIncrement (γ ∘ α) (δ ∘ β) a b c d' = pairIncrement γ δ (α a) (α b) (β c) (β d') := by
  obtain ⟨p, q, hpq⟩ := bddBelow_bddAbove_iff_subset_Icc.1
    ⟨(isCompact_uIcc (a := a) (b := b)).bddBelow_image hα.continuousOn,
      (isCompact_uIcc (a := a) (b := b)).bddAbove_image hα.continuousOn⟩
  obtain ⟨r, s, hrs⟩ := bddBelow_bddAbove_iff_subset_Icc.1
    ⟨(isCompact_uIcc (a := c) (b := d')).bddBelow_image hβ.continuousOn,
      (isCompact_uIcc (a := c) (b := d')).bddAbove_image hβ.continuousOn⟩
  have hαm : MapsTo α (uIcc a b) (Icc p q) := fun x hx => hpq (mem_image_of_mem α hx)
  have hβm : MapsTo β (uIcc c d') (Icc r s) := fun x hx => hrs (mem_image_of_mem β hx)
  set R := |p| + |q| + |r| + |s|
  have hK : Icc p q ×ˢ Icc r s ⊆ paramSquare R := by
    refine prod_mono (fun x hx => ⟨?_, ?_⟩) fun x hx => ⟨?_, ?_⟩ <;>
      linarith [hx.1, hx.2, abs_nonneg p, abs_nonneg q, abs_nonneg r, abs_nonneg s, le_abs_self q,
        le_abs_self s, neg_le_abs p, neg_le_abs r]
  obtain ⟨hc, hg⟩ := pairFunction_spec hγ hδ R
  have hmap : MapsTo (fun z : ℝ × ℝ => (α z.1, β z.2)) (uIcc a b ×ˢ uIcc c d') (paramSquare R) :=
    fun z hz => hK ⟨hαm hz.1, hβm hz.2⟩
  have hedge : ∀ p ∈ rectEdges a b c d', (γ ∘ α) p.1 ≠ (δ ∘ β) p.2 := by
    rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(hγc _).1, (hγc _).2, (hδc _).1, (hδc _).2]
  rw [← pairIncrement_eq (hγ.comp hα) (hδ.comp hβ) hedge Subset.rfl
    (F := fun z => pairFunction γ δ R (α z.1, β z.2)) (hg.comp (by fun_prop) hmap)]
  have hh : ∀ t, t = β c ∨ t = β d' → ∀ x, γ x ≠ δ t := by
    rintro t (rfl | rfl) x
    exacts [(hγc x).1, (hγc x).2]
  have hv : ∀ x, x = α a ∨ x = α b → ∀ t, γ x ≠ δ t := by
    rintro x (rfl | rfl) t
    exacts [(hδc t).1, (hδc t).2]
  have htI : ∀ t, t = β c ∨ t = β d' → t ∈ Icc r s := by
    rintro t (rfl | rfl)
    exacts [hβm left_mem_uIcc, hβm right_mem_uIcc]
  have hxI : ∀ x, x = α a ∨ x = α b → x ∈ Icc p q := by
    rintro x (rfl | rfl)
    exacts [hαm left_mem_uIcc, hαm right_mem_uIcc]
  rw [rectIncrement_comp hα.continuousOn hαm hβ.continuousOn hβm (hc.mono hK)
    (fun t ht x hx => glued_pair_ne_zero hg (hK ⟨hx, htI t ht⟩) (hh t ht x))
    (fun x hx t ht => glued_pair_ne_zero hg (hK ⟨hxI x hx, ht⟩) (hv x hx t))]
  refine pairIncrement_eq hγ hδ ?_ ?_ hg
  · rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(hγc _).1, (hγc _).2, (hδc _).1, (hδc _).2]
  · exact (prod_mono (uIcc_subset_Icc (hαm left_mem_uIcc) (hαm right_mem_uIcc))
      (uIcc_subset_Icc (hβm left_mem_uIcc) (hβm right_mem_uIcc))).trans hK

/-- The increments add in the first parameter. -/
theorem pairIncrement_split_fst (hγ : Continuous γ) (hδ : Continuous δ) {m : ℝ}
    (hγc : ∀ x, γ x ≠ δ c ∧ γ x ≠ δ d') (h : ∀ x ∈ ({a, m, b} : Set ℝ), ∀ t, γ x ≠ δ t) :
    pairIncrement γ δ a m c d' + pairIncrement γ δ m b c d' = pairIncrement γ δ a b c d' := by
  set R := |a| + |b| + |c| + |d'| + |m|
  have hb : cornerBound a m c d' ≤ R ∧ cornerBound m b c d' ≤ R ∧ cornerBound a b c d' ≤ R := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [cornerBound, R] <;>
      linarith [abs_nonneg a, abs_nonneg b, abs_nonneg m]
  have hap : ∀ {u w : ℝ}, u ∈ ({a, m, b} : Set ℝ) → w ∈ ({a, m, b} : Set ℝ) →
      EndsApart γ δ u w c d' := by
    rintro u w hu hw ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(hγc _).1, (hγc _).2, h _ hu _, h _ hw _]
  rw [← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.1,
    ← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.2.1,
    ← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.2.2]
  obtain ⟨hc, hg⟩ := pairFunction_spec hγ hδ R
  have hmem : ∀ x, |x| ≤ R → x ∈ Icc (-R) R := fun x => abs_le.1
  refine rectIncrement_split_fst (p := -R) (q := R) (fun t ht => ?_) (hmem a ?_) (hmem m ?_)
    (hmem b ?_)
  · have htR : t ∈ Icc (-R) R := by
      refine hmem t ?_
      rcases ht with h' | h' <;> rw [h'] <;> simp only [R] <;>
        linarith [abs_nonneg a, abs_nonneg b, abs_nonneg m, abs_nonneg c, abs_nonneg d']
    refine ⟨hc.comp (by fun_prop) fun x hx => ⟨hx, htR⟩,
      fun x hx => glued_pair_ne_zero hg ⟨hx, htR⟩ ?_⟩
    rcases ht with rfl | rfl
    exacts [(hγc x).1, (hγc x).2]
  all_goals simp only [R]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg m, abs_nonneg c,
    abs_nonneg d']

/-- The increments add in the second parameter. -/
theorem pairIncrement_split_snd (hγ : Continuous γ) (hδ : Continuous δ) {m : ℝ}
    (hδc : ∀ t, γ a ≠ δ t ∧ γ b ≠ δ t) (h : ∀ t ∈ ({c, m, d'} : Set ℝ), ∀ x, γ x ≠ δ t) :
    pairIncrement γ δ a b c m + pairIncrement γ δ a b m d' = pairIncrement γ δ a b c d' := by
  set R := |a| + |b| + |c| + |d'| + |m|
  have hb : cornerBound a b c m ≤ R ∧ cornerBound a b m d' ≤ R ∧ cornerBound a b c d' ≤ R := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [cornerBound, R] <;>
      linarith [abs_nonneg c, abs_nonneg d', abs_nonneg m]
  have hap : ∀ {u w : ℝ}, u ∈ ({c, m, d'} : Set ℝ) → w ∈ ({c, m, d'} : Set ℝ) →
      EndsApart γ δ a b u w := by
    rintro u w hu hw ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [h _ hu _, h _ hw _, (hδc _).1, (hδc _).2]
  rw [← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.1,
    ← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.2.1,
    ← pairIncrement_eq_square hγ hδ (hap (by simp) (by simp)) hb.2.2]
  obtain ⟨hc, hg⟩ := pairFunction_spec hγ hδ R
  have hmem : ∀ x, |x| ≤ R → x ∈ Icc (-R) R := fun x => abs_le.1
  refine rectIncrement_split_snd (p := -R) (q := R) (fun x hx => ?_) (hmem c ?_) (hmem m ?_)
    (hmem d' ?_)
  · have hxR : x ∈ Icc (-R) R := by
      refine hmem x ?_
      rcases hx with h' | h' <;> rw [h'] <;> simp only [R] <;>
        linarith [abs_nonneg a, abs_nonneg b, abs_nonneg m, abs_nonneg c, abs_nonneg d']
    refine ⟨hc.comp (by fun_prop) fun t ht => ⟨hxR, ht⟩,
      fun t ht => glued_pair_ne_zero hg ⟨hxR, ht⟩ ?_⟩
    rcases hx with rfl | rfl
    exacts [(hδc t).1, (hδc t).2]
  all_goals simp only [R]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg m, abs_nonneg c,
    abs_nonneg d']

/-- **Invariance under deformations** of the two paths that keep the edges apart. -/
theorem pairIncrement_eq_of_homotopy {Γ Δ : ℝ → ℝ → S}
    (hΓ : Continuous fun x : ℝ × ℝ => Γ x.1 x.2) (hΔ : Continuous fun x : ℝ × ℝ => Δ x.1 x.2)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, EndsApart (Γ r) (Δ r) a b c d') :
    pairIncrement (Γ 0) (Δ 0) a b c d' = pairIncrement (Γ 1) (Δ 1) a b c d' := by
  set R := cornerBound a b c d'
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d') (R := R) le_rfl
  set K := Icc (0 : ℝ) 1 ×ˢ paramSquare R
  have hPc : Continuous fun z : ℝ × ℝ × ℝ => Γ z.1 z.2.1 :=
    hΓ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hQc : Continuous fun z : ℝ × ℝ × ℝ => Δ z.1 z.2.2 :=
    hΔ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  obtain ⟨H, hH, hHg⟩ := exists_isGlued_resultant (isCompact_Icc.prod (isCompact_paramSquare R))
    (fun z hz t ht => ⟨(convex_Icc (0 : ℝ) 1).smul_mem_of_zero_mem (left_mem_Icc.2 zero_le_one)
      hz.1 ht, smul_mem_paramSquare z.2 hz.2 t ht⟩)
    (continuous_single hPc).continuousOn (continuous_single hQc).continuousOn (K := K)
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, rectIncrement (fun p => H (r, p)) a b c d' =
      pairIncrement (Γ r) (Δ r) a b c d' := fun r hr =>
    pairIncrement_eq (hΓ.comp (Continuous.prodMk_right r)) (hΔ.comp (Continuous.prodMk_right r))
      (h r hr) hR (hHg.comp (h := fun p : ℝ × ℝ => (r, p))
        (Continuous.prodMk_right r).continuousOn fun p hp => ⟨hr, hp⟩)
  rw [← hat 0 (left_mem_Icc.2 zero_le_one), ← hat 1 (right_mem_Icc.2 zero_le_one)]
  exact rectIncrement_eq_of_homotopy (hH.mono (prod_mono Subset.rfl hR)) fun r hr p hp =>
    glued_pair_ne_zero hHg ⟨hr, hR (rectEdges_subset hp)⟩ (h r hr p hp)

end IND

end FloerAnalysis

end
