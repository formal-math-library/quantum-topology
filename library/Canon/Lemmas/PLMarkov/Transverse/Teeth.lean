/-
The transverse Markov theorem for polygonal links: the geometry of single teeth.
-/
import Canon.Lemmas.PLMarkov.Transverse.Chains
import Canon.Lemmas.PLMarkov.Transverse.EdgeFamilies
import Canon.Lemmas.PLMarkov.Transverse.Freeness

/-!
# Single teeth

* `PolyLink.GoodTooth.sub`, `PolyLink.GoodTooth.of_le`: a standard tooth stays good on a smaller
  cell around its level, and when its apex moves towards the axis.
* `PolyLink.GoodTooth.lineMap_apex`, `PolyLink.GoodTooth.exists_standard`: the apex of a good
  tooth slides to a standard one inside the tooth.
* `PolyLink.GoodTooth.eventually`: being good is open.
* `PolyLink.FineCell`, `PolyLink.exists_grid`: the cells that carry good standard teeth of every
  level, and a finite set of parameters that cuts the edge into such cells.
-/

open Set Filter Topology Knot

namespace PolyLink

variable {n : ℕ} {Q : PolyLink n} {A B : R3}

/-- A cell of a clockwise segment is clockwise. -/
theorem cross2_cell_neg (hAB : cross2 A B < 0) {s t : ℝ} (hst : s < t) :
    cross2 (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) < 0 := by
  rw [cross2_lineMap_lineMap]
  exact mul_neg_of_pos_of_neg (sub_pos.2 hst) hAB

/-- A cell of a transverse segment is transverse. -/
theorem contactIncrement_cell_pos (hI : 0 < contactIncrement A B) {s t : ℝ} (hst : s < t) :
    0 < contactIncrement (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
  rw [contactIncrement_lineMap_lineMap]
  exact mul_pos (sub_pos.2 hst) hI

/-- A triangle is convex. -/
theorem lineMap_mem_triangle {X Y D D₁ : R3} (h₁ : D₁ ∈ triangle X Y D) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap D D₁ τ ∈ triangle X Y D := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := h₁
  refine ⟨τ * a, τ * b, 1 - τ + τ * c, mul_nonneg hτ.1 ha, mul_nonneg hτ.1 hb,
    add_nonneg (sub_nonneg.2 hτ.2) (mul_nonneg hτ.1 hc), ?_, ?_⟩
  · linear_combination τ * hsum
  · simp only [AffineMap.lineMap_apply_module]
    module

/-- A triangle contains the triangles of its base and its points. -/
theorem triangle_subset_of_mem' {X Y D D' : R3} (h : D' ∈ triangle X Y D) :
    triangle X Y D' ⊆ triangle X Y D := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := h
  rintro x ⟨α, β, γ, hα, hβ, hγ, hsum', rfl⟩
  exact ⟨α + γ * a, β + γ * b, γ * c, by positivity, by positivity, by positivity,
    by linear_combination hsum' + γ * hsum, by module⟩

/-- A triangle over a smaller cell lies in the triangle over the cell. -/
theorem triangle_cell_subset (A B D : R3) {s s' t t' : ℝ} (hst : s < t) (hs : s ≤ s')
    (hst' : s' ≤ t') (ht : t' ≤ t) :
    triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D ⊆
      triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D := by
  rintro x ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have h1 : 0 < t - s := sub_pos.2 hst
  set u := (s' - s) / (t - s) with hu
  set v := (t' - s) / (t - s) with hv
  have hu' : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hs) h1.le, (div_le_one h1).2 (by linarith)⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩
  have es : s' = s + u * (t - s) := by rw [hu, div_mul_cancel₀ _ h1.ne']; ring
  have et : t' = s + v * (t - s) := by rw [hv, div_mul_cancel₀ _ h1.ne']; ring
  refine ⟨α * (1 - u) + β * (1 - v), α * u + β * v, γ,
    add_nonneg (mul_nonneg hα (sub_nonneg.2 hu'.2)) (mul_nonneg hβ (sub_nonneg.2 hv'.2)),
    add_nonneg (mul_nonneg hα hu'.1) (mul_nonneg hβ hv'.1), hγ, by linear_combination hsum, ?_⟩
  rw [es, et]
  simp only [AffineMap.lineMap_apply_module]
  module

/-- The apex of a good tooth is off the line of the edge. -/
theorem GoodTooth.ne_lineMap {s t : ℝ} {D : R3} (h : GoodTooth Q A B s t D) (hAB : cross2 A B < 0)
    (τ : ℝ) : D ≠ AffineMap.lineMap A B τ := by
  rintro rfl
  have h1 := h.pos_left
  have h2 := h.pos_right
  rw [cross2_lineMap_lineMap] at h1 h2
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h.lt) hAB]

/-- In a tooth, the line of the edge meets only the base. -/
theorem mem_segment_of_mem_triangle_of_lineMap {D : R3} {s t : ℝ}
    (hD : ∀ τ : ℝ, D ≠ AffineMap.lineMap A B τ) {r : ℝ}
    (hx : (AffineMap.lineMap A B r : R3) ∈
      triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    (AffineMap.lineMap A B r : R3) ∈
      segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hx⟩ := hx
  rcases hγ.eq_or_lt with hγ0 | hγ0
  · subst hγ0
    exact ⟨α, β, hα, hβ, by linarith, by rw [hx]; simp⟩
  exfalso
  apply hD ((r - α * s - β * t) / γ)
  have h1 : γ • D = γ • (AffineMap.lineMap A B ((r - α * s - β * t) / γ) : R3) := by
    have h2 : γ • D = (AffineMap.lineMap A B r : R3) - α • (AffineMap.lineMap A B s : R3) -
        β • (AffineMap.lineMap A B t : R3) := by rw [hx]; abel
    have h3 : γ * ((r - α * s - β * t) / γ) = r - α * s - β * t := mul_div_cancel₀ _ hγ0.ne'
    have h4 : α = 1 - β - γ := by linarith
    rw [h2]
    simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul, mul_sub, mul_one, h3]
    subst h4
    module
  exact (smul_right_injective R3 hγ0.ne') h1

/-- The point set of a link meets a smaller tooth only in its base, when it meets the tooth only
in its base. -/
theorem free_of_cell {D : R3} {s s' t t' : ℝ} (hD : ∀ τ : ℝ, D ≠ AffineMap.lineMap A B τ)
    (hst : s < t) (hs : s ≤ s') (hst' : s' ≤ t') (ht : t' ≤ t)
    (hfree : ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D,
      x ∈ Q.carrier → x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t))
    {x : R3} (hx : x ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D)
    (hxQ : x ∈ Q.carrier) :
    x ∈ segment ℝ (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hfree x (triangle_cell_subset A B D hst hs hst' ht hx) hxQ
  have he : a • (AffineMap.lineMap A B s : R3) + b • (AffineMap.lineMap A B t : R3) =
      (AffineMap.lineMap A B (a * s + b * t) : R3) := by
    have h' : a = 1 - b := by linarith
    subst h'
    simp only [AffineMap.lineMap_apply_module]
    module
  rw [he] at hx ⊢
  exact mem_segment_of_mem_triangle_of_lineMap hD hx

/-- **A standard tooth stays good on a smaller cell around its level.** -/
theorem GoodTooth.sub {η ℓ s s' t t' : ℝ}
    (h : GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ))) (hI : 0 < contactIncrement A B)
    (hAB : cross2 A B < 0) (hη : 0 < η) (hs : s ≤ s') (hsℓ : s' < ℓ) (hℓt : ℓ < t')
    (ht : t' ≤ t) : GoodTooth Q A B s' t' (apexAt η (AffineMap.lineMap A B ℓ)) := by
  obtain ⟨⟨p1, p2⟩, t1, t2⟩ := pos_standardTooth hI hAB hη hsℓ hℓt
  exact ⟨h.nonneg.trans hs, hsℓ.trans hℓt, ht.trans h.le_one, p1, p2, t1, t2,
    fun x hx => free_of_cell (h.ne_lineMap hAB) h.lt hs (hsℓ.trans hℓt).le ht h.free hx⟩

/-- **The apex of a good tooth may move inside the tooth**, as long as the upper edges stay
counterclockwise and transverse. -/
theorem GoodTooth.of_mem {s t : ℝ} {D D' : R3} (h : GoodTooth Q A B s t D)
    (hD' : D' ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D)
    (p1 : 0 < cross2 (AffineMap.lineMap A B s) D') (p2 : 0 < cross2 D' (AffineMap.lineMap A B t))
    (t1 : 0 < contactIncrement (AffineMap.lineMap A B s) D')
    (t2 : 0 < contactIncrement D' (AffineMap.lineMap A B t)) : GoodTooth Q A B s t D' :=
  ⟨h.nonneg, h.lt, h.le_one, p1, p2, t1, t2,
    fun x hx => h.free x (triangle_subset_of_mem' hD' hx)⟩

/-- A convex combination of two positive numbers is positive. -/
theorem combination_pos {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < (1 - τ) * a + τ * b := by
  rcases hτ.1.eq_or_lt with rfl | h
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hτ.2) ha.le) (mul_pos h hb)

/-- The apexes between two good apexes, one inside the tooth of the other, are good. -/
theorem GoodTooth.lineMap_apex {s t : ℝ} {D D' : R3} (h : GoodTooth Q A B s t D)
    (h' : GoodTooth Q A B s t D')
    (hD' : D' ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : GoodTooth Q A B s t (AffineMap.lineMap D D' τ) := by
  have hc1 : ∀ v : R3, cross2 v (AffineMap.lineMap D D' τ) =
      (1 - τ) * cross2 v D + τ * cross2 v D' := fun v => by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hc2 : ∀ v : R3, cross2 (AffineMap.lineMap D D' τ) v =
      (1 - τ) * cross2 D v + τ * cross2 D' v := fun v => by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  refine h.of_mem (lineMap_mem_triangle hD' hτ) ?_ ?_ ?_ ?_
  · rw [hc1]
    exact combination_pos h.pos_left h'.pos_left hτ
  · rw [hc2]
    exact combination_pos h.pos_right h'.pos_right hτ
  · rw [contactIncrement_lineMap]
    exact combination_pos h.trans_left h'.trans_left hτ
  · rw [contactIncrement_lineMap_left]
    exact combination_pos h.trans_right h'.trans_right hτ

/-- An apex nearer to the axis lies in the tooth of an apex farther from it. -/
theorem apexAt_mem_triangle {η η₀ ℓ s t : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀) (hℓ : ℓ ∈ Icc s t)
    (hst : s < t) :
    apexAt η (AffineMap.lineMap A B ℓ) ∈ triangle (AffineMap.lineMap A B s)
      (AffineMap.lineMap A B t) (apexAt η₀ (AffineMap.lineMap A B ℓ)) := by
  have h0 : 0 < η₀ + 1 := by linarith
  have h1 : 0 < t - s := sub_pos.2 hst
  set μ := (ℓ - s) / (t - s) with hμdef
  have hμ : μ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hℓ.1) h1.le, (div_le_one h1).2 (by linarith [hℓ.2])⟩
  have he : ℓ = s + μ * (t - s) := by rw [hμdef, div_mul_cancel₀ _ h1.ne']; ring
  set c := (η + 1) / (η₀ + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := (div_le_one h0).2 (by linarith)
  have hce : c * (η₀ + 1) = η + 1 := div_mul_cancel₀ _ h0.ne'
  refine ⟨(1 - c) * (1 - μ), (1 - c) * μ, c,
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hμ.2), mul_nonneg (sub_nonneg.2 hc1) hμ.1, hc0,
    by ring, ?_⟩
  clear_value μ c
  subst he
  refine ext3 ?_ ?_ ?_ <;>
    simp only [apexAt_zero_apply, apexAt_one_apply, apexAt_two_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, AffineMap.lineMap_apply_module]
  · linear_combination ((A 0) + (s + μ * (t - s)) * (B 0 - A 0)) * hce
  · linear_combination ((A 1) + (s + μ * (t - s)) * (B 1 - A 1)) * hce
  · ring

/-- A standard tooth stays good when its apex moves towards the axis. -/
theorem GoodTooth.of_le {η η₀ ℓ s t : ℝ}
    (h : GoodTooth Q A B s t (apexAt η₀ (AffineMap.lineMap A B ℓ)))
    (hI : 0 < contactIncrement A B) (hAB : cross2 A B < 0) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hℓ : ℓ ∈ Ioo s t) : GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ)) := by
  obtain ⟨⟨p1, p2⟩, t1, t2⟩ := pos_standardTooth hI hAB hη hℓ.1 hℓ.2
  exact h.of_mem (apexAt_mem_triangle hη hη₀ ⟨hℓ.1.le, hℓ.2.le⟩ h.lt) p1 p2 t1 t2

/-- **A good tooth contains standard teeth of a level inside its cell.** -/
theorem GoodTooth.exists_standard {s t : ℝ} {D : R3} (h : GoodTooth Q A B s t D)
    (hI : 0 < contactIncrement A B) (hAB : cross2 A B < 0) :
    ∃ ℓ ∈ Ioo s t, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ)) ∧
      apexAt η (AffineMap.lineMap A B ℓ) ∈
        triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D := by
  obtain ⟨q, α, β, γ, hα, hβ, hγ, hsum, hq, hq1, hq2⟩ := exists_axisPt_of_transverse_tooth
    (cross2_cell_neg hAB h.lt) h.pos_left h.pos_right (contactIncrement_cell_pos hI h.lt)
    h.trans_left h.trans_right
  have hz := height_lt_of_clockwise hI hAB.le
  rw [lineMap_height] at hq1 hq2
  set ℓ := (q - A 2) / (B 2 - A 2) with hℓdef
  have hℓe : ℓ * (B 2 - A 2) = q - A 2 := div_mul_cancel₀ _ (sub_pos.2 hz).ne'
  have hℓ : ℓ ∈ Ioo s t := by constructor <;> nlinarith
  have hp : (AffineMap.lineMap A B ℓ : R3) 2 = q := by rw [lineMap_height, hℓe]; ring
  refine ⟨ℓ, hℓ, ?_⟩
  set μ := (ℓ - s) / (t - s) with hμdef
  have hts : 0 < t - s := sub_pos.2 h.lt
  have he : (AffineMap.lineMap A B ℓ : R3) =
      (1 - μ) • AffineMap.lineMap A B s + μ • AffineMap.lineMap A B t := by
    rw [show ℓ = s + μ * (t - s) by rw [hμdef, div_mul_cancel₀ _ hts.ne']; ring]
    simp only [AffineMap.lineMap_apply_module]
    module
  have e1 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < (1 + η) * α - η * (1 - μ) :=
    (Continuous.tendsto (by fun_prop) 0).eventually (lt_mem_nhds (by simpa using hα))
  have e2 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < (1 + η) * β - η * μ :=
    (Continuous.tendsto (by fun_prop) 0).eventually (lt_mem_nhds (by simpa using hβ))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2]
    with η hη h1 h2
  have hmem : apexAt η (AffineMap.lineMap A B ℓ) ∈
      triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D := by
    refine ⟨(1 + η) * α - η * (1 - μ), (1 + η) * β - η * μ, (1 + η) * γ, h1.le, h2.le,
      mul_nonneg (by linarith [show 0 < η from hη]) hγ.le,
      by linear_combination (1 + η) * hsum, ?_⟩
    rw [apexAt, hp, hq, he]
    module
  obtain ⟨⟨p1, p2⟩, t1, t2⟩ := pos_standardTooth hI hAB hη hℓ.1 hℓ.2
  exact ⟨h.of_mem hmem p1 p2 t1 t2, hmem⟩

/-! ### Openness -/

/-- **Being good is open.** -/
theorem GoodTooth.eventually {X : Type*} [TopologicalSpace X] (hQ : Q.Embedded)
    (hT : Q.Transverse) (hAB : (A, B) ∈ Q.negEdges) {s t : X → ℝ} {D : X → R3} {x₀ : X}
    (hs : Continuous s) (ht : Continuous t) (hD : Continuous D)
    (h : GoodTooth Q A B (s x₀) (t x₀) (D x₀)) :
    ∀ᶠ x in 𝓝 x₀, 0 ≤ s x → t x ≤ 1 → GoodTooth Q A B (s x) (t x) (D x) := by
  have hI := hT _ hAB.1
  have hp : ∀ {f : X → ℝ}, Continuous f →
      Continuous fun x => (AffineMap.lineMap A B (f x) : R3) := fun hf =>
    continuous_const.lineMap continuous_const hf
  set K : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      exact ⟨⟨ha, hb⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩
  set f : X × (ℝ × ℝ) → R3 := fun z => z.2.1 • (AffineMap.lineMap A B (s z.1) : R3) +
    z.2.2 • (AffineMap.lineMap A B (t z.1) : R3) + (1 - z.2.1 - z.2.2) • D z.1 with hf
  have hfc : Continuous f := by
    have h1 := (hp hs).comp (continuous_fst (X := X) (Y := ℝ × ℝ))
    have h2 := (hp ht).comp (continuous_fst (X := X) (Y := ℝ × ℝ))
    have h3 := hD.comp (continuous_fst (X := X) (Y := ℝ × ℝ))
    simp only [hf]
    fun_prop
  have hfree : ∀ e ∈ Q.edges, Disjoint (segment ℝ A B) (segment ℝ e.1 e.2) →
      ∀ᶠ x in 𝓝 x₀, ∀ z ∈ K, f (x, z) ∉ segment ℝ e.1 e.2 := by
    intro e he hdisj
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    refine ((isClosed_segment e.1 e.2).preimage hfc).isOpen_compl.mem_nhds fun hmem => ?_
    have hb := h.free _ ⟨z.1, z.2, 1 - z.1 - z.2, hz.1, hz.2.1, by linarith [hz.2.2], by ring,
      rfl⟩ ⟨e, he, hmem⟩
    refine Set.disjoint_left.1 hdisj ((convex_segment A B).segment_subset ?_ ?_ hb) hmem
    · exact lineMap_mem_segment ℝ A B ⟨h.nonneg, h.lt.le.trans h.le_one⟩
    · exact lineMap_mem_segment ℝ A B ⟨h.nonneg.trans h.lt.le, h.le_one⟩
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ e ∈ Q.edges, Disjoint (segment ℝ A B) (segment ℝ e.1 e.2) →
      ∀ z ∈ K, f (x, z) ∉ segment ℝ e.1 e.2 := by
    rw [eventually_all_finite Q.finite_edges]
    intro e he
    by_cases hd : Disjoint (segment ℝ A B) (segment ℝ e.1 e.2)
    · filter_upwards [hfree e he hd] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hd
  filter_upwards [hall, hs.continuousAt.eventually_lt ht.continuousAt h.lt,
    ((continuous_cross2 (hp hs) hD).tendsto x₀).eventually (lt_mem_nhds h.pos_left),
    ((continuous_cross2 hD (hp ht)).tendsto x₀).eventually (lt_mem_nhds h.pos_right),
    ((continuous_contactIncrement (hp hs) hD).tendsto x₀).eventually (lt_mem_nhds h.trans_left),
    ((continuous_contactIncrement hD (hp ht)).tendsto x₀).eventually (lt_mem_nhds h.trans_right)]
    with x hx hst p1 p2 t1 t2 h0 h1
  refine ⟨h0, hst, h1, p1, p2, t1, t2, fun y hy hyQ => ?_⟩
  have hg : GoodTooth (fun _ : Fin n => ([] : List R3)) A B (s x) (t x) (D x) :=
    ⟨h0, hst, h1, p1, p2, t1, t2, fun y _ hy' => by
      obtain ⟨e, ⟨i, hi⟩, -⟩ := hy'
      simp [edgeList] at hi⟩
  have hline := hg.ne_lineMap hAB.2
  obtain ⟨e, he, hye⟩ := hyQ
  have hbase : ∀ r : ℝ, y = AffineMap.lineMap A B r →
      y ∈ segment ℝ (AffineMap.lineMap A B (s x)) (AffineMap.lineMap A B (t x)) := by
    rintro r rfl
    exact mem_segment_of_mem_triangle_of_lineMap hline hy
  by_cases heU : e = (A, B)
  · subst heU
    rw [segment_eq_image_lineMap] at hye
    obtain ⟨r, -, rfl⟩ := hye
    exact hbase r rfl
  rcases hQ.disjoint_or_consecutive hAB.1 he (fun h => heU h.symm) with h2 | h2 | h2
  · -- the edge that arrives at `A`
    dsimp only at h2
    have hle := contactIncrement_nonpos_of_mem_segment (v := A) (X := e.1)
      (h2 ▸ (hT e he).le) (by rwa [h2] at hye)
    obtain ⟨i1, i2⟩ := hg.contactIncrement_start hI hy
    obtain ⟨i3, i4⟩ := hg.contactIncrement_end hI hy
    have key : (t x - s x) * contactIncrement A y =
        t x * contactIncrement (AffineMap.lineMap A B (s x)) y -
          s x * contactIncrement (AffineMap.lineMap A B (t x)) y := by
      simp only [contactIncrement_lineMap_left]
      ring
    have e1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hst.le) hle
    have e2 := mul_nonneg (h0.trans hst.le) i1
    have e3 := mul_nonpos_of_nonneg_of_nonpos h0 i3
    have e4 : t x * contactIncrement (AffineMap.lineMap A B (s x)) y = 0 := by linarith
    rw [i2 ((mul_eq_zero.1 e4).resolve_left (h0.trans_lt hst).ne')]
    exact left_mem_segment ℝ _ _
  · -- the edge that leaves `B`
    dsimp only at h2
    have hge := contactIncrement_nonneg_of_mem_segment (v := B) (X := e.2)
      (h2 ▸ (hT e he).le) (by rwa [← h2] at hye)
    obtain ⟨i1, i2⟩ := hg.contactIncrement_start hI hy
    obtain ⟨i3, i4⟩ := hg.contactIncrement_end hI hy
    have key : (t x - s x) * contactIncrement B y =
        (1 - s x) * contactIncrement (AffineMap.lineMap A B (t x)) y -
          (1 - t x) * contactIncrement (AffineMap.lineMap A B (s x)) y := by
      simp only [contactIncrement_lineMap_left]
      ring
    have e1 := mul_nonneg (sub_nonneg.2 hst.le) hge
    have e2 := mul_nonneg (sub_nonneg.2 h1) i1
    have e3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hst.le.trans h1)) i3
    have e4 : (1 - s x) * contactIncrement (AffineMap.lineMap A B (t x)) y = 0 := by linarith
    rw [i4 ((mul_eq_zero.1 e4).resolve_left (sub_pos.2 (hst.trans_le h1)).ne')]
    exact right_mem_segment ℝ _ _
  · obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hy
    refine absurd hye ?_
    have := hx e he (Set.disjoint_left.2 h2) (a, b) ⟨ha, hb, by linarith⟩
    simpa [hf, show 1 - a - b = c by linarith] using this

/-! ### Fine cells -/

/-- The interior of the cell is clear and the cell carries free standard teeth of all compact
ranges of levels, with all small apex parameters. -/
structure FineCell (Q : PolyLink n) (A B : R3) (s t : ℝ) : Prop where
  /-- The cell starts in the segment. -/
  nonneg : 0 ≤ s
  /-- The cell is not degenerate. -/
  lt : s < t
  /-- The cell ends in the segment. -/
  le_one : t ≤ 1
  /-- The interior is clear. -/
  clear : ∀ r ∈ Ioo s t, Q.Clear (AffineMap.lineMap A B r)
  /-- Standard teeth are free. -/
  good : ∀ l₁ l₂ : ℝ, s < l₁ → l₁ ≤ l₂ → l₂ < t → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ Icc l₁ l₂,
    GoodTooth Q A B s t (apexAt η (AffineMap.lineMap A B ℓ))

/-- A part of a fine cell is fine. -/
theorem FineCell.sub {s s' t t' : ℝ} (h : FineCell Q A B s t) (hI : 0 < contactIncrement A B)
    (hAB : cross2 A B < 0) (hs : s ≤ s') (hst : s' < t') (ht : t' ≤ t) :
    FineCell Q A B s' t' := by
  refine ⟨h.nonneg.trans hs, hst, ht.trans h.le_one,
    fun r hr => h.clear r ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩, fun l₁ l₂ h1 h2 h3 => ?_⟩
  filter_upwards [h.good l₁ l₂ (hs.trans_lt h1) h2 (h3.trans_le ht), self_mem_nhdsWithin]
    with η hη hη0 ℓ hℓ
  exact (hη ℓ hℓ).sub hI hAB hη0 hs (h1.trans_le hℓ.1) (hℓ.2.trans_lt h3) ht

/-- **An unshaded negative edge is cut into fine cells by finitely many parameters.** -/
theorem exists_grid (hQ : Q.Embedded) (hT : Q.Transverse) (hg : Q.AxisGeneric)
    (hAB : (A, B) ∈ Q.negEdges) (hU : Q.Unshaded (A, B)) :
    ∃ G : Finset ℝ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → (∀ g ∈ G, g ∉ Ioo s t) →
      FineCell Q A B s t := by
  classical
  obtain ⟨w, hw, hfree⟩ := exists_width hQ hT hg hAB hU
  have hI := hT _ hAB.1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / w)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨(finite_not_clear hT hg hAB hU).toFinset ∪
    (Finset.range (N + 1)).image fun k : ℕ => (k : ℝ) / N, fun s t h0 hst h1 hG => ?_⟩
  have hclear : ∀ r ∈ Ioo s t, Q.Clear (AffineMap.lineMap A B r) := by
    intro r hr
    by_contra hc
    exact hG r (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2
      ⟨⟨h0.trans hr.1.le, hr.2.le.trans h1⟩, hc⟩)) hr
  have hgap : t - s < w := by
    by_contra hle
    set k := ⌊s * N⌋₊ + 1 with hk
    have hk1 : s < (k : ℝ) / N := by
      rw [lt_div_iff₀ hN0, hk]
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : 2 < (N : ℝ) * w := by rwa [div_lt_iff₀ hw] at hN
    have h3 := Nat.floor_le (mul_nonneg h0 hN0.le)
    have hk2 : (k : ℝ) / N < t := by
      rw [div_lt_iff₀ hN0, hk]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) hN0.le]
    have hkN : k ≤ N := by
      have : (k : ℝ) < N := by
        have := (div_lt_iff₀ hN0).1 (hk2.trans_le h1)
        linarith
      exact le_of_lt (by exact_mod_cast this)
    exact hG _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)) ⟨hk1, hk2⟩
  refine ⟨h0, hst, h1, hclear, fun l₁ l₂ hl₁ hl hl₂ => ?_⟩
  filter_upwards [hfree s t h0 hst h1 hgap hclear l₁ l₂ hl₁ hl hl₂, self_mem_nhdsWithin]
    with η hη hη0 ℓ hℓ
  obtain ⟨⟨p1, p2⟩, t1, t2⟩ :=
    pos_standardTooth hI hAB.2 hη0 (hl₁.trans_le hℓ.1) (hℓ.2.trans_lt hl₂)
  exact ⟨h0, hst, h1, p1, p2, t1, t2, hη ℓ hℓ⟩

end PolyLink
