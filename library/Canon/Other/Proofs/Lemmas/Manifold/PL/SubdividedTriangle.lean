import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The triangles of a subdivision at an edge inside a triangle

An edge of a subdivision in a triangle of the subdivided complex lies in two of the triangles
there when it is inside, and in one when it is on the rim.

## Main results

* `Canon.IsSubdivision.card_trianglesIn`: the count.
-/

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K K' : Geometry.SimplicialComplex ℝ E} {F a τ t : Finset E}

omit [FiniteDimensional ℝ E] in
/-- An affine function vanishing at two distinct points of a segment vanishes at its ends. -/
theorem eq_zero_of_eq_zero_of_mem_segment (ℓ : E →ᴬ[ℝ] ℝ) {p q x y : E}
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) (hxy : x ≠ y) (hx₀ : ℓ x = 0)
    (hy₀ : ℓ y = 0) : ℓ p = 0 ∧ ℓ q = 0 := by
  obtain ⟨r, s, -, -, hrs, rfl⟩ := hx
  obtain ⟨r', s', -, -, hrs', rfl⟩ := hy
  have hval : ∀ r s : ℝ, r + s = 1 → ℓ (r • p + s • q) = r * ℓ p + s * ℓ q := fun r s h ↦
    Convex.combo_affine_apply (f := ℓ.toAffineMap) h
  rw [hval _ _ hrs] at hx₀
  rw [hval _ _ hrs'] at hy₀
  obtain rfl : s = 1 - r := by linarith
  obtain rfl : s' = 1 - r' := by linarith
  have hr : r - r' ≠ 0 := sub_ne_zero.2 fun h ↦ hxy (by rw [h])
  have h : (r - r') * (ℓ p - ℓ q) = 0 := by linarith
  have hpq : ℓ p - ℓ q = 0 := (mul_eq_zero.1 h).resolve_left hr
  have hqp : ℓ q = ℓ p := by linarith
  rw [hqp] at hx₀ ⊢
  constructor <;> linarith

namespace IsSubdivision

open scoped Classical in
/-- An edge of a subdivision inside a triangle of the complex is in two triangles of the
subdivision there, and in one when it lies on the rim. -/
theorem card_trianglesIn (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite) (hF : F ∈ K.faces)
    (hF₃ : F.card = 3) (ha : a ∈ K'.faces) (ha₂ : a.card = 2) (ht : t ∈ K.faces) (htF : t ⊆ F)
    (hat : openFace a ⊆ openFace t) :
    (hK'.toFinset.filter fun τ : Finset E ↦
      τ.card = 3 ∧ a ⊆ τ ∧ openFace τ ⊆ openFace F).card = if t = F then 2 else 1 := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ha₂
  have haF : convexHull ℝ (({p, q} : Finset E) : Set E) ⊆ convexHull ℝ (F : Set E) :=
    (convexHull_subset_of_openFace_subset hat).trans (convexHull_mono (Finset.coe_subset.2 htF))
  have hpF : p ∈ convexHull ℝ (F : Set E) := haF (subset_convexHull ℝ _ (by simp))
  have hqF : q ∈ convexHull ℝ (F : Set E) := haF (subset_convexHull ℝ _ (by simp))
  -- a vertex `c` of the triangle off the line of the edge
  obtain ⟨c, hcF, hind⟩ : ∃ c ∈ F, AffineIndependent ℝ ![p, q, c] := by
    by_contra! h
    have hcol : ∀ c ∈ F, c ∈ affineSpan ℝ ({p, q} : Set E) := fun c hc ↦ by
      by_contra hcs
      exact h c hc (affineIndependent_of_ne_of_mem_of_mem_of_notMem hpq
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hcs)
    have hle : affineSpan ℝ (F : Set E) ≤ affineSpan ℝ ({p, q} : Set E) :=
      affineSpan_le.2 fun c hc ↦ hcol c hc
    have h2 := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan] at h2
    have hF₂ : Module.finrank ℝ (vectorSpan ℝ (F : Set E)) = 2 := by
      have := (K.indep hF).finrank_vectorSpan (n := 2) (by simp [hF₃])
      rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
    have hpq₁ : Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set E)) ≤ 1 := by
      rw [vectorSpan_pair]
      exact (finrank_span_le_card _).trans (by simp)
    omega
  have hqc : p ≠ c ∧ q ≠ c := ⟨hind.injective.ne (a₁ := 0) (a₂ := 2) (by decide),
    hind.injective.ne (a₁ := 1) (a₂ := 2) (by decide)⟩
  have hthree : AffineIndependent ℝ ((↑) : ↥({p, q, c} : Finset E) → E) := by
    have hr := hind.range
    refine hr.mono fun z hz ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨ℓ, hℓ⟩ := exists_affine_interpolation hthree fun z ↦ if z = c then (1 : ℝ) else 0
  have hp₀ : ℓ p = 0 := by simp [hℓ, hqc.1]
  have hq₀ : ℓ q = 0 := by simp [hℓ, hqc.2]
  have hc₁ : ℓ c = 1 := by simp [hℓ]
  -- the points of the triangle in these coordinates
  have hrepr : ∀ y ∈ convexHull ℝ (F : Set E), ∃ α β : ℝ,
      α + β + ℓ y = 1 ∧ α • p + β • q + ℓ y • c = y := by
    intro y hy
    have hspan : affineSpan ℝ (range ![p, q, c]) = affineSpan ℝ (F : Set E) := by
      refine hind.affineSpan_eq_of_le_of_card_eq_finrank_add_one (affineSpan_le.2 ?_) ?_
      · rintro z ⟨i, rfl⟩
        fin_cases i
        exacts [convexHull_subset_affineSpan _ hpF, convexHull_subset_affineSpan _ hqF,
          subset_affineSpan ℝ _ hcF]
      · have := (K.indep hF).finrank_vectorSpan (n := 2) (by simp [hF₃])
        rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
        rw [direction_affineSpan, this]
        simp
    have hy' : y ∈ affineSpan ℝ (range ![p, q, c]) := hspan ▸ convexHull_subset_affineSpan _ hy
    obtain ⟨w, hw, hyw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hy'
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hyw
    have hlin : ℓ y = w 2 := by
      rw [hyw, affine_map_finsetSum ℓ _ hw]
      simp [Fin.sum_univ_three, hp₀, hq₀, hc₁]
    refine ⟨w 0, w 1, ?_, ?_⟩
    · simpa [hlin, Fin.sum_univ_three] using hw
    · rw [hlin]; conv_rhs => rw [hyw]
      simp [Fin.sum_univ_three]
  -- the third vertex of a triangle at the edge
  have hapex : ∀ τ ∈ hK'.toFinset.filter (fun τ : Finset E ↦
      τ.card = 3 ∧ {p, q} ⊆ τ ∧ openFace τ ⊆ openFace F),
      ∃ z, τ = {p, q, z} ∧ p ≠ z ∧ q ≠ z ∧ τ ∈ K'.faces ∧ z ∈ convexHull ℝ (F : Set E) ∧
        ℓ z ≠ 0 := by
    intro τ hτ
    obtain ⟨hτK, hτ₃, hpqτ, hτF⟩ := Finset.mem_filter.1 hτ
    rw [Set.Finite.mem_toFinset] at hτK
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (τ \ {p, q}).card = 1 by
      rw [Finset.card_sdiff_of_subset hpqτ, hτ₃, Finset.card_pair hpq])
    have hz' := Finset.mem_sdiff.1 (hz.symm.subset (Finset.mem_singleton_self z))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    have hτe : τ = {p, q, z} := by
      rw [← Finset.sdiff_union_of_subset hpqτ, hz]
      ext v
      simp [or_comm]
    have hzF : z ∈ convexHull ℝ (F : Set E) :=
      convexHull_subset_of_openFace_subset hτF (subset_convexHull ℝ _ hz'.1)
    refine ⟨z, hτe, Ne.symm hz'.2.1, Ne.symm hz'.2.2, hτK, hzF, fun hz₀ ↦ ?_⟩
    obtain ⟨α, β, hsum, hval⟩ := hrepr z hzF
    rw [hz₀, add_zero] at hsum
    rw [hz₀, zero_smul, add_zero] at hval
    have hp₁ := Ne.symm hz'.2.1
    have hq₁ := Ne.symm hz'.2.2
    have := weights_unique (K'.indep hτK)
      (w := fun v ↦ if v = p then α else if v = q then β else 0)
      (w' := fun v ↦ if v = z then (1 : ℝ) else 0)
      (by simp [hτe, hpq, hp₁, hq₁, hpq.symm, hp₁.symm, hq₁.symm, hsum])
      (by simp [hτe, hpq, hp₁, hq₁, hpq.symm, hp₁.symm, hq₁.symm]; exact hval)
      z (by simp [hτe])
    simp [hp₁.symm, hq₁.symm] at this
  -- a point of the edge
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ openFace ({p, q} : Finset E) :=
    ⟨fun _ ↦ 1 / 2, by simp, by simp [hpq], by simp [hpq]⟩
  set m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q with hm'
  -- each side has at most one triangle
  let side : Finset E → Bool := fun τ ↦ decide (∃ v ∈ τ, 0 < ℓ v)
  have hside : ∀ z : E, side {p, q, z} = decide (0 < ℓ z) := fun z ↦ by
    simp [side, hp₀, hq₀]
  have hinj : InjOn side (hK'.toFinset.filter fun τ : Finset E ↦
      τ.card = 3 ∧ {p, q} ⊆ τ ∧ openFace τ ⊆ openFace F) := by
    intro τ hτ τ' hτ' he
    obtain ⟨z, rfl, hpz, hqz, hτK, hzF, hz₀⟩ := hapex τ hτ
    obtain ⟨z', rfl, hpz', hqz', hτK', hzF', hz₀'⟩ := hapex τ' hτ'
    rw [hside, hside, decide_eq_decide] at he
    obtain ⟨α, β, hsum, hval⟩ := hrepr z hzF
    obtain ⟨α', β', hsum', hval'⟩ := hrepr z' hzF'
    set r := ℓ z' / ℓ z with hr
    have hrpos : 0 < r := by
      rcases lt_or_gt_of_ne hz₀ with h | h
      · exact div_pos_of_neg_of_neg
          (lt_of_le_of_ne (not_lt.1 fun h' ↦ h.not_gt (he.2 h')) hz₀') h
      · exact div_pos (he.1 h) h
    have hrz : r * ℓ z = ℓ z' := div_mul_cancel₀ _ hz₀
    -- the second apex in the coordinates of the first triangle
    set s₁ := α' - r * α
    set s₂ := β' - r * β
    have hs : r + s₁ + s₂ = 1 := by simp only [s₁, s₂]; linear_combination hsum' - r * hsum + hrz
    have hz' : z' = r • z + s₁ • p + s₂ • q := by
      rw [← hval', ← hval, ← hrz]
      simp only [s₁, s₂]
      module
    set ε := 1 / (2 * (2 + |s₁| + |s₂|)) with hε
    have hε₀ : 0 < ε := by positivity
    have hbound : ε * (2 + |s₁| + |s₂|) = 1 / 2 := by rw [hε]; field_simp
    have hs₁ : 0 < (1 - ε) / 2 + ε * s₁ := by
      nlinarith [neg_abs_le s₁, abs_nonneg s₂, abs_nonneg s₁]
    have hs₂ : 0 < (1 - ε) / 2 + ε * s₂ := by
      nlinarith [neg_abs_le s₂, abs_nonneg s₂, abs_nonneg s₁]
    refine face_eq_of_mem_openFace hτK hτK' (x := (1 - ε) • m + ε • z')
      ⟨fun v ↦ if v = z then ε * r else if v = p then (1 - ε) / 2 + ε * s₁
        else (1 - ε) / 2 + ε * s₂, ?_, ?_, ?_⟩
      ⟨fun v ↦ if v = z' then ε else (1 - ε) / 2, ?_, ?_, ?_⟩
    · intro v _
      dsimp only
      split_ifs
      exacts [mul_pos hε₀ hrpos, hs₁, hs₂]
    · simp [hpq, hpq.symm, hpz, hqz]
      linear_combination ε * hs
    · simp [hpq, hpq.symm, hpz, hqz, hz', hm']
      module
    · intro v _
      dsimp only
      split_ifs
      · exact hε₀
      · nlinarith [abs_nonneg s₂, abs_nonneg s₁]
    · simp [hpq, hpz', hqz']
      ring
    · simp [hpq, hpz', hqz', hm']
      module
  -- each side of the triangle gives a triangle
  have hex : ∀ v ∈ F, ℓ v ≠ 0 → ∃ τ ∈ hK'.toFinset.filter (fun τ : Finset E ↦
      τ.card = 3 ∧ {p, q} ⊆ τ ∧ openFace τ ⊆ openFace F), (side τ = decide (0 < ℓ v)) := by
    intro v hv hv₀
    obtain ⟨U, hU, hmU, hstar⟩ := exists_star_nhds hK' ha hm
    have hcont : Continuous fun l : ℝ ↦ (1 - l) • m + l • v := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by simpa using hmU)
    set l := min (δ / 2) (1 / 2)
    have hl : 0 < l := lt_min (by linarith) (by norm_num)
    have hl₁ : l ≤ 1 := (min_le_right _ _).trans (by norm_num)
    set y := (1 - l) • m + l • v with hy
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl]
      linarith [min_le_left (δ / 2) (1 / 2)])
    have hyF : y ∈ convexHull ℝ (F : Set E) :=
      convex_convexHull ℝ _ (haF (openFace_subset_convexHull _ hm)) (subset_convexHull ℝ _ hv)
        (by linarith) hl.le (by ring)
    have hval : ∀ r s : ℝ, ∀ x x' : E, r + s = 1 → ℓ (r • x + s • x') = r * ℓ x + s * ℓ x' :=
      fun r s x x' h ↦ Convex.combo_affine_apply (f := ℓ.toAffineMap) h
    have hm₀ : ℓ m = 0 := by rw [hm', hval _ _ _ _ (by norm_num), hp₀, hq₀]; ring
    have hy₀ : ℓ y = l * ℓ v := by rw [hy, hval _ _ _ _ (by ring), hm₀]; ring
    obtain ⟨τ, hτ, hpqτ, hyτ⟩ := hstar y ⟨hsub.space_eq ▸ K.convexHull_subset_space hF hyF, hyU⟩
    obtain ⟨u, hu, hτu⟩ := hsub.exists_openFace_subset hτ
    have huF : u ⊆ F := face_subset_of_mem hu hF (hτu hyτ) hyF
    have hle : τ.card ≤ 3 := (card_le_of_openFace_subset (K'.indep hτ) hτu).trans
      (hF₃ ▸ Finset.card_le_card huF)
    obtain ⟨w, hw, hw₁, hwy⟩ := hyτ
    have hℓy : ℓ y = ∑ x ∈ τ, w x * ℓ x := by
      rw [← hwy, affine_sum_smul ℓ hw₁]; rfl
    have hτ₃ : τ.card = 3 := by
      refine le_antisymm hle ?_
      by_contra hlt
      have he : ({p, q} : Finset E) = τ :=
        Finset.eq_of_subset_of_card_le hpqτ (by rw [Finset.card_pair hpq]; omega)
      rw [← he, Finset.sum_pair hpq, hp₀, hq₀, hy₀] at hℓy
      simp [hl.ne', hv₀] at hℓy
    have hu₃ : u = F := Finset.eq_of_subset_of_card_le huF
      ((hF₃.trans hτ₃.symm).le.trans (card_le_of_openFace_subset (K'.indep hτ) hτu))
    have hmem : τ ∈ hK'.toFinset.filter (fun τ : Finset E ↦
        τ.card = 3 ∧ {p, q} ⊆ τ ∧ openFace τ ⊆ openFace F) :=
      Finset.mem_filter.2 ⟨hK'.mem_toFinset.2 hτ, hτ₃, hpqτ, hu₃ ▸ hτu⟩
    refine ⟨τ, hmem, ?_⟩
    obtain ⟨z, rfl, hpz, hqz, -, -, hz₀⟩ := hapex τ hmem
    rw [hside, decide_eq_decide]
    rw [hy₀, Finset.sum_insert (by simp [hpq, hpz]), Finset.sum_pair hqz, hp₀, hq₀,
      mul_zero, zero_add, mul_zero, zero_add] at hℓy
    have hwz := hw z (by simp)
    rw [← mul_pos_iff_of_pos_left hwz, ← hℓy, mul_pos_iff_of_pos_left hl]
  rw [← Finset.card_image_of_injOn hinj]
  have htrue : true ∈ (hK'.toFinset.filter fun τ : Finset E ↦
      τ.card = 3 ∧ {p, q} ⊆ τ ∧ openFace τ ⊆ openFace F).image side := by
    obtain ⟨τ, hτ, hs⟩ := hex c hcF (by rw [hc₁]; exact one_ne_zero)
    exact Finset.mem_image.2 ⟨τ, hτ, by simp [hs, hc₁]⟩
  split_ifs with htF'
  · -- inside, the values of `ℓ` at the vertices take both signs
    obtain ⟨w, hw, hw₁, hwm⟩ := htF' ▸ hat hm
    have hzero : ∑ x ∈ F, w x * ℓ x = 0 := by
      have h1 : ℓ m = 0 := by
        rw [hm', show ℓ ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = _ from
          Convex.combo_affine_apply (f := ℓ.toAffineMap) (by norm_num)]
        show (1 / 2 : ℝ) • ℓ p + (1 / 2 : ℝ) • ℓ q = 0
        simp [hp₀, hq₀]
      rw [← h1, ← hwm, affine_sum_smul ℓ hw₁]
      rfl
    obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ F, ℓ v < 0 := by
      by_contra! h
      have := (Finset.sum_eq_zero_iff_of_nonneg
        fun x hx ↦ mul_nonneg (hw x hx).le (h x hx)).1 hzero c hcF
      simp [hc₁, (hw c hcF).ne'] at this
    obtain ⟨τ, hτ, hs⟩ := hex v hv hv₀.ne
    refine (Finset.card_eq_two.2 ⟨true, false, by simp, ?_⟩)
    refine subset_antisymm (fun b _ ↦ by cases b <;> simp) fun b hb ↦ ?_
    cases b
    · exact Finset.mem_image.2 ⟨τ, hτ, by simp [hs, hv₀.not_gt]⟩
    · exact htrue
  · -- on the rim, the side of the third vertex is the only one
    refine Finset.card_eq_one.2 ⟨true, Finset.eq_singleton_iff_unique_mem.2 ⟨htrue, ?_⟩⟩
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, rfl, -, -, -, hzF, hz₀⟩ := hapex τ hτ
    have ht₂ : t.card = 2 := le_antisymm
      (by have := Finset.card_lt_card (htF.ssubset_of_ne htF'); omega)
      (Finset.card_pair hpq ▸ card_le_of_openFace_subset (K'.indep ha) hat)
    obtain ⟨x₁, x₂, hx, rfl⟩ := Finset.card_eq_two.1 ht₂
    have hseg : ∀ v ∈ ({p, q} : Finset E), v ∈ segment ℝ x₁ x₂ := fun v hv ↦ by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact convexHull_subset_of_openFace_subset hat (subset_convexHull ℝ _ hv)
    obtain ⟨h₁, h₂⟩ := eq_zero_of_eq_zero_of_mem_segment ℓ (hseg p (by simp)) (hseg q (by simp))
      hpq hp₀ hq₀
    obtain ⟨w, hw, hw₁, hwz⟩ := Finset.mem_convexHull'.1 hzF
    have hℓz : ℓ z = ∑ x ∈ F, w x * ℓ x := by rw [← hwz, affine_sum_smul ℓ hw₁]; rfl
    have hnn : ∀ x ∈ F, 0 ≤ ℓ x := fun x hx' ↦ by
      obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.1 (show (F \ {x₁, x₂}).card = 1 by
        rw [Finset.card_sdiff_of_subset htF, hF₃, ht₂])
      have hzero : ∀ y ∈ F, y ≠ x₃ → ℓ y = 0 := fun y hy hne ↦ by
        by_cases hy' : y ∈ ({x₁, x₂} : Finset E)
        · rcases Finset.mem_insert.1 hy' with rfl | hy'
          · exact h₁
          · rw [Finset.mem_singleton.1 hy']; exact h₂
        · exact absurd (Finset.mem_singleton.1 (hx₃ ▸ Finset.mem_sdiff.2 ⟨hy, hy'⟩)) hne
      have hcx : c = x₃ := by
        by_contra hne
        exact one_ne_zero (hc₁.symm.trans (hzero c hcF hne))
      by_cases hxc : x = x₃
      · rw [hxc, ← hcx, hc₁]; exact zero_le_one
      · rw [hzero x hx' hxc]
    rw [hside, decide_eq_true_iff]
    refine lt_of_le_of_ne ?_ (Ne.symm hz₀)
    rw [hℓz]
    exact Finset.sum_nonneg fun x hx' ↦ mul_nonneg (hw x hx') (hnn x hx')

end IsSubdivision

end Canon
