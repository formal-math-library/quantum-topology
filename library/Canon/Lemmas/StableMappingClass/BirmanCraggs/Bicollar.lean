/-
A bicollar of the surface of a topological Heegaard splitting.
-/
import Canon.Lemmas.Manifold3.HeegaardPieces
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Bicollars of Heegaard surfaces

The collars of the surface of a Heegaard splitting in the two pieces form together an open
embedding of the product of the surface with the line, the non-positive heights in the first
piece.

## Main results

* `StableMappingClass.BirmanCraggs.exists_bicollar`: the bicollar.
-/

noncomputable section

open Set Topology

namespace StableMappingClass.BirmanCraggs

/-- The height of a point of the line in a collar of one side. -/
def collarHeight (t : ℝ) : unitInterval :=
  ⟨|t| / (1 + |t|), div_nonneg (abs_nonneg t) (add_nonneg zero_le_one (abs_nonneg t)),
    (div_le_one (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t))).2 (by linarith)⟩

/-- The height is continuous. -/
theorem continuous_collarHeight : Continuous collarHeight :=
  (continuous_abs.div (continuous_const.add continuous_abs)
    fun t => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne').subtype_mk _

/-- The height is less than one. -/
theorem collarHeight_lt_one (t : ℝ) : (collarHeight t : ℝ) < 1 := by
  show |t| / (1 + |t|) < 1
  rw [div_lt_one (by positivity)]
  linarith

/-- The height determines the absolute value. -/
theorem abs_eq_of_collarHeight (t : ℝ) :
    (collarHeight t : ℝ) / (1 - collarHeight t) = |t| := by
  have h : 0 < 1 + |t| := by positivity
  show |t| / (1 + |t|) / (1 - |t| / (1 + |t|)) = |t|
  field_simp
  ring

/-- Every height less than one is the height of a non-negative number. -/
theorem collarHeight_div {s : unitInterval} (hs : (s : ℝ) < 1) :
    collarHeight ((s : ℝ) / (1 - s)) = s := by
  refine Subtype.ext ?_
  show |(s : ℝ) / (1 - s)| / (1 + |(s : ℝ) / (1 - s)|) = s
  rw [abs_of_nonneg (div_nonneg s.2.1 (by linarith))]
  have : (1 : ℝ) - s ≠ 0 := by linarith
  field_simp
  ring

/-- Opposite numbers have the same height. -/
theorem collarHeight_neg (t : ℝ) : collarHeight (-t) = collarHeight t :=
  Subtype.ext (by simp only [collarHeight, abs_neg])

/-- The height of zero is zero. -/
theorem collarHeight_zero : collarHeight 0 = 0 := Subtype.ext (by simp [collarHeight])

/-- The height is zero only at zero. -/
theorem eq_zero_of_collarHeight_eq_zero {t : ℝ} (h : collarHeight t = 0) : t = 0 :=
  abs_eq_zero.1 (by rw [← abs_eq_of_collarHeight t, h]; simp)

/-- The surface of a Heegaard splitting has a bicollar with the non-positive heights in the first
piece and the non-negative ones in the second. -/
theorem exists_bicollar {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    ∃ u : ↥(H₁ ∩ H₂) × ℝ → M, IsOpenEmbedding u ∧ (∀ p, u (p, 0) = p) ∧
      (∀ p t, u (p, t) ∈ H₁ ↔ t ≤ 0) ∧ ∀ p t, u (p, t) ∈ H₂ ↔ 0 ≤ t := by
  classical
  have := h.compactSpace
  have : CompactSpace ↥H₁ := isCompact_iff_compactSpace.1 h.isClosed_fst.isCompact
  have : CompactSpace ↥H₂ := isCompact_iff_compactSpace.1 h.isClosed_snd.isCompact
  obtain ⟨k₁, hk₁, hk₁0, hk₁b, hk₁o⟩ :=
    TopManifold.exists_boundaryCollar h.isTopologicalManifold_fst
  obtain ⟨k₂, hk₂, hk₂0, hk₂b, hk₂o⟩ :=
    TopManifold.exists_boundaryCollar h.isTopologicalManifold_snd
  let τ₁ : ↥(H₁ ∩ H₂) → ↥(TopManifold.boundary 3 ↥H₁) := fun p =>
    ⟨⟨p, p.2.1⟩, h.boundary_fst.superset p.2.2⟩
  let τ₂ : ↥(H₁ ∩ H₂) → ↥(TopManifold.boundary 3 ↥H₂) := fun p =>
    ⟨⟨p, p.2.2⟩, h.boundary_snd.superset p.2.1⟩
  let σ₁ : ↥(TopManifold.boundary 3 ↥H₁) → ↥(H₁ ∩ H₂) := fun y =>
    ⟨y, y.1.2, h.boundary_fst.subset y.2⟩
  let σ₂ : ↥(TopManifold.boundary 3 ↥H₂) → ↥(H₁ ∩ H₂) := fun y =>
    ⟨y, h.boundary_snd.subset y.2, y.1.2⟩
  have hτ₁ : Continuous τ₁ := by fun_prop
  have hτ₂ : Continuous τ₂ := by fun_prop
  let u : ↥(H₁ ∩ H₂) × ℝ → M := fun z =>
    if z.2 ≤ 0 then (k₁ (τ₁ z.1, collarHeight z.2) : M) else k₂ (τ₂ z.1, collarHeight z.2)
  have hneg : ∀ p t, t ≤ 0 → u (p, t) = k₁ (τ₁ p, collarHeight t) := fun p t ht => if_pos ht
  have hpos : ∀ p t, 0 ≤ t → u (p, t) = k₂ (τ₂ p, collarHeight t) := by
    intro p t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hneg p 0 le_rfl, collarHeight_zero, hk₁0, hk₂0]
    · exact if_neg ht.not_ge
  have h0 : ∀ p, u (p, 0) = p := fun p => by
    rw [hneg p 0 le_rfl, collarHeight_zero, hk₁0]
  have hm₁ : ∀ p t, u (p, t) ∈ H₁ ↔ t ≤ 0 := by
    intro p t
    refine ⟨fun hu => not_lt.1 fun ht => ?_, fun ht => by rw [hneg p t ht]; exact Subtype.prop _⟩
    rw [hpos p t ht.le] at hu
    exact ht.ne' (eq_zero_of_collarHeight_eq_zero (hk₂b _ _ (h.boundary_snd.superset hu)))
  have hm₂ : ∀ p t, u (p, t) ∈ H₂ ↔ 0 ≤ t := by
    intro p t
    refine ⟨fun hu => not_lt.1 fun ht => ?_, fun ht => by rw [hpos p t ht]; exact Subtype.prop _⟩
    rw [hneg p t ht.le] at hu
    exact ht.ne (eq_zero_of_collarHeight_eq_zero (hk₁b _ _ (h.boundary_fst.superset hu)))
  have hc₁ : Continuous fun z : ↥(H₁ ∩ H₂) × ℝ => (k₁ (τ₁ z.1, collarHeight z.2) : M) :=
    continuous_subtype_val.comp (k₁.continuous.comp
      ((hτ₁.comp continuous_fst).prodMk (continuous_collarHeight.comp continuous_snd)))
  have hc₂ : Continuous fun z : ↥(H₁ ∩ H₂) × ℝ => (k₂ (τ₂ z.1, collarHeight z.2) : M) :=
    continuous_subtype_val.comp (k₂.continuous.comp
      ((hτ₂.comp continuous_fst).prodMk (continuous_collarHeight.comp continuous_snd)))
  have hc : Continuous u := Continuous.if_le hc₁ hc₂ continuous_snd continuous_const fun z hz =>
    (hneg z.1 z.2 hz.le).symm.trans (hpos z.1 z.2 hz.ge)
  have habs : ∀ t s, collarHeight t = collarHeight s → |t| = |s| := fun t s he => by
    rw [← abs_eq_of_collarHeight t, ← abs_eq_of_collarHeight s, he]
  have hinj : Function.Injective u := by
    rintro ⟨p, t⟩ ⟨q, s⟩ he
    rcases le_total t 0 with ht | ht
    · have hs : s ≤ 0 := (hm₁ q s).1 (he ▸ (hm₁ p t).2 ht)
      rw [hneg p t ht, hneg q s hs] at he
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hk₁.injective (Subtype.ext he))
      have hts := habs t s e₂
      rw [abs_of_nonpos ht, abs_of_nonpos hs, neg_inj] at hts
      exact Prod.ext ((congrArg σ₁ e₁ : σ₁ (τ₁ p) = σ₁ (τ₁ q))) hts
    · have hs : 0 ≤ s := (hm₂ q s).1 (he ▸ (hm₂ p t).2 ht)
      rw [hpos p t ht, hpos q s hs] at he
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hk₂.injective (Subtype.ext he))
      have hts := habs t s e₂
      rw [abs_of_nonneg ht, abs_of_nonneg hs] at hts
      exact Prod.ext ((congrArg σ₂ e₁ : σ₂ (τ₂ p) = σ₂ (τ₂ q))) hts
  refine ⟨u, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj fun W hW => ?_, h0, hm₁,
    hm₂⟩
  -- the trace of the image on either piece is open there
  let V₁ : Set (↥(TopManifold.boundary 3 ↥H₁) × unitInterval) :=
    {y | (y.2 : ℝ) < 1 ∧ (σ₁ y.1, -((y.2 : ℝ) / (1 - y.2))) ∈ W}
  let V₂ : Set (↥(TopManifold.boundary 3 ↥H₂) × unitInterval) :=
    {y | (y.2 : ℝ) < 1 ∧ (σ₂ y.1, (y.2 : ℝ) / (1 - y.2)) ∈ W}
  have hV₁ : IsOpen V₁ := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const) hW
    refine (Continuous.continuousOn (by fun_prop)).prodMk (ContinuousOn.neg ?_)
    exact (Continuous.continuousOn (by fun_prop)).div₀ (Continuous.continuousOn (by fun_prop))
      fun y hy => sub_ne_zero.2 (ne_of_lt hy).symm
  have hV₂ : IsOpen V₂ := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const) hW
    refine (Continuous.continuousOn (by fun_prop)).prodMk ?_
    exact (Continuous.continuousOn (by fun_prop)).div₀ (Continuous.continuousOn (by fun_prop))
      fun y hy => sub_ne_zero.2 (ne_of_lt hy).symm
  have hO₁ : IsOpen (k₁ '' V₁) := by
    obtain ⟨O, hO, hOV⟩ := hk₁.isInducing.isOpen_iff.1 hV₁
    have e : k₁ '' V₁ = O ∩ k₁ '' {y | (y.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hOV.symm.subset hy, y, hy.1, rfl⟩
      · rintro ⟨hx, y, -, rfl⟩
        exact ⟨y, hOV.subset hx, rfl⟩
    rw [e]
    exact hO.inter hk₁o
  have hO₂ : IsOpen (k₂ '' V₂) := by
    obtain ⟨O, hO, hOV⟩ := hk₂.isInducing.isOpen_iff.1 hV₂
    have e : k₂ '' V₂ = O ∩ k₂ '' {y | (y.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hOV.symm.subset hy, y, hy.1, rfl⟩
      · rintro ⟨hx, y, -, rfl⟩
        exact ⟨y, hOV.subset hx, rfl⟩
    rw [e]
    exact hO.inter hk₂o
  have e₁ : (Subtype.val : ↥H₁ → M) ⁻¹' (u '' W) = k₁ '' V₁ := by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, hz, hx⟩
      have ht : t ≤ 0 := (hm₁ p t).1 (hx ▸ x.2)
      refine ⟨(τ₁ p, collarHeight t), ⟨collarHeight_lt_one t, ?_⟩,
        Subtype.ext ((hneg p t ht).symm.trans hx)⟩
      rw [abs_eq_of_collarHeight, abs_of_nonpos ht, neg_neg]
      exact hz
    · rintro ⟨⟨y, s⟩, ⟨hs, hy⟩, rfl⟩
      refine ⟨_, hy, ?_⟩
      have hs' : (s : ℝ) < 1 := hs
      have hle : -((s : ℝ) / (1 - s)) ≤ 0 := neg_nonpos.2 (div_nonneg s.2.1 (by linarith))
      have hh : collarHeight (-((s : ℝ) / (1 - s))) = s := by
        rw [collarHeight_neg, collarHeight_div hs']
      rw [hneg _ _ hle, hh]
  have e₂ : (Subtype.val : ↥H₂ → M) ⁻¹' (u '' W) = k₂ '' V₂ := by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, hz, hx⟩
      have ht : 0 ≤ t := (hm₂ p t).1 (hx ▸ x.2)
      refine ⟨(τ₂ p, collarHeight t), ⟨collarHeight_lt_one t, ?_⟩,
        Subtype.ext ((hpos p t ht).symm.trans hx)⟩
      rw [abs_eq_of_collarHeight, abs_of_nonneg ht]
      exact hz
    · rintro ⟨⟨y, s⟩, ⟨hs, hy⟩, rfl⟩
      refine ⟨_, hy, ?_⟩
      have hs' : (s : ℝ) < 1 := hs
      rw [hpos _ _ (div_nonneg s.2.1 (by linarith)), collarHeight_div hs']
  have ec : (u '' W)ᶜ = Subtype.val '' (k₁ '' V₁)ᶜ ∪ Subtype.val '' (k₂ '' V₂)ᶜ := by
    rw [← e₁, ← e₂, ← preimage_compl, ← preimage_compl, Subtype.image_preimage_coe,
      Subtype.image_preimage_coe, ← union_inter_distrib_right, h.union_eq_univ, univ_inter]
  rw [← isClosed_compl_iff, ec]
  exact (h.isClosed_fst.isClosedEmbedding_subtypeVal.isClosedMap _ hO₁.isClosed_compl).union
    (h.isClosed_snd.isClosedEmbedding_subtypeVal.isClosedMap _ hO₂.isClosed_compl)

end StableMappingClass.BirmanCraggs
