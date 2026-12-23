import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith

/-!
# Model polygons

The convex polygon on finitely many points of the standard parabola, with vertices named by their
abscissas, its triangles, and its cuts along diagonals.
-/

open Set

namespace Canon

/-- The point of the standard parabola over a number. -/
def parabolaVertex (a : ℝ) : Fin 2 → ℝ :=
  ![a, a ^ 2]

/-- The affine function vanishing on the chord over `a` and `b`. -/
def chordForm (a b : ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) -
      (a + b) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin 2 → ℝ) (a * b)

/-- The value of the chord function. -/
theorem chordForm_apply (a b : ℝ) (z : Fin 2 → ℝ) :
    chordForm a b z = z 1 - (a + b) * z 0 + a * b := by
  simp [chordForm]

/-- On the parabola the chord function is the quadratic with roots at the ends of the chord. -/
theorem chordForm_parabolaVertex (a b c : ℝ) :
    chordForm a b (parabolaVertex c) = (c - a) * (c - b) := by
  simp [chordForm_apply, parabolaVertex]
  ring

/-- The polygon with the given abscissas of vertices. -/
def modelPolygon (S : Set ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (parabolaVertex '' S)

/-- Larger vertex sets give larger polygons. -/
theorem modelPolygon_mono {S S' : Set ℝ} (h : S ⊆ S') : modelPolygon S ⊆ modelPolygon S' :=
  convexHull_mono (image_mono h)

/-- A polygon with finitely many vertices is closed. -/
theorem isClosed_modelPolygon {S : Set ℝ} (hS : S.Finite) : IsClosed (modelPolygon S) :=
  (hS.image _).isClosed_convexHull ℝ

/-- The polygons lie above the parabola. -/
theorem sq_le_of_mem_modelPolygon {S : Set ℝ} {z : Fin 2 → ℝ} (hz : z ∈ modelPolygon S) :
    z 0 ^ 2 ≤ z 1 := by
  refine convexHull_min (t := {z : Fin 2 → ℝ | z 0 ^ 2 ≤ z 1}) ?_ ?_ hz
  · rintro _ ⟨a, -, rfl⟩
    simp [parabolaVertex]
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
      mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- A two-vertex polygon is a segment. -/
theorem modelPolygon_pair (a b : ℝ) :
    modelPolygon {a, b} = segment ℝ (parabolaVertex a) (parabolaVertex b) := by
  rw [modelPolygon, image_pair, convexHull_pair]

/-- Above the parabola the zeros of a chord function form the chord. -/
theorem mem_segment_of_chordForm_eq_zero {a b : ℝ} (hab : a < b) {z : Fin 2 → ℝ}
    (hz : z 0 ^ 2 ≤ z 1) (h : chordForm a b z = 0) :
    z ∈ segment ℝ (parabolaVertex a) (parabolaVertex b) := by
  rw [chordForm_apply] at h
  have h₁ : (z 0 - a) * (z 0 - b) ≤ 0 := by nlinarith
  have ha : a ≤ z 0 := by nlinarith
  have hb : z 0 ≤ b := by nlinarith
  have hne : b - a ≠ 0 := by linarith
  refine ⟨(b - z 0) / (b - a), (z 0 - a) / (b - a), div_nonneg (by linarith) (by linarith),
    div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
  funext i
  fin_cases i <;> simp [parabolaVertex] <;> field_simp
  · ring
  · linear_combination -(b - a) * h

variable {S : Set ℝ} {a b : ℝ}

/-- A diagonal cuts a polygon into the polygons on the vertices on its two sides. -/
theorem modelPolygon_eq_union (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    modelPolygon S = modelPolygon {c ∈ S | a ≤ c ∧ c ≤ b} ∪
      modelPolygon {c ∈ S | c ≤ a ∨ b ≤ c} := by
  set A := {c ∈ S | a ≤ c ∧ c ≤ b}
  set B := {c ∈ S | c ≤ a ∨ b ≤ c}
  refine Subset.antisymm ?_ (union_subset (modelPolygon_mono fun c hc ↦ hc.1)
    (modelPolygon_mono fun c hc ↦ hc.1))
  intro z hz
  have hS : S = A ∪ B := by
    refine Subset.antisymm (fun c hc ↦ ?_) (union_subset (fun c h ↦ h.1) fun c h ↦ h.1)
    rcases le_total a c with h₁ | h₁
    · rcases le_total c b with h₂ | h₂
      · exact Or.inl ⟨hc, h₁, h₂⟩
      · exact Or.inr ⟨hc, Or.inr h₂⟩
    · exact Or.inr ⟨hc, Or.inl h₁⟩
  have hA : ∀ u ∈ modelPolygon A, chordForm a b u ≤ 0 := by
    refine fun u hu ↦ convexHull_min (t := {u | chordForm a b u ≤ 0}) ?_ ?_ hu
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_ofPred_eq, chordForm_parabolaVertex]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hc.2.1]) (by linarith [hc.2.2])
    · exact (convex_Iic (0 : ℝ)).affine_preimage (chordForm a b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
  have hB : ∀ u ∈ modelPolygon B, 0 ≤ chordForm a b u := by
    refine fun u hu ↦ convexHull_min (t := {u | 0 ≤ chordForm a b u}) ?_ ?_ hu
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_ofPred_eq, chordForm_parabolaVertex]
      rcases hc.2 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    · exact (convex_Ici (0 : ℝ)).affine_preimage (chordForm a b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
  have haA : a ∈ A := ⟨ha, le_rfl, hab.le⟩
  have haB : a ∈ B := ⟨ha, Or.inl le_rfl⟩
  have hz' : z ∈ convexJoin ℝ (modelPolygon A) (modelPolygon B) := by
    rw [modelPolygon, hS, image_union, convexHull_union (Set.Nonempty.image _ ⟨a, haA⟩)
      (Set.Nonempty.image _ ⟨a, haB⟩)] at hz
    exact hz
  obtain ⟨u, hu, v, hv, hzuv⟩ := mem_convexJoin.1 hz'
  -- the segment from `u` to `v` meets the line of the chord inside the chord
  obtain ⟨c, hc, hc₀⟩ : ∃ c ∈ segment ℝ u v, chordForm a b c = 0 := by
    have h : (0 : ℝ) ∈ (chordForm a b) '' segment ℝ u v := by
      have him := image_segment ℝ (chordForm a b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) u v
      simp only [ContinuousAffineMap.coe_toAffineMap] at him
      rw [him, segment_eq_uIcc]
      exact ⟨(inf_le_left).trans (hA u hu), (hB v hv).trans le_sup_right⟩
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, h⟩
  have hcS : c ∈ modelPolygon S := by
    refine (convex_convexHull ℝ _).segment_subset ?_ ?_ hc
    · exact modelPolygon_mono (hS ▸ subset_union_left) hu
    · exact modelPolygon_mono (hS ▸ subset_union_right) hv
  have hseg := mem_segment_of_chordForm_eq_zero hab (sq_le_of_mem_modelPolygon hcS) hc₀
  rw [← modelPolygon_pair] at hseg
  have hcA : c ∈ modelPolygon A := modelPolygon_mono
    (insert_subset haA (singleton_subset_iff.2 ⟨hb, hab.le, le_rfl⟩)) hseg
  have hcB : c ∈ modelPolygon B := modelPolygon_mono
    (insert_subset haB (singleton_subset_iff.2 ⟨hb, Or.inr le_rfl⟩)) hseg
  rw [← insert_endpoints_openSegment] at hzuv
  rcases hzuv with rfl | rfl | hzuv
  · exact Or.inl hu
  · exact Or.inr hv
  · have hzuv := openSegment_subset_segment ℝ _ _ hzuv
    replace hzuv : z ∈ segment ℝ u c ∪ segment ℝ c v := by
      rw [segment_eq_image_lineMap] at hc hzuv
      obtain ⟨t, ht, rfl⟩ := hc
      obtain ⟨s, hs, rfl⟩ := hzuv
      have himg : ∀ x y, AffineMap.lineMap u v '' segment ℝ x y =
          segment ℝ (AffineMap.lineMap u v x) (AffineMap.lineMap u v y) :=
        fun x y ↦ image_segment ℝ (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] (Fin 2 → ℝ)) x y
      rcases le_total s t with h | h
      · left
        exact (by simpa using (himg 0 t).le ⟨s, by rw [segment_eq_Icc ht.1]; exact ⟨hs.1, h⟩, rfl⟩)
      · right
        exact (by simpa using (himg t 1).le ⟨s, by rw [segment_eq_Icc ht.2]; exact ⟨h, hs.2⟩, rfl⟩)
    exact hzuv.imp (fun h ↦ (convex_convexHull ℝ _).segment_subset hu hcA h)
      fun h ↦ (convex_convexHull ℝ _).segment_subset hcB hv h

/-- The two sides of a diagonal meet in it. -/
theorem modelPolygon_inter_subset (hab : a < b) :
    modelPolygon {c ∈ S | a ≤ c ∧ c ≤ b} ∩ modelPolygon {c ∈ S | c ≤ a ∨ b ≤ c} ⊆
      segment ℝ (parabolaVertex a) (parabolaVertex b) := by
  rintro z ⟨hz₁, hz₂⟩
  refine mem_segment_of_chordForm_eq_zero hab (sq_le_of_mem_modelPolygon hz₁) (le_antisymm ?_ ?_)
  · refine convexHull_min (t := {u | chordForm a b u ≤ 0}) ?_ ?_ hz₁
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_ofPred_eq, chordForm_parabolaVertex]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hc.2.1]) (by linarith [hc.2.2])
    · exact (convex_Iic (0 : ℝ)).affine_preimage (chordForm a b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
  · refine convexHull_min (t := {u | 0 ≤ chordForm a b u}) ?_ ?_ hz₂
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_ofPred_eq, chordForm_parabolaVertex]
      rcases hc.2 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    · exact (convex_Ici (0 : ℝ)).affine_preimage (chordForm a b : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)

/-- The abscissa and the height of a weighted sum of three points of the parabola. -/
theorem simplexMap_parabola (a b c : ℝ) (w : Fin 3 → ℝ) :
    simplexMap ![parabolaVertex a, parabolaVertex b, parabolaVertex c] w =
      ![w 0 * a + w 1 * b + w 2 * c, w 0 * a ^ 2 + w 1 * b ^ 2 + w 2 * c ^ 2] := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_three, parabolaVertex]

/-- The weights of a point of the plane for three points of the parabola. -/
noncomputable def parabolaWeights (a b c : ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![((a - b) * (a - c))⁻¹, 0,
      0]).toContinuousAffineMap.comp
      (chordForm b c) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![0, ((b - a) * (b - c))⁻¹,
      0]).toContinuousAffineMap.comp
      (chordForm a c) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![0, 0,
      ((c - a) * (c - b))⁻¹]).toContinuousAffineMap.comp
      (chordForm a b)

/-- Three distinct points of the parabola are affinely independent. -/
theorem affineIndependent_parabola {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![parabolaVertex a, parabolaVertex b, parabolaVertex c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h i
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [Fin.sum_univ_three, parabolaVertex] at h₀ h₁
  rw [Fin.sum_univ_three] at hw
  fin_cases i <;> simp
  · refine (mul_eq_zero.1 (show w 0 * ((a - b) * (a - c)) = 0 by
      linear_combination h₁ - (b + c) * h₀ + b * c * hw)).resolve_right ?_
    exact mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac)
  · refine (mul_eq_zero.1 (show w 1 * ((b - a) * (b - c)) = 0 by
      linear_combination h₁ - (a + c) * h₀ + a * c * hw)).resolve_right ?_
    exact mul_ne_zero (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hbc)
  · refine (mul_eq_zero.1 (show w 2 * ((c - a) * (c - b)) = 0 by
      linear_combination h₁ - (a + b) * h₀ + a * b * hw)).resolve_right ?_
    exact mul_ne_zero (sub_ne_zero.2 hac.symm) (sub_ne_zero.2 hbc.symm)

/-- The weights of a weighted sum are the weights. -/
theorem parabolaWeights_simplexMap {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {w : Fin 3 → ℝ} (hw : ∑ i, w i = 1) :
    parabolaWeights a b c (simplexMap ![parabolaVertex a, parabolaVertex b, parabolaVertex c] w) =
      w := by
  rw [Fin.sum_univ_three] at hw
  have h₁ := sub_ne_zero.2 hab
  have h₂ := sub_ne_zero.2 hac
  have h₃ := sub_ne_zero.2 hbc
  have h₁' := sub_ne_zero.2 hab.symm
  have h₂' := sub_ne_zero.2 hac.symm
  have h₃' := sub_ne_zero.2 hbc.symm
  rw [simplexMap_parabola]
  funext i
  fin_cases i <;> simp [parabolaWeights, chordForm_apply] <;> field_simp
  · linear_combination (-(b * c)) * hw
  · linear_combination (-(a * c)) * hw
  · linear_combination (-(a * b)) * hw

/-- The weights map the triangle on three points of the parabola onto the standard simplex. -/
theorem bijOn_parabolaWeights {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    BijOn (parabolaWeights a b c) (modelPolygon {a, b, c}) (stdSimplex ℝ (Fin 3)) := by
  have hs := bijOn_simplexMap (affineIndependent_parabola hab hac hbc)
  have hr : range ![parabolaVertex a, parabolaVertex b, parabolaVertex c] =
      parabolaVertex '' {a, b, c} := by
    ext z
    simp [image_insert_eq]
    tauto
  rw [hr] at hs
  have hl : LeftInvOn (parabolaWeights a b c)
      (simplexMap ![parabolaVertex a, parabolaVertex b, parabolaVertex c])
      (stdSimplex ℝ (Fin 3)) := fun w hw ↦ parabolaWeights_simplexMap hab hac hbc hw.2
  refine InvOn.bijOn ⟨?_, hl⟩ ?_ hs.mapsTo
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hs.surjOn hz
    rw [hl hw]
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hs.surjOn hz
    rw [hl hw]
    exact hw

end Canon
