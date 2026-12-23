import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SubdivisionSide
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The product between the two graphs of a subdivided complex

A point strictly between the two graphs lies on a segment from one to the other: the weights of
each side, scaled, give its two ends. Sliding along these segments makes the open set between the
graphs the middle level times a line.

## Main results

* `Canon.exists_joinProduct`
-/

noncomputable section

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)

/-- The weight of a face after the two sides are scaled to the totals `1 - τ` and `τ`. -/
def joinWeight (τ : ℝ) (x : K.space) (s : Finset E) : ℝ :=
  (if s ∈ sideFaces hK 1 then (1 - τ) / (1 - sideHeight hK 1 x) else τ / sideHeight hK 1 x) *
    faceWeight hK s x

/-- The point of the segment through a point at height `τ`. -/
def joinSlide (τ : ℝ) (x : K.space) : E :=
  ∑ s ∈ hK.toFinset, joinWeight hK τ x s • faceCentre s

theorem sum_joinWeight_lower {τ : ℝ} {x : K.space} (hx : sideHeight hK 1 x ≠ 1) :
    ∑ s ∈ sideFaces hK 1, joinWeight hK τ x s = 1 - τ := by
  have h : 1 - sideHeight hK 1 x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hsum : ∑ s ∈ sideFaces hK 1, faceWeight hK s x = 1 - sideHeight hK 1 x := by
    rw [sideHeight_apply]; ring
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [joinWeight, if_pos hs], ← Finset.mul_sum, hsum,
    div_mul_cancel₀ _ h]

variable (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q) {τ : ℝ} {x : K.space}
  (hx : sideHeight hK 1 x ∈ Ioo 0 1) (hτ : τ ∈ Ioo (0 : ℝ) 1)
include hpure hx hτ

/-- A slid point is in the space, at the given height, with the scaled weights. -/
theorem joinSlide_spec : ∃ y : K.space, (y : E) = joinSlide hK τ x ∧ sideHeight hK 1 y = τ ∧
    ∀ s ∈ K.faces, faceWeight hK s y = joinWeight hK τ x s := by
  obtain ⟨hx0, hx1⟩ := hx
  have hsub : sideFaces hK 1 ⊆ hK.toFinset := Finset.filter_subset _ _
  have hnn : ∀ s, 0 ≤ joinWeight hK τ x s := fun s ↦ by
    refine mul_nonneg ?_ (faceWeight_nonneg hK)
    split_ifs
    · exact div_nonneg (by linarith [hτ.2]) (by linarith)
    · exact div_nonneg hτ.1.le hx0.le
  have hupper : ∑ s ∈ hK.toFinset \ sideFaces hK 1, joinWeight hK τ x s = τ := by
    have hsum : ∑ s ∈ hK.toFinset \ sideFaces hK 1, faceWeight hK s x = sideHeight hK 1 x := by
      rw [Finset.sum_sdiff_eq_sub hsub, sum_faceWeight hK hpure x.2, sideHeight_apply]
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [joinWeight, if_neg (Finset.mem_sdiff.1 hs).2],
      ← Finset.mul_sum, hsum, div_mul_cancel₀ _ hx0.ne']
  have hone : ∑ s ∈ hK.toFinset, joinWeight hK τ x s = 1 := by
    rw [← Finset.sum_sdiff hsub, hupper, sum_joinWeight_lower hK hx1.ne]
    ring
  have hpos : ∀ s, 0 < joinWeight hK τ x s → 0 < faceWeight hK s x := fun s hs ↦
    (faceWeight_nonneg hK).lt_of_ne' fun h ↦ by simp [joinWeight, h] at hs
  obtain ⟨hy, hw⟩ := faceWeight_combination hK hpure (fun s _ ↦ hnn s) hone fun s hs t ht hs' ht' ↦
    subset_or_subset_of_faceWeight_pos hK hs ht (hpos s hs') (hpos t ht')
  refine ⟨⟨_, hy⟩, rfl, ?_, hw⟩
  rw [sideHeight_apply, Finset.sum_congr rfl fun s hs ↦ hw s ((mem_sideFaces hK).1 hs).1,
    sum_joinWeight_lower hK hx1.ne]
  ring

omit hτ in
/-- Sliding to its own height fixes a point. -/
theorem joinSlide_self : joinSlide hK (sideHeight hK 1 x) x = x := by
  conv_rhs => rw [← sum_faceWeight_smul_faceCentre hK hpure x.2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [joinWeight]
  split_ifs
  · rw [div_self (sub_ne_zero.2 hx.2.ne'), one_mul]
  · rw [div_self hx.1.ne', one_mul]

/-- Two slides make one. -/
theorem joinSlide_joinSlide {y : K.space} (hy : (y : E) = joinSlide hK τ x) {σ : ℝ} :
    joinSlide hK σ y = joinSlide hK σ x := by
  obtain ⟨y', hy', hh, hw⟩ := joinSlide_spec hK hpure hx hτ
  obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have h₁ : (1 : ℝ) - τ ≠ 0 := sub_ne_zero.2 hτ.2.ne'
  have h₂ : (1 : ℝ) - sideHeight hK 1 x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  have h₃ := hτ.1.ne'
  have h₄ := hx.1.ne'
  simp only [joinWeight, hh, hw s (hK.mem_toFinset.1 hs)]
  split_ifs <;> congr 1 <;> field_simp

omit hx hτ in
/-- The set between the two graphs is the middle level times the line, the height being the
sigmoid of the parameter. -/
theorem exists_joinProduct :
    ∃ e : {x : K.space // sideHeight hK 1 x = 1 / 2} × ℝ → K.space,
      IsOpenEmbedding e ∧ range e = sideHeight hK 1 ⁻¹' Ioo 0 1 ∧ (∀ a, e (a, 0) = a) ∧
      ∀ a t, sideHeight hK 1 (e (a, t)) = Real.sigmoid t := by
  set f := sideHeight hK 1
  set U : Set K.space := f ⁻¹' Ioo 0 1
  have hσ : ∀ t, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 :=
    fun t ↦ ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hhalf : ((1 : ℝ) / 2) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlevel : ∀ a : {x : K.space // f x = 1 / 2}, f a ∈ Ioo (0 : ℝ) 1 := fun a ↦ by
    rw [a.2]; exact hhalf
  choose S hS hSh hSw using fun p : {x : K.space // f x = 1 / 2} × ℝ ↦
    joinSlide_spec hK hpure (hlevel p.1) (hσ p.2)
  choose B hB hBh hBw using fun y : U ↦ joinSlide_spec hK hpure y.2 hhalf
  have hinv : ∀ u ∈ Ioo (0 : ℝ) 1, Real.sigmoid (-Real.log (u⁻¹ - 1)) = u := fun u hu ↦ by
    have h : 0 < u⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hu.1).2 hu.2)
    simp [Real.sigmoid_def, Real.exp_log h]
  have hC : Continuous fun p : ℝ × U ↦ joinSlide hK p.1 p.2.1 := by
    refine continuous_finsetSum _ fun s _ ↦ Continuous.smul ?_ continuous_const
    refine Continuous.mul ?_ ((continuous_faceWeight hK s).comp
      (continuous_subtype_val.comp continuous_snd))
    have hf : Continuous fun p : ℝ × U ↦ f p.2.1 :=
      f.continuous.comp (continuous_subtype_val.comp continuous_snd)
    split_ifs
    · exact (continuous_const.sub continuous_fst).div (continuous_const.sub hf)
        fun p ↦ (sub_pos.2 p.2.2.2).ne'
    · exact continuous_fst.div hf fun p ↦ p.2.2.1.ne'
  let Φ : ({x : K.space // f x = 1 / 2} × ℝ) ≃ₜ U :=
    { toFun := fun p ↦ ⟨S p, show f (S p) ∈ Ioo 0 1 by rw [hSh]; exact hσ _⟩
      invFun := fun y ↦ (⟨B y, hBh y⟩, -Real.log ((f y)⁻¹ - 1))
      left_inv := fun p ↦ by
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Real.sigmoid_injective ?_)
        · change (B _ : E) = p.1.1
          rw [hB, joinSlide_joinSlide hK hpure (hlevel p.1) (hσ p.2) (hS p)]
          exact (congrArg (joinSlide hK · p.1.1) p.1.2.symm).trans
            (joinSlide_self hK hpure (hlevel p.1))
        · change Real.sigmoid (-Real.log ((f (S p))⁻¹ - 1)) = _
          rw [hinv _ (by rw [hSh]; exact hσ _), hSh]
      right_inv := fun y ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        change (S _ : E) = y.1
        rw [hS]
        change joinSlide hK (Real.sigmoid _) (B y) = _
        rw [hinv _ y.2, joinSlide_joinSlide hK hpure y.2 hhalf (hB y)]
        exact joinSlide_self hK hpure y.2
      continuous_toFun := by
        refine Continuous.subtype_mk (IsInducing.subtypeVal.continuous_iff.2 ?_) _
        refine Continuous.congr ?_ fun p ↦ (hS p).symm
        exact hC.comp ((continuous_sigmoid.comp continuous_snd).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
            fun p ↦ hlevel p.1))
      continuous_invFun := by
        refine (Continuous.subtype_mk (IsInducing.subtypeVal.continuous_iff.2 ?_) _).prodMk ?_
        · exact (hC.comp (continuous_const.prodMk continuous_id)).congr fun y ↦ (hB y).symm
        · refine (Real.continuousOn_log.comp_continuous ?_ fun y ↦ ?_).neg
          · exact ((f.continuous.comp continuous_subtype_val).inv₀ fun y ↦ y.2.1.ne').sub
              continuous_const
          · exact (sub_pos.2 ((one_lt_inv₀ y.2.1).2 y.2.2)).ne' }
  refine ⟨fun p ↦ (Φ p : K.space),
    (f.continuous.isOpen_preimage _ isOpen_Ioo).isOpenEmbedding_subtypeVal.comp Φ.isOpenEmbedding,
    ?_, fun a ↦ ?_, fun a t ↦ hSh (a, t)⟩
  · exact (Φ.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · refine Subtype.ext ((hS (a, 0)).trans ?_)
    change joinSlide hK (Real.sigmoid 0) (a : K.space) = _
    rw [Real.sigmoid_zero, ← one_div]
    exact (congrArg (joinSlide hK · a.1) a.2.symm).trans (joinSlide_self hK hpure (hlevel a))

end Canon
