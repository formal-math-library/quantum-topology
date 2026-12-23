/-
A flat framed disc from a map onto the bidisc with few singular values.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The box around a horizontal disc

A map of a compact space onto the bidisc, injective over the boundary, is restricted to the
preimage of a box `D² × D'` around a given horizontal disc that avoids a closed set of bad
values and whose side has no singular value.

* `TopologicalFour.Skyscraper.exists_regular_radius`: the radius of the small disc `D'`.
* `TopologicalFour.Skyscraper.exists_box`: the box.
* `TopologicalFour.Skyscraper.exists_framedDisc_of_replication`: the flat framed disc, from
  homeomorphisms agreeing over the boundary for the restricted maps.
* `TopologicalFour.Skyscraper.exists_embedding_box`: a homeomorphism of the restricted map's
  domain with the box, agreeing with the map over the boundary, is a flat framed disc.
-/

open Metric Set Function

namespace TopologicalFour.Skyscraper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Around a point off a closed set there is a disc that misses the set and has a boundary
circle without any point of a given countable set. -/
theorem exists_regular_radius {p : E} (hp : ‖p‖ < 1) {F S : Set E} (hF : IsClosed F)
    (hpF : p ∉ F) (hS : S.Countable) :
    ∃ ρ : ℝ, 0 < ρ ∧ ‖p‖ + ρ < 1 ∧ Disjoint (closedBall p ρ) F ∧ Disjoint (sphere p ρ) S := by
  obtain ⟨δ, hδ, hδF⟩ := Metric.isOpen_iff.1 hF.isOpen_compl p hpF
  set r := min δ (1 - ‖p‖)
  have hr : 0 < r := lt_min hδ (sub_pos.2 hp)
  obtain ⟨ρ, hρ, hρS⟩ : ∃ ρ ∈ Ioo 0 r, ρ ∉ (fun w => dist w p) '' S := by
    by_contra! h
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hr)) ((hS.image _).mono h)
  refine ⟨ρ, hρ.1, by linarith [hρ.2.trans_le (min_le_right δ _)], ?_, ?_⟩
  · exact disjoint_left.2 fun w hw hwF =>
      hδF ((mem_closedBall.1 hw).trans_lt (hρ.2.trans_le (min_le_left _ _))) hwF
  · exact disjoint_left.2 fun w hw hwS => hρS ⟨w, hwS, hw⟩

section Box

variable {E₁ : Type*} [NormedAddCommGroup E₁]

/-- The affine parametrisation of the box `D × closedBall p ρ` by the bidisc. -/
noncomputable def boxChart (p : E) {ρ : ℝ} (hρ : ρ ≠ 0) : E₁ × E ≃ₜ E₁ × E :=
  (Homeomorph.refl E₁).prodCongr ((Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addLeft p))

@[simp]
theorem boxChart_apply (p : E) {ρ : ℝ} (hρ : ρ ≠ 0) (z : E₁ × E) :
    boxChart p hρ z = (z.1, p + ρ • z.2) := rfl

variable {p : E} {ρ : ℝ}

theorem boxChart_mem_closedBall_iff (hρ : 0 < ρ) (z : E₁ × E) :
    boxChart p hρ.ne' z ∈ closedBall (0 : E₁) 1 ×ˢ closedBall p ρ ↔ ‖z‖ ≤ 1 := by
  simp [norm_smul, abs_of_pos hρ, Prod.norm_def, mul_le_iff_le_one_right hρ]

theorem boxChart_mem_ball_iff (hρ : 0 < ρ) (z : E₁ × E) :
    boxChart p hρ.ne' z ∈ ball (0 : E₁) 1 ×ˢ ball p ρ ↔ ‖z‖ < 1 := by
  simp [norm_smul, abs_of_pos hρ, Prod.norm_def, mul_lt_iff_lt_one_right hρ]

theorem boxChart_mem_bidisc (hρ : 0 < ρ) (hp : ‖p‖ + ρ < 1) {z : E₁ × E} (hz : ‖z‖ ≤ 1) :
    ‖boxChart p hρ.ne' z‖ ≤ 1 := by
  rw [Prod.norm_def, boxChart_apply]
  refine max_le ((norm_fst_le z).trans hz) ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg hρ.le]
  nlinarith [norm_snd_le z, norm_nonneg z.2]

/-- If the map over the box is replaced by a homeomorphism agreeing with it over the boundary of
the box, the box embeds with the given values on its boundary and its interior is open. -/
theorem exists_embedding_box {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → E₁ × E}
    (hf : Continuous f) (hρ : 0 < ρ)
    (e : {x : X // ‖(boxChart p hρ.ne').symm (f x)‖ ≤ 1} ≃ₜ closedBall (0 : E₁ × E) 1)
    (he : ∀ x, ‖(boxChart p hρ.ne').symm (f x.1)‖ = 1 →
      (e x : E₁ × E) = (boxChart p hρ.ne').symm (f x.1))
    (hsurj : ∀ z : E₁ × E, ‖z‖ = 1 → ∃ x, f x = boxChart p hρ.ne' z) :
    ∃ Φ : closedBall (0 : E₁ × E) 1 → X, Topology.IsEmbedding Φ ∧
      range Φ = f ⁻¹' (closedBall (0 : E₁) 1 ×ˢ closedBall p ρ) ∧
      (∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E)‖ = 1 → f (Φ z) = boxChart p hρ.ne' z) ∧
      IsOpen (Φ '' {z : closedBall (0 : E₁ × E) 1 | ‖(z : E₁ × E)‖ < 1}) := by
  refine ⟨fun z => (e.symm z).1, Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding, ?_,
    fun z hz => ?_, ?_⟩
  · rw [range_comp', e.symm.surjective.range_eq, image_univ, Subtype.range_coe_subtype]
    ext x
    rw [mem_ofPred_eq, mem_preimage, ← boxChart_mem_closedBall_iff hρ,
      (boxChart p hρ.ne').apply_symm_apply]
  · obtain ⟨x, hx⟩ := hsurj z hz
    have hxn : ‖(boxChart p hρ.ne').symm (f x)‖ = 1 := by
      rw [hx, (boxChart p hρ.ne').symm_apply_apply, hz]
    have hex : e ⟨x, hxn.le⟩ = z :=
      Subtype.ext (by rw [he _ hxn, hx, (boxChart p hρ.ne').symm_apply_apply])
    simp only [← hex, e.symm_apply_apply, hx]
  · have : (fun z => (e.symm z).1) '' {z | ‖(z : E₁ × E)‖ < 1} =
        {x | ‖(boxChart p hρ.ne').symm (f x)‖ < 1} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine lt_of_le_of_ne (e.symm z).2 fun h1 => ?_
        rw [mem_ofPred_eq, ← e.apply_symm_apply z, he _ h1, h1] at hz
        exact lt_irrefl _ hz
      · intro hx
        refine ⟨e ⟨x, hx.le⟩, lt_of_le_of_ne (mem_closedBall_zero_iff.1 (e _).2) fun h1 => ?_,
          by simp⟩
        obtain ⟨y, hy⟩ := hsurj _ h1
        have hyn : ‖(boxChart p hρ.ne').symm (f y)‖ = 1 := by
          rw [hy, (boxChart p hρ.ne').symm_apply_apply, h1]
        have hey : e ⟨y, hyn.le⟩ = e ⟨x, hx.le⟩ :=
          Subtype.ext (by rw [he _ hyn, hy, (boxChart p hρ.ne').symm_apply_apply])
        obtain rfl : y = x := congrArg Subtype.val (e.injective hey)
        exact hx.ne hyn
    rw [this]
    exact isOpen_lt (by fun_prop) continuous_const

/-- A map onto the bidisc, injective off countably many values inside with nowhere dense closure,
restricts over some box around a horizontal disc missing a closed set `F` of values to a map of
the same kind whose values avoid `F` and whose singular values stay off the boundary of the box. -/
theorem exists_box {X : Type*} {f : X → E₁ × E} {F S : Set (E₁ × E)}
    (hsurj : ∀ z : E₁ × E, ‖z‖ ≤ 1 → ∃ x, f x = z) (hp : ‖p‖ < 1) (hpF : p ∉ Prod.snd '' F)
    (hF : IsCompact F) (hSc : S.Countable) (hSd : IsNowhereDense S)
    (hSb : ∀ z ∈ S, ‖z‖ < 1) (hinj : ∀ x y, f x = f y → f x ∉ S → x = y) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ‖p‖ + ρ < 1 ∧
      (∀ z : E₁ × E, ‖z‖ ≤ 1 → boxChart p hρ.ne' z ∉ F ∧ ∃ x, f x = boxChart p hρ.ne' z) ∧
      (∀ z : E₁ × E, ‖z‖ = 1 → boxChart p hρ.ne' z ∉ S) ∧
      ∃ S' : Set (E₁ × E), S'.Countable ∧ IsNowhereDense S' ∧ (∀ z ∈ S', ‖z‖ < 1) ∧
        S' ⊆ boxChart p hρ.ne' ⁻¹' S ∧
        ∀ x y, f x = f y → ‖(boxChart p hρ.ne').symm (f x)‖ ≤ 1 →
          (boxChart p hρ.ne').symm (f x) ∉ S' → x = y := by
  obtain ⟨ρ, hρ, hp, hdF, hdS⟩ := exists_regular_radius hp
    (hF.image continuous_snd).isClosed hpF (hSc.image Prod.snd)
  refine ⟨ρ, hρ, hp, fun z hz => ⟨fun hzF => ?_, hsurj _ (boxChart_mem_bidisc hρ hp hz)⟩, ?_⟩
  · exact hdF.notMem_of_mem_left ((boxChart_mem_closedBall_iff hρ z).2 hz).2
      (mem_image_of_mem Prod.snd hzF)
  have hside : ∀ z : E₁ × E, ‖z‖ = 1 → boxChart p hρ.ne' z ∉ S := fun z hz hzS => by
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [← Prod.norm_def, hz] at h
    · have h1 := (norm_fst_le (boxChart p hρ.ne' z)).trans_lt (hSb _ hzS)
      rw [boxChart_apply, ← h] at h1
      exact lt_irrefl _ h1
    · refine hdS.notMem_of_mem_left ?_ (mem_image_of_mem Prod.snd hzS)
      simp [norm_smul, ← h, abs_of_pos hρ]
  refine ⟨hside, boxChart p hρ.ne' ⁻¹' S ∩ ball 0 1,
    (hSc.preimage (boxChart p hρ.ne').injective).mono inter_subset_left, ?_,
    fun z hz => mem_ball_zero_iff.1 hz.2, inter_subset_left, fun x y hxy hx hx' => ?_⟩
  · rw [IsNowhereDense] at hSd ⊢
    refine subset_empty_iff.1 ((interior_mono (closure_mono inter_subset_left)).trans ?_)
    rw [← (boxChart p hρ.ne').preimage_closure, ← (boxChart p hρ.ne').preimage_interior, hSd,
      preimage_empty]
  · refine hinj x y hxy fun hS => hx' ⟨?_, mem_ball_zero_iff.2 (hx.lt_of_ne fun h1 => ?_)⟩
    · simpa using hS
    · exact hside _ h1 (by rwa [Homeomorph.apply_symm_apply])

/-- If the restriction over every box off `F` can be replaced by a homeomorphism that agrees
with it over the boundary, then some box embeds with the given values on its boundary, and the
image of its interior is open. -/
theorem exists_framedDisc_of_replication {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → E₁ × E} (hf : Continuous f) {F S : Set (E₁ × E)}
    (hsurj : ∀ z : E₁ × E, ‖z‖ ≤ 1 → ∃ x, f x = z) (hp : ‖p‖ < 1) (hpF : p ∉ Prod.snd '' F)
    (hF : IsCompact F) (hSc : S.Countable) (hSd : IsNowhereDense S)
    (hSb : ∀ z ∈ S, ‖z‖ < 1) (hinj : ∀ x y, f x = f y → f x ∉ S → x = y)
    (hrep : ∀ (ρ : ℝ) (hρ : 0 < ρ),
      (∀ z : E₁ × E, ‖z‖ ≤ 1 → boxChart p hρ.ne' z ∉ F) →
      ∀ g : {x : X // ‖(boxChart p hρ.ne').symm (f x)‖ ≤ 1} → closedBall (0 : E₁ × E) 1,
      (∀ x, (g x : E₁ × E) = (boxChart p hρ.ne').symm (f x.1)) → Continuous g → Surjective g →
      ∀ S' : Set (E₁ × E), S'.Countable → IsNowhereDense S' → (∀ z ∈ S', ‖z‖ < 1) →
      S' ⊆ boxChart p hρ.ne' ⁻¹' S → (∀ x y, g x = g y → (g x : E₁ × E) ∉ S' → x = y) →
      ∃ e : {x : X // ‖(boxChart p hρ.ne').symm (f x)‖ ≤ 1} ≃ₜ closedBall (0 : E₁ × E) 1,
        ∀ x, ‖(g x : E₁ × E)‖ = 1 → e x = g x) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ‖p‖ + ρ < 1 ∧
      ∃ Φ : closedBall (0 : E₁ × E) 1 → X, Topology.IsEmbedding Φ ∧
        range Φ = f ⁻¹' (closedBall (0 : E₁) 1 ×ˢ closedBall p ρ) ∧
        (∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E)‖ = 1 →
          f (Φ z) = boxChart p hρ.ne' z) ∧
        IsOpen (Φ '' {z : closedBall (0 : E₁ × E) 1 | ‖(z : E₁ × E)‖ < 1}) := by
  obtain ⟨ρ, hρ, hp, hbox, -, S', hS'c, hS'd, hS'b, hS'S, hS'i⟩ :=
    exists_box hsurj hp hpF hF hSc hSd hSb hinj
  let g : {x : X // ‖(boxChart p hρ.ne').symm (f x)‖ ≤ 1} → closedBall (0 : E₁ × E) 1 :=
    fun x => ⟨(boxChart p hρ.ne').symm (f x.1), mem_closedBall_zero_iff.2 x.2⟩
  have hgs : Surjective g := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    obtain ⟨x, hx⟩ := (hbox z hz).2
    exact ⟨⟨x, by rw [hx, Homeomorph.symm_apply_apply]; exact hz⟩,
      Subtype.ext (by simp only [g, hx, Homeomorph.symm_apply_apply])⟩
  obtain ⟨e, he⟩ := hrep ρ hρ (fun z hz => (hbox z hz).1) g (fun _ => rfl)
    (by fun_prop) hgs S' hS'c hS'd hS'b hS'S fun x y hxy hx => Subtype.ext (hS'i x.1 y.1
      ((boxChart p hρ.ne').symm.injective (congrArg Subtype.val hxy)) x.2 hx)
  exact ⟨ρ, hρ, hp, exists_embedding_box hf hρ e
    (fun x hx => congrArg Subtype.val (he x hx)) fun z hz => (hbox z hz.le).2⟩

end Box

end TopologicalFour.Skyscraper
