import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tracks in a part of the slab

Tracks that stand still between two heights leave room there: after an affine change of the
height the knot meets the slab in straight lines again. So inserting tracks, and then others in
the room, is inserting concatenated tracks.

## Main results

* `Canon.PlaneMotion.MeetsInLines.exists_rescale`
* `Canon.PlaneMotion.MeetsInLines.exists_lowerHalf`
* `Canon.PlaneMotion.MeetsInLines.exists_upperHalf`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

/-- The affine change of the height with slope `exp c` and shift `b`, as an ambient isotopy. -/
def heightIsotopy (c b : ℝ) : AmbientIsotopy where
  toFun t y := point (shadow y) (Real.exp (t * c) * y 2 + t * b)
  invFun t y := point (shadow y) (Real.exp (-(t * c)) * (y 2 - t * b))
  smooth := contDiff_point.comp ((contDiff_shadow.comp contDiff_snd).prodMk
    (((contDiff_fst.mul contDiff_const).exp.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_const)))
  smooth_inv := contDiff_point.comp ((contDiff_shadow.comp contDiff_snd).prodMk
    ((contDiff_fst.mul contDiff_const).neg.exp.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).sub
        (contDiff_fst.mul contDiff_const))))
  left_inv t y := by
    simp [← mul_assoc, ← Real.exp_add]
  right_inv t y := by
    simp [← mul_assoc, ← Real.exp_add]
  map_zero y := by simp

lemma heightIsotopy_toFun_one (c b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (heightIsotopy c b).toFun 1 y = point (shadow y) (Real.exp c * y 2 + b) := by
  simp [heightIsotopy]

variable {C S : Set ℂ} {γ δ η : ℂ → ℝ → ℂ}

namespace MeetsInLines

variable {K : Knot} (h : MeetsInLines K C S)
include h

/-- Tracks that stand still between the heights `a` and `b` leave room for further tracks. -/
theorem exists_rescale (hγ : IsTracks C S γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hstill : ∀ q ∈ S, ∀ z ∈ Icc a b, γ q z = q) :
    ∃ (K₁ : Knot) (h₁ : MeetsInLines K₁ C S), K₁.type = (h.insert hγ).type ∧
      ∀ η (hη : IsTracks C S η) δ (hδ : IsTracks C S δ),
        (∀ q ∈ S, ∀ z, δ q z = γ q z + (η q ((z - a) / (b - a)) - q)) →
          (h₁.insert hη).type = (h.insert hδ).type := by
  classical
  have hd : 0 < b - a := sub_pos.2 hab
  set ψ := heightIsotopy (-Real.log (b - a)) (-a / (b - a))
  have hψ : ∀ y, ψ.toFun 1 y = point (shadow y) ((y 2 - a) / (b - a)) := fun y => by
    rw [heightIsotopy_toFun_one, Real.exp_neg, Real.exp_log hd]
    congr 1
    field_simp
    ring
  have hmem : ∀ z, (z - a) / (b - a) ∈ Icc (0 : ℝ) 1 ↔ z ∈ Icc a b := fun z => by
    rw [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd, mem_Icc]
    constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
  set Kg := h.insert hγ
  -- in the rescaled slab the inserted knot shows straight lines
  have hline : ∀ t, ψ.toFun 1 (Kg.curve t) ∈ slab C →
      K.curve t ∈ slab C ∧ Kg.curve t = K.curve t ∧ K.curve t 2 ∈ Icc a b := fun t ht => by
    obtain ⟨hs, hz⟩ := ht
    rw [hψ, shadow_point] at hs
    rw [hψ, point_two, hmem, insert_curve, insertCurve_two] at hz
    have hin : K.curve t ∈ slab C := by
      by_contra hn
      rw [insert_curve, insertCurve_of_notMem hn] at hs
      exact hn ⟨hs, Icc_subset_Icc ha hb hz⟩
    refine ⟨hin, ?_, hz⟩
    rw [insert_curve, insertCurve_of_mem hin, hstill _ (h.shadow_mem hin) _ hz, point_shadow]
  have hcur : ∀ t, (Kg.move ψ).curve t = ψ.toFun 1 (Kg.curve t) := fun t => rfl
  have h₁ : MeetsInLines (Kg.move ψ) C S := by
    refine ⟨h.isClosed, h.finite, h.subset, Subset.antisymm ?_ fun y ⟨hy, hyz⟩ => ?_⟩
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      rw [hcur] at ht ⊢
      obtain ⟨hin, he, -⟩ := hline t ht
      refine ⟨?_, ht.2⟩
      rw [hψ, shadow_point, he]
      exact h.shadow_mem hin
    · have hz : a + y 2 * (b - a) ∈ Icc a b :=
        ⟨by nlinarith [hyz.1], by nlinarith [hyz.2]⟩
      obtain ⟨⟨t, ht⟩, hts⟩ := h.inter_slab.symm.subset
        (show point (shadow y) (a + y 2 * (b - a)) ∈ slab S from
          ⟨by simpa using hy, by simpa using Icc_subset_Icc ha hb hz⟩)
      refine ⟨⟨t, ?_⟩, interior_subset (h.subset hy), hyz⟩
      rw [hcur, hψ, insert_curve, insertCurve_of_mem (ht ▸ hts), ht]
      simp [hstill _ hy _ hz, hd.ne']
  refine ⟨_, h₁, (Knot.type_eq_of_ambientIsotopy ψ .id fun t => rfl).symm,
    fun η hη δ hδ e => (Knot.type_eq_of_ambientIsotopy ψ .id fun t => ?_).symm⟩
  show ψ.toFun 1 ((h.insert hδ).curve t) = (h₁.insert hη).curve t
  rw [insert_curve, insert_curve, show insertCurve C η = replaceCurve C _ from rfl,
      replaceCurve, hcur]
  split_ifs with ht
  · obtain ⟨hin, he, hz⟩ := hline t ht
    rw [insertCurve_of_mem hin, e _ (h.shadow_mem hin), hstill _ (h.shadow_mem hin) _ hz, hψ, hψ,
      he]
    simp
  · by_cases hin : K.curve t ∈ slab C
    · have hnz : K.curve t 2 ∉ Icc a b := fun hz => ht (by
        rw [hψ, insert_curve, insertCurve_of_mem hin, hstill _ (h.shadow_mem hin) _ hz]
        exact ⟨by simpa using hin.1, by simpa [hmem] using hz⟩)
      rw [insert_curve, insertCurve_of_mem hin, insertCurve_of_mem hin,
        e _ (h.shadow_mem hin), hη.ends _ (h.shadow_mem hin) _ fun hh =>
          hnz ((hmem _).1 (Ioo_subset_Icc_self hh))]
      simp
    · rw [insertCurve_of_notMem hin, insert_curve, insertCurve_of_notMem hin]

/-- After inserting `γ` further tracks can be inserted below them. -/
theorem exists_lowerHalf (hγ : IsTracks C S γ) :
    ∃ (K₁ : Knot) (h₁ : MeetsInLines K₁ C S), K₁.type = (h.insert hγ).type ∧
      ∀ η (hη : IsTracks C S η),
        (h₁.insert hη).type = (h.insert (hη.concat hγ (a := 1 / 2) (by norm_num))).type := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc := isTracks_const (h.subset.trans interior_subset)
  obtain ⟨K₁, h₁, e₁, he⟩ := h.exists_rescale (hc.concat hγ ha) le_rfl ha.1 ha.2.le
    fun q hq z hz => by rw [hγ.concat_of_le ha hq hz.2]
  refine ⟨K₁, h₁,
    e₁.trans ((hγ.homotopic_const_concat
        (h.subset.trans interior_subset) ha).isotopicNear_insert h).type_eq,
    fun η hη => he η hη _ (hη.concat hγ ha) fun q hq z => ?_⟩
  simp only [PlaneMotion.concat, sub_zero]
  ring

/-- After inserting `γ` further tracks can be inserted above them. -/
theorem exists_upperHalf (hγ : IsTracks C S γ) :
    ∃ (K₁ : Knot) (h₁ : MeetsInLines K₁ C S), K₁.type = (h.insert hγ).type ∧
      ∀ η (hη : IsTracks C S η),
        (h₁.insert hη).type = (h.insert (hγ.concat hη (a := 1 / 2) (by norm_num))).type := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc := isTracks_const (h.subset.trans interior_subset)
  obtain ⟨K₁, h₁, e₁, he⟩ := h.exists_rescale (hγ.concat hc ha) ha.1.le ha.2 le_rfl
    fun q hq z hz => by rw [hγ.concat_of_ge ha hq hz.1]
  refine ⟨K₁, h₁,
    e₁.trans ((hγ.homotopic_concat_const
        (h.subset.trans interior_subset) ha).isotopicNear_insert h).type_eq,
    fun η hη => he η hη _ (hγ.concat hη ha) fun q hq z => ?_⟩
  simp only [PlaneMotion.concat]
  ring

end MeetsInLines

end Canon.PlaneMotion
