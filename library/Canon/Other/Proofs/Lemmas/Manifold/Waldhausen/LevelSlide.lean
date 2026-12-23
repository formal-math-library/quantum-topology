import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy

/-!
# Sliding one level of a product onto another

A product of a compact space with the line that is open in a compact space carries an isotopy of
that space which slides the level one onto the level zero along the lines.

## Main results

* `Canon.exists_isIsotopicToIdRel_level`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- The height `t` moved down by `s` times a tent of half width two round one. -/
private def slide (s t : ℝ) : ℝ := t - s * max 0 (1 - |t - 1| / 2)

/-- An isotopy slides the level one of an open product onto the level zero along the lines. -/
theorem exists_isIsotopicToIdRel_level {C Y : Type*} [TopologicalSpace C] [CompactSpace C]
    [T2Space C] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {E : C × ℝ → Y}
    (hE : IsOpenEmbedding E) :
    ∃ φ : Y ≃ₜ Y, IsIsotopicToIdRel ∅ φ ∧ ∀ x, φ (E (x, 1)) = E (x, 0) := by
  have hkc : Continuous fun q : I × ℝ => slide q.1 q.2 := by unfold slide; fun_prop
  have hkm : ∀ s : I, StrictMono (slide s) := fun s a b hab => by
    have h1 : |max 0 (1 - |b - 1| / 2) - max 0 (1 - |a - 1| / 2)| ≤ (b - a) / 2 := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le (by rw [sub_self, abs_zero]; linarith) ?_)
      rw [show 1 - |b - 1| / 2 - (1 - |a - 1| / 2) = (|a - 1| - |b - 1|) / 2 by ring, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have := abs_abs_sub_abs_le_abs_sub (a - 1) (b - 1)
      rw [show a - 1 - (b - 1) = -(b - a) by ring, abs_neg, abs_of_pos (sub_pos.2 hab)] at this
      linarith
    have h2 := abs_le.1 h1
    unfold slide
    nlinarith [s.2.1, s.2.2]
  have hkout : ∀ (s : I) (t : ℝ), t ∉ Ioo (-1 : ℝ) 3 → slide s t = t := fun s t ht => by
    have h2 : 2 ≤ |t - 1| := by
      rcases not_and_or.1 ht with h | h <;> rw [not_lt] at h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    rw [slide, max_eq_left (by linarith), mul_zero, sub_zero]
  have hks : ∀ s : I, Surjective (slide s) := fun s y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show min y (-1) ≤ max y 3 from (min_le_left _ _).trans (le_max_left _ _))
      (hkc.comp (continuous_const.prodMk continuous_id) : Continuous (slide s)).continuousOn
      (show y ∈ Icc (slide s (min y (-1))) (slide s (max y 3)) by
        rw [hkout s _ fun h => absurd h.1 (not_lt.2 (min_le_right _ _)),
          hkout s _ fun h => absurd h.2 (not_lt.2 (le_max_right _ _))]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨t, ht⟩
  obtain ⟨J, hJ⟩ := exists_homeomorph_of_eqOn_compl
    (f := fun q : I × C × ℝ => (q.1, (q.2.1, slide q.1 q.2.2)))
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (hkc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    ⟨fun a b h => by
      simp only [Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1] at h3
      exact Prod.ext h1 (Prod.ext h2 ((hkm _).injective h3)), fun q => by
      obtain ⟨t, ht⟩ := hks q.1 q.2.2
      exact ⟨(q.1, (q.2.1, t)), by simp only [ht]⟩⟩
    (isCompact_univ.prod ((isCompact_univ (X := C)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 3))))
    (fun q hq => by
      simp [hkout q.1 q.2.2 fun h => hq ⟨mem_univ _, mem_univ _, h.1.le, h.2.le⟩])
  obtain ⟨G, hG₁, hG₀, -, hGE⟩ := exists_fibred_extend hE (J := J) (fun p => by simp [hJ])
    (fun z => by simp [hJ, slide])
    (K := univ ×ˢ Icc (-1 : ℝ) 3) (isCompact_univ.prod isCompact_Icc) fun s z hz => by
      simp [hJ, hkout s z.2 fun h => hz ⟨mem_univ _, h.1.le, h.2.le⟩]
  have hG : ∀ y, G (1, y) = (1, (G (1, y)).2) := fun y => Prod.ext (hG₁ _) rfl
  have hG' : ∀ y, G.symm (1, y) = (1, (G.symm (1, y)).2) := fun y => Prod.ext (by
    conv_rhs => rw [show (1 : I) = (G (G.symm (1, y))).1 by rw [G.apply_symm_apply]]
    rw [hG₁]) rfl
  let φ : Y ≃ₜ Y :=
    { toFun := fun y => (G (1, y)).2
      invFun := fun y => (G.symm (1, y)).2
      left_inv := fun y => by
        show (G.symm (1, (G (1, y)).2)).2 = y
        rw [← hG, G.symm_apply_apply]
      right_inv := fun y => by
        show (G (1, (G.symm (1, y)).2)).2 = y
        rw [← hG', G.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨φ, ⟨G, hG₁, hG₀, hG, fun s x hx => hx.elim⟩, fun x => ?_⟩
  show (G (1, E (x, 1))).2 = E (x, 0)
  rw [hGE]
  simp [hJ, slide]

end Canon

end
