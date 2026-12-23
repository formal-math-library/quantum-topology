/-
Two chords of the circle, and the ends of an arc.
-/
import Canon.Lemmas.SkeinStructure.Guts.ArcHulls

/-!
# Pairs of chords

The ends of an arc of the circle do not depend on how it is run through.  Two chords with four
different ends that meet have their ends in alternating order.  An affine function negative on
the frontier of a convex compact set is negative on the set.

## Main results

* `SkeinStructure.Guts.pair_eq_of_range_eq`: the ends of an arc.
* `SkeinStructure.Guts.exists_alternating_of_meet`: chords that meet alternate.
* `SkeinStructure.Guts.neg_of_neg_on_frontier`: negative on the frontier, negative throughout.
-/

open Set Metric Topology Real
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- **The ends of an arc.** -/
theorem pair_eq_of_range_eq {γ : C(I, Circle)} (hγ : Function.Injective γ) {lo hi : ℝ}
    (h : lo < hi) (h' : hi < lo + 2 * π) (hr : range γ = Circle.exp '' Icc lo hi) :
    ({γ 0, γ 1} : Set Circle) = {Circle.exp lo, Circle.exp hi} := by
  have hinj : Function.Injective fun c : Icc lo hi => Circle.exp c := fun c d e => Subtype.ext
    (circleExp_inj e (abs_lt.2 ⟨by linarith [c.2.1, d.2.2], by linarith [c.2.2, d.2.1]⟩))
  have hemb : IsEmbedding fun c : Icc lo hi => Circle.exp c :=
    ((Circle.exp.continuous.comp continuous_subtype_val).isClosedEmbedding hinj).isEmbedding
  choose τ hτ hτe using fun u : I => hr.subset (mem_range_self u)
  have hcont : Continuous τ := by
    have : Continuous fun u => (⟨τ u, hτ u⟩ : Icc lo hi) :=
      hemb.isInducing.continuous_iff.2 (by
        rw [show ((fun c : Icc lo hi => Circle.exp c) ∘ fun u => (⟨τ u, hτ u⟩ : Icc lo hi)) = γ
          from funext hτe]
        exact γ.continuous)
    exact continuous_subtype_val.comp this
  have hτi : Function.Injective τ := fun u v e => hγ (by rw [← hτe, e, hτe])
  have hsurj : ∀ c ∈ Icc lo hi, ∃ u, τ u = c := fun c hc => by
    obtain ⟨u, hu⟩ := hr.superset (mem_image_of_mem _ hc)
    exact ⟨u, congrArg Subtype.val (hinj (a₁ := ⟨τ u, hτ u⟩) (a₂ := ⟨c, hc⟩) ((hτe u).trans hu))⟩
  obtain ⟨a, ha⟩ := hsurj lo (left_mem_Icc.2 h.le)
  obtain ⟨b, hb⟩ := hsurj hi (right_mem_Icc.2 h.le)
  rcases hcont.strictMono_of_inj hτi with hm | hm
  · have e0 : a = 0 := le_antisymm (not_lt.1 fun hlt => by
      linarith [(hτ 0).1, hm hlt]) unitInterval.nonneg'
    have e1 : b = 1 := le_antisymm unitInterval.le_one' (not_lt.1 fun hlt => by
      linarith [(hτ 1).2, hm hlt])
    rw [← hτe 0, ← hτe 1, ← e0, ← e1, ha, hb]
  · have e0 : b = 0 := le_antisymm (not_lt.1 fun hlt => by
      linarith [(hτ 0).2, hm hlt]) unitInterval.nonneg'
    have e1 : a = 1 := le_antisymm unitInterval.le_one' (not_lt.1 fun hlt => by
      linarith [(hτ 1).1, hm hlt])
    rw [← hτe 0, ← hτe 1, ← e0, ← e1, ha, hb, pair_comm]

/-- **Chords that meet have alternating ends.** -/
theorem exists_alternating_of_meet {a b c d : Circle} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hm : (segment ℝ (a : ℂ) b ∩ segment ℝ (c : ℂ) d).Nonempty) :
    ∃ θ : Fin 4 → ℝ, StrictMono θ ∧ θ 3 < θ 0 + 2 * π ∧ Circle.exp (θ 0) = a ∧
      Circle.exp (θ 2) = b ∧ (Circle.exp (θ 1) = c ∧ Circle.exp (θ 3) = d ∨
        Circle.exp (θ 1) = d ∧ Circle.exp (θ 3) = c) := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  have lift : ∀ w : Circle, Circle.exp α ≠ w →
      ∃ r, α < r ∧ r < α + 2 * π ∧ Circle.exp r = w := fun w hw => by
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := exists_exp_eq (Circle.norm_coe w) α
    obtain rfl : Circle.exp r = w := Circle.ext hr
    exact ⟨r, h1.lt_of_ne fun e => hw (congrArg Circle.exp e), h2, rfl⟩
  obtain ⟨β, hαβ, hβ, rfl⟩ := lift b hab
  obtain ⟨γ, hαγ, hγ, rfl⟩ := lift c hac
  obtain ⟨δ, hαδ, hδ, rfl⟩ := lift d had
  obtain ⟨z, hzab, hzcd⟩ := hm
  have hsign : ∀ r, α < r → r < α + 2 * π → Circle.exp β ≠ Circle.exp r →
      chordMap (Circle.exp α) (Circle.exp β) (Circle.exp r) < 0 ∧ r < β ∨
        0 < chordMap (Circle.exp α) (Circle.exp β) (Circle.exp r) ∧ β < r := fun r h1 h2 hne => by
    rcases lt_trichotomy r β with h | h | h
    · exact Or.inl ⟨(chordMap_exp_neg_iff hαβ hβ h1.le h2).2 ⟨h1, h⟩, h⟩
    · exact absurd (congrArg Circle.exp h).symm hne
    · refine Or.inr ⟨(chordMap_exp_pos_iff hαβ hβ).2 ?_, h⟩
      rintro ⟨s, ⟨hs1, hs2⟩, e⟩
      obtain rfl := circleExp_inj e (abs_lt.2 ⟨by linarith, by linarith⟩)
      linarith
  have hzero : chordMap (Circle.exp α) (Circle.exp β) z = 0 :=
    ((setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _)
      (fun e => hab (Circle.ext e))).ge hzab).2
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hzcd
  rw [Convex.combo_affine_apply hpq, smul_eq_mul, smul_eq_mul] at hzero
  rcases hsign γ hαγ hγ hbc with ⟨hc0, hc⟩ | ⟨hc0, hc⟩ <;>
    rcases hsign δ hαδ hδ hbd with ⟨hd0, hd⟩ | ⟨hd0, hd⟩
  · rcases hp.eq_or_lt with rfl | hp
    · nlinarith [show q = 1 by linarith]
    · nlinarith [mul_neg_of_pos_of_neg hp hc0, mul_nonpos_of_nonneg_of_nonpos hq hd0.le]
  · exact ⟨![α, γ, β, δ], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith,
      by simp; linarith, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨![α, δ, β, γ], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith,
      by simp; linarith, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rcases hp.eq_or_lt with rfl | hp
    · nlinarith [show q = 1 by linarith]
    · nlinarith [mul_pos hp hc0, mul_nonneg hq hd0.le]

/-- **An affine function negative on the frontier of a convex compact set is negative on it.** -/
theorem neg_of_neg_on_frontier {S : Set ℂ} (hS : IsCompact S) {f : ℂ →ᵃ[ℝ] ℝ}
    (hne : f.linear ≠ 0) (hf : ∀ z ∈ frontier S, f z < 0) {z : ℂ} (hz : z ∈ S) : f z < 0 := by
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨z, hz⟩ f.continuous_of_finiteDimensional.continuousOn
  refine (hmax hz : f z ≤ f v).trans_lt (hf v ⟨subset_closure hv, fun hvi => ?_⟩)
  obtain ⟨u, hu⟩ : ∃ u, 0 < f.linear u := by
    by_contra! hall
    refine hne (LinearMap.ext fun u => le_antisymm (hall u) ?_)
    have := hall (-u)
    rw [map_neg] at this
    simpa using this
  have hev : ∀ᶠ r : ℝ in 𝓝 0, v + r • u ∈ S :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) v
      (by simp)).eventually (mem_interior_iff_mem_nhds.1 hvi)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
  have : f (v + (δ / 2) • u) ≤ f v := hmax hmem
  rw [add_comm v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, smul_eq_mul] at this
  nlinarith

end SkeinStructure.Guts

end
