/-
Isotopy of simple closed curves of the once-punctured torus: curves advancing by the same vector
up to sign are isotopic, curves advancing by independent vectors are not.
-/
import Canon.Lemmas.Skein.Punctured.Classify

/-!
# Isotopy of simple closed curves of the once-punctured torus

Two simple closed curves of the once-punctured torus whose lifts to the plane advance by the same
non-zero vector, up to sign, are both carried onto the straight line of that slope by isotopies of
the surface (`Skein.Punctured.IsPLoop.exists_family_slopeLoop`), so they are isotopic.  Two curves
whose lifts advance by linearly independent vectors are not isotopic: a character of the torus
has closed lifts over a curve exactly when its exponents are orthogonal to the advance, and this
property passes along an isotopy of curves, ambient or not.

## Main results

* `Surface.HasClosedLifts.of_isotopic`: closed lifts pass along an isotopy of subsets.
* `Skein.Punctured.isotopic_of_smooth_families`: subsets carried onto the same subset by two
  smooth families of diffeomorphisms starting at the identity are isotopic.
* `Skein.Punctured.IsPLoop.isotopic_of_eq_or_eq_neg`: curves advancing by the same non-zero vector
  up to sign are isotopic.
* `Skein.Punctured.IsPLoop.not_isotopic_of_det_ne_zero`: curves advancing by independent vectors
  are not isotopic.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

open Set

variable {X : Type*} [TopologicalSpace X]

/-- If a continuous map to the circle has closed lifts over a subset `D`, it has closed lifts
over every subset which is isotopic to `D`.  The isotopy need not extend to the space. -/
theorem HasClosedLifts.of_isotopic {χ : C(X, Circle)} {C D : Set X} (hCD : IsotopicB C D)
    (h : HasClosedLifts χ D) : HasClosedLifts χ C := by
  obtain ⟨F, hF, -, hF0, hF1⟩ := hCD
  intro ℓ a hℓ ha hclosed hK hlift
  have cov := Circle.isCoveringMap_exp
  -- the path, in the subset
  let ℓ' : I → C := fun t => ⟨ℓ t, hK t⟩
  have hℓ' : Continuous ℓ' := hℓ.subtype_mk _
  have hℓ'01 : ℓ' 0 = ℓ' 1 := Subtype.ext hclosed
  -- a lift along the moved path, which closes up by the hypothesis
  have hφ : Continuous fun t => F (1, ℓ' t) := hF.comp (continuous_const.prodMk hℓ')
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (χ (F (1, ℓ' 0)))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : C(I, ℝ), ∀ t, Circle.exp (a₀ t) = χ (F (1, ℓ' t)) :=
    ⟨cov.liftPath (χ.comp ⟨fun t => F (1, ℓ' t), hφ⟩) e₀ he₀.symm,
      fun t => congr_fun (cov.liftPath_lifts (χ.comp ⟨fun t => F (1, ℓ' t), hφ⟩) e₀ he₀.symm) t⟩
  have h₀ : a₀ 1 = a₀ 0 :=
    h (fun t => F (1, ℓ' t)) a₀ hφ a₀.continuous (by rw [hℓ'01])
      (fun t => by rw [← hF1]; exact mem_range_self (ℓ' t)) ha₀
  -- the quotient of `χ` along the isotopy by `χ` on the moved path extends over a disc
  have hcont : Continuous fun p : I × I => χ (F (σ p.1, ℓ' p.2)) * (χ (F (1, ℓ' p.2)))⁻¹ :=
    (χ.continuous.comp (hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (hℓ'.comp continuous_snd)))).mul
      (χ.continuous.comp (hF.comp (continuous_const.prodMk (hℓ'.comp continuous_snd)))).inv
  have key : a 1 - a₀ 1 = a 0 - a₀ 0 :=
    lift_one_eq_lift_zero (a := fun t => a t - a₀ t) ⟨_, hcont⟩
      (fun t => by
        simp only [ContinuousMap.coe_mk, unitInterval.symm_zero, mul_inv_cancel])
      (fun s => by simp only [ContinuousMap.coe_mk, hℓ'01])
      (ha.sub a₀.continuous)
      (fun t => by
        simp only [ContinuousMap.coe_mk, unitInterval.symm_one]
        rw [Circle.exp_sub, hlift, ha₀, div_eq_mul_inv, hF0])
  linarith

end Surface

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-! ### Subsets carried onto the same subset -/

/-- Two subsets of the punctured torus which are carried onto the same subset by the time-one
maps of two smooth families of diffeomorphisms starting at the identity are isotopic: follow the
first family, then the second one backwards. -/
theorem isotopic_of_smooth_families
    {G G' : ℝ → Surface.puncturedTorus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
      Surface.puncturedTorus}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × Surface.puncturedTorus => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x)
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × Surface.puncturedTorus => G' q.1 q.2)
    (h0' : ∀ x, G' 0 x = x) {S S' : Set Surface.puncturedTorus}
    (h : G 1 '' S = G' 1 '' S') : Surface.IsotopicB S S' := by
  refine ⟨fun z => if (z.1 : ℝ) ≤ 1 / 2 then G (2 * z.1) z.2
    else G' (2 - 2 * z.1) ((G' 1).symm (G 1 z.2)), ?_, fun t => ?_, fun x => ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const
      fun z hz => ?_
    · exact hG.continuous.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
    · exact hG'.continuous.comp ((continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk
        ((G' 1).symm.continuous.comp ((G 1).continuous.comp
          (continuous_subtype_val.comp continuous_snd))))
    · have h1 : (2 : ℝ) * z.1 = 1 := by rw [hz]; norm_num
      have h2 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h1, h2]
      exact ((G' 1).apply_symm_apply _).symm
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [ht, if_true]
      exact (G _).toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    · simp only [ht, if_false]
      exact ((G' _).toHomeomorph.isEmbedding.comp ((G' 1).symm.toHomeomorph.isEmbedding.comp
        (G 1).toHomeomorph.isEmbedding)).comp Topology.IsEmbedding.subtypeVal
  · have h1 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by rw [Set.Icc.coe_zero]; norm_num
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then G (2 * ((0 : unitInterval) : ℝ)) x
      else G' (2 - 2 * ((0 : unitInterval) : ℝ)) ((G' 1).symm (G 1 x))) = x
    rw [if_pos h1, Set.Icc.coe_zero, mul_zero]
    exact h0 x
  · have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by rw [Set.Icc.coe_one]; norm_num
    have h2 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    have h3 : ∀ x : S, (if ((1 : unitInterval) : ℝ) ≤ 1 / 2
        then G (2 * ((1 : unitInterval) : ℝ)) x
        else G' (2 - 2 * ((1 : unitInterval) : ℝ)) ((G' 1).symm (G 1 x))) =
        (G' 1).symm (G 1 x) := fun x => by
      rw [if_neg h1, Set.Icc.coe_one, h2, h0']
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y', hy', hy⟩ : G 1 x.1 ∈ G' 1 '' S' := h ▸ mem_image_of_mem _ x.2
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then G (2 * ((1 : unitInterval) : ℝ)) x
        else G' (2 - 2 * ((1 : unitInterval) : ℝ)) ((G' 1).symm (G 1 x))) ∈ S'
      rw [h3, ← hy, (G' 1).symm_apply_apply]
      exact hy'
    · intro hy
      obtain ⟨x, hx, hxy⟩ : G' 1 y ∈ G 1 '' S := h ▸ mem_image_of_mem _ hy
      refine ⟨⟨x, hx⟩, ?_⟩
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then G (2 * ((1 : unitInterval) : ℝ)) x
        else G' (2 - 2 * ((1 : unitInterval) : ℝ)) ((G' 1).symm (G 1 x))) = y
      rw [h3 ⟨x, hx⟩]
      change (G' 1).symm (G 1 x) = y
      rw [hxy, (G' 1).symm_apply_apply]

/-! ### Reversing a curve -/

/-- The subset of the punctured torus covered by one curve. -/
theorem pSet_single (c : ℝ → ℝ × ℝ) : pSet ![c] = range fun s => proj (c s) := by
  ext x
  simp only [pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨_, s, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨0, s, hs⟩⟩

/-- The lift of a simple closed curve, run through backwards, is the lift of a simple closed
curve, and advances by the opposite vector. -/
theorem IsPLoop.reverse {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    IsPLoop (fun s => c (-s)) (-w) := by
  obtain ⟨hsm, hstep, hder, hoff, hinj⟩ := hc
  refine ⟨hsm.comp contDiff_neg, fun s => ?_, fun s => ?_, fun s => hoff _, fun s s' h => ?_⟩
  · have h1 := hstep (-(s + 1))
    have h2 : -(s + 1) + 1 = -s := by ring
    rw [h2] at h1
    change c (-(s + 1)) = c (-s) + _
    rw [h1]
    ext
    · simp
    · simp
  · rw [deriv_comp_neg]
    exact neg_ne_zero.2 (hder _)
  · obtain ⟨k, hk⟩ := hinj (-s) (-s') h
    refine ⟨-k, ?_⟩
    push_cast
    linarith

/-- A curve run through backwards covers the same subset of the punctured torus. -/
theorem pSet_reverse (c : ℝ → ℝ × ℝ) : pSet ![fun s => c (-s)] = pSet ![c] := by
  rw [pSet_single, pSet_single]
  ext x
  simp only [mem_range]
  exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by rw [neg_neg]; exact hs⟩⟩

/-! ### Isotopy and the advance -/

/-- **Curves with the same advance up to sign are isotopic.**  Two simple closed curves of the
once-punctured torus whose lifts to the plane advance by the same non-zero vector, or by opposite
non-zero vectors, are isotopic. -/
theorem IsPLoop.isotopic_of_eq_or_eq_neg {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (hc : IsPLoop c w)
    (hc' : IsPLoop c' w') (hw : w ≠ 0) (h : w' = w ∨ w' = -w) :
    Surface.IsotopicB (pSet ![c]) (pSet ![c']) := by
  -- we may assume that the advances agree
  obtain ⟨c'', hc'', hset⟩ : ∃ c'' : ℝ → ℝ × ℝ, IsPLoop c'' w ∧ pSet ![c''] = pSet ![c'] := by
    rcases h with rfl | rfl
    · exact ⟨c', hc', rfl⟩
    · exact ⟨fun s => c' (-s), by simpa only [neg_neg] using hc'.reverse, pSet_reverse c'⟩
  obtain ⟨-, G, hG, hG0, himg⟩ := hc.exists_family_slopeLoop hw
  obtain ⟨-, G', hG', hG0', himg'⟩ := hc''.exists_family_slopeLoop hw
  rw [← hset]
  exact isotopic_of_smooth_families hG hG0 hG' hG0' (himg.trans himg'.symm)

/-- **Curves with independent advances are not isotopic.**  Two simple closed curves of the
once-punctured torus whose lifts to the plane advance by linearly independent vectors are not
isotopic. -/
theorem IsPLoop.not_isotopic_of_det_ne_zero {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ}
    (hc : IsPLoop c w) (hc' : IsPLoop c' w') (h : w.1 * w'.2 - w.2 * w'.1 ≠ 0) :
    ¬ Surface.IsotopicB (pSet ![c]) (pSet ![c']) := by
  intro hiso
  rw [pSet_single, pSet_single] at hiso
  have h1 : Surface.HasClosedLifts (pchar (w'.2, -w'.1)) (range fun s => proj (c' s)) :=
    (hasClosedLifts_pchar_iff hc' _).2 (by ring)
  have h2 := (hasClosedLifts_pchar_iff hc _).1 (Surface.HasClosedLifts.of_isotopic hiso h1)
  exact h (by linarith)

end Skein.Punctured
