/-
The transposed picture.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Reparam
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Transposed

/-!
# Pictures with rows and columns exchanged

* `LowDimensionalTopology.GridPicture.transposedLevels`: the levels after the half turn.
* `LowDimensionalTopology.GridPicture.IsPicture.exists_transposed`: the transposed picture is plane isotopic
  to a picture of the exchanged data.
-/

open Real Set Grid.RoundStair

open scoped Manifold

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c : ℝ} {a b lev : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- The levels of the transposed picture: those of the parts, negated. -/
def transposedLevels (lev : ℤ → ℝ) (m : ℤ) : ℝ := -lev (m - 1)

/-- The segments of exchanged data cross where those of the data do. -/
theorem crosses_transposed_iff {q p : ℤ} :
    Crosses b (fun q => a (q - 1)) q p ↔ Crosses a b p (q - 1) := by
  simp only [Crosses, add_sub_cancel_right, sub_add_cancel]
  exact and_comm

/-- The levels of the transposed picture differ at every crossing. -/
theorem IsLevels.transposed (hl : IsLevels n a b lev) :
    IsLevels n b (fun q => a (q - 1)) (transposedLevels lev) where
  periodic m := by
    simp only [transposedLevels]
    rw [show m + 2 * (n : ℤ) - 1 = m - 1 + 2 * n by ring, hl.periodic]
  ne q p hx := by
    have := hl.ne p (q - 1) (crosses_transposed_iff.1 hx)
    rw [show 2 * (q - 1) + 1 = 2 * q - 1 by ring] at this
    simp only [transposedLevels, add_sub_cancel_right, ne_eq, neg_inj]
    exact this.symm

/-- **The transposed picture is a picture of the exchanged data.** -/
theorem IsPicture.exists_transposed (hD : IsPicture n a b lev D) :
    ∃ D', IsPicture n b (fun q => a (q - 1)) (transposedLevels lev) D' ∧
      (transposed D).PlaneIsotopic D' := by
  obtain ⟨K, c, L, hn, hc', hc, h, hl, hL, hP⟩ := hD
  obtain ⟨M, hM⟩ := exists_link h.symm hl.transposed hn hc hc'
  obtain ⟨Q, hQ⟩ := Diagram.exists_isProjectionOf_of_isGeneric M
    (by simpa only [vertProj_eq_curve hM] using isGeneric_curve h.symm hn hc hc')
  refine ⟨Q, ⟨K, c, M, hn, hc', hc, h.symm, hl.transposed, hM, hQ⟩, ?_⟩
  have hpn : (π / n : ℝ) ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hdiv : ∀ s : ℝ, (s + π / n) / (π / n) = s / (π / n) + 1 := fun s => by
    rw [add_div, div_self hpn]
  have hφ : Diagram.IsCircleReparam fun s : ℝ => s + π / n :=
    ⟨contDiff_id.add contDiff_const, fun t => by ring, fun t => by simp⟩
  have hcur : ∀ i s, transposed D i s = Q i (s + π / n) := fun i s => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [transposed_apply, hP.1, vertProj_eq_curve hL, hQ.1, vertProj_eq_curve hM, planeSwap_apply]
    ext k
    fin_cases k
    · simp [curve, hdiv]
    · simp [curve, hdiv, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]
  refine (planeIsotopic_of_reparam (φ := fun _ s => s + π / n) (fun _ => hφ) hcur
    fun i j s t hst hne => ?_).symm
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have he : D 0 s = D 0 t := (transposed_apply_eq_iff D).1 hst
  have hQst : Q 0 (s + π / n) = Q 0 (t + π / n) := by rw [← hcur, ← hcur, hst]
  have hne' : ¬ Diagram.SameParam (0 : Fin 1) 0 (s + π / n) (t + π / n) := by
    rintro ⟨-, m, hm⟩
    exact hne ⟨rfl, m, by linarith⟩
  have hneD : ¬ Diagram.SameParam (0 : Fin 1) 0 t s := fun h' => hne h'.symm
  rw [transposed_isOver_iff, hQ.2 0 0 _ _ hQst hne', hM, hM,
    and_iff_right ⟨0, t, he, hne⟩, ← D.isOver_xor he.symm hneD, hP.2 0 0 t s he.symm hneD, hL, hL]
  simp only [hP.1, vertProj_eq_curve hL] at he
  rcases sameParam_or_crossingAt h hn hc hc' he with hk | ⟨q, p, τ, σ, hcase, hX⟩
  · exact absurd ⟨rfl, hk⟩ hne
  obtain ⟨lτ, lσ⟩ := hX.level_eq (lev := lev) hc hc'
  have mσ : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ) + c) (2 * ((p + 1 : ℤ) : ℝ) + 1 - c) := by
    obtain ⟨u, v⟩ := hX.mem_horizontal
    push_cast
    exact ⟨by linarith, by linarith⟩
  have mτ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1 + c) (2 * q + 2 - c) := by
    obtain ⟨u, v⟩ := hX.mem_vertical
    exact ⟨by linarith, by linarith⟩
  have tσ := level_vertical (lev := transposedLevels lev) hc hc' mσ
  have tτ := level_horizontal (lev := transposedLevels lev) hc hc' mτ
  have eσ : 2 * (p + 1) - 1 = 2 * p + 1 := by ring
  rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp [e1, e2, hdiv, tσ, tτ, lσ, lτ, transposedLevels, eσ]

end LowDimensionalTopology.GridPicture
