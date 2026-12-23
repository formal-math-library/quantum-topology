/-
Normal forms for the points of the polygon cut into cells.
-/
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Cells
import Canon.Lemmas.Surface.BandModelGeometry

/-!
# Normal forms of the points of the cells

A point of the annulus of the polygon, up to the identification of the sides, is an inner point of
a band cell, an inner point of a sector cell, the vertex, a point of a radius or a point of the
core of a band.  Both the code of the polygon and the point of the disc with bands are injective
functions of this normal form, and every point of a cell has one.

## Main results

* `Normal.code_injective`, `Normal.point_injective`: normal forms are unique on both sides.
* `exists_normal_band`, `exists_normal_sector`: every cell point has a normal form.
-/

open Set Metric Topology
open Canon.Skein (Disc polygonCode polygonEdgeCode)
open Surface.BandModel

noncomputable section

namespace StableMappingClass.Moduli.PolygonModel

variable {g : ℕ}

/-- The middle of a band, across. -/
def middle : unitInterval := half 1

/-- A normal form of a point of the annulus of the polygon. -/
inductive Normal (g : ℕ) : Type
  | band (d : Side g) (t l : unitInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hl : (l : ℝ) < 1)
  | sector (d : Side g) (a l : ℝ) (ha : a ∈ Icc (-1) 1) (hl : l ∈ Ico 0 1)
  | centre
  | radial (e : Side g) (ρ : ℝ) (hρ : ρ ∈ Ioc 0 1)
  | core (x : Fin g ⊕ Fin g) (t : unitInterval) (ht : (t : ℝ) ∈ Ioo 0 1)

namespace Normal

/-- The code of the polygon. -/
def code : Normal g → ℂ ⊕ Option (ℕ × Bool × ℝ)
  | band d t l _ _ => .inl (polar g (bandTurn d t) ((1 + l) / 2))
  | sector d a l _ _ => .inl (polar g (sectorTurn d a) ((1 + l) / 2))
  | centre => .inr none
  | radial e ρ _ => .inr (some ((e.1 : ℕ), ![false, true, false, true] e.2,
      ![ρ / 4, 1 - ρ / 4, 1 - ρ / 4, ρ / 4] e.2))
  | core x t _ => .inr (some (Sum.elim (fun i : Fin g => ((i : ℕ), true, 3 / 4 - (t : ℝ) / 2))
      (fun i : Fin g => ((i : ℕ), false, 1 / 4 + (t : ℝ) / 2)) x))

/-- The point of the disc with bands. -/
def point : Normal g → ℂ × ℝ
  | band d t l _ _ => bandCell d t l
  | sector d a l _ _ => (sectorCell d a l, 0)
  | centre => (0, 0)
  | radial e ρ _ => (polar g (2 * sideIndex e + 1 / 2) ρ, 0)
  | core x t _ => bandMap x (middle, t)

/-- Different normal forms have different codes. -/
theorem code_injective (hg : 0 < g) : Function.Injective (code (g := g)) := by
  have side : ∀ {d d' : Side g} {u u' : ℝ}, (2 * (sideIndex d : ℝ) + u = 2 * sideIndex d' + u') →
      |u' - u| < 2 → d = d' ∧ u = u' := fun {d d' u u'} h hu => by
    have h1 := abs_lt.1 hu
    have a : (sideIndex d : ℝ) < sideIndex d' + 1 := by linarith
    have b : (sideIndex d' : ℝ) < sideIndex d + 1 := by linarith
    have e : sideIndex d = sideIndex d' := le_antisymm
      (Nat.lt_succ_iff.1 (by exact_mod_cast a)) (Nat.lt_succ_iff.1 (by exact_mod_cast b))
    exact ⟨sideIndex_injective e, by rw [e] at h; linarith⟩
  have lt : ∀ d : Side g, (sideIndex d : ℝ) + 1 ≤ 4 * g := fun d => by
    exact_mod_cast sideIndex_lt d
  have inner : ∀ {θ θ' l l' : ℝ}, 0 ≤ l → 0 ≤ l' →
      polar g θ ((1 + l) / 2) = polar g θ' ((1 + l') / 2) →
      θ - θ' < 8 * g → θ' - θ < 8 * g → θ = θ' ∧ l = l' := fun {θ θ' l l'} hl hl' h h₁ h₂ => by
    obtain ⟨e, n, hn⟩ := (polar_eq_polar_iff hg
        (div_pos (add_pos_of_pos_of_nonneg zero_lt_one hl) zero_lt_two) (by linarith)).1 h
    exact ⟨eq_of_eq_add_turn hn h₁ h₂, by linarith⟩
  have low : ∀ d : Side g, (0 : ℝ) ≤ sideIndex d := fun d => Nat.cast_nonneg _
  rintro (⟨d, t, l, ht, hl⟩ | ⟨d, a, l, ha, hl⟩ | _ | ⟨e, ρ, hρ⟩ | ⟨x, t, ht⟩)
    (⟨d', t', l', ht', hl'⟩ | ⟨d', a', l', ha', hl'⟩ | _ | ⟨e', ρ', hρ'⟩ | ⟨x', t', ht'⟩) h <;>
    simp only [code, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Option.some.injEq] at h <;>
    try trivial
  · have := lt d; have := lt d'; have := low d; have := low d'
    obtain ⟨e, e'⟩ := inner l.2.1 l'.2.1 h
      (by unfold bandTurn; linarith [ht.2, ht'.1]) (by unfold bandTurn; linarith [ht.1, ht'.2])
    obtain ⟨rfl, e⟩ := side (d := d) (d' := d') (u := 1 / 2 + (t : ℝ)) (u' := 1 / 2 + (t' : ℝ))
      (by unfold bandTurn at e; linarith) (abs_lt.2 ⟨by linarith [ht.2, ht'.1],
        by linarith [ht.1, ht'.2]⟩)
    obtain rfl : t = t' := Subtype.ext (by linarith)
    obtain rfl : l = l' := Subtype.ext e'
    rfl
  · have := lt d; have := lt d'; have := low d; have := low d'
    obtain ⟨e, -⟩ := inner l.2.1 hl'.1 h
      (by unfold bandTurn sectorTurn; linarith [ht.2, ha'.1])
      (by unfold bandTurn sectorTurn; linarith [ht.1, ha'.2])
    have h1 : (sideIndex d : ℝ) < sideIndex d' + 1 := by
      unfold bandTurn sectorTurn at e; linarith [ht.1, ha'.2]
    have h2 : (sideIndex d' : ℝ) < sideIndex d + 1 := by
      unfold bandTurn sectorTurn at e; linarith [ht.2, ha'.1]
    have e0 : sideIndex d = sideIndex d' := le_antisymm
      (Nat.lt_succ_iff.1 (by exact_mod_cast h1)) (Nat.lt_succ_iff.1 (by exact_mod_cast h2))
    unfold bandTurn sectorTurn at e
    rw [e0] at e
    linarith [ht.2, ha'.1]
  · have := lt d; have := lt d'; have := low d; have := low d'
    obtain ⟨e, -⟩ := inner hl.1 l'.2.1 h
      (by unfold bandTurn sectorTurn; linarith [ha.2, ht'.1])
      (by unfold bandTurn sectorTurn; linarith [ha.1, ht'.2])
    have h1 : (sideIndex d : ℝ) < sideIndex d' + 1 := by
      unfold bandTurn sectorTurn at e; linarith [ha.1, ht'.2]
    have h2 : (sideIndex d' : ℝ) < sideIndex d + 1 := by
      unfold bandTurn sectorTurn at e; linarith [ha.2, ht'.1]
    have e0 : sideIndex d = sideIndex d' := le_antisymm
      (Nat.lt_succ_iff.1 (by exact_mod_cast h1)) (Nat.lt_succ_iff.1 (by exact_mod_cast h2))
    unfold bandTurn sectorTurn at e
    rw [e0] at e
    linarith [ha.1, ht'.2]
  · have := lt d; have := lt d'; have := low d; have := low d'
    obtain ⟨e, rfl⟩ := inner hl.1 hl'.1 h
      (by unfold sectorTurn; linarith [ha.2, ha'.1]) (by unfold sectorTurn; linarith [ha.1, ha'.2])
    obtain ⟨rfl, e⟩ := side (d := d) (d' := d') (u := 2 + a / 2) (u' := 2 + a' / 2)
      (by unfold sectorTurn at e; linarith)
      (abs_lt.2 ⟨by linarith [ha.2, ha'.1], by linarith [ha.1, ha'.2]⟩)
    obtain rfl : a = a' := by linarith
    rfl
  · obtain ⟨i, r⟩ := e
    obtain ⟨i', r'⟩ := e'
    have hρ1 := hρ.1; have hρ2 := hρ.2; have hρ1' := hρ'.1; have hρ2' := hρ'.2
    fin_cases r <;> fin_cases r' <;> simp [Fin.val_inj] at h ⊢ <;>
      first | (exact ⟨h.1, h.2⟩) | (exfalso; linarith [h.2])
  · obtain ⟨i, r⟩ := e
    have hρ1 := hρ.1; have hρ2 := hρ.2; have h1 := ht'.1; have h2 := ht'.2
    rcases x' with i' | i' <;> fin_cases r <;> simp at h <;> linarith [h.2]
  · obtain ⟨i, r⟩ := e'
    have hρ1 := hρ'.1; have hρ2 := hρ'.2; have h1 := ht.1; have h2 := ht.2
    rcases x with i' | i' <;> fin_cases r <;> simp at h <;> linarith [h.2]
  · rcases x with i | i <;> rcases x' with i' | i' <;> simp [Fin.val_inj] at h
    all_goals
      obtain ⟨rfl, h⟩ := h
      obtain rfl : t = t' := Subtype.ext (by linarith)
      rfl

/-- An inner point of a band is off the disc. -/
theorem bandMap_ne (x : Fin g ⊕ Fin g) {s t : unitInterval} (ht : (t : ℝ) ∈ Ioo 0 1) (z : ℂ)
    (hz : ‖z‖ ≤ 1) : bandMap x (s, t) ≠ (z, 0) := fun h => by
  have hmem : bandMap x (s, t) ∈ range (loneBand g 0 (Sum.inl x)) ∩ range disc :=
    ⟨mem_range_self _, ⟨z, mem_closedBall_zero_iff.2 hz⟩, h.symm⟩
  rw [range_loneBand_inter_range_disc] at hmem
  obtain ⟨p, hp, hpe⟩ := hmem
  obtain rfl : p = (s, t) := injective_loneBand g 0 _ hpe
  rcases hp with h | h <;> simp only at h <;> subst h <;> simp at ht

/-- Inner points of bands determine the band and the point. -/
theorem bandMap_eq_iff {x y : Fin g ⊕ Fin g} {p q : unitInterval × unitInterval} :
    bandMap x p = bandMap y q ↔ x = y ∧ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  by_cases e : x = y
  · subst e
    exact ⟨rfl, injective_loneBand g 0 _ h⟩
  · exact absurd h (disjoint_iff_forall_ne.1 (disjoint_range_loneBand g 0
      (Sum.inl_injective.ne e)) (mem_range_self _) (mem_range_self _))

/-- The radius of a sector point lies in the unit interval. -/
theorem sectorRadius_mem {a l : ℝ} (ha : a ∈ Icc (-1) 1) (hl : l ∈ Icc 0 1) :
    sectorRadius a l ∈ Icc 0 1 := by
  have h0 : 0 ≤ |a| := abs_nonneg a
  have h1 : |a| ≤ 1 := abs_le.2 ha
  unfold sectorRadius
  exact ⟨add_nonneg (sub_nonneg.2 hl.2) (mul_nonneg hl.1 h0), by nlinarith [hl.1, hl.2]⟩

/-- An inner point of a sector cell is strictly inside its sector. -/
theorem sectorRadius_pos_and_abs_shift_lt {a l : ℝ} (ha : a ∈ Icc (-1) 1) (hl : l ∈ Ico 0 1) :
    0 < sectorRadius a l ∧ |sectorShift a l| < 1 := by
  have h0 : 0 ≤ |a| := abs_nonneg a
  have h1 : |a| ≤ 1 := abs_le.2 ha
  have hρ : 0 < sectorRadius a l := by
    unfold sectorRadius; nlinarith [hl.1, hl.2]
  refine ⟨hρ, ?_⟩
  rw [sectorShift, abs_div, abs_mul, abs_of_nonneg (add_nonneg zero_le_one hl.1 : 0 ≤ 1 + l),
    abs_of_pos (mul_pos zero_lt_two hρ : 0 < 2 * sectorRadius a l), div_lt_one
        (mul_pos zero_lt_two hρ),
        sectorRadius]
  nlinarith [hl.1, hl.2]

/-- Different normal forms have different points. -/
theorem point_injective (hg : 0 < g) : Function.Injective (point (g := g)) := by
  have left : ∀ {l : unitInterval}, (l : ℝ) < 1 → ∀ r (t : unitInterval),
      ((sideSquare r t l).1 : ℝ) ≠ middle := fun {l} hl r t => by
    fin_cases r <;> simp [sideSquare, middle, half, unitInterval.coe_symm_eq] <;>
      intro h <;> linarith
  have bandDisc : ∀ (d : Side g) {t : unitInterval} (_ : (t : ℝ) ∈ Ioo 0 1) (l : unitInterval)
      (z : ℂ), ‖z‖ ≤ 1 → bandCell d t l ≠ (z, 0) := fun d {t} ht l z hz => by
    obtain ⟨i, r⟩ := d
    have ht' : (unitInterval.symm t : ℝ) ∈ Ioo 0 1 := by
      simp [unitInterval.coe_symm_eq, ht.1, ht.2]
    fin_cases r <;> exact bandMap_ne _ (by assumption) z hz
  have sNorm : ∀ {d : Side g} {a l : ℝ}, a ∈ Icc (-1) 1 → l ∈ Ico (0 : ℝ) 1 →
      ‖sectorCell d a l‖ ≤ 1 := fun {d a l} ha hl => by
    rw [sectorCell, norm_polar, abs_of_nonneg (sectorRadius_mem ha ⟨hl.1, hl.2.le⟩).1]
    exact (sectorRadius_mem ha ⟨hl.1, hl.2.le⟩).2
  have rNorm : ∀ {e : Side g} {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) 1 →
      ‖polar g (2 * sideIndex e + 1 / 2) ρ‖ ≤ 1 := fun {e ρ} hρ => by
    rw [norm_polar, abs_of_pos hρ.1]; exact hρ.2
  have lt : ∀ d : Side g, (0 : ℝ) ≤ sideIndex d ∧ (sideIndex d : ℝ) + 1 ≤ 4 * g := fun d =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast sideIndex_lt d⟩
  have sNeZero : ∀ {d : Side g} {a l : ℝ}, a ∈ Icc (-1) 1 → l ∈ Ico (0 : ℝ) 1 →
      sectorCell d a l ≠ 0 := fun {d a l} ha hl h => by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simp only [sectorCell, norm_polar, norm_zero] at this
    linarith [(sectorRadius_pos_and_abs_shift_lt ha hl).1, le_abs_self (sectorRadius a l)]
  have rNeZero : ∀ {e : Side g} {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) 1 →
      polar g (2 * sideIndex e + 1 / 2) ρ ≠ 0 := fun {e ρ} hρ h => by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_polar, norm_zero, abs_of_pos hρ.1] at this
    exact hρ.1.not_ge this.le
  have sr : ∀ {d e : Side g} {a l ρ : ℝ}, a ∈ Icc (-1) 1 → l ∈ Ico (0 : ℝ) 1 → ρ ∈ Ioc (0 : ℝ) 1 →
      sectorCell d a l ≠ polar g (2 * sideIndex e + 1 / 2) ρ := fun {d e a l ρ} ha hl hρ h => by
    obtain ⟨hpos, hv⟩ := sectorRadius_pos_and_abs_shift_lt ha hl
    rw [abs_lt] at hv
    obtain ⟨-, n, hn⟩ := (polar_eq_polar_iff hg hpos hρ.1).1 h
    have := lt (d.1, arcPlace d.2); have := lt e
    have he := eq_of_eq_add_turn hn (by unfold sectorAngle; linarith)
      (by unfold sectorAngle; linarith)
    unfold sectorAngle at he
    rcases Nat.lt_or_ge (sideIndex (d.1, arcPlace d.2)) (sideIndex e) with hlt | hle
    · have : (sideIndex (d.1, arcPlace d.2) : ℝ) + 1 ≤ sideIndex e := by exact_mod_cast hlt
      linarith
    · have : (sideIndex e : ℝ) ≤ sideIndex (d.1, arcPlace d.2) := by exact_mod_cast hle
      linarith
  rintro (⟨d, t, l, ht, hl⟩ | ⟨d, a, l, ha, hl⟩ | _ | ⟨e, ρ, hρ⟩ | ⟨x, t, ht⟩)
    (⟨d', t', l', ht', hl'⟩ | ⟨d', a', l', ha', hl'⟩ | _ | ⟨e', ρ', hρ'⟩ | ⟨x', t', ht'⟩) h <;>
    simp only [point, Prod.mk.injEq, and_true] at h <;> try trivial
  · obtain ⟨hx, hp⟩ := bandMap_eq_iff.1 h
    obtain ⟨i, r⟩ := d
    obtain ⟨i', r'⟩ := d'
    have b1 := l.2.1; have b2 := l'.2.1
    fin_cases r <;> fin_cases r' <;>
      simp [sideBand, sideSquare, half, Prod.ext_iff, Subtype.ext_iff,
        unitInterval.coe_symm_eq] at hx hp ⊢ <;>
      first
        | (exact ⟨hx, hp.2, hp.1⟩)
        | (exfalso; linarith [hp.1])
  · exact absurd h (bandDisc d ht l _ (sNorm ha' hl'))
  · exact absurd h (bandDisc d ht l 0 (by simp))
  · exact absurd h (bandDisc d ht l _ (rNorm hρ'))
  · exact absurd (congrArg (fun p : unitInterval × unitInterval => (p.1 : ℝ))
      (bandMap_eq_iff.1 h).2) (left hl _ _)
  · exact absurd h.symm (bandDisc d' ht' l' _ (sNorm ha hl))
  · obtain ⟨hpos, hv⟩ := sectorRadius_pos_and_abs_shift_lt ha hl
    obtain ⟨hpos', hv'⟩ := sectorRadius_pos_and_abs_shift_lt ha' hl'
    rw [abs_lt] at hv hv'
    obtain ⟨hρ, n, hn⟩ := (polar_eq_polar_iff hg hpos hpos').1 h
    have := lt (d.1, arcPlace d.2); have := lt (d'.1, arcPlace d'.2)
    have he := eq_of_eq_add_turn hn (by unfold sectorAngle; linarith)
      (by unfold sectorAngle; linarith)
    unfold sectorAngle at he
    have a1 : (sideIndex (d.1, arcPlace d.2) : ℝ) < sideIndex (d'.1, arcPlace d'.2) + 1 := by
      linarith
    have a2 : (sideIndex (d'.1, arcPlace d'.2) : ℝ) < sideIndex (d.1, arcPlace d.2) + 1 := by
      linarith
    have e0 : sideIndex (d.1, arcPlace d.2) = sideIndex (d'.1, arcPlace d'.2) := le_antisymm
      (Nat.lt_succ_iff.1 (by exact_mod_cast a1)) (Nat.lt_succ_iff.1 (by exact_mod_cast a2))
    have e1 := Prod.ext_iff.1 (sideIndex_injective e0)
    obtain rfl : d = d' := Prod.ext e1.1 (arcPlace_injective e1.2)
    have hs : a * (1 + l) = a' * (1 + l') := by
      have hs' : sectorShift a l = sectorShift a' l' := by linarith
      rw [sectorShift, sectorShift, hρ] at hs'
      exact (div_left_inj' ((mul_pos zero_lt_two hpos').ne')).1 hs'
    have habs := congrArg (fun x : ℝ => |x|) hs
    simp only [abs_mul, abs_of_nonneg (add_nonneg zero_le_one hl.1 : 0 ≤ 1 + l),
      abs_of_nonneg (by linarith [hl'.1] : 0 ≤ 1 + l')] at habs
    unfold sectorRadius at hρ
    have hsum : |a| + l = |a'| + l' := by linarith
    obtain rfl : l = l' := by
      by_contra hne
      have h2 : (l - l') * (l' - |a| + 1) = 0 := by
        linear_combination -hρ + l' * hsum
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hne (sub_eq_zero.1 h3)
      · have h4 : |a| ≤ 1 := abs_le.2 ha
        have h5 : |a'| ≤ 1 := abs_le.2 ha'
        have : l' = 0 := by linarith [hl'.1]
        exact hne (by linarith [hl.1])
    obtain rfl : a = a' := mul_right_cancel₀ (by linarith [hl.1]) hs
    rfl
  · exact absurd h (sNeZero ha hl)
  · exact absurd h (sr ha hl hρ')
  · exact absurd h.symm (bandMap_ne _ ht' _ (sNorm ha hl))
  · exact absurd h.symm (bandDisc d' ht' l' 0 (by simp))
  · exact absurd h.symm (sNeZero ha' hl')
  · exact absurd h.symm (rNeZero hρ')
  · exact absurd h.symm (bandMap_ne _ ht' 0 (by simp))
  · exact absurd h.symm (bandDisc d' ht' l' _ (rNorm hρ))
  · exact absurd h.symm (sr ha' hl' hρ)
  · exact absurd h (rNeZero hρ)
  · obtain ⟨h', n, hn⟩ := (polar_eq_polar_iff hg hρ.1 hρ'.1).1 h
    subst h'
    have := lt e; have := lt e'
    have := eq_of_eq_add_turn hn (by linarith) (by linarith)
    obtain rfl := sideIndex_injective (a₁ := e) (a₂ := e')
      (Nat.cast_injective (R := ℝ) (by linarith))
    rfl
  · exact absurd h.symm (bandMap_ne _ ht' _ (rNorm hρ))
  · exact absurd (congrArg (fun p : unitInterval × unitInterval => (p.1 : ℝ))
      (bandMap_eq_iff.1 h).2).symm (left hl' _ _)
  · exact absurd h (bandMap_ne _ ht _ (sNorm ha' hl'))
  · exact absurd h (bandMap_ne _ ht 0 (by simp))
  · exact absurd h (bandMap_ne _ ht _ (rNorm hρ'))
  · obtain ⟨rfl, hp⟩ := bandMap_eq_iff.1 h
    obtain rfl : t = t' := congrArg Prod.snd hp
    rfl

end Normal

end StableMappingClass.Moduli.PolygonModel
