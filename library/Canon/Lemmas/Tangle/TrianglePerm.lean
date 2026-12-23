/-
The exchange of passages at a triangle, read on the points of a placed code.
-/
import Canon.Lemmas.Tangle.TriangleCorners

/-!
# The exchange of passages at a triangle, on the points of the darts

Let a code `D` be placed on a tangle `T`, and let its ends `P`, `Q`, `S` be the corners of the
triangle of three windows (`TangleB.IsTriangleCorners`).  The permutation `D.trianglePerm P Q S`
of the darts exchanges, on each of the three windows, the darts at its two crossings with the
other windows, keeping their directions, and fixes every other dart.

## Main results

* `TangleB.IsTriangleChange.curve_eq_curve_iff`: the six points of the windows over the three
  crossings are pairwise different.
* `TangleB.IsTriangleCorners.markPoint_trianglePerm`: the point of the image of a dart is the
  image of its point under the exchange, on each window, of its two points over the crossings.
* `TangleB.IsTriangleCorners.trianglePerm_apply`, `trianglePerm_apply_of_ne`: the image of a
  dart at one of the six points, and of a dart elsewhere.
-/

open Set

namespace TangleB

variable {a b k l : ℕ} {T T' : TangleB k l} {x : Fin 3 → Fin k ⊕ Fin l} {lo hi : Fin 3 → ℝ}
  {p p' : Fin 3 → Fin 3 → ℝ} {D : RawPD a b} {o : D.Orientation} {comp : D.Dart → Fin k ⊕ Fin l}
  {par : D.Dart → ℝ}

open RawPD

/-- **The six points of the windows over the three crossings are pairwise different.** -/
theorem IsTriangleChange.curve_eq_curve_iff (h : IsTriangleChange T T' x lo hi p p')
    {w u w' u' : Fin 3} (hwu : w ≠ u) (hwu' : w' ≠ u') :
    T.curve (x w) (p w u) = T.curve (x w') (p w' u') ↔ w = w' ∧ u = u' := by
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hproj : proj (T.curve (x w) (p w u)) = proj (T.curve (x w') (p w' u')) :=
    congrArg proj heq
  by_cases hww : w = w'
  · subst hww
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact h.param_ne hwu hwu' hne (h.injOn w (Ioo_subset_Icc_self (h.mem w u hwu))
      (Ioo_subset_Icc_self (h.mem w u' hwu')) hproj)
  · exfalso
    obtain ⟨h1, h2⟩ := h.unique w w' hww _ (Ioo_subset_Icc_self (h.mem w u hwu)) _
      (Ioo_subset_Icc_self (h.mem w' u' hwu')) hproj
    by_cases huw : u = w'
    · by_cases huw' : u' = w
      · subst huw huw'
        exact h.curve_ne hwu heq
      · exact h.param_ne hwu' (Ne.symm hww) huw' h2
    · exact h.param_ne hwu hww huw h1

namespace RawPD

namespace IsMarking

/-- A dart at the point of an end at a crossing is this end or the other end of its strand. -/
theorem eq_or_eq_opp_of_markPoint_eq (hm : D.IsMarking o T comp par) {d : D.Dart}
    {e : D.Crossing × ZMod 4}
    (h : markPoint T comp par d = markPoint T comp par (Sum.inl e)) :
    d = Sum.inl e ∨ d = Sum.inl (D.opp e) := by
  by_cases ho : o.out d = o.out (Sum.inl e)
  · exact Or.inl (hm.eq_of_markPoint_eq h ho)
  · refine Or.inr (hm.eq_of_markPoint_eq (h.trans (hm.markPoint_opp e).symm) ?_)
    rw [o.out_opp]
    cases h1 : o.out d <;> cases h2 : o.out (Sum.inl e) <;> simp_all

/-- Let `e` and `f` be ends at two different points.  Exchanging `e` with the end opposite to `f`
and the end opposite to `e` with `f` moves the point of a dart by the exchange of the points of
`e` and `f`. -/
theorem markPoint_swap_swap (hm : D.IsMarking o T comp par) {e f : D.Crossing × ZMod 4}
    (hne : markPoint T comp par (Sum.inl e) ≠ markPoint T comp par (Sum.inl f)) (d : D.Dart) :
    markPoint T comp par (Equiv.swap (Sum.inl e) (Sum.inl (D.opp f))
        (Equiv.swap (Sum.inl (D.opp e)) (Sum.inl f) d)) =
      Equiv.swap (markPoint T comp par (Sum.inl e)) (markPoint T comp par (Sum.inl f))
        (markPoint T comp par d) := by
  have hoe := hm.markPoint_opp e
  have hof := hm.markPoint_opp f
  have hopp : ∀ y : D.Crossing × ZMod 4, (Sum.inl (D.opp y) : D.Dart) ≠ Sum.inl y := fun y hy =>
    absurd (add_eq_left.1 (congrArg Prod.snd (Sum.inl.inj hy) : y.2 + 2 = y.2)) (by decide)
  have hee := hopp e
  have hff := hopp f
  have hef : (Sum.inl e : D.Dart) ≠ Sum.inl f := fun h => hne (by rw [h])
  have he'f' : (Sum.inl (D.opp e) : D.Dart) ≠ Sum.inl (D.opp f) := fun h =>
    hne (by rw [← hoe, h, hof])
  by_cases hA : markPoint T comp par d = markPoint T comp par (Sum.inl e)
  · rw [hA, Equiv.swap_apply_left]
    rcases hm.eq_or_eq_opp_of_markPoint_eq hA with rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hee.symm hef, Equiv.swap_apply_left, hof]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hef.symm hff.symm]
  · by_cases hB : markPoint T comp par d = markPoint T comp par (Sum.inl f)
    · rw [hB, Equiv.swap_apply_right]
      rcases hm.eq_or_eq_opp_of_markPoint_eq hB with rfl | rfl
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hee he'f', hoe]
      · rw [Equiv.swap_apply_of_ne_of_ne he'f'.symm hff, Equiv.swap_apply_right]
    · have h1 : d ≠ Sum.inl e := fun h => hA (by rw [h])
      have h2 : d ≠ Sum.inl (D.opp e) := fun h => hA (by rw [h, hoe])
      have h3 : d ≠ Sum.inl f := fun h => hB (by rw [h])
      have h4 : d ≠ Sum.inl (D.opp f) := fun h => hB (by rw [h, hof])
      rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h4,
        Equiv.swap_apply_of_ne_of_ne hA hB]

end IsMarking

end RawPD

namespace IsTriangleCorners

variable {i₁ i₂ : Fin 3} {P Q S : D.Crossing × ZMod 4}

/-- **The exchange of passages at a triangle, on points.**  The point of the image of a dart is
the image of its point under the exchange, on each of the three windows, of the two points of the
window over its crossings with the other windows. -/
theorem markPoint_trianglePerm (hc : IsTriangleCorners D o T comp par x p i₁ i₂ P Q S)
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    (h12 : i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 2 ∧ i₂ = 1) (d : D.Dart) :
    markPoint T comp par (D.trianglePerm P Q S d) =
      Equiv.swap (T.curve (x i₁) (p i₁ 0)) (T.curve (x i₁) (p i₁ i₂))
        (Equiv.swap (T.curve (x i₂) (p i₂ i₁)) (T.curve (x i₂) (p i₂ 0))
          (Equiv.swap (T.curve (x 0) (p 0 i₂)) (T.curve (x 0) (p 0 i₁))
            (markPoint T comp par d))) := by
  have h01 : (0 : Fin 3) ≠ i₁ := by rcases h12 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h02 : (0 : Fin 3) ≠ i₂ := by rcases h12 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have h12' : i₁ ≠ i₂ := by rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have e1 : markPoint T comp par (Sum.inl (D.rot P)) ≠ markPoint T comp par (Sum.inl Q) := by
    rw [hc.markPoint_rot_P, hc.markPoint_Q]
    exact fun heq => h02 ((h.curve_eq_curve_iff h01.symm h12').1 heq).2
  have e2 : markPoint T comp par (Sum.inl (D.rot Q)) ≠ markPoint T comp par (Sum.inl S) := by
    rw [hc.markPoint_rot_Q, hc.markPoint_S]
    exact fun heq => h01 ((h.curve_eq_curve_iff h12'.symm h02.symm).1 heq).2.symm
  have e3 : markPoint T comp par (Sum.inl (D.rot S)) ≠ markPoint T comp par (Sum.inl P) := by
    rw [hc.markPoint_rot_S, hc.markPoint_P]
    exact fun heq => h12' ((h.curve_eq_curve_iff h02 h01).1 heq).2.symm
  simp only [trianglePerm, Equiv.Perm.mul_apply]
  rw [hm.markPoint_swap_swap e1, hm.markPoint_swap_swap e2, hm.markPoint_swap_swap e3,
    hc.markPoint_rot_P, hc.markPoint_Q, hc.markPoint_rot_Q, hc.markPoint_S, hc.markPoint_rot_S,
    hc.markPoint_P]

/-- **The exchange of passages at a triangle moves a dart at a crossing of a window to the other
crossing of the window**, keeping its direction. -/
theorem trianglePerm_apply (hc : IsTriangleCorners D o T comp par x p i₁ i₂ P Q S)
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    (h12 : i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 2 ∧ i₂ = 1) {w u v : Fin 3} (hwu : w ≠ u) (hwv : w ≠ v)
    (huv : u ≠ v) {d : D.Crossing × ZMod 4}
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x w) (p w u)) :
    ∃ d' : D.Crossing × ZMod 4, D.trianglePerm P Q S (Sum.inl d) = Sum.inl d' ∧
      markPoint T comp par (Sum.inl d') = T.curve (x w) (p w v) ∧
      o.out (Sum.inl d') = o.out (Sum.inl d) := by
  have hpt : markPoint T comp par (D.trianglePerm P Q S (Sum.inl d)) = T.curve (x w) (p w v) := by
    rw [hc.markPoint_trianglePerm h hm h12, hd]
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w <;> fin_cases u <;> fin_cases v <;>
      simp [Equiv.swap_apply_def, h.curve_eq_curve_iff] at hwu hwv huv ⊢
  have hout := o.out_trianglePerm hc.edge_rot_P hc.edge_rot_Q hc.edge_rot_S (Sum.inl d)
  rcases hd' : D.trianglePerm P Q S (Sum.inl d) with d' | q
  · exact ⟨d', rfl, hd' ▸ hpt, hd' ▸ hout⟩
  · exfalso
    rw [hd'] at hpt
    exact hm.proj_markPoint_inr_notMem_crossings q (hpt ▸ h.proj_curve_mem_crossings hwv)

/-- **The exchange of passages at a triangle fixes the darts away from the three crossings.** -/
theorem trianglePerm_apply_of_ne (hc : IsTriangleCorners D o T comp par x p i₁ i₂ P Q S)
    (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    (h12 : i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 2 ∧ i₂ = 1) {d : D.Dart}
    (hd : ∀ w u, w ≠ u → markPoint T comp par d ≠ T.curve (x w) (p w u)) :
    D.trianglePerm P Q S d = d := by
  have h01 : (0 : Fin 3) ≠ i₁ := by rcases h12 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h02 : (0 : Fin 3) ≠ i₂ := by rcases h12 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have h12' : i₁ ≠ i₂ := by rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine hm.eq_of_markPoint_eq ?_ (o.out_trianglePerm hc.edge_rot_P hc.edge_rot_Q hc.edge_rot_S d)
  rw [hc.markPoint_trianglePerm h hm h12,
    Equiv.swap_apply_of_ne_of_ne (hd 0 i₂ h02) (hd 0 i₁ h01),
    Equiv.swap_apply_of_ne_of_ne (hd i₂ i₁ h12'.symm) (hd i₂ 0 h02.symm),
    Equiv.swap_apply_of_ne_of_ne (hd i₁ 0 h01.symm) (hd i₁ i₂ h12')]

end IsTriangleCorners

end TangleB
