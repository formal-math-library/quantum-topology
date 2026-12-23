/-
The classes of the waves at the bottom circle.
-/
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Canon.Lemmas.Jordan.TorusCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Returns

/-!
# Waves at the bottom circle

A return of winding zero that is not null is a simple loop of the torus, so its class is plus or
minus the meridian `β 0 + α 0 * I` of the bottom side. A return at the other class of spots is
disjoint from it, so if it is not null either it has that class too.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.eq_meridian`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.eq_meridian_of_disjoint`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame.IsReturn

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : ℝ → M} {a b : ℝ} {c : ℝ → ℂ}

/-- The interior of a return, seen in the torus, is injective and misses its end. -/
theorem eq_of_class (h : F.IsReturn γ a b c) (hinj : InjOn γ (Ioo a b)) {x y : ℝ}
    (hx : x ∈ Ico a b) (hy : y ∈ Ico a b) (he : latticeClass (c x) = latticeClass (c y)) :
    x = y := by
  rcases hx.1.eq_or_lt with rfl | hx' <;> rcases hy.1.eq_or_lt with rfl | hy'
  · rfl
  · exact absurd (mem_spots_of_class h.mem_start he) (h.lift y ⟨hy', hy.2⟩).1
  · exact absurd (mem_spots_of_class h.mem_start he.symm) (h.lift x ⟨hx', hx.2⟩).1
  · refine hinj ⟨hx', hx.2⟩ ⟨hy', hy.2⟩ ?_
    rw [← (h.lift x ⟨hx', hx.2⟩).2, ← (h.lift y ⟨hy', hy.2⟩).2,
      F.chart_eq_iff _ (h.lift x ⟨hx', hx.2⟩).1 _ (h.lift y ⟨hy', hy.2⟩).1]
    exact latticeClass_eq_iff.1 he

/-- **A return of winding zero runs once along the meridian.** -/
theorem eq_meridian (h : F.IsReturn γ a b c) (hinj : InjOn γ (Ioo a b))
    (hcop : IsCoprime (α 0) (β 0)) (hne : c a ≠ c b) {i l : ℤ}
    (hv : c b = c a + (i + l * Complex.I)) (h0 : α 0 * i - β 0 * l = 0) :
    c b = c a + (β 0 + α 0 * Complex.I) ∨ c b = c a - (β 0 + α 0 * Complex.I) := by
  set μ : ℂ := β 0 + α 0 * Complex.I
  obtain ⟨u, w, huw⟩ := hcop
  set j : ℤ := u * l + w * i
  have hi : i = j * β 0 := by simp only [j]; linear_combination (-i) * huw + u * h0
  have hl : l = j * α 0 := by simp only [j]; linear_combination (-l) * huw - w * h0
  have hj : c b = c a + j * μ := by rw [hv, hi, hl]; simp only [μ]; push_cast; ring
  have hj0 : j ≠ 0 := fun h' => hne (by rw [hj, h']; simp)
  have hμ : μ ≠ 0 := fun h' => hj0 <| by
    have h1 := congrArg Complex.re h'
    have h2 := congrArg Complex.im h'
    simp [μ] at h1 h2
    simp [h1, h2] at huw
  -- the loop read over the unit interval
  set f : ℝ → ℂ := fun t => c (a + (b - a) * t)
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, a + (b - a) * t ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1, h.lt], by nlinarith [ht.2, h.lt]⟩
  have hj1 : j = 1 ∨ j = -1 := by
    refine Jordan.eq_one_or_neg_one_of_simple_loop (c := f) (h.continuousOn.comp (by fun_prop) hpar)
      (p := β 0) (q := α 0) rfl hμ hj0
      (by simp only [f, mul_one, add_sub_cancel, mul_zero, add_zero]; exact hj)
      fun s hs t ht m n hst => ?_
    have hIco : ∀ u ∈ Ico (0 : ℝ) 1, a + (b - a) * u ∈ Ico a b := fun u hu =>
      ⟨(hpar u (Ico_subset_Icc_self hu)).1, by nlinarith [hu.2, h.lt]⟩
    exact mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (add_left_cancel
      (h.eq_of_class hinj (hIco s hs) (hIco t ht) (latticeClass_eq_iff.2 ⟨-m, -n, by
        simp only [f] at hst
        rw [hst]
        push_cast
        ring⟩)))
  rcases hj1 with h' | h'
  · exact Or.inl (by rw [hj, h']; simp)
  · exact Or.inr (by rw [hj, h']; simp [sub_eq_add_neg])

/-- **A disjoint return at other spots has the class of the meridian.** -/
theorem eq_meridian_of_disjoint {a' b' : ℝ} {c' : ℝ → ℂ} (h : F.IsReturn γ a b c)
    (h' : F.IsReturn γ a' b' c') (hinj' : InjOn γ (Ioo a' b'))
    (hdisj : Disjoint (γ '' Ioo a b) (γ '' Ioo a' b'))
    (hcls : latticeClass (c a) ≠ latticeClass (c' a')) (hcop : IsCoprime (α 0) (β 0))
    (hμ : c b = c a + (β 0 + α 0 * Complex.I) ∨ c b = c a - (β 0 + α 0 * Complex.I))
    (hne : c' a' ≠ c' b') :
    c' b' = c' a' + (β 0 + α 0 * Complex.I) ∨ c' b' = c' a' - (β 0 + α 0 * Complex.I) := by
  obtain ⟨u, v, huv⟩ := latticeClass_eq_iff.1 h'.class_eq
  obtain ⟨e, he, heq⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      c b = c a + ((e * β 0 : ℤ) + (e * α 0 : ℤ) * Complex.I) := by
    rcases hμ with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [h1]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; push_cast; ring⟩
  have hmaps : ∀ {p q : ℝ}, p < q → ∀ t ∈ Icc (0 : ℝ) 1, p + (q - p) * t ∈ Icc p q :=
    fun hpq t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hprim : IsCoprime (e * β 0) (e * α 0) := by
    rcases he with rfl | rfl
    · simpa using hcop.symm
    · simpa using hcop.symm.neg_neg
  have hdet := Jordan.natAbs_det_le_encard_congr (α := fun t => c (a + (b - a) * t))
    (β := fun t => c' (a' + (b' - a') * t)) (a := (e * β 0, e * α 0)) (b := (u, v))
    (h.continuousOn.comp (by fun_prop) (hmaps h.lt))
    (h'.continuousOn.comp (by fun_prop) (hmaps h'.lt))
    (by simpa using heq) (by simpa using huv) hprim
  rw [Set.encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 ?_)] at hdet
  · have hd : e * β 0 * v - e * α 0 * u = 0 := by
      simpa using hdet
    refine h'.eq_meridian hinj' hcop hne huv ?_
    rcases he with rfl | rfl <;> linarith
  rintro ⟨x, y⟩ ⟨hx, hy, m, n, hmn⟩
  have hcl : latticeClass (c (a + (b - a) * x)) = latticeClass (c' (a' + (b' - a') * y)) :=
    (latticeClass_eq_iff.2 ⟨m, n, hmn⟩).symm
  have hin : ∀ {p q t : ℝ}, p < q → t ∈ Ico (0 : ℝ) 1 → t ≠ 0 → p + (q - p) * t ∈ Ioo p q :=
    fun hpq ht h0 => ⟨by nlinarith [lt_of_le_of_ne ht.1 (Ne.symm h0)], by nlinarith [ht.2]⟩
  rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
  · exact hcls (by simpa using hcl)
  · refine (h'.lift _ (hin h'.lt hy hy0)).1 (mem_spots_of_class h.mem_start ?_)
    simpa using hcl
  · refine (h.lift _ (hin h.lt hx hx0)).1 (mem_spots_of_class h'.mem_start ?_)
    simpa using hcl.symm
  · have hX := hin h.lt hx hx0
    have hY := hin h'.lt hy hy0
    refine hdisj.le_bot ⟨⟨_, hX, rfl⟩, _, hY, ?_⟩
    rw [← (h.lift _ hX).2, ← (h'.lift _ hY).2, F.chart_eq_iff _ (h'.lift _ hY).1 _ (h.lift _ hX).1]
    exact latticeClass_eq_iff.1 hcl.symm

end Manifold3.SeifertIsotopy.LevelFrame.IsReturn
