/-
The middle page of a flip of a point at which the chord changes three times.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Page
import Mathlib.Data.Set.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# The pages of a flip

Where the chord at `p` runs from `s₂` by `s₃` to `s₄`, the two sides of the chord `p s₃` can be
run one after the other. The new pages are patched from old ones, but for the page between the
two new saddles, whose six corners lie on one side of every other chord.

## Main results

* `LowDimensionalTopology.Movie.IsPage.piecewise`
* `LowDimensionalTopology.Movie.IsPage.piecewise_compl`
* `LowDimensionalTopology.Movie.IsPage.replace`
* `LowDimensionalTopology.Movie.IsPage.flip_middle`
* `LowDimensionalTopology.Movie.IsPage.flip`
-/

open Set Function

namespace LowDimensionalTopology.Movie

variable {α : Type*} [LinearOrder α] {f g h : α → α} {B : Set α}

/-- Two pages patched along an interval that both keep. -/
theorem IsPage.piecewise (hf : IsPage f) (hg : IsPage g) [∀ x, Decidable (x ∈ B)]
    (hconn : B.OrdConnected) (hfB : MapsTo f B B) (hgB : MapsTo g B B) :
    IsPage (B.piecewise f g) := by
  have hout : ∀ z ∉ B, g z ∉ B := fun z hz h => hz (hg.involutive z ▸ hgB h)
  refine ⟨fun z => ?_, fun x y h₁ h₂ h₃ => ?_⟩
  · by_cases hz : z ∈ B
    · simp [hz, hfB hz, hf.involutive z]
    · simp [hz, hout z hz, hg.involutive z]
  · by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · simp only [piecewise_eq_of_mem, hx, hy] at h₂ h₃
        exact hf.noncrossing x y h₁ h₂ h₃
      · simp only [piecewise_eq_of_mem, hx] at h₂
        exact hy (hconn.out hx (hfB hx) ⟨h₁.le, h₂.le⟩)
    · by_cases hy : y ∈ B
      · simp only [piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_mem, hy] at h₂ h₃
        exact hout x hx (hconn.out hy (hfB hy) ⟨h₂.le, h₃.le⟩)
      · simp only [piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_notMem _ _ _ hy] at h₂ h₃
        exact hg.noncrossing x y h₁ h₂ h₃

/-- Two pages patched along the complement of an interval. -/
theorem IsPage.piecewise_compl (hf : IsPage f) (hg : IsPage g) [∀ x, Decidable (x ∈ B)]
    (hconn : Bᶜ.OrdConnected) (hfB : MapsTo f B B) (hgB : MapsTo g B B) :
    IsPage (B.piecewise f g) := by
  have hmap : ∀ {k : α → α}, IsPage k → MapsTo k B B → MapsTo k Bᶜ Bᶜ := fun hk hB z hz h =>
    hz (hk.involutive z ▸ hB h)
  rw [← Set.piecewise_compl]
  exact hg.piecewise hf hconn (hmap hg hgB) (hmap hf hfB)

/-- The partner of a point off a chord is on the same side of it. -/
theorem IsPage.inside_iff (hf : IsPage f) {x z : α} :
    x < f z ∧ f z < f x ↔ x < z ∧ z < f x :=
  ⟨fun h => hf.involutive z ▸ hf.between h.1 h.2, fun h => hf.between h.1 h.2⟩

/-- **Chords exchanged at corners on one side of every other chord.** -/
theorem IsPage.replace (hg : IsPage g) (hh : Involutive h) {K : Set α} (hhK : MapsTo h K K)
    (heq : ∀ x ∉ K, h x = g x)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x < y → y < h x → h x < h y → False)
    (hside : ∀ x ∉ K, ∀ y ∈ K, ∀ z ∈ K, x < y → y < g x → x < z ∧ z < g x) : IsPage h := by
  refine ⟨hh, fun x y h₁ h₂ h₃ => ?_⟩
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · exact hK x hx y hy h₁ h₂ h₃
    · rw [heq y hy] at h₃
      exact lt_asymm h₁ (hside y hy _ (hhK hx) x hx h₂ h₃).1
  · rw [heq x hx] at h₂ h₃
    by_cases hy : y ∈ K
    · exact lt_asymm h₃ (hside x hx y hy _ (hhK hy) h₁ h₂).2
    · rw [heq y hy] at h₃
      exact hg.noncrossing x y h₁ h₂ h₃

/-- **The middle page of a flip.** A page `g` has the chords `p s₂`, `s₃ s₅`, `s₄ s₆`, and each of
its other chords is on pages with the chords `p s₃` and `p s₄`. Then exchanging the first and
third for `p s₄`, `s₂ s₆` gives a page, if that is so of the six points alone. -/
theorem IsPage.flip_middle (hg : IsPage g) (hh : Involutive h) {p s₂ s₃ s₄ s₅ s₆ : α}
    (h₂ : g p = s₂) (h₃ : g s₃ = s₅) (h₄ : g s₄ = s₆) (hp : h p = s₄) (h₃' : h s₃ = s₅)
    (h₂' : h s₂ = s₆)
    (heq : ∀ x ∉ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), h x = g x)
    (hK : ∀ x ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∀ y ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
      x < y → y < h x → h x < h y → False)
    (hfirst : ∀ x ∉ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∃ k, IsPage k ∧ k x = g x ∧ k p = s₃)
    (hlast : ∀ x ∉ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∃ k, IsPage k ∧ k x = g x ∧ k p = s₄) :
    IsPage h := by
  have e₄ : h s₄ = p := hp ▸ hh p
  have e₅ : h s₅ = s₃ := h₃' ▸ hh s₃
  have e₆ : h s₆ = s₂ := h₂' ▸ hh s₂
  refine hg.replace hh (K := {p, s₂, s₃, s₄, s₅, s₆}) ?_ heq hK
    fun x hx y hy z hz hxy hyx => ?_
  · rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [by simp [hp], by simp [h₂'], by simp [h₃'], by simp [e₄], by simp [e₅], by simp [e₆]]
  obtain ⟨k, hk, hkx, hkp⟩ := hfirst x hx
  obtain ⟨l, hl, hlx, hlp⟩ := hlast x hx
  -- all corners are where `p` is
  have key : ∀ w ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), (x < w ∧ w < g x ↔ x < p ∧ p < g x) := by
    have e₂ : x < s₂ ∧ s₂ < g x ↔ x < p ∧ p < g x := h₂ ▸ hg.inside_iff
    have e₃ : x < s₃ ∧ s₃ < g x ↔ x < p ∧ p < g x := by
      have := hk.inside_iff (x := x) (z := p)
      rwa [hkp, hkx] at this
    have e₄ : x < s₄ ∧ s₄ < g x ↔ x < p ∧ p < g x := by
      have := hl.inside_iff (x := x) (z := p)
      rwa [hlp, hlx] at this
    have e₅ : x < s₅ ∧ s₅ < g x ↔ x < s₃ ∧ s₃ < g x := h₃ ▸ hg.inside_iff
    have e₆ : x < s₆ ∧ s₆ < g x ↔ x < s₄ ∧ s₄ < g x := h₄ ▸ hg.inside_iff
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [Iff.rfl, e₂, e₃, e₄, e₅.trans e₃, e₆.trans e₄]
  exact (key z hz).2 ((key y hy).1 ⟨hxy, hyx⟩)

/-- **The six corners of a flip alone.** With `s₂`, `s₅` beside one another on one side of the
chord `p s₃` and `s₄`, `s₆` on the other, the chords `p s₄`, `s₃ s₅`, `s₂ s₆` do not interlace. -/
theorem flip_corners {p s₂ s₃ s₄ s₅ s₆ : α}
    (hord : p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∧ s₃ < s₆ ∧ s₆ < s₄ ∨
      s₂ < s₅ ∧ s₅ < s₃ ∧ s₃ < s₆ ∧ s₆ < s₄ ∧ s₄ < p ∨
      s₅ < s₃ ∧ s₃ < s₆ ∧ s₆ < s₄ ∧ s₄ < p ∧ p < s₂ ∨
      s₃ < s₆ ∧ s₆ < s₄ ∧ s₄ < p ∧ p < s₂ ∧ s₂ < s₅ ∨
      s₆ < s₄ ∧ s₄ < p ∧ p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∨
      s₄ < p ∧ p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∧ s₃ < s₆)
    (hh : Involutive h) (hp : h p = s₄) (h₃' : h s₃ = s₅) (h₂' : h s₂ = s₆) :
    ∀ x ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∀ y ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
      x < y → y < h x → h x < h y → False := by
  have e₄ : h s₄ = p := hp ▸ hh p
  have e₅ : h s₅ = s₃ := h₃' ▸ hh s₃
  have e₆ : h s₆ = s₂ := h₂' ▸ hh s₂
  have key : ∀ (φ : Fin 6 → α) (σ : Fin 6 → Fin 6), StrictMono φ → (∀ i, h (φ i) = φ (σ i)) →
      (∀ i j, i < j → j < σ i → σ i < σ j → False) →
      range φ = ({p, s₂, s₃, s₄, s₅, s₆} : Set α) →
      ∀ x ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∀ y ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
        x < y → y < h x → h x < h y → False := by
    rintro φ σ hφ hσ hfree hrange x hx y hy h₁ h₂ h₃
    obtain ⟨i, rfl⟩ := hrange.ge hx
    obtain ⟨j, rfl⟩ := hrange.ge hy
    rw [hσ i] at h₂ h₃
    rw [hσ j] at h₃
    exact hfree i j (hφ.lt_iff_lt.1 h₁) (hφ.lt_iff_lt.1 h₂) (hφ.lt_iff_lt.1 h₃)
  have hmono : ∀ {a b c d e f : α}, a < b → b < c → c < d → d < e → e < f →
      StrictMono ![a, b, c, d, e, f] := fun h₁ h₂ h₃ h₄ h₅ =>
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> assumption
  rcases hord with g | g | g | g | g | g <;> obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := g
  · refine key ![p, s₂, s₅, s₃, s₆, s₄] ![5, 4, 3, 2, 1, 0] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto
  · refine key ![s₂, s₅, s₃, s₆, s₄, p] ![3, 2, 1, 0, 5, 4] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto
  · refine key ![s₅, s₃, s₆, s₄, p, s₂] ![1, 0, 5, 4, 3, 2] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto
  · refine key ![s₃, s₆, s₄, p, s₂, s₅] ![5, 4, 3, 2, 1, 0] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto
  · refine key ![s₆, s₄, p, s₂, s₅, s₃] ![3, 2, 1, 0, 5, 4] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto
  · refine key ![s₄, p, s₂, s₅, s₃, s₆] ![1, 0, 5, 4, 3, 2] (hmono g₁ g₂ g₃ g₄ g₅)
      (fun i => by fin_cases i <;> assumption) (by decide) ?_
    ext; simp [Matrix.range_cons, Matrix.range_empty]; tauto

/-- A page read in the opposite order is a page. -/
theorem IsPage.dual (hf : IsPage f) :
    IsPage (OrderDual.toDual ∘ f ∘ OrderDual.ofDual : αᵒᵈ → αᵒᵈ) where
  involutive x := hf.involutive (OrderDual.ofDual x)
  noncrossing x y h₁ h₂ h₃ := by
    have e := hf.involutive
    exact hf.noncrossing (f (OrderDual.ofDual y)) (f (OrderDual.ofDual x)) h₃
      (by rw [e]; exact h₂) (by rw [e, e]; exact h₁)

/-- The order of the corners when `s₂` is under the chord from `p` up to `s₃`. -/
theorem flip_order {f₀ f₁ f₂ f₃ : α → α} (h₀ : IsPage f₀) (h₁ : IsPage f₁) (h₂ : IsPage f₂)
    (h₃ : IsPage f₃) {p s₂ s₃ s₄ s₅ s₆ : α} (a₀ : f₀ p = s₂) (b₀ : f₀ s₃ = s₅) (a₁ : f₁ p = s₃)
    (b₁ : f₁ s₂ = s₅) (a₂ : f₂ p = s₃) (b₂ : f₂ s₄ = s₆) (a₃ : f₃ p = s₄) (b₃ : f₃ s₃ = s₆)
    (hne : p ≠ s₄ ∧ s₂ ≠ s₅ ∧ s₄ ≠ s₆ ∧ s₃ ≠ s₄ ∧ s₃ ≠ s₆ ∧ p ≠ s₆)
    (hin : p < s₂ ∧ s₂ < s₃) (hout : ¬(p < s₄ ∧ s₄ < s₃)) :
    p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∧ s₃ < s₆ ∧ s₆ < s₄ ∨
      s₆ < s₄ ∧ s₄ < p ∧ p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∨
      s₄ < p ∧ p < s₂ ∧ s₂ < s₅ ∧ s₅ < s₃ ∧ s₃ < s₆ := by
  obtain ⟨hp₄, h₂₅, h₄₆, h₃₄, h₃₆, hp₆⟩ := hne
  have h₅ : p < s₅ ∧ s₅ < s₃ := by
    have := h₁.between (x := p) (y := s₂) hin.1 (a₁ ▸ hin.2)
    rwa [a₁, b₁] at this
  have h25 : s₂ < s₅ := by
    refine h₂₅.lt_or_gt.resolve_right fun hlt => ?_
    have := h₀.between (x := p) (y := s₅) h₅.1 (a₀ ▸ hlt)
    rw [a₀, ← b₀, h₀.involutive] at this
    exact lt_asymm this.2 hin.2
  have h₆ : ¬(p < s₆ ∧ s₆ < s₃) := fun g => hout <| by
    have := h₂.between (x := p) (y := s₆) g.1 (a₂ ▸ g.2)
    rwa [a₂, ← b₂, h₂.involutive] at this
  have hps : p < s₃ := hin.1.trans hin.2
  rcases hp₄.lt_or_gt with g₄ | g₄
  · have g : s₃ < s₄ := h₃₄.lt_or_gt.resolve_right fun g => hout ⟨g₄, g⟩
    have := h₃.between (x := p) (y := s₃) hps (a₃ ▸ g)
    rw [a₃, b₃] at this
    exact .inl ⟨hin.1, h25, h₅.2,
      h₃₆.lt_or_gt.resolve_right fun g' => h₆ ⟨this.1, g'⟩, this.2⟩
  · rcases hp₆.lt_or_gt with g₆ | g₆
    · exact .inr (.inr ⟨g₄, hin.1, h25, h₅.2,
        h₃₆.lt_or_gt.resolve_right fun g' => h₆ ⟨g₆, g'⟩⟩)
    · refine .inr (.inl ⟨h₄₆.lt_or_gt.resolve_left fun g => ?_, g₄, hin.1, h25, h₅.2⟩)
      have hb : f₃ s₄ = p := a₃ ▸ h₃.involutive p
      have := h₃.between (x := s₄) (y := s₆) g (hb ▸ g₆)
      rw [hb, ← b₃, h₃.involutive] at this
      exact lt_asymm this.2 hps

/-- The side of the points `p`, `q` on which `w` is. -/
def sideSet (p q w : α) : Set α :=
  {z | z ≠ p ∧ z ≠ q ∧ ((min p q < z ∧ z < max p q) ↔ (min p q < w ∧ w < max p q))}

/-- A page keeps the sides of its chords. -/
theorem IsPage.mapsTo_sideSet (hf : IsPage f) {p q : α} (hp : f p = q) (w : α) :
    MapsTo f (sideSet p q w) (sideSet p q w) := by
  rintro z ⟨h₁, h₂, h₃⟩
  have hq : f q = p := hp ▸ hf.involutive p
  refine ⟨fun e => h₂ (by rw [← hf.involutive z, e, hp]),
    fun e => h₁ (by rw [← hf.involutive z, e, hq]), ?_⟩
  rcases le_total p q with g | g
  · rw [min_eq_left g, max_eq_right g] at h₃ ⊢
    have := hf.inside_iff (x := p) (z := z)
    rw [hp] at this
    exact this.trans h₃
  · rw [min_eq_right g, max_eq_left g] at h₃ ⊢
    have := hf.inside_iff (x := q) (z := z)
    rw [hq] at this
    exact this.trans h₃

/-- Two pages patched along a side that both keep. -/
theorem IsPage.piecewise_sideSet (hf : IsPage f) (hg : IsPage g) (p q w : α)
    [∀ x, Decidable (x ∈ sideSet p q w)] (hfB : MapsTo f (sideSet p q w) (sideSet p q w))
    (hgB : MapsTo g (sideSet p q w) (sideSet p q w)) :
    IsPage ((sideSet p q w).piecewise f g) := by
  by_cases hw : min p q < w ∧ w < max p q
  · refine hf.piecewise hg ?_ hfB hgB
    convert ordConnected_Ioo (a := min p q) (b := max p q)
    ext z
    simp only [sideSet, mem_ofPred_eq, mem_Ioo]
    grind
  · refine hf.piecewise_compl hg ?_ hfB hgB
    convert ordConnected_Icc (a := min p q) (b := max p q)
    ext z
    simp only [sideSet, mem_compl_iff, mem_ofPred_eq, mem_Icc]
    grind

/-- Six points whose chords do not interlace read from the right do not read from the left. -/
theorem noncrossing_of_dual {K : Set α} (hh : Involutive h) (hK : ∀ z ∈ K, h z ∈ K)
    (key : ∀ a ∈ K, ∀ b ∈ K, b < a → h a < b → h b < h a → False) :
    ∀ x ∈ K, ∀ y ∈ K, x < y → y < h x → h x < h y → False := fun x hx y hy g₁ g₂ g₃ =>
  key (h y) (hK y hy) (h x) (hK x hx) g₃ (by rwa [hh]) (by rwa [hh, hh])

omit [LinearOrder α] in
/-- The corners are paired among themselves. -/
theorem mapsTo_corners {p s₂ s₃ s₄ s₅ s₆ : α} (hh : Involutive h) (hp : h p = s₄)
    (h₃' : h s₃ = s₅) (h₂' : h s₂ = s₆) :
    MapsTo h ({p, s₂, s₃, s₄, s₅, s₆} : Set α) {p, s₂, s₃, s₄, s₅, s₆} := by
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [by simp [hp], by simp [h₂'], by simp [h₃'], by simp [← hp, hh p],
    by simp [← h₃', hh s₃], by simp [← h₂', hh s₂]]

/-- The corners alone, if `p` is before `s₃`. -/
theorem flip_corners_of_lt {f₀ f₁ f₂ f₃ : α → α} (h₀ : IsPage f₀) (h₁ : IsPage f₁)
    (h₂ : IsPage f₂) (h₃ : IsPage f₃) {p s₂ s₃ s₄ s₅ s₆ : α} (a₀ : f₀ p = s₂) (b₀ : f₀ s₃ = s₅)
    (a₁ : f₁ p = s₃)
    (b₁ : f₁ s₂ = s₅) (a₂ : f₂ p = s₃) (b₂ : f₂ s₄ = s₆) (a₃ : f₃ p = s₄) (b₃ : f₃ s₃ = s₆)
    (hne : [p, s₂, s₃, s₄, s₅, s₆].Nodup)
    (hsep : p < s₂ ∧ s₂ < s₃ ↔ ¬(p < s₄ ∧ s₄ < s₃))
    (hh : Involutive h) (hp : h p = s₄) (h₃' : h s₃ = s₅) (h₂' : h s₂ = s₆) :
    ∀ x ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∀ y ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
      x < y → y < h x → h x < h y → False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  obtain ⟨⟨hp₂, hp₃, hp₄, hp₅, hp₆⟩, ⟨h₂₃, h₂₄, h₂₅, h₂₆⟩, ⟨h₃₄, h₃₅, h₃₆⟩, ⟨h₄₅, h₄₆⟩, h₅₆, -⟩ :=
    hne
  by_cases hin : p < s₂ ∧ s₂ < s₃
  · rcases flip_order h₀ h₁ h₂ h₃ a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃
      ⟨hp₄, h₂₅, h₄₆, h₃₄, h₃₆, hp₆⟩ hin (hsep.1 hin) with g | g | g
    exacts [flip_corners (.inl g) hh hp h₃' h₂',
      flip_corners (.inr (.inr (.inr (.inr (.inl g))))) hh hp h₃' h₂',
      flip_corners (.inr (.inr (.inr (.inr (.inr g))))) hh hp h₃' h₂']
  · have hin' : p < s₄ ∧ s₄ < s₃ := not_not.1 fun g => hin (hsep.2 g)
    refine noncrossing_of_dual hh (mapsTo_corners hh hp h₃' h₂') ?_
    -- read from the right
    set h' : αᵒᵈ → αᵒᵈ := OrderDual.toDual ∘ h ∘ OrderDual.ofDual
    have hh' : Involutive h' := fun z => hh (OrderDual.ofDual z)
    show ∀ a ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set αᵒᵈ), ∀ b ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set αᵒᵈ),
      a < b → b < h' a → h' a < h' b → False
    rcases flip_order h₃ h₂ h₁ h₀ a₃ b₃ a₂ b₂ a₁ b₁ a₀ b₀
      ⟨hp₂, h₄₆, h₂₅, Ne.symm h₂₃, h₃₅, hp₅⟩ hin' hin with
      ⟨e₁, e₂, e₃, e₄, e₅⟩ | ⟨e₁, e₂, e₃, e₄, e₅⟩ | ⟨e₁, e₂, e₃, e₄, e₅⟩
    · exact flip_corners (α := αᵒᵈ) (.inr (.inl ⟨e₅, e₄, e₃, e₂, e₁⟩)) hh' hp h₃' h₂'
    · exact flip_corners (α := αᵒᵈ) (.inr (.inr (.inr (.inl ⟨e₅, e₄, e₃, e₂, e₁⟩)))) hh' hp h₃'
        h₂'
    · exact flip_corners (α := αᵒᵈ) (.inr (.inr (.inl ⟨e₅, e₄, e₃, e₂, e₁⟩))) hh' hp h₃' h₂'

/-- The corners alone. -/
theorem flip_corners_of_sep {f₀ f₁ f₂ f₃ : α → α} (h₀ : IsPage f₀) (h₁ : IsPage f₁)
    (h₂ : IsPage f₂) (h₃ : IsPage f₃) {p s₂ s₃ s₄ s₅ s₆ : α} (a₀ : f₀ p = s₂) (b₀ : f₀ s₃ = s₅)
    (a₁ : f₁ p = s₃)
    (b₁ : f₁ s₂ = s₅) (a₂ : f₂ p = s₃) (b₂ : f₂ s₄ = s₆) (a₃ : f₃ p = s₄) (b₃ : f₃ s₃ = s₆)
    (hne : [p, s₂, s₃, s₄, s₅, s₆].Nodup)
    (hsep : ¬((min p s₃ < s₂ ∧ s₂ < max p s₃) ↔ (min p s₃ < s₄ ∧ s₄ < max p s₃)))
    (hh : Involutive h) (hp : h p = s₄) (h₃' : h s₃ = s₅) (h₂' : h s₂ = s₆) :
    ∀ x ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α), ∀ y ∈ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
      x < y → y < h x → h x < h y → False := by
  rcases lt_or_gt_of_ne (show p ≠ s₃ from fun e => by simp [e] at hne) with g | g
  · refine flip_corners_of_lt h₀ h₁ h₂ h₃ a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hne ?_ hh hp h₃' h₂'
    have v : ¬((p < s₂ ∧ s₂ < s₃) ↔ (p < s₄ ∧ s₄ < s₃)) := fun e =>
      hsep (by rwa [min_eq_left g.le, max_eq_right g.le])
    tauto
  · have v : ¬((s₃ < s₂ ∧ s₂ < p) ↔ (s₃ < s₄ ∧ s₄ < p)) := fun e =>
      hsep (by rwa [min_eq_right g.le, max_eq_left g.le])
    refine noncrossing_of_dual hh (mapsTo_corners hh hp h₃' h₂') ?_
    exact flip_corners_of_lt (α := αᵒᵈ) h₀.dual h₁.dual h₂.dual h₃.dual a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hne
      (show (s₂ < p ∧ s₃ < s₂) ↔ ¬(s₄ < p ∧ s₃ < s₄) by tauto)
      (h := OrderDual.toDual ∘ h ∘ OrderDual.ofDual) (fun z => hh (OrderDual.ofDual z)) hp h₃' h₂'

/-- **The three new pages of a flip.** Where the chord at `p` goes from `s₂` by `s₃` to `s₄`,
and `s₂`, `s₄` are on different sides of `p s₃`, the side of `s₄` may be run first: the pages
before, between and after the two new saddles are pages. -/
theorem IsPage.flip {f₀ f₁ f₂ f₃ : α → α} (h₀ : IsPage f₀) (h₁ : IsPage f₁) (h₂ : IsPage f₂)
    (h₃ : IsPage f₃) {p s₂ s₃ s₄ s₅ s₆ : α} (a₀ : f₀ p = s₂) (b₀ : f₀ s₃ = s₅) (a₁ : f₁ p = s₃)
    (b₁ : f₁ s₂ = s₅) (a₂ : f₂ p = s₃) (b₂ : f₂ s₄ = s₆) (a₃ : f₃ p = s₄) (b₃ : f₃ s₃ = s₆)
    (e₀ : ∀ z ∉ ({p, s₂, s₃, s₅} : Set α), f₁ z = f₀ z)
    (e₂ : ∀ z ∉ ({p, s₃, s₄, s₆} : Set α), f₂ z = f₃ z)
    (hne : [p, s₂, s₃, s₄, s₅, s₆].Nodup) (hsep : s₂ ∉ sideSet p s₃ s₄)
    [∀ z, Decidable (z ∈ sideSet p s₃ s₄)] [∀ z, Decidable (z ∈ sideSet p s₃ s₂)]
    (hh : Involutive h) (hp : h p = s₄) (h₃' : h s₃ = s₅) (h₂' : h s₂ = s₆)
    (heq : ∀ z ∉ ({p, s₂, s₃, s₄, s₅, s₆} : Set α),
      h z = (sideSet p s₃ s₄).piecewise f₂ f₀ z) :
    IsPage ((sideSet p s₃ s₄).piecewise f₂ f₀) ∧ IsPage h ∧
      IsPage ((sideSet p s₃ s₂).piecewise f₁ f₃) := by
  have hne' := hne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne'
  obtain ⟨⟨hp₂, hp₃, hp₄, hp₅, hp₆⟩, ⟨h₂₃, h₂₄, h₂₅, h₂₆⟩, ⟨h₃₄, h₃₅, h₃₆⟩, ⟨h₄₅, h₄₆⟩, h₅₆, -⟩ :=
    hne'
  have hs₂ : s₂ ∈ sideSet p s₃ s₂ := ⟨Ne.symm hp₂, h₂₃, Iff.rfl⟩
  have hs₄ : s₄ ∈ sideSet p s₃ s₄ := ⟨Ne.symm hp₄, Ne.symm h₃₄, Iff.rfl⟩
  have hs₅ : s₅ ∈ sideSet p s₃ s₂ := b₁ ▸ h₁.mapsTo_sideSet a₁ _ hs₂
  have hs₆ : s₆ ∈ sideSet p s₃ s₄ := b₂ ▸ h₂.mapsTo_sideSet a₂ _ hs₄
  have hiff : ∀ z, z ∈ sideSet p s₃ s₂ → z ∉ sideSet p s₃ s₄ := fun z hz hzB =>
    hsep ⟨hs₂.1, hs₂.2.1, hz.2.2.symm.trans hzB.2.2⟩
  have hcover : ∀ z, z ≠ p → z ≠ s₃ → z ∉ sideSet p s₃ s₄ → z ∈ sideSet p s₃ s₂ :=
      fun z g g' g'' => by
    refine ⟨g, g', ?_⟩
    have u : ¬((min p s₃ < z ∧ z < max p s₃) ↔ (min p s₃ < s₄ ∧ s₄ < max p s₃)) :=
      fun e => g'' ⟨g, g', e⟩
    have v : ¬((min p s₃ < s₂ ∧ s₂ < max p s₃) ↔ (min p s₃ < s₄ ∧ s₄ < max p s₃)) :=
      fun e => hsep ⟨hs₂.1, hs₂.2.1, e⟩
    tauto
  have hB₀ : ∀ z ∈ sideSet p s₃ s₄, f₀ z = f₁ z := fun z hz => (e₀ z <| by
    rintro (rfl | rfl | rfl | rfl)
    exacts [hz.1 rfl, hiff _ hs₂ hz, hz.2.1 rfl, hiff _ hs₅ hz]).symm
  have hA₃ : ∀ z ∈ sideSet p s₃ s₂, f₃ z = f₂ z := fun z hz => (e₂ z <| by
    rintro (rfl | rfl | rfl | rfl)
    exacts [hz.1 rfl, hz.2.1 rfl, hiff _ hz hs₄, hiff _ hz hs₆]).symm
  have hY₀ : IsPage ((sideSet p s₃ s₄).piecewise f₂ f₀) :=
    h₂.piecewise_sideSet h₀ _ _ _ (h₂.mapsTo_sideSet a₂ _)
      fun z hz => hB₀ z hz ▸ h₁.mapsTo_sideSet a₁ _ hz
  have hY₂ : IsPage ((sideSet p s₃ s₂).piecewise f₁ f₃) :=
    h₁.piecewise_sideSet h₃ _ _ _ (h₁.mapsTo_sideSet a₁ _)
      fun z hz => hA₃ z hz ▸ h₂.mapsTo_sideSet a₂ _ hz
  refine ⟨hY₀, hY₀.flip_middle hh (p := p) (s₂ := s₂) (s₃ := s₃) (s₄ := s₄) (s₅ := s₅) (s₆ := s₆)
    ?_ ?_ ?_ hp h₃' h₂' heq ?_ (fun x hx => ?_) (fun x hx => ?_), hY₂⟩
  · rw [piecewise_eq_of_notMem _ _ _ fun g : p ∈ sideSet p s₃ s₄ => g.1 rfl, a₀]
  · rw [piecewise_eq_of_notMem _ _ _ fun g : s₃ ∈ sideSet p s₃ s₄ => g.2.1 rfl, b₀]
  · rw [piecewise_eq_of_mem _ _ _ hs₄, b₂]
  · refine flip_corners_of_sep h₀ h₁ h₂ h₃ a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ hne ?_ hh hp h₃' h₂'
    exact fun e => hsep ⟨hs₂.1, hs₂.2.1, e⟩
  · by_cases hxB : x ∈ sideSet p s₃ s₄
    · exact ⟨f₂, h₂, (piecewise_eq_of_mem _ _ _ hxB).symm, a₂⟩
    · refine ⟨f₁, h₁, ?_, a₁⟩
      rw [piecewise_eq_of_notMem _ _ _ hxB]
      exact e₀ x fun g => hx (by simp only [mem_insert_iff, mem_singleton_iff] at g ⊢; tauto)
  · by_cases hxB : x ∈ sideSet p s₃ s₄
    · refine ⟨f₃, h₃, ?_, a₃⟩
      rw [piecewise_eq_of_mem _ _ _ hxB]
      exact (e₂ x fun g => hx (by
        simp only [mem_insert_iff, mem_singleton_iff] at g ⊢; tauto)).symm
    · have hpA : p ∉ sideSet p s₃ s₂ := fun g => g.1 rfl
      refine ⟨_, hY₂, ?_, by rw [piecewise_eq_of_notMem _ _ _ hpA, a₃]⟩
      have hxA : x ∈ sideSet p s₃ s₂ :=
        hcover x (fun g => hx (by simp [g])) (fun g => hx (by simp [g])) hxB
      rw [piecewise_eq_of_notMem _ _ _ hxB, piecewise_eq_of_mem _ _ _ hxA]
      exact e₀ x fun g => hx (by simp only [mem_insert_iff, mem_singleton_iff] at g ⊢; tauto)

end LowDimensionalTopology.Movie
