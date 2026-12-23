import Canon.Lemmas.PointedMorita.Stratification
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Collapse maps between stratifications

A collapse map between stratifications of `ℝⁿ` is given by monotone surjections of the extended line
that take hyperplanes to hyperplanes or to infinity: they determine in which interval between
hyperplanes the preimage of such an interval lies.

## Main definitions

* `FactorizationHomology.Stratification.homMk`: the collapse map given by monotone surjections.

## Main results

* `FactorizationHomology.Stratification.hom_ext`: collapse maps are equal if they agree on space.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ} {X Y : Stratification n m} {d : Fin n}

/-- Every interval between neighbouring hyperplanes contains a point. -/
theorem nonempty_region (X : Stratification n m) (d : Fin n)
    (j : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)) : (X.region d j).Nonempty := by
  classical
  obtain ⟨x, h₁, h₂⟩ := Order.exists_between_finsets
    ((Finset.univ.filter fun i => i.castSucc < j).image (X.cut d))
    ((Finset.univ.filter fun i => j ≤ i.castSucc).image (X.cut d)) (by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
      exact X.strictMono_cut d (Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le hi')))
  exact ⟨x, fun i => ⟨fun hi => h₁ _ (Finset.mem_image_of_mem _ (by simpa using hi)),
    fun hi => h₂ _ (Finset.mem_image_of_mem _ (by simpa using hi))⟩⟩

/-- Between points of two different intervals there is a hyperplane. -/
theorem exists_cut_between {x x' : ℝ} {j j' : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)}
    (h : x ∈ X.region d j) (h' : x' ∈ X.region d j') (hj : j < j') :
    ∃ i, x < X.cut d i ∧ X.cut d i < x' :=
  ⟨j.castLT (lt_of_lt_of_le hj (Fin.le_last j')), (h _).2 le_rfl, (h' _).1 hj⟩

theorem eq_of_mem_region {x : ℝ} {j j' : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)}
    (h : x ∈ X.region d j) (h' : x ∈ X.region d j') : j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · obtain ⟨i, h₁, h₂⟩ := exists_cut_between h h' hj
    exact absurd (h₁.trans h₂) (lt_irrefl _)
  · exact hj
  · obtain ⟨i, h₁, h₂⟩ := exists_cut_between h' h hj
    exact absurd (h₁.trans h₂) (lt_irrefl _)

theorem mem_region_of_le {x y z : ℝ} {j : Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1)}
    (hx : x ∈ X.region d j) (hz : z ∈ X.region d j) (h : x ≤ y) (h' : y ≤ z) : y ∈ X.region d j :=
  fun i => ⟨fun hi => ((hx i).1 hi).trans_le h, fun hi => h'.trans_lt ((hz i).2 hi)⟩

/-- A monotone surjection of the extended line that takes hyperplanes to hyperplanes or to infinity
comes with a monotone map between the intervals in the other direction. -/
theorem exists_regionMap {c : EReal →o EReal} (hc : Function.Surjective c)
    (h : ∀ x y : ℝ, c x = y → x ∈ Set.range (X.cut d) → y ∈ Set.range (Y.cut d)) :
    ∃ α : Fin ((Y.index (Fin.castAdd m d.castSucc)).len + 1) →o
        Fin ((X.index (Fin.castAdd m d.castSucc)).len + 1),
      ∀ (x y : ℝ) j, c x = y → y ∈ Y.region d j → x ∈ X.region d (α j) := by
  have hr {x y : ℝ} {j} (hxy : c x = y) (hy : y ∈ Y.region d j) : x ∉ Set.range (X.cut d) :=
    fun hx => by
      obtain ⟨i, rfl⟩ := h x y hxy hx
      exact Y.cut_notMem_region d i j hy
  have hb {x x' y y' : ℝ} {j} (hxy : c x = y) (hxy' : c x' = y') (hy : y ∈ Y.region d j)
      (hy' : y' ∈ Y.region d j) {k k'} (hk : x ∈ X.region d k) (hk' : x' ∈ X.region d k') :
      ¬ k < k' := fun hlt => by
    obtain ⟨i, h₁, h₂⟩ := exists_cut_between hk hk' hlt
    have h₁' := c.monotone (EReal.coe_le_coe_iff.2 h₁.le)
    have h₂' := c.monotone (EReal.coe_le_coe_iff.2 h₂.le)
    rw [hxy] at h₁'
    rw [hxy'] at h₂'
    have e := EReal.coe_toReal (h₂'.trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le h₁').ne'
    rw [← e] at h₁' h₂'
    exact hr e.symm (mem_region_of_le hy hy' (EReal.coe_le_coe_iff.1 h₁')
      (EReal.coe_le_coe_iff.1 h₂')) ⟨i, rfl⟩
  choose y hy using Y.nonempty_region d
  choose x' hx' using fun j => hc (y j : EReal)
  choose x hx using fun j => exists_real hc (hx' j)
  have hxy j : c (x j) = y j := hx j ▸ hx' j
  choose α hα using fun j => X.exists_mem_region d (hr (hxy j) (hy j))
  refine ⟨⟨α, fun j j' hj => ?_⟩, fun u v j huv hv => ?_⟩
  · by_contra hlt
    obtain ⟨i, h₁, h₂⟩ := exists_cut_between (hα j') (hα j) (not_le.1 hlt)
    have h₃ := c.monotone (EReal.coe_le_coe_iff.2 (h₁.trans h₂).le)
    rw [hxy, hxy, EReal.coe_le_coe_iff] at h₃
    rcases hj.lt_or_eq with hj | rfl
    · obtain ⟨i, h₄, h₅⟩ := exists_cut_between (hy j) (hy j') hj
      exact (h₄.trans h₅).not_ge h₃
    · exact hlt le_rfl
  · obtain ⟨k, hk⟩ := X.exists_mem_region d (hr huv hv)
    obtain rfl : k = α j := le_antisymm (not_lt.1 (hb (hxy j) huv (hy j) hv (hα j) hk))
      (not_lt.1 (hb huv (hxy j) hv (hy j) hk (hα j)))
    exact hk

/-- Collapse maps are equal if they agree on space and in the entries of the multi-index that do not
belong to directions of space. -/
theorem hom_ext {f g : X ⟶ Y} (h : f.collapse = g.collapse)
    (h' : ∀ i : Fin (n + 1 + m), n ≤ i.1 → f.index i = g.index i) : f = g := by
  have key : f.index = g.index := funext fun i => by
    by_cases hi : i.1 < n
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
      obtain ⟨y, hy⟩ := Y.nonempty_region ⟨i.1, hi⟩ j
      obtain ⟨x', hx'⟩ := f.surjective ⟨i.1, hi⟩ y
      obtain ⟨x, rfl⟩ := exists_real (f.surjective ⟨i.1, hi⟩) hx'
      exact eq_of_mem_region (f.mem_region ⟨i.1, hi⟩ x y j hx' hy)
        (g.mem_region ⟨i.1, hi⟩ x y j (h ▸ hx') hy)
    · exact h' i (not_lt.1 hi)
  obtain ⟨a, c, _, _⟩ := f
  obtain ⟨a', c', _, _⟩ := g
  obtain rfl : a = a' := key
  obtain rfl : c = c' := h
  rfl

/-- The collapse map given by monotone surjections of the extended line that take hyperplanes to
hyperplanes or to infinity, and by maps in the entries of the multi-index that do not belong to
directions of space. -/
def homMk (c : Fin n → EReal →o EReal) (hc : ∀ d, Function.Surjective (c d))
    (h : ∀ d (x y : ℝ), c d x = y → x ∈ Set.range (X.cut d) → y ∈ Set.range (Y.cut d))
    (β : ∀ i : Fin (n + 1 + m), n ≤ i.1 → (Y.index i ⟶ X.index i)) : X ⟶ Y where
  index i := if hi : i.1 < n then
      SimplexCategory.Hom.mk (exists_regionMap (hc ⟨i.1, hi⟩) (h ⟨i.1, hi⟩)).choose
    else β i (not_lt.1 hi)
  collapse := c
  surjective := hc
  mem_region d x y j hxy hy := by
    rw [dif_pos (show (Fin.castAdd m d.castSucc).1 < n from d.2)]
    exact (exists_regionMap (hc d) (h d)).choose_spec x y j hxy hy

theorem homMk_index {c : Fin n → EReal →o EReal} {hc : ∀ d, Function.Surjective (c d)}
    {h : ∀ d (x y : ℝ), c d x = y → x ∈ Set.range (X.cut d) → y ∈ Set.range (Y.cut d)}
    {β : ∀ i : Fin (n + 1 + m), n ≤ i.1 → (Y.index i ⟶ X.index i)} {i : Fin (n + 1 + m)}
    (hi : n ≤ i.1) : (homMk c hc h β).index i = β i hi :=
  dif_neg (not_lt.2 hi)

end Stratification

end FactorizationHomology
