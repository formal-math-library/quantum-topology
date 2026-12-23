import Canon.Lemmas.RibbonTangleFunctor.FlatStrips
import Canon.Lemmas.RibbonTangleFunctor.ReadAs

/-!
# Vertical bands are read as rebracketings

The letter at an end of a band of a ribbon tangle is read off the place of the end. A tangle of
vertical bands over the slots of a word is read as every rebracketing between two rows with this
word.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.getElem_of_end`: the letter at an end of a band.
* `ComparisonTheorems.RibbonTangleFunctor.isReadAs_struct`: vertical bands.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB RibbonTangle
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

variable {V : Type u} {K : RibbonTangle V}

/-- The letter in the slot `k` of a level is read off a band that ends there. -/
theorem getElem_of_end {b : Fin K.bands} {e top : Bool} {k : ℕ}
    (h : K.toFun (.inl (b, if e then 1 else 0, 0)) = ribbonEnd k (e == top) (level top) 0) :
    ∃ hk : k < (if top then K.target else K.source).length,
      (if top then K.target else K.source)[k] = (K.label (.inl b), e == top) := by
  have h1 := K.slot_spec b e
  rcases hs : K.slot (b, e) with j | j <;> rw [hs] at h1 <;> simp only at h1 <;>
    have h2 := (h1.2 0).symm.trans h <;> have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2 <;>
    have h4 := congrArg Prod.fst h2 <;> cases top <;> simp [ribbonEnd, level] at h3 h4
  all_goals
    subst h4
    refine ⟨j.2, ?_⟩
    cases e <;> exact h1.1

/-- The letters at the ends of a flat strip. -/
theorem getElem_of_flatStrip {b : Fin K.bands} {x y : ℝ → ℝ} {d : Bool}
    (h : ∀ p : I × I, K.toFun (.inl (b, p)) = flatStrip x y d (p.1, p.2)) {top : Bool} {k : ℕ}
    (hx : x (level top) = k) (hy : y (level top) = 0) :
    ∃ hk : k < (if top then K.target else K.source).length,
      (if top then K.target else K.source)[k] = (K.label (.inl b), d) := by
  have h1 : ((d == top) == top) = d := by cases d <;> cases top <;> rfl
  have h2 := getElem_of_end (K := K) (b := b) (e := d == top) (top := top) (k := k) (by
    have h3 : (((if (d == top) = true then 1 else 0 : I) : I) : ℝ) =
        stdCrossHeight d (level top) := by
      cases d <;> cases top <;> simp [stdCrossHeight, level]
    rw [h, flatStrip, h3, stdCrossHeight_stdCrossHeight, hx, hy, h1]
    refine Prod.ext ?_ rfl
    simp only [outward, stdOffset, ribbonEnd, Icc.coe_zero]
    ring)
  rwa [h1] at h2

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : FreeMonoidalCategory (V × Bool)}

/-- **Vertical bands.** A ribbon tangle of vertical bands over the slots of the word of two rows is
read as every rebracketing between the rows. -/
theorem isReadAs_struct (s : X ⟶ Y) {u : ℝ × ℝ → ℝ}
    (hu : IsChart K.source K.target (boundary X) (boundary Y) u) (hK : K.annuli = 0) {n : ℕ}
    (e : Fin n ≃ Fin K.bands) (hn : K.source.length = n) {d : Fin n → Bool}
    (h : ∀ i (p : I × I), K.toFun (.inl (e i, p)) =
      flatStrip (fun _ => i) (fun _ => 0) (d i) (p.1, p.2)) :
    IsReadAs K (.struct s) := by
  obtain ⟨D, W, hD, hDW, hc, hW⟩ := exists_picture_of_flatStrips hu hK e
    (fun _ => contDiff_const) (fun _ => contDiff_const) h
  obtain ⟨D', hD'⟩ := isDrawn_struct s
  refine ⟨D, D', hD, hD', ?_⟩
  have hs := eq_word_of_isLevelChart hu.bottom (hu.strictMono _)
  have ht := eq_word_of_isLevelChart hu.top (hu.strictMono _)
  have hX : (ends X).length = n := by
    rw [← hn, hs.1, word_eq_map_ends, List.length_map]
  have hpX : (places X).length = n := (length_places X).trans hX
  have hpY : (places Y).length = n := (length_places Y).trans (ends_eq_of_hom s ▸ hX)
  have key : ∀ {Z : FreeMonoidalCategory (V × Bool)} {top : Bool} {l : List (V × Bool)},
      l = (if top then K.target else K.source) →
      (∀ (k : ℕ) (hk : k < l.length) (hk' : k < (places Z).length),
        u (edgeEnd k l[k].2, level top) = ((places Z)[k].app (1 / 2, 1 / 2)).2) →
      ∀ (hp : (places Z).length = n) (j : Fin n),
        W.pos j (level top) = ((places Z)[j.1]'(hp ▸ j.2)).app (1 / 2, 1 / 2) ∧
          W.frame j (level top) = (1, 0) := by
    rintro Z top l rfl hl hp j
    have h1 : level top = (projIcc (0 : ℝ) 1 zero_le_one (level top) : ℝ) := by
      cases top <;> simp [level]
    obtain ⟨h2, h3⟩ := hW j (level top) _ h1
    obtain ⟨hk, h4⟩ := getElem_of_flatStrip (h j) (top := top) (k := j) rfl rfl
    have h5 := hl j hk (hp ▸ j.2)
    rw [h4] at h5
    rw [h2, h3]
    exact ⟨Prod.ext (slabDepth_zero.trans
      (app_fst_of_mem_places Z _ (List.getElem_mem _) (1 / 2, 1 / 2)).1.symm) h5, by simp⟩
  refine isDeformableTo_struct s hX hpX hpY (fun j => ?_) (key (top := false) rfl hs.2 hpX)
    (key (top := true) rfl ht.2 hpY) (fun i t => ?_) (fun i j hij t => ?_) hDW hD'
  · obtain ⟨hk, h4⟩ := getElem_of_flatStrip (h j) (top := false) (k := j) rfl rfl
    obtain ⟨h5, h6⟩ := Prod.mk.inj (h4.symm.trans ((List.getElem_of_eq
      (hs.1.trans (word_eq_map_ends X)) hk).trans (List.getElem_map _)))
    rw [(hc j).1, (hc j).2, h5, h6, Bool.not_not]
  · rw [(hW i t _ rfl).2]
    positivity
  · rw [(hW i t _ rfl).1, (hW j t _ rfl).1]
    exact hu.strictMono _ (edgeEnd_lt hij _ _)

end ComparisonTheorems.RibbonTangleFunctor

end
