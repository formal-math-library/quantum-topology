import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Run
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterChord

/-!
# The pieces of a closed curve in the quarters

A piece of a closed curve in position is the stretch between two successive meetings with the
necklace. Pieces of one quarter are equal up to whole turns or disjoint, the two pieces at a
crossing lie in different quarters, and pieces of one quarter do not interleave.

## Main definitions

* `Canon.Necklace.cores`: the union of some circles.
* `Canon.Necklace.IsPiece`: a piece of a curve in a quarter.

## Main results

* `Canon.Necklace.IsPiece.eq_add_int`: a crossing starts one piece of each quarter only.
* `Canon.Necklace.IsPiece.mem_of_mem`: pieces do not interleave.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- The union of the circles in `J`. -/
def cores (J : Set (ZMod n)) : Set F := ⋃ j ∈ J, N.core j

/-- Between the meetings `τ` and `τ'`, in either order, the curve runs through the quarter `q`. -/
structure IsPiece (β : ℝ → F) (q : Bool × Bool) (τ τ' : ℝ) : Prop where
  ne : τ ≠ τ'
  mem_left : β τ ∈ N.graph
  mem_right : β τ' ∈ N.graph
  mapsTo : MapsTo β (uIoo τ τ') (N.quarter q)

variable {N}

/-- A crossing is no point of the union of circles where the curve is at vertices only. -/
theorem IsCrossing.notMem_cores [T2Space F] {β : ℝ → F} {J : Set (ZMod n)}
    (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k) {t : ℝ} {i : ZMod n}
    (h : N.IsCrossing β t i) : β t ∉ N.cores J := fun hm => by
  obtain ⟨k, hk⟩ := hP t hm
  have h1 : β t ∈ N.core k := hk ▸ ⟨1 / 2, rfl⟩
  have h2 : β t ∈ N.core (k + 1) := hk ▸ ⟨0, (N.band_half k).symm⟩
  rw [h.mem_core_iff] at h1 h2
  have := congrArg N.plane (h1.trans h2.symm)
  rw [N.plane_add_one] at this
  exact Bool.eq_not.1 this rfl

namespace IsPiece

variable {β : ℝ → F} {q : Bool × Bool} {τ τ' σ σ' : ℝ}

/-- A piece may be run backwards. -/
theorem symm (h : N.IsPiece β q τ τ') : N.IsPiece β q τ' τ :=
  ⟨h.ne.symm, h.mem_right, h.mem_left, by rw [uIoo_comm]; exact h.mapsTo⟩

/-- Inside a piece the necklace is not met. -/
theorem notMem (h : N.IsPiece β q τ τ') {s : ℝ} (hs : s ∈ uIoo τ τ') : β s ∉ N.graph :=
  N.notMem_graph_of_mem_quarter (h.mapsTo hs)

variable (hper : Periodic β 1)
include hper

/-- Whole turns move pieces to pieces. -/
theorem add_int (h : N.IsPiece β q τ τ') (k : ℤ) : N.IsPiece β q (τ + k) (τ' + k) := by
  have hk : ∀ s, β (s + k) = β s := fun s => by simpa using hper.int_mul k s
  refine ⟨fun e => h.ne (add_right_cancel e), by rw [hk]; exact h.mem_left,
    by rw [hk]; exact h.mem_right, fun s hs => ?_⟩
  have hs' : s - k ∈ uIoo τ τ' := by
    simp only [uIoo, mem_Ioo, min_add_add_right, max_add_add_right] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have := h.mapsTo hs'
  rwa [← hk, sub_add_cancel] at this

/-- Pieces whose interiors meet modulo whole turns have the same ends. -/
theorem eq_or_eq (h : N.IsPiece β q τ τ') {q' : Bool × Bool} (h' : N.IsPiece β q' σ σ')
    {s : ℝ} {k : ℤ} (hs : s ∈ uIoo τ τ') (hs' : s + k ∈ uIoo σ σ') :
    (σ = τ + k ∧ σ' = τ' + k) ∨ (σ = τ' + k ∧ σ' = τ + k) := by
  have hk := h.add_int hper k
  have hsk : s + k ∈ uIoo (τ + k) (τ' + k) := by
    simp only [uIoo, mem_Ioo, min_add_add_right, max_add_add_right] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have key : ∀ {a b c d x : ℝ}, x ∈ Ioo a b → x ∈ Ioo c d → c ∉ Ioo a b → d ∉ Ioo a b →
      a ∉ Ioo c d → b ∉ Ioo c d → a = c ∧ b = d := by
    intro a b c d x hx hx' hc hd ha hb
    simp only [mem_Ioo, not_and, not_lt] at hx hx' hc hd ha hb
    constructor
    · refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · linarith [ha h]
      · linarith [hc h]
    · refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · linarith [hd (by linarith)]
      · linarith [hb (by linarith)]
  have ends : ∀ {q'' : Bool × Bool} {a b : ℝ}, N.IsPiece β q'' a b →
      β (min a b) ∈ N.graph ∧ β (max a b) ∈ N.graph := fun {q'' a b} hp => by
    rcases le_total a b with e | e <;> simp [e, hp.mem_left, hp.mem_right]
  obtain ⟨e₁, e₂⟩ := key hsk hs' (fun hm => hk.notMem hm (ends h').1)
    (fun hm => hk.notMem hm (ends h').2) (fun hm => h'.notMem hm (ends hk).1)
    (fun hm => h'.notMem hm (ends hk).2)
  rcases le_total (τ + k) (τ' + k) with e | e <;> rcases le_total σ σ' with e' | e' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, e, e'] at e₁ e₂
  · exact .inl ⟨e₁.symm, e₂.symm⟩
  · exact .inr ⟨e₂.symm, e₁.symm⟩
  · exact .inr ⟨e₁.symm, e₂.symm⟩
  · exact .inl ⟨e₂.symm, e₁.symm⟩

/-- At a crossing one piece of each quarter starts, up to whole turns. -/
theorem eq_add_int (hinj : ∀ s t, β s = β t → ∃ k : ℤ, t = s + k) (h : N.IsPiece β q τ τ')
    {j : ZMod n} (hc : N.IsCrossing β τ j) (h' : N.IsPiece β q σ σ') (e : β σ = β τ) :
    ∃ k : ℤ, σ = τ + k ∧ σ' = τ' + k := by
  obtain ⟨k, hk⟩ := hinj τ σ e.symm
  refine ⟨k, hk, ?_⟩
  have h₁ := h.add_int hper k
  rw [← hk] at h₁
  have hc' : N.IsCrossing β σ j := hk ▸ hc.add_int hper k
  obtain ⟨hsame, -, b, hl, hr⟩ := hc'.eventually_side
  have key : ∀ {s}, β s ∈ N.quarter q →
      N.side (N.plane j) (β s) = bif N.plane j then q.2 else q.1 := by
    intro s hs
    have := N.eq_of_mem_quarter (N.mem_quarter_side (N.notMem_graph_of_mem_quarter hs)) hs
    cases hb : N.plane j <;> simp [← this]
  have hleft : ∀ {u}, N.IsPiece β q σ u → u < σ → b = bif N.plane j then q.2 else q.1 := by
    intro u hu hlt
    obtain ⟨s, hs, hs'⟩ := (hl.and (Ioo_mem_nhdsLT hlt)).exists
    exact hs.symm.trans (key (hu.mapsTo (by rwa [uIoo_of_gt hlt])))
  have hright : ∀ {u}, N.IsPiece β q σ u → σ < u → (!b) = bif N.plane j then q.2 else q.1 := by
    intro u hu hlt
    obtain ⟨s, hs, hs'⟩ := (hr.and (Ioo_mem_nhdsGT hlt)).exists
    exact hs.symm.trans (key (hu.mapsTo (by rwa [uIoo_of_lt hlt])))
  have a₁ : σ' ∉ uIoo σ (τ' + k) := fun hm => h₁.notMem hm h'.mem_right
  have a₂ : τ' + k ∉ uIoo σ σ' := fun hm => h'.notMem hm h₁.mem_right
  rcases lt_or_gt_of_ne h₁.ne with e₁ | e₁ <;> rcases lt_or_gt_of_ne h'.ne with e₂ | e₂
  · rw [uIoo_of_lt e₁] at a₁
    rw [uIoo_of_lt e₂] at a₂
    exact le_antisymm (not_lt.1 fun h => a₂ ⟨e₁, h⟩) (not_lt.1 fun h => a₁ ⟨e₂, h⟩)
  · exact absurd ((hright h₁ e₁).trans (hleft h' e₂).symm) (by cases b <;> simp)
  · exact absurd ((hright h' e₂).trans (hleft h₁ e₁).symm) (by cases b <;> simp)
  · rw [uIoo_of_gt e₁] at a₁
    rw [uIoo_of_gt e₂] at a₂
    exact le_antisymm (not_lt.1 fun h => a₁ ⟨h, e₂⟩) (not_lt.1 fun h => a₂ ⟨h, e₁⟩)

/-- A piece starting at a crossing, run on the unit interval, is an arc. -/
theorem injOn_lineMap (hinj : ∀ s t, β s = β t → ∃ k : ℤ, t = s + k) (h : N.IsPiece β q τ τ')
    {j : ZMod n} (hc : N.IsCrossing β τ j) :
    InjOn (fun s : ℝ => β (τ + s * (τ' - τ))) (Icc 0 1) := by
  have hle : |τ' - τ| ≤ 1 := by
    have a : τ + 1 ∉ uIoo τ τ' := fun hm => h.notMem hm (by rw [hper]; exact h.mem_left)
    have b : τ - 1 ∉ uIoo τ τ' := fun hm => h.notMem hm (by rw [hper.sub_eq]; exact h.mem_left)
    rw [abs_sub_le_iff]
    rcases lt_or_gt_of_ne h.ne with e | e
    · rw [uIoo_of_lt e] at a
      exact ⟨not_lt.1 fun h => a ⟨by linarith, by linarith⟩, by linarith⟩
    · rw [uIoo_of_gt e] at b
      exact ⟨by linarith, not_lt.1 fun h => b ⟨by linarith, by linarith⟩⟩
  intro s hs s' hs' e
  obtain ⟨k, hk⟩ := hinj _ _ e
  by_contra hne
  have h1 : |(k : ℝ)| = |s' - s| * |τ' - τ| := by
    rw [← abs_mul]; congr 1; linear_combination -hk
  have h2 : |s' - s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
  have h3 : (k : ℝ) ≠ 0 := fun h0 => by
    rw [h0, abs_zero, zero_eq_mul, abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    exact h1.elim (fun e => hne e.symm) fun e => h.ne e.symm
  have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h3)
  have h5 : |s' - s| * |τ' - τ| ≤ |s' - s| := mul_le_of_le_one_right (abs_nonneg _) hle
  have h6 : |τ' - τ| = 1 := le_antisymm hle (by
    linarith [mul_le_of_le_one_left (abs_nonneg (τ' - τ)) h2])
  obtain ⟨m, hm⟩ : ∃ m : ℤ, τ' = τ + m := by
    rcases abs_eq_abs.1 (h6.trans abs_one.symm) with e | e
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
  have hτ : β τ' = β τ := by rw [hm]; simpa using hper.int_mul m τ
  obtain ⟨k', e1, e2⟩ := h.eq_add_int hper hinj hc h.symm hτ
  exact h.ne (by linarith)

/-- **Pieces of one quarter do not interleave.** -/
theorem mem_of_mem [T2Space F] (hβ : Continuous β)
    (hinj : ∀ s t, β s = β t → ∃ k : ℤ, t = s + k) (h : N.IsPiece β q τ τ') {j j' : ZMod n}
    (hc : N.IsCrossing β τ j) (hc' : N.IsCrossing β τ' j') (h' : N.IsPiece β q σ σ')
    {l : ZMod n} (hs : N.IsCrossing β σ l) {A : Set F}
    (hA : A ⊆ N.closedQuarter q \ N.quarter q) (hAc : IsPreconnected A) (h0 : β τ ∈ A)
    (h1 : β τ' ∈ A) (hAc' : IsPreconnected (A \ {β τ, β τ'})) (hσ : β σ ∈ A \ {β τ, β τ'}) :
    β σ' ∈ A \ {β τ, β τ'} := by
  set u : ℝ → F := fun s => β (τ + s * (τ' - τ)) with hu
  set w : ℝ → F := fun s => β (σ + s * (σ' - σ)) with hw
  have hmem : ∀ {a b x : ℝ}, a ≠ b → x ∈ Ioo (0 : ℝ) 1 → a + x * (b - a) ∈ uIoo a b := by
    intro a b x hab hx
    rcases lt_or_gt_of_ne hab with e | e
    · rw [uIoo_of_lt e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIoo_of_gt e]; constructor <;> nlinarith [hx.1, hx.2]
  have hd : Disjoint (w '' Ioo 0 1) (u '' Ioo 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨k, hk⟩ := hinj _ _ e
    rcases h.eq_or_eq hper h' (hmem h.ne hy) (hk ▸ hmem h'.ne hx) with ⟨e₁, -⟩ | ⟨e₁, -⟩
    · exact hσ.2 (.inl (by rw [e₁]; simpa using hper.int_mul k τ))
    · exact hσ.2 (.inr (by rw [e₁, mem_singleton_iff]; simpa using hper.int_mul k τ'))
  have hw1 : β σ' ∈ N.closedQuarter q \ N.quarter q := by
    refine ⟨?_, fun hq => N.notMem_graph_of_mem_quarter hq h'.mem_right⟩
    have hcl : σ' ∈ closure (uIoo σ σ') := by
      rw [show uIoo σ σ' = Ioo (min σ σ') (max σ σ') from rfl,
        closure_Ioo (ne_of_lt (min_lt_max.2 h'.ne))]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    exact (N.isClosed_closedQuarter q).closure_subset_iff.2
      (N.quarter_subset_closedQuarter q) (map_mem_closure hβ hcl h'.mapsTo)
  have hne : β σ' ∉ ({β τ, β τ'} : Set F) := by
    rintro (e | e)
    · obtain ⟨k, -, e'⟩ := h.eq_add_int hper hinj hc h'.symm e
      exact hσ.2 (.inr (by rw [e', mem_singleton_iff]; simpa using hper.int_mul k τ'))
    · obtain ⟨k, -, e'⟩ := h.symm.eq_add_int hper hinj hc' h'.symm e
      exact hσ.2 (.inl (by rw [e']; simpa using hper.int_mul k τ))
  have hu0 : u 0 = β τ := by simp [hu]
  have hu1 : u 1 = β τ' := by simp [hu]
  have hw0 : w 0 = β σ := by simp [hw]
  have hw1' : w 1 = β σ' := by simp [hw]
  have hres := N.mem_of_disjoint_chords (q := q) (u := u) (w := w)
    (hβ.comp (by fun_prop)).continuousOn (h.injOn_lineMap hper hinj hc)
    (fun x hx => h.mapsTo (hmem h.ne hx)) (hβ.comp (by fun_prop)).continuousOn
    (h'.injOn_lineMap hper hinj hs) (fun x hx => h'.mapsTo (hmem h'.ne hx)) hd hA hAc
    (by rwa [hu0]) (by rwa [hu1]) (by rwa [hu0, hu1]) (by rwa [hu0, hu1, hw0])
    (by rwa [hw1']) (by rwa [hu0, hu1, hw1'])
  rwa [hu0, hu1, hw1'] at hres

end IsPiece

end Canon.Necklace

end
