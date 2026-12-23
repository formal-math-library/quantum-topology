/-
The outer collar of an arc of a Jordan curve that a closed set crosses in finitely many points.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Rectangle
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Strip
import Canon.Lemmas.Jordan.Ladder

/-!
# The outer collar of an arc crossed by a closed set

Let `α ∪ Γ` be a Jordan curve in the plane, the union of two arcs from `a` to `b`, and let the
closed set `K` meet `α` in finitely many points, crossing `α` at each of them other than `a`, `b`.
Then `α` has a collar inside the Jordan domain which `K` meets only in disjoint arcs (hairs), one
from each of these points to the other side of the collar.

* `Jordan.isCut_notch`: a crosscut between two points of the arc `α` of the Jordan curve `α ∪ Γ`
  cuts the curve into the piece of `α` between the two points and the rest.
-/

open Set Topology Metric

namespace MarkedSurface

section Notch

variable {α Γ A₀ A A₁ N : Set ℂ} {a b p q : ℂ}

/-- A crosscut `N` between two points `p`, `q` of the arc `α` of the Jordan curve `α ∪ Γ`: it cuts
the curve into the piece `A` of `α` between `p` and `q` and the rest, and replacing `A` by `N`
gives an arc from `a` to `b` that meets `Γ` in `a` and `b` only. -/
theorem _root_.Jordan.isCut_notch (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b)
    (hαΓ : α ∩ Γ = {a, b}) (hA₀ : Jordan.IsArc A₀ a p) (hA : Jordan.IsArc A p q)
    (hA₁ : Jordan.IsArc A₁ q b) (hun : A₀ ∪ A ∪ A₁ = α) (h₀ : A₀ ∩ A = {p}) (h₁ : A ∩ A₁ = {q})
    (h₀₁ : Disjoint A₀ A₁) (hN : Jordan.IsArc N p q)
    (hNJ : N ⊆ Jordan.inside (α ∪ Γ) ∪ {p, q}) :
    Jordan.IsCut (α ∪ Γ) A (A₀ ∪ Γ ∪ A₁) N p q ∧ Jordan.IsArc (A₀ ∪ N ∪ A₁) a b ∧
      (A₀ ∪ N ∪ A₁) ∩ Γ = {a, b} := by
  have haA₀ := hA₀.left_mem
  have hpA₀ := hA₀.right_mem
  have hpA := hA.left_mem
  have hqA := hA.right_mem
  have hqA₁ := hA₁.left_mem
  have hbA₁ := hA₁.right_mem
  have haΓ := hΓ.left_mem
  have hbΓ := hΓ.right_mem
  have hpN := hN.left_mem
  have hqN := hN.right_mem
  have hap := hA₀.ne
  have hpq := hA.ne
  have hqb := hA₁.ne
  have hab := hα.ne
  have e₁ := Set.ext_iff.1 hαΓ
  have e₂ := Set.ext_iff.1 hun
  have e₃ := Set.ext_iff.1 h₀
  have e₄ := Set.ext_iff.1 h₁
  have e₅ := Set.disjoint_left.1 h₀₁
  have e₆ : ∀ z ∈ N, z ∈ α ∪ Γ → z = p ∨ z = q := by
    intro z hz hzJ
    rcases hNJ hz with h | h
    · exact absurd hzJ h.1
    · exact h
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff] at e₁ e₂ e₃ e₄ e₆
  have hA₀Γ : A₀ ∩ Γ = {a} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    grind
  have hΓA₁ : (A₀ ∪ Γ) ∩ A₁ = {b} := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_singleton_iff]
    grind
  have hA₀N : A₀ ∩ N = {p} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    grind
  have hNA₁ : (A₀ ∪ N) ∩ A₁ = {q} := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_singleton_iff]
    grind
  refine ⟨⟨hα.isJordanCurve_union hΓ.symm hαΓ, hA, (hA₀.symm.union hΓ hA₀Γ).union hA₁.symm hΓA₁,
    ?_, ?_, hN, hNJ⟩, (hA₀.union hN hA₀N).union hA₁ hNA₁, ?_⟩
  · ext z
    simp only [mem_union]
    grind
  · ext z
    simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
    grind
  · ext z
    simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
    grind

end Notch

section Step

variable {K α Γ Z X A₀ A A₁ N τ₀ α' R₁ : Set ℂ} {a b p q x w : ℂ} {τ₁ : ℂ → Set ℂ} {e₁ : ℂ → ℂ}

/-- The step of the induction for the collar: a cell `Jordan.cell (A ∪ N)` cut off by the notch
`N` at the crossing point `x`, in which `K` is the hair `τ₀` from `x` to the point `w` of the
notch, together with a collar of the notched arc `A₀ ∪ N ∪ A₁` pinched at `w`, is a collar of the
arc `α = A₀ ∪ A ∪ A₁`. -/
theorem exists_collar_of_notch (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b)
    (hαΓ : α ∩ Γ = {a, b}) (hXα : X ⊆ α) (hxX : x ∉ X) (hKα : K ∩ α ⊆ insert x X ∪ Z)
    (hA₀ : Jordan.IsArc A₀ a p) (hA : Jordan.IsArc A p q) (hA₁ : Jordan.IsArc A₁ q b)
    (hun : A₀ ∪ A ∪ A₁ = α) (h₀ : A₀ ∩ A = {p}) (h₁ : A ∩ A₁ = {q}) (h₀₁ : Disjoint A₀ A₁)
    (hxA : x ∈ A) (hxp : x ≠ p) (hxq : x ≠ q) (hN : Jordan.IsArc N p q)
    (hNJ : N ⊆ Jordan.inside (α ∪ Γ) ∪ {p, q})
    (hcell : Disjoint (Jordan.cell (A ∪ N)) (Z ∪ X)) (hwN : w ∈ N) (hτ₀ : Jordan.IsArc τ₀ x w)
    (hτ₀in : τ₀ ⊆ Jordan.inside (A ∪ N) ∪ {x, w}) (hKcell : K ∩ Jordan.cell (A ∪ N) = τ₀)
    (hα' : Jordan.IsArc α' a b) (hZα' : Z ∪ {w} ⊆ α')
    (hα'in : α' ⊆ Jordan.inside (A₀ ∪ N ∪ A₁ ∪ Γ) ∪ (Z ∪ {w}))
    (hR₁ : IsClosed R₁) (hR₁sub : A₀ ∪ N ∪ A₁ ∪ α' ⊆ R₁)
    (hR₁cell : R₁ ⊆ Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ))
    (hconn : IsPreconnected (Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) \ R₁))
    (hΓR : Γ \ {a, b} ⊆ Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) \ R₁)
    (hτ₁ : ∀ y ∈ X, Jordan.IsArc (τ₁ y) y (e₁ y) ∧ e₁ y ∈ α' ∧ e₁ y ∉ A₀ ∪ N ∪ A₁ ∧
      τ₁ y ⊆ K ∩ R₁ ∧ τ₁ y ∩ (A₀ ∪ N ∪ A₁ ∪ α') = {y, e₁ y})
    (hdisj : ∀ y ∈ X, ∀ y' ∈ X, y ≠ y' → Disjoint (τ₁ y) (τ₁ y'))
    (hKR₁ : K ∩ R₁ ⊆ (⋃ y ∈ X, τ₁ y) ∪ (Z ∪ {w})) :
    ∃ (α' R : Set ℂ) (τ : ℂ → Set ℂ) (e : ℂ → ℂ),
      Jordan.IsArc α' a b ∧ Z ⊆ α' ∧ α' ⊆ Jordan.inside (α ∪ Γ) ∪ Z ∧
      IsClosed R ∧ α ∪ α' ⊆ R ∧ R ⊆ Jordan.cell (α ∪ Γ) ∧
      IsPreconnected (Jordan.cell (α ∪ Γ) \ R) ∧ Γ \ {a, b} ⊆ Jordan.cell (α ∪ Γ) \ R ∧
      (∀ y ∈ insert x X, Jordan.IsArc (τ y) y (e y) ∧ e y ∈ α' ∧ e y ∉ α ∧ τ y ⊆ K ∩ R ∧
        τ y ∩ (α ∪ α') = {y, e y}) ∧
      (∀ y ∈ insert x X, ∀ y' ∈ insert x X, y ≠ y' → Disjoint (τ y) (τ y')) ∧
      K ∩ R ⊆ (⋃ y ∈ insert x X, τ y) ∪ Z := by
  obtain ⟨hcut, -, -⟩ := Jordan.isCut_notch hα hΓ hαΓ hA₀ hA hA₁ hun h₀ h₁ h₀₁ hN hNJ
  have hJ₂ : A₀ ∪ Γ ∪ A₁ ∪ N = A₀ ∪ N ∪ A₁ ∪ Γ := by
    ext z
    simp only [mem_union]
    tauto
  -- the two cells
  have F1 : Jordan.cell (A ∪ N) ∪ Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) = Jordan.cell (α ∪ Γ) := by
    rw [← hJ₂]
    exact hcut.cell_union
  have F2 : Jordan.cell (A ∪ N) ∩ Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) = N := by
    rw [← hJ₂]
    exact hcut.cell_inter_cell
  have F3 : Disjoint (Jordan.inside (A ∪ N)) (Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ)) := by
    rw [← hJ₂]
    exact hcut.disjoint_inside_cell
  have F4 : Jordan.inside (A₀ ∪ N ∪ A₁ ∪ Γ) ⊆ Jordan.inside (α ∪ Γ) := by
    rw [← hJ₂]
    exact hcut.inside_right_subset
  have F6 : IsClosed (Jordan.cell (A ∪ N)) := hcut.isJordanCurve_left.isCompact_cell.isClosed
  have hAC : A ⊆ Jordan.cell (A ∪ N) := subset_union_left.trans (Jordan.subset_cell _)
  have hNC : N ⊆ Jordan.cell (A ∪ N) := subset_union_right.trans (Jordan.subset_cell _)
  have hAα : A ⊆ α := hun ▸ subset_union_right.trans subset_union_left
  have hA₀α : A₀ ⊆ α := hun ▸ subset_union_left.trans subset_union_left
  have hA₁α : A₁ ⊆ α := hun ▸ subset_union_right
  have hxα : x ∈ α := hAα hxA
  have hxC : x ∈ Jordan.cell (A ∪ N) := hAC hxA
  have hwC : w ∈ Jordan.cell (A ∪ N) := hNC hwN
  have hτ₀K : τ₀ ⊆ K := hKcell ▸ inter_subset_left
  have hτ₀C : τ₀ ⊆ Jordan.cell (A ∪ N) := hKcell ▸ inter_subset_right
  -- no point of `A` other than `x` lies on `K`
  have hAK : ∀ z ∈ A, z ∈ K → z = x := by
    intro z hzA hzK
    rcases hKα ⟨hzK, hAα hzA⟩ with (rfl | h) | h
    · rfl
    · exact absurd (Or.inr h) (disjoint_left.1 hcell (hAC hzA))
    · exact absurd (Or.inl h) (disjoint_left.1 hcell (hAC hzA))
  have hwp : w ≠ p := fun h => hxp (hAK p hA.left_mem (hτ₀K (h ▸ hτ₀.right_mem))).symm
  have hwq : w ≠ q := fun h => hxq (hAK q hA.right_mem (hτ₀K (h ▸ hτ₀.right_mem))).symm
  have hwJ : w ∈ Jordan.inside (α ∪ Γ) := hcut.arc_diff_subset ⟨hwN, by simp [hwp, hwq]⟩
  have hwα : w ∉ α := fun h => hwJ.1 (Or.inl h)
  have hwα' : w ∈ α' := hZα' (Or.inr rfl)
  have hxN : x ∉ N := by
    intro h
    rcases hNJ h with h' | h'
    · exact h'.1 (Or.inl hxα)
    · rcases h' with h' | h'
      · exact hxp h'
      · exact hxq h'
  have hwX : w ∉ X := fun h => disjoint_left.1 hcell hwC (Or.inr h)
  -- a point of the arc `A` in the second cell is an end point of `A`
  have hAC₁ : ∀ z ∈ A, z ∈ Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) → z ∈ A₀ ∪ N ∪ A₁ := by
    intro z hzA hz
    have hzN : z ∈ N := F2 ▸ (⟨hAC hzA, hz⟩ : z ∈ Jordan.cell (A ∪ N) ∩ _)
    exact Or.inl (Or.inr hzN)
  have hα₁R : A₀ ∪ N ∪ A₁ ⊆ R₁ := subset_union_left.trans hR₁sub
  have hα'R : α' ⊆ R₁ := subset_union_right.trans hR₁sub
  -- the inside of the cell that is cut off misses `α`, `α'` and `R₁`
  have hinR : Disjoint (Jordan.inside (A ∪ N)) R₁ := F3.mono_right hR₁cell
  have hinα : Disjoint (Jordan.inside (A ∪ N)) (α ∪ α') := by
    rw [disjoint_left]
    intro z hz hzα
    rcases hzα with hzα | hzα
    · rw [← hun] at hzα
      rcases hzα with (h | h) | h
      · exact disjoint_left.1 hinR hz (hα₁R (Or.inl (Or.inl h)))
      · exact hz.1 (Or.inl h)
      · exact disjoint_left.1 hinR hz (hα₁R (Or.inr h))
    · exact disjoint_left.1 hinR hz (hα'R hzα)
  have hcompl : Jordan.cell (α ∪ Γ) \ (Jordan.cell (A ∪ N) ∪ R₁) =
      Jordan.cell (A₀ ∪ N ∪ A₁ ∪ Γ) \ R₁ := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      rw [← F1] at hz
      rcases hz with hz | hz
      · exact absurd (Or.inl hz) hz'
      · exact ⟨hz, fun h => hz' (Or.inr h)⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨F1 ▸ Or.inr hz, ?_⟩
      rintro (h | h)
      · exact hz' (hα₁R (Or.inl (Or.inr (F2 ▸ (⟨h, hz⟩ : z ∈ Jordan.cell (A ∪ N) ∩ _)))))
      · exact hz' h
  refine ⟨α', Jordan.cell (A ∪ N) ∪ R₁, Function.update τ₁ x τ₀, Function.update e₁ x w, hα',
    subset_union_left.trans hZα', ?_, F6.union hR₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hα'in hz with h | h | h
    · exact Or.inl (F4 h)
    · exact Or.inr h
    · exact Or.inl (mem_singleton_iff.1 h ▸ hwJ)
  · rintro z (hz | hz)
    · rw [← hun] at hz
      rcases hz with (h | h) | h
      · exact Or.inr (hα₁R (Or.inl (Or.inl h)))
      · exact Or.inl (hAC h)
      · exact Or.inr (hα₁R (Or.inr h))
    · exact Or.inr (hα'R hz)
  · rw [← F1]
    exact union_subset_union_right _ hR₁cell
  · rw [hcompl]
    exact hconn
  · rw [hcompl]
    exact hΓR
  · intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · rw [Function.update_self, Function.update_self]
      refine ⟨hτ₀, hwα', hwα, fun z hz => ⟨hτ₀K hz, Or.inl (hτ₀C hz)⟩, ?_⟩
      ext z
      constructor
      · rintro ⟨hz, hzα⟩
        rcases hτ₀in hz with h | h
        · exact absurd hzα (disjoint_left.1 hinα h)
        · exact h
      · rintro (rfl | rfl)
        · exact ⟨hτ₀.left_mem, Or.inl hxα⟩
        · exact ⟨hτ₀.right_mem, Or.inr hwα'⟩
    · have hyX : y ∈ X := hy.resolve_left hyx
      rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hτ₁ y hyX
      refine ⟨h1, h2, ?_, fun z hz => ⟨(h4 hz).1, Or.inr (h4 hz).2⟩, ?_⟩
      · intro h
        rw [← hun] at h
        rcases h with (h | h) | h
        · exact h3 (Or.inl (Or.inl h))
        · exact h3 (hAC₁ _ h (hR₁cell (hα'R h2)))
        · exact h3 (Or.inr h)
      · ext z
        constructor
        · rintro ⟨hz, hzα⟩
          refine h5 ▸ (⟨hz, ?_⟩ : z ∈ τ₁ y ∩ (A₀ ∪ N ∪ A₁ ∪ α'))
          rcases hzα with hzα | hzα
          · rw [← hun] at hzα
            rcases hzα with (h | h) | h
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (hAC₁ _ h (hR₁cell (h4 hz).2))
            · exact Or.inl (Or.inr h)
          · exact Or.inr hzα
        · intro hz
          have hz' : z ∈ τ₁ y ∩ (A₀ ∪ N ∪ A₁ ∪ α') := h5 ▸ hz
          refine ⟨hz'.1, ?_⟩
          rcases hz with rfl | rfl
          · exact Or.inl (hXα hyX)
          · exact Or.inr h2
  · -- the new hair misses the old ones
    have key : ∀ y ∈ X, Disjoint τ₀ (τ₁ y) := by
      intro y hyX
      obtain ⟨h1, h2, h3, h4, h5⟩ := hτ₁ y hyX
      rw [disjoint_left]
      intro z hz hz'
      have hzN : z ∈ N :=
        F2 ▸ (⟨hτ₀C hz, hR₁cell (h4 hz').2⟩ : z ∈ Jordan.cell (A ∪ N) ∩ _)
      have hzw : z = w := by
        rcases hτ₀in hz with h | h
        · exact absurd (Or.inr hzN) h.1
        · rcases h with h | h
          · exact absurd (h ▸ hzN) hxN
          · exact h
      subst hzw
      have hz'' : z ∈ ({y, e₁ y} : Set ℂ) :=
        h5 ▸ (⟨hz', Or.inr hwα'⟩ : z ∈ τ₁ y ∩ (A₀ ∪ N ∪ A₁ ∪ α'))
      rcases hz'' with rfl | rfl
      · exact hwX hyX
      · exact h3 (Or.inl (Or.inr hwN))
    intro y hy y' hy' hne
    rcases eq_or_ne y x with rfl | hyx
    · have hy'x : y' ≠ y := hne.symm
      rw [Function.update_self, Function.update_of_ne hy'x]
      exact key y' (hy'.resolve_left hy'x)
    · rw [Function.update_of_ne hyx]
      rcases eq_or_ne y' x with rfl | hy'x
      · rw [Function.update_self]
        exact (key y (hy.resolve_left hyx)).symm
      · rw [Function.update_of_ne hy'x]
        exact hdisj y (hy.resolve_left hyx) y' (hy'.resolve_left hy'x) hne
  · rintro z ⟨hzK, hz | hz⟩
    · refine Or.inl (mem_biUnion (mem_insert x X) ?_)
      rw [Function.update_self, ← hKcell]
      exact ⟨hzK, hz⟩
    · rcases hKR₁ ⟨hzK, hz⟩ with h | h | h
      · obtain ⟨y, hyX, hzy⟩ := mem_iUnion₂.1 h
        have hyx : y ≠ x := fun h => hxX (h ▸ hyX)
        refine Or.inl (mem_biUnion (mem_insert_of_mem x hyX) ?_)
        rw [Function.update_of_ne hyx]
        exact hzy
      · exact Or.inr h
      · refine Or.inl (mem_biUnion (mem_insert x X) ?_)
        rw [Function.update_self, mem_singleton_iff.1 h]
        exact hτ₀.right_mem

end Step

/-- **SLIDE-COLLAR-IND.**  Let `α ∪ Γ` be a Jordan curve (two arcs from `a` to `b`), `Z` a closed
subset of `α` containing `a` and `b`, and `X` a finite subset of `α` off `Z`; let the closed set
`K` meet `α` only in `X ∪ Z` and cross `α` at every point of `X`.  Then there are an arc `α'` from
`a` to `b` in the Jordan domain, touching `α` exactly along `Z`, and a closed set `R` (the collar
between `α` and `α'`, pinched along `Z`) that contains `α ∪ α'`, whose complement in the closed
Jordan domain is connected and contains `Γ` without its end points, and which `K` meets only in
`Z` and in pairwise disjoint arcs `τ x` (hairs), one from each point `x` of `X` to a point `e x`
of `α'` off `α`.

Induction on the number of points of `X`: the rectangle at one of them
(`MarkedSurface.exists_rectangle_of_crossesAt`) is cut off by a notch, and the notched arc has
one crossing point less; without crossing points this is `MarkedSurface.exists_strip`. -/
theorem exists_collar_of_crossesAt
    {K α Γ Z X : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b) (hαΓ : α ∩ Γ = {a, b})
    (hZ : IsClosed Z) (hZα : Z ⊆ α) (haZ : a ∈ Z) (hbZ : b ∈ Z)
    (hX : X.Finite) (hXα : X ⊆ α) (hXZ : Disjoint X Z) (hKα : K ∩ α ⊆ X ∪ Z)
    (hcross : ∀ x ∈ X, CrossesAt K α x) :
    ∃ (α' R : Set ℂ) (τ : ℂ → Set ℂ) (e : ℂ → ℂ),
      Jordan.IsArc α' a b ∧ Z ⊆ α' ∧ α' ⊆ Jordan.inside (α ∪ Γ) ∪ Z ∧
      IsClosed R ∧ α ∪ α' ⊆ R ∧ R ⊆ Jordan.cell (α ∪ Γ) ∧
      IsPreconnected (Jordan.cell (α ∪ Γ) \ R) ∧ Γ \ {a, b} ⊆ Jordan.cell (α ∪ Γ) \ R ∧
      (∀ x ∈ X, Jordan.IsArc (τ x) x (e x) ∧ e x ∈ α' ∧ e x ∉ α ∧ τ x ⊆ K ∩ R ∧
        τ x ∩ (α ∪ α') = {x, e x}) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (τ x) (τ y)) ∧
      K ∩ R ⊆ (⋃ x ∈ X, τ x) ∪ Z := by
  induction X, hX using Set.Finite.induction_on generalizing α Z with
  | empty =>
    obtain ⟨α', R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_strip hK hα hΓ hαΓ hZ hZα haZ hbZ (by simpa using hKα)
    exact ⟨α', R, fun _ => ∅, fun _ => 0, h1, h2, h3, h4, h5, h6, h7, h8, by simp, by simp,
      h9.trans subset_union_right⟩
  | @insert x X hxX hX ih =>
    have hxα : x ∈ α := hXα (mem_insert x X)
    have hxZ : x ∉ Z := fun h => disjoint_left.1 hXZ (mem_insert x X) h
    have hxa : x ≠ a := fun h => hxZ (h ▸ haZ)
    have hxb : x ≠ b := fun h => hxZ (h ▸ hbZ)
    have hxΓ : x ∉ Γ := by
      intro h
      have hx : x ∈ ({a, b} : Set ℂ) := hαΓ ▸ (⟨hxα, h⟩ : x ∈ α ∩ Γ)
      rcases hx with h | h
      · exact hxa h
      · exact hxb h
    have hU : IsOpen (Z ∪ Γ ∪ X)ᶜ :=
      ((hZ.union hΓ.isCompact.isClosed).union hX.isClosed).isOpen_compl
    have hxU : x ∈ (Z ∪ Γ ∪ X)ᶜ := by
      rintro ((h | h) | h)
      · exact hxZ h
      · exact hxΓ h
      · exact hxX h
    obtain ⟨A₀, A, A₁, N, τ₀, p, q, w, hA₀, hA, hA₁, hun, h₀, h₁, h₀₁, hxA, hxp, hxq, hN, hNJ,
      hcellU, hwN, hτ₀, hτ₀in, hKcell⟩ :=
      exists_rectangle_of_crossesAt hα hΓ hαΓ hxα hxa hxb (hcross x (mem_insert x X)) hU hxU
    obtain ⟨-, hα₁, hα₁Γ⟩ := Jordan.isCut_notch hα hΓ hαΓ hA₀ hA hA₁ hun h₀ h₁ h₀₁ hN hNJ
    have hAC : A ⊆ Jordan.cell (A ∪ N) := subset_union_left.trans (Jordan.subset_cell _)
    have hNC : N ⊆ Jordan.cell (A ∪ N) := subset_union_right.trans (Jordan.subset_cell _)
    have hcell : Disjoint (Jordan.cell (A ∪ N)) (Z ∪ X) := by
      rw [disjoint_left]
      rintro z hz (h | h)
      · exact hcellU hz (Or.inl (Or.inl h))
      · exact hcellU hz (Or.inr h)
    have hCclosed : IsClosed (Jordan.cell (A ∪ N)) :=
      (hA.isJordanCurve_union hN.symm (by
        ext z
        constructor
        · rintro ⟨hzA, hzN⟩
          rcases hNJ hzN with h | h
          · exact absurd (Or.inl (hun ▸ Or.inl (Or.inr hzA))) h.1
          · exact h
        · rintro (rfl | rfl)
          · exact ⟨hA.left_mem, hN.left_mem⟩
          · exact ⟨hA.right_mem, hN.right_mem⟩)).isCompact_cell.isClosed
    -- a point of `α` off the cell that is cut off lies on the notched arc
    have hαα₁ : ∀ z ∈ α, z ∉ Jordan.cell (A ∪ N) → z ∈ A₀ ∪ N ∪ A₁ := by
      intro z hz hzC
      rw [← hun] at hz
      rcases hz with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact absurd (hAC h) hzC
      · exact Or.inr h
    have hxN : x ∉ N := by
      intro h
      rcases hNJ h with h' | h'
      · exact h'.1 (Or.inl hxα)
      · rcases h' with h' | h'
        · exact hxp h'
        · exact hxq h'
    have hxA₀ : x ∉ A₀ := fun h =>
      hxp (mem_singleton_iff.1 (h₀ ▸ (⟨h, hxA⟩ : x ∈ A₀ ∩ A) : x ∈ ({p} : Set ℂ)))
    have hxA₁ : x ∉ A₁ := fun h =>
      hxq (mem_singleton_iff.1 (h₁ ▸ (⟨hxA, h⟩ : x ∈ A ∩ A₁) : x ∈ ({q} : Set ℂ)))
    have hA₀α : A₀ ⊆ α := hun ▸ subset_union_left.trans subset_union_left
    have hA₁α : A₁ ⊆ α := hun ▸ subset_union_right
    have hKα₁ : K ∩ (A₀ ∪ N ∪ A₁) ⊆ X ∪ (Z ∪ {w}) := by
      rintro z ⟨hzK, (hz | hz) | hz⟩
      · rcases hKα ⟨hzK, hA₀α hz⟩ with (rfl | h) | h
        · exact absurd hz hxA₀
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hzτ : z ∈ τ₀ := hKcell ▸ (⟨hzK, hNC hz⟩ : z ∈ K ∩ Jordan.cell (A ∪ N))
        rcases hτ₀in hzτ with h | h | h
        · exact absurd (Or.inr hz) h.1
        · exact absurd (h ▸ hz) hxN
        · exact Or.inr (Or.inr h)
      · rcases hKα ⟨hzK, hA₁α hz⟩ with (rfl | h) | h
        · exact absurd hz hxA₁
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hcross₁ : ∀ y ∈ X, CrossesAt K (A₀ ∪ N ∪ A₁) y := by
      intro y hy
      refine (hcross y (mem_insert_of_mem x hy)).of_inter_eq hCclosed.isOpen_compl
        (fun h => disjoint_left.1 hcell h (Or.inr hy)) rfl ?_
      ext z
      constructor
      · rintro ⟨hz, hzC⟩
        exact ⟨hαα₁ z hz hzC, hzC⟩
      · rintro ⟨(hz | hz) | hz, hzC⟩
        · exact ⟨hA₀α hz, hzC⟩
        · exact absurd (hNC hz) hzC
        · exact ⟨hA₁α hz, hzC⟩
    obtain ⟨α', R₁, τ₁, e₁, hα', hZα', hα'in, hR₁, hR₁sub, hR₁cell, hconn, hΓR, hτ₁, hdisj,
      hKR₁⟩ := ih hα₁ hα₁Γ (hZ.union isClosed_singleton)
        (union_subset (fun z hz => hαα₁ z (hZα hz) fun h => disjoint_left.1 hcell h (Or.inl hz))
          (singleton_subset_iff.2 (Or.inl (Or.inr hwN))))
        (Or.inl haZ) (Or.inl hbZ)
        (fun z hz => hαα₁ z (hXα (mem_insert_of_mem x hz))
          fun h => disjoint_left.1 hcell h (Or.inr hz))
        (disjoint_union_right.2 ⟨hXZ.mono_left (subset_insert x X),
          disjoint_singleton_right.2 fun h => disjoint_left.1 hcell (hNC hwN) (Or.inr h)⟩)
        hKα₁ hcross₁
    exact exists_collar_of_notch hα hΓ hαΓ (fun z hz => hXα (mem_insert_of_mem x hz)) hxX hKα
      hA₀ hA hA₁ hun h₀ h₁ h₀₁ hxA hxp hxq hN hNJ hcell hwN hτ₀ hτ₀in hKcell hα' hZα' hα'in hR₁
      hR₁sub hR₁cell hconn hΓR hτ₁ hdisj hKR₁

/-- **SLIDE-COLLAR** (outer collar).  Let `α ∪ Γ` be a Jordan curve (two arcs from `a` to `b`), and
let the closed set `K` meet `α` in finitely many points and cross `α` at each of them other than
`a`, `b`.  Then there is an arc `α'` from `a` to `b` inside the Jordan domain such that the
closed Jordan domain of `α ∪ α'` meets `K` only in pairwise disjoint arcs `τ x` (hairs), one from
each point `x` of `K ∩ α` other than `a`, `b` to a point `e x` of `α'`, each crossing that
domain, and possibly in `a`, `b`.

From `MarkedSurface.exists_collar_of_crossesAt` with the pinch set `{a, b}`: then `α'` is a
crosscut, and the complement of the collar in the closed Jordan domain of `α ∪ Γ` is connected,
misses `α ∪ α'` and contains points of `Γ`, so the closed Jordan domain of `α ∪ α'` lies in the
collar. -/
theorem exists_outer_collar
    {K α Γ : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b) (hαΓ : α ∩ Γ = {a, b})
    (hfin : (K ∩ α).Finite)
    (hcross : ∀ x ∈ K ∩ α, x ≠ a → x ≠ b → CrossesAt K α x) :
    ∃ (α' : Set ℂ) (τ : ℂ → Set ℂ) (e : ℂ → ℂ), Jordan.IsArc α' a b ∧
      α' ⊆ Jordan.inside (α ∪ Γ) ∪ {a, b} ∧
      (∀ x ∈ K ∩ α, x ≠ a → x ≠ b → Jordan.IsArc (τ x) x (e x) ∧ e x ∈ α' \ {a, b} ∧
        τ x ⊆ K ∧ τ x ⊆ Jordan.inside (α ∪ α') ∪ {x, e x}) ∧
      (∀ x ∈ K ∩ α, ∀ y ∈ K ∩ α, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
        Disjoint (τ x) (τ y)) ∧
      K ∩ Jordan.cell (α ∪ α') ⊆ (⋃ x ∈ (K ∩ α) \ {a, b}, τ x) ∪ {a, b} := by
  have hmem : ∀ x ∈ K ∩ α, x ≠ a → x ≠ b → x ∈ (K ∩ α) \ {a, b} := fun x hx hxa hxb =>
    ⟨hx, by simp [hxa, hxb]⟩
  obtain ⟨α', R, τ, e, hα', -, hα'in, -, hRsub, hRcell, hconn, hΓR, hτ, hdisj, hKR⟩ :=
    exists_collar_of_crossesAt hK hα hΓ hαΓ (Set.toFinite {a, b}).isClosed
      (pair_subset hα.left_mem hα.right_mem) (mem_insert a {b}) (mem_insert_of_mem a rfl)
      (hfin.subset sdiff_subset) (sdiff_subset.trans inter_subset_right) disjoint_sdiff_left
      (fun z hz => by
        by_cases h : z ∈ ({a, b} : Set ℂ)
        · exact Or.inr h
        · exact Or.inl ⟨hz, h⟩)
      (fun x hx => hcross x hx.1 (fun h => hx.2 (Or.inl h)) fun h => hx.2 (Or.inr h))
  have hcut : Jordan.IsCut (α ∪ Γ) α Γ α' a b :=
    ⟨hα.isJordanCurve_union hΓ.symm hαΓ, hα, hΓ, rfl, hαΓ, hα', hα'in⟩
  have hαα' : α ∩ α' = {a, b} := hcut.left_inter_arc
  -- the complement of the collar lies outside `α ∪ α'`
  have hout : Jordan.cell (α ∪ Γ) \ R ⊆ Jordan.outside (α ∪ α') := by
    obtain ⟨g, hgΓ, hga, hgb⟩ := hΓ.exists_mem_ne
    have hg : g ∈ Γ \ {a, b} := ⟨hgΓ, by simp [hga, hgb]⟩
    have hgα : g ∉ α ∪ α' := fun h => (hΓR hg).2 (hRsub h)
    have hgin : g ∉ Jordan.inside (α ∪ α') := fun h =>
      disjoint_left.1 hcut.disjoint_inside_cell h (Or.inr (Or.inl hgΓ))
    exact Jordan.subset_outside_of_isPreconnected hconn
      (disjoint_left.2 fun z hz hzα => hz.2 (hRsub hzα)) (hΓR hg)
      ((Jordan.mem_inside_or_mem_outside hgα).resolve_left hgin)
  have hcellR : Jordan.cell (α ∪ α') ⊆ R := by
    intro z hz
    by_contra hzR
    exact disjoint_left.1 (Jordan.disjoint_cell_outside _) hz (hout ⟨hcut.cell_left_subset hz, hzR⟩)
  refine ⟨α', τ, e, hα', hα'in, fun x hx hxa hxb => ?_, fun x hx y hy hxa hxb hya hyb hxy =>
    hdisj x (hmem x hx hxa hxb) y (hmem y hy hya hyb) hxy, fun z hz =>
    hKR ⟨hz.1, hcellR hz.2⟩⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hτ x (hmem x hx hxa hxb)
  refine ⟨h1, ⟨h2, fun h => h3 ?_⟩, fun z hz => (h4 hz).1, fun z hz => ?_⟩
  · rcases h with rfl | rfl
    · exact hα.left_mem
    · exact hα.right_mem
  · by_cases hzx : z ∈ ({x, e x} : Set ℂ)
    · exact Or.inr hzx
    · left
      have hdisjτ : Disjoint (τ x \ {x, e x}) (α ∪ α') :=
        disjoint_left.2 fun y hy hyα => hy.2 (h5 ▸ (⟨hy.1, hyα⟩ : y ∈ τ x ∩ (α ∪ α')))
      have hzα : z ∉ α ∪ α' := fun h => disjoint_left.1 hdisjτ ⟨hz, hzx⟩ h
      refine (Jordan.mem_inside_or_mem_outside hzα).resolve_right fun hzout => ?_
      -- otherwise the hair without its end points lies in the other cell, which is closed
      have hsub : τ x \ {x, e x} ⊆ Jordan.cell (Γ ∪ α') := by
        intro y hy
        have hyout : y ∈ Jordan.outside (α ∪ α') :=
          Jordan.subset_outside_of_isPreconnected h1.isPreconnected_diff hdisjτ ⟨hz, hzx⟩ hzout hy
        have hyJ : y ∈ Jordan.cell (α ∪ Γ) := hRcell (h4 hy.1).2
        rw [← hcut.cell_union] at hyJ
        exact hyJ.resolve_left fun h => disjoint_left.1 (Jordan.disjoint_cell_outside _) h hyout
      have hxcl : x ∈ Jordan.cell (Γ ∪ α') :=
        closure_minimal hsub hcut.isJordanCurve_right.isCompact_cell.isClosed
          h1.left_mem_closure_diff
      have hxα' : x ∈ α' := hcut.cell_inter_cell ▸
        (⟨Jordan.subset_cell _ (Or.inl hx.2), hxcl⟩ :
          x ∈ Jordan.cell (α ∪ α') ∩ Jordan.cell (Γ ∪ α'))
      have hxab : x ∈ ({a, b} : Set ℂ) := hαα' ▸ (⟨hx.2, hxα'⟩ : x ∈ α ∩ α')
      rcases hxab with h | h
      · exact hxa h
      · exact hxb h

end MarkedSurface
