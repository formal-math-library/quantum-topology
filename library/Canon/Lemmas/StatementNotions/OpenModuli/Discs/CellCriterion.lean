/-
A criterion for cells.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ProductCells

/-!
# A criterion for cells

Let the links of a poset be spheres. A chain all of whose simplices begin with `b` is a cell over
`b` if its boundary has a cell over a minimal greater element.

## Main results

* `StatementNotions.OpenModuli.HasSphericalLinks.mem_linkCycles_of_listTail`: a cycle that is a top
  cycle near one vertex.
* `StatementNotions.OpenModuli.IsCell.of_boundary`: the criterion.
-/

open CategoryTheory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet Finsupp

/-- A homogeneous cycle above `b` is a top cycle if its part over a minimal greater element is a top
cycle that is not zero. -/
theorem HasSphericalLinks.mem_linkCycles_of_listTail {P : Type*} [PartialOrder P] {K : Type*}
    [CommRing K] {dim : P → ℕ} (h : HasSphericalLinks K dim) {b a : P}
    (ha : ∀ x, b < x → ¬ x < a) {m : ℕ} {y : List P →₀ K} (hy : y ∈ chainsOn K (Set.Ioi b))
    (hm : y ∈ supported K K {σ | σ.length = m}) (h0 : listBoundary K y = 0)
    (hya : listTail K a y ∈ linkCycles K dim a) (hne : listTail K a y ≠ 0) :
    y ∈ linkCycles K dim b := by
  obtain rfl | hmb := eq_or_ne m (dim b)
  · exact mem_linkCycles.2 ⟨hy, hm, h0⟩
  refine absurd ?_ hne
  obtain ⟨σ, hσ⟩ := support_nonempty_iff.2 hne
  have hma : dim a < m := by
    have h₁ : σ.length = dim a := (mem_supported K _).1 (mem_linkCycles.1 hya).2.1 hσ
    have h₂ : (a :: σ).length = m := (mem_supported K _).1 hm (mem_support_iff.2
      (mem_support_iff.1 hσ :))
    rw [List.length_cons] at h₂
    omega
  obtain ⟨w, hw, h₁⟩ := h.exists_sub_mem_linkCycles hy h0
  have hf (p : List P → Prop) [DecidablePred p] : ∀ σ ∈ (w.filter p).support, σ ∈ w.support ∧ p σ :=
    fun σ hσ => Finset.mem_filter.1 (support_filter p w ▸ hσ)
  set v := w.filter fun σ => σ.length = m + 1 with hv
  have hvb : v ∈ chainsOn K (Set.Ioi b) := (mem_supported K _).2 fun σ hσ =>
    (mem_supported K w).1 hw (hf _ σ hσ).1
  have hvm : v ∈ supported K K {σ | σ.length = m + 1} := (mem_supported K _).2 fun σ hσ =>
    (hf _ σ hσ).2
  have h₂ : y = listBoundary K v := by
    have h₃ := listBoundary_mem_supported (p := fun k => ¬ k = m + 1) (q := fun k => k ≠ m)
      (fun k h h' => h (by rw [h'])) ((mem_supported K _).2 fun σ hσ =>
        (hf (fun σ => ¬ σ.length = m + 1) σ hσ).2)
    have h₄ : y - listBoundary K w ∈ supported K K {σ : List P | σ.length ≠ m} :=
      supported_mono (s := {σ : List P | σ.length = dim b}) (t := {σ | σ.length ≠ m})
        (fun σ hσ h => hmb (h.symm.trans hσ)) (mem_linkCycles.1 h₁).2.1
    have h₅ : y - listBoundary K v = y - listBoundary K w +
        listBoundary K (w.filter fun σ => ¬ σ.length = m + 1) := by
      have e := congrArg (listBoundary K) (filter_add_filter_not w fun σ => σ.length = m + 1)
      rw [map_add] at e
      rw [← e]
      abel
    refine sub_eq_zero.1 (Submodule.disjoint_def.1 (disjoint_supported_supported (R := K) (M := K)
      (s := {σ : List P | σ.length = m}) (t := {σ | σ.length ≠ m})
        (Set.disjoint_left.2 fun σ h h' => h' h)) _ (sub_mem hm (listBoundary_mem_supported
          (p := fun k => k = m + 1) (q := fun k => k = m) (fun k => Nat.succ.inj) hvm))
            (h₅ ▸ add_mem h₄ h₃))
  have h₆ : listTail K a v = 0 := h.eq_zero_of_length hma
    (chainsOn_mono (listTail_mem_chainsOn ha hvb).1 fun x hx => hx.2)
      ((mem_supported K _).2 fun σ hσ => Nat.succ_injective ((mem_supported K _).1 hvm
        (mem_support_iff.2 (mem_support_iff.1 hσ :) : a :: σ ∈ v.support)))
  rw [h₂, listTail_listBoundary ha hvb, h₆, map_zero, neg_zero]

variable {P : Type u} [PartialOrder P] {K : Type u} [Field K] {dim : P → ℕ}

/-- **A criterion for cells.** A homogeneous chain whose simplices begin with `b` is a cell over `b`
if its boundary has none of these simplices and has a cell over a minimal greater element. -/
theorem IsCell.of_boundary (h : HasSphericalLinks K dim) {b a : P} (ha : ∀ x, b < x → ¬ x < a)
    {m : ℕ} {x : (ofSSet (nerve P)).Chains K 0} (hx : x ∈ (ofSSet (nerve P)).ofDegree K 0 m)
    (hb : startPart K b x = x) (h0 : startPart K b (boundary K 0 _ x) = 0)
    (hu : IsCell dim a (startPart K a (boundary K 0 _ x))) : IsCell dim b x := by
  have hne : x ≠ 0 := fun h' => hu.1 (by rw [h', map_zero, map_zero])
  have hxy := (congrArg (toLists K) hb).symm.trans (toLists_startPart b x)
  set y := listTail K b (toLists K x) with hy
  have hyb : y ∈ chainsOn K (Set.Ioi b) := (mem_supported K _).2 fun σ hσ => by
    have h₁ := List.pairwise_cons.1 ((mem_supported K _).1 (toLists_mem K x)
      (mem_support_iff.2 (mem_support_iff.1 hσ :) : b :: σ ∈ (toLists K x).support)).1
    exact ⟨h₁.2, h₁.1⟩
  have h₁ : toLists K (boundary K 0 _ x) + single [] _ = y - listCone K b (listBoundary K y) :=
    (listBoundary_toLists K x).symm.trans ((congrArg _ hxy).trans (listBoundary_listCone b y))
  have h₂ := congrArg (toLists K) h0
  rw [toLists_startPart, map_zero] at h₂
  have h₃ := congrArg (listTail K b) h₁
  rw [map_add, listTail_single_nil, add_zero, map_sub, listTail_listCone,
    listTail_eq_zero hyb (lt_irrefl b), zero_sub, ← listTail_listCone b (listTail K b _), h₂,
    map_zero, zero_eq_neg] at h₃
  rw [h₃, map_zero, sub_zero] at h₁
  obtain ⟨hu, z, hz, hz'⟩ := hu
  have h₄ : listTail K a y = z := by
    rw [← h₁, map_add, listTail_single_nil, add_zero, ← listTail_listCone a (listTail K a _),
      ← toLists_startPart, hz', listTail_listCone]
  have hm : y ∈ supported K K {σ | σ.length = m} := (mem_supported K _).2 fun σ hσ =>
    Nat.succ_injective ((mem_supported K _).1 (toLists_mem_supported hx)
      (mem_support_iff.2 (mem_support_iff.1 hσ :) : b :: σ ∈ (toLists K x).support))
  exact ⟨hne, y, h.mem_linkCycles_of_listTail ha hyb hm h₃ (h₄ ▸ hz) fun h' => hu
    (toLists_injective K (by rw [hz', ← h₄, h', map_zero, map_zero])), hxy⟩

end StatementNotions.OpenModuli

end
