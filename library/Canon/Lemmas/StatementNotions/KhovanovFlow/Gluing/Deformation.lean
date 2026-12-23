/-
Deformations of a space that is built from cells.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells
import Canon.Lemmas.Topology.PairHomotopy

/-!
# Deformations of a space that is built from cells

Let a space be built from finitely many cells, and let `A` be a closed subset that contains the base
point.  If every cell can be deformed into its boundary and `A`, with the points of the boundary and
of `A` fixed, then the space can be deformed into `A`.

## Main results

* `StatementNotions.KhovanovFlow.IsCellular.exists_retraction`: the deformation.
-/

open Set Topology
open ContinuousMap (HomotopicOfPairs homotopicOfPairs_comp_left homotopicOfPairs_comp_right
  homotopicOfPairs_of_map)
open scoped unitInterval

namespace StatementNotions.KhovanovFlow.IsCellular

variable {ι : Type*} {K : ι → Type*} [∀ x, TopologicalSpace (K x)] {g : ι → ℕ}
  {B : ∀ x, Set (K x)} {X : Type*} [TopologicalSpace X] {pt : X} {q : ∀ x, K x → X} {A : Set X}

omit [∀ x, TopologicalSpace (K x)] [TopologicalSpace X] in
/-- A larger set of cells gives a larger union with `A`. -/
theorem union_part_subset (A : Set X) (pt : X) (q : ∀ x, K x → X) (S : Set ι) (x : ι) :
    A ∪ part pt q S ⊆ A ∪ part pt q (insert x S) :=
  union_subset_union_right A (part_mono pt q (subset_insert x S))

/-- **The deformation of one cell.**  If one cell can be deformed into its boundary and `A`, then
the union of `A` with this cell and with all cells in a set can be deformed into the union without
this cell. -/
theorem exists_retraction_insert [T2Space X] [∀ x, CompactSpace (K x)] (h : IsCellular g B pt q)
    (hA : IsCompact A) {S : Set ι} (hfin : S.Finite) (hS : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S) {x : ι}
    (hx : x ∉ S) (hxS : ∀ z, g z < g x → z ∈ S) (H : C(I × K x, K x)) (h0 : ∀ a, H (0, a) = a)
    (h1 : ∀ a, H (1, a) ∈ B x ∨ q x (H (1, a)) ∈ A)
    (hH : ∀ t a, (a ∈ B x ∨ q x a ∈ A) → H (t, a) = a) :
    ∃ (r : C(↥(A ∪ part pt q (insert x S)), ↥(A ∪ part pt q S)))
      (D : C(I × ↥(A ∪ part pt q (insert x S)), ↥(A ∪ part pt q (insert x S)))),
      (∀ y, D (0, y) = y) ∧ (∀ y, D (1, y) = inclusion (union_part_subset A pt q S x) (r y)) ∧
        ∀ t (y : ↥(A ∪ part pt q S)), D (t, inclusion (union_part_subset A pt q S x) y) =
          inclusion (union_part_subset A pt q S x) y := by
  set Y := A ∪ part pt q S with hY
  set Y' := A ∪ part pt q (insert x S) with hY'
  let i : C(Y, Y') := ContinuousMap.inclusion (union_part_subset A pt q S x)
  have hYc : CompactSpace Y :=
    isCompact_iff_compactSpace.1 (hA.union (h.isCompact_part hfin))
  have hmem (a : K x) : q x a ∈ Y' := Or.inr (mem_part (mem_insert x S) a)
  let π : C(K x, Y') := ⟨fun a => ⟨q x a, hmem a⟩, (h.continuous x).subtype_mk _⟩
  have hs : ∀ y : Y', y.1 ∈ Y ∨ ∃ a, π a = y := by
    rintro ⟨y, hy | hy⟩
    · exact Or.inl (Or.inl hy)
    · rw [part_insert] at hy
      exact hy.imp Or.inr fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩
  have hπ (a : K x) : q x a ∈ Y ↔ a ∈ B x ∨ q x a ∈ A := by
    rw [hY, mem_union, h.map_mem_part_iff hS hx hxS, or_comm]
  have hinj (a a' : K x) (haa : π a = π a') : a = a' ∨ (q x a ∈ Y ∧ q x a' ∈ Y) := by
    have haa' : q x a = q x a' := congrArg Subtype.val haa
    by_cases ha : q x a ∈ Y
    · exact Or.inr ⟨ha, haa' ▸ ha⟩
    · have ha₁ : a ∉ B x := fun h' => ha ((hπ a).2 (Or.inl h'))
      have ha₂ : a' ∉ B x := fun h' => ha (haa' ▸ (hπ a').2 (Or.inl h'))
      exact Or.inl (eq_of_heq (Sigma.mk.inj (h.sigma_eq x x a ha₁ a' ha₂ haa')).2)
  have hq : IsQuotientMap (Sum.elim i π) := by
    refine IsQuotientMap.of_compact_t2 (i.continuous.sumElim π.continuous) fun y => ?_
    rcases hs y with hy | ⟨a, rfl⟩
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  let G : C((Y ⊕ K x) × I, Y') :=
    ⟨fun z => Sum.elim (fun z : Y × I => i z.1) (fun z : K x × I => π (H (z.2, z.1)))
      (Homeomorph.sumProdDistrib z), by fun_prop⟩
  have hfix (a : K x) (ha : q x a ∈ Y) (t : I) : H (t, a) = a := hH t a ((hπ a).1 ha)
  obtain ⟨D, hD⟩ := exists_lift_prod hq G (by
    rintro (y | a) (y' | a') t hyy
    · exact hyy
    · change i y = π (H (t, a'))
      have hyy' : y.1 = q x a' := congrArg Subtype.val hyy
      rw [hfix a' (hyy' ▸ y.2)]
      exact hyy
    · change π (H (t, a)) = i y'
      have hyy' : q x a = y'.1 := congrArg Subtype.val hyy
      rw [hfix a (hyy' ▸ y'.2)]
      exact hyy
    · change π (H (t, a)) = π (H (t, a'))
      rcases hinj a a' hyy with rfl | ⟨ha, ha'⟩
      · rfl
      · rw [hfix a ha, hfix a' ha']
        exact hyy)
  have hD₁ (t : I) (y : Y) : D (i y, t) = i y := hD (Sum.inl y) t
  have hD₂ (t : I) (a : K x) : D (π a, t) = π (H (t, a)) := hD (Sum.inr a) t
  have hend (y : Y') : (D (y, 1)).1 ∈ Y := by
    rcases hs y with hy | ⟨a, rfl⟩
    · exact (congrArg (fun y : Y' => y.1 ∈ Y) (hD₁ 1 ⟨y, hy⟩)).mpr hy
    · rw [hD₂]
      exact (hπ _).2 (h1 a)
  refine ⟨⟨fun y => ⟨D (y, 1), hend y⟩, by fun_prop⟩, ⟨fun z => D (z.2, z.1), by fun_prop⟩,
    fun y => ?_, fun y => rfl, fun t y => hD₁ t y⟩
  rcases hs y with hy | ⟨a, rfl⟩
  · exact hD₁ 0 ⟨y, hy⟩
  · exact (hD₂ 0 a).trans (congrArg π (h0 a))

/-- **The deformation of a space that is built from cells.**  Let `A` be a closed subset that
contains the base point.  If every cell can be deformed into its boundary and `A`, with the points
of the boundary and of `A` fixed, then the whole space can be deformed into `A`. -/
theorem exists_retraction [Finite ι] [T2Space X] [∀ x, CompactSpace (K x)]
    (h : IsCellular g B pt q) (hA : IsClosed A) (hpt : pt ∈ A) (H : ∀ x, C(I × K x, K x))
    (h0 : ∀ x a, H x (0, a) = a) (h1 : ∀ x a, H x (1, a) ∈ B x ∨ q x (H x (1, a)) ∈ A)
    (hH : ∀ x t a, (a ∈ B x ∨ q x a ∈ A) → H x (t, a) = a) :
    ∃ r : C(X, A), (∀ a : A, r a = a) ∧
      HomotopicOfPairs ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp r) (.id X)
        {pt} {pt} := by
  classical
  have := Fintype.ofFinite ι
  have hX : IsCompact (univ : Set X) := h.part_univ ▸ h.isCompact_part finite_univ
  have hAc : IsCompact A := hX.of_isClosed_subset hA (subset_univ A)
  have key : ∀ (s : Finset ι) (S : Set ι) (_ : S = s) (_ : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S),
      ∃ r : C(↥(A ∪ part pt q S), A), (∀ a : A, r ⟨a, Or.inl a.2⟩ = a) ∧
        HomotopicOfPairs ((ContinuousMap.inclusion subset_union_left).comp r) (.id _)
          {⟨pt, Or.inl hpt⟩} {⟨pt, Or.inl hpt⟩} := by
    intro s
    induction s using Finset.induction_on_max_value g with
    | empty =>
      intro S hSs _
      have hS : ∀ y : ↥(A ∪ part pt q S), y.1 ∈ A := by
        rintro ⟨y, hy | hy⟩
        · exact hy
        · rw [hSs, mem_part_iff] at hy
          obtain rfl | ⟨x, hx, -⟩ := hy
          · exact hpt
          · simp at hx
      exact ⟨⟨fun y => ⟨y, hS y⟩, by fun_prop⟩, fun _ => rfl, .refl _ fun _ h => h⟩
    | insert x s hx hmax ih =>
      intro S hSs hS
      obtain rfl : S = insert x (s : Set ι) := by rw [hSs, Finset.coe_insert]
      have hs1 : ∀ y ∈ (s : Set ι), ∀ z, g z < g y → z ∈ (s : Set ι) := by
        intro y hy z hz
        rcases hS y (Or.inr hy) z hz with rfl | h3
        · exact absurd (hmax y hy) (not_le.2 hz)
        · exact h3
      have hs2 : ∀ z, g z < g x → z ∈ (s : Set ι) := by
        intro z hz
        rcases hS x (Or.inl rfl) z hz with rfl | h3
        · exact absurd hz (lt_irrefl _)
        · exact h3
      obtain ⟨r, hr, hr'⟩ := ih s rfl hs1
      obtain ⟨r₁, D, hD0, hD1, hD⟩ := h.exists_retraction_insert hAc s.finite_toSet hs1 hx hs2 (H x)
        (h0 x) (h1 x) (hH x)
      have hr₁ (y : ↥(A ∪ part pt q s)) :
          r₁ (inclusion (union_part_subset A pt q s x) y) = y :=
        inclusion_injective (union_part_subset A pt q s x) ((hD1 _).symm.trans (hD 1 y))
      have hj := homotopicOfPairs_comp_left
        (ContinuousMap.inclusion (union_part_subset A pt q s x))
        (C := {⟨pt, Or.inl hpt⟩}) (by rintro _ rfl; rfl)
        (homotopicOfPairs_comp_right (A := {⟨pt, Or.inl hpt⟩}) r₁
          (by rintro _ rfl; exact hr₁ ⟨pt, Or.inl hpt⟩) hr')
      refine ⟨r.comp r₁, fun a => ?_, hj.trans (homotopicOfPairs_of_map D hD0 hD1 ?_).symm⟩
      · exact (congrArg r (hr₁ ⟨a, Or.inl a.2⟩)).trans (hr a)
      · rintro t _ rfl
        exact hD t ⟨pt, Or.inl hpt⟩
  obtain ⟨r, hr, hr'⟩ := key Finset.univ univ Finset.coe_univ.symm fun _ _ z _ => mem_univ z
  have hu (y : X) : y ∈ A ∪ part pt q univ := Or.inr (h.part_univ ▸ mem_univ y)
  let e : C(X, ↥(A ∪ part pt q univ)) := ⟨fun y => ⟨y, hu y⟩, by fun_prop⟩
  have he := homotopicOfPairs_comp_right (A := {pt}) e (by rintro _ rfl; rfl) hr'
  exact ⟨r.comp e, hr, homotopicOfPairs_comp_left (C := {pt})
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∪ part pt q univ), X)) (by rintro _ rfl; rfl) he⟩

end StatementNotions.KhovanovFlow.IsCellular
