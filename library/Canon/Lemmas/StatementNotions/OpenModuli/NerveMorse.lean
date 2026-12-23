/-
A poset with a gradient field whose punctured stars are acyclic is acyclic.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Logic.Hydra
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel

/-!
# Gradient fields on posets

The augmented complex of chains of a set `X` in a poset has the finite strictly increasing lists of
elements of `X` as a basis, the empty list being the simplex of dimension `-1`. If `X` is a maximal
element together with pairs `b < c`, and the elements above `b` other than `c` lie in earlier pairs
and form an acyclic set, then `X` is acyclic: the last pair can be pushed off every cycle.

## Main definitions

* `StatementNotions.OpenModuli.listBoundary`: the boundary of a combination of lists.
* `StatementNotions.OpenModuli.IsAcyclicSet`: every cycle of chains in the set is a boundary.

## Main results

* `StatementNotions.OpenModuli.isAcyclicSet_of_pairs`.
-/

namespace StatementNotions.OpenModuli

open Finsupp

variable {P : Type*} (K : Type*) [CommRing K]

/-- The combinations of lists with one more element in front. -/
noncomputable def listCone (x : P) : (List P →₀ K) →ₗ[K] List P →₀ K :=
  lmapDomain K K (List.cons x)

variable {K} in
theorem listCone_single (x : P) (σ : List P) (k : K) :
    listCone K x (single σ k) = single (x :: σ) k :=
  mapDomain_single

/-- The alternating sum of the lists with one element left out. -/
noncomputable def faces : List P → List P →₀ K
  | [] => 0
  | x :: σ => single σ 1 - listCone K x (faces σ)

/-- The boundary of a combination of lists. -/
noncomputable def listBoundary : (List P →₀ K) →ₗ[K] List P →₀ K := linearCombination K (faces K)

variable {K}

theorem listBoundary_single (σ : List P) : listBoundary K (single σ 1) = faces K σ := by
  simp [listBoundary]

/-- The boundary of a cone. -/
theorem listBoundary_listCone (x : P) (z : List P →₀ K) :
    listBoundary K (listCone K x z) = z - listCone K x (listBoundary K z) := by
  refine LinearMap.congr_fun (f := listBoundary K ∘ₗ listCone K x)
    (g := LinearMap.id - listCone K x ∘ₗ listBoundary K) (lhom_ext' fun σ => LinearMap.ext_ring ?_) z
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [listCone_single, listBoundary_single, listBoundary_single, faces]

theorem listBoundary_listBoundary (z : List P →₀ K) : listBoundary K (listBoundary K z) = 0 := by
  refine LinearMap.congr_fun (f := listBoundary K ∘ₗ listBoundary K) (g := 0)
    (lhom_ext' fun σ => LinearMap.ext_ring ?_) z
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
  rw [listBoundary_single]
  induction σ with
  | nil => exact map_zero _
  | cons x σ ih =>
    rw [faces, map_sub, listBoundary_listCone, ih, listBoundary_single, map_zero, sub_zero, sub_self]

variable (K) in
/-- The chains of a set of elements of a poset: the combinations of increasing lists in it. -/
def chainsOn [Preorder P] (X : Set P) : Submodule K (List P →₀ K) :=
  supported K K {σ | σ.Pairwise (· < ·) ∧ ∀ x ∈ σ, x ∈ X}

variable (K) in
/-- Every cycle of chains in the set, in the augmented complex, is a boundary. -/
def IsAcyclicSet [Preorder P] (X : Set P) : Prop :=
  ∀ z ∈ chainsOn K X, listBoundary K z = 0 → ∃ w ∈ chainsOn K X, listBoundary K w = z

section Chains

variable [Preorder P] {X Y : Set P} {x b : P} {z : List P →₀ K}

theorem chainsOn_mono (hz : z ∈ chainsOn K X) (h : ∀ x ∈ X, x ∈ Y) : z ∈ chainsOn K Y :=
  (mem_supported K z).2 fun _ hσ =>
    let hσ' := (mem_supported K z).1 hz hσ
    ⟨hσ'.1, fun x hx => h x (hσ'.2 x hx)⟩

theorem single_mem_chainsOn {σ : List P} (h : σ.Pairwise (· < ·)) (h' : ∀ x ∈ σ, x ∈ X) (k : K) :
    single σ k ∈ chainsOn K X :=
  single_mem_supported K k ⟨h, h'⟩

theorem listCone_mem_chainsOn (h : z ∈ chainsOn K Y) (hx : x ∈ X) (hY : ∀ y ∈ Y, y ∈ X ∧ x < y) :
    listCone K x z ∈ chainsOn K X := by
  rw [chainsOn, supported_eq_span_single] at h
  refine (Submodule.span_le (p := (chainsOn K X).comap (listCone K x))).2 ?_ h
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, listCone_single]
  exact single_mem_chainsOn (List.pairwise_cons.2 ⟨fun y hy => (hY y (hσ.2 y hy)).2, hσ.1⟩)
    (List.forall_mem_cons.2 ⟨hx, fun y hy => (hY y (hσ.2 y hy)).1⟩) 1

/-- The boundary of a chain is a chain. -/
theorem listBoundary_mem_chainsOn (h : z ∈ chainsOn K X) : listBoundary K z ∈ chainsOn K X := by
  rw [chainsOn, supported_eq_span_single] at h
  refine (Submodule.span_le (p := (chainsOn K X).comap (listBoundary K))).2 ?_ h
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, listBoundary_single]
  clear h
  have key : ∀ σ : List P, σ.Pairwise (· < ·) → faces K σ ∈ chainsOn K {x | x ∈ σ} := by
    intro σ
    induction σ with
    | nil => exact fun _ => zero_mem _
    | cons x σ ih =>
      intro hσ
      rw [List.pairwise_cons] at hσ
      exact sub_mem (single_mem_chainsOn hσ.2 (fun _ => List.mem_cons_of_mem x) 1)
        (listCone_mem_chainsOn (ih hσ.2) List.mem_cons_self fun y hy =>
          ⟨List.mem_cons_of_mem x hy, hσ.1 y hy⟩)
  exact chainsOn_mono (key σ hσ.1) hσ.2

/-- A chain of a set with the minimal element `b` is the sum of a cone at `b` and a chain without
`b`. -/
theorem exists_eq_listCone_add (hb : ∀ x ∈ X, ¬ x < b) (hz : z ∈ chainsOn K X) :
    ∃ u ∈ chainsOn K {x ∈ X | b < x}, ∃ v ∈ chainsOn K (X \ {b}), z = listCone K b u + v := by
  rw [chainsOn, supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨u', hu', v', hv', rfl⟩ := h'
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by rw [map_add]; abel⟩
  | smul k _ _ h =>
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    exact ⟨k • u, Submodule.smul_mem _ _ hu, k • v, Submodule.smul_mem _ _ hv, by
      rw [map_smul, smul_add]⟩
  | mem _ h =>
    obtain ⟨σ, ⟨hσ, hσ'⟩, rfl⟩ := h
    by_cases hbσ : b ∈ σ
    · match σ with
      | x :: σ =>
        rw [List.pairwise_cons] at hσ
        rcases List.mem_cons.1 hbσ with rfl | hbσ
        · refine ⟨single σ 1, single_mem_chainsOn hσ.2 (fun y hy => ?_) 1, 0, zero_mem _, ?_⟩
          · exact ⟨hσ' y (List.mem_cons_of_mem _ hy), hσ.1 y hy⟩
          · rw [listCone_single, add_zero]
        · exact (hb x (hσ' x List.mem_cons_self) (hσ.1 b hbσ)).elim
    · refine ⟨0, zero_mem _, single σ 1, single_mem_chainsOn hσ (fun y hy => ?_) 1, by simp⟩
      exact ⟨hσ' y hy, fun hyb => hbσ (hyb ▸ hy)⟩

/-- The cone at `b` of a combination and a chain without `b` determine each other's sum. -/
theorem eq_zero_of_listCone_add_eq_zero (hb : b ∉ X) {u v : List P →₀ K} (hv : v ∈ chainsOn K X)
    (h : listCone K b u + v = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    ext σ
    have hσ := DFunLike.congr_fun h (b :: σ)
    have hv' : v (b :: σ) = 0 := by
      by_contra hne
      exact hb (((mem_supported K v).1 hv (mem_support_iff.2 hne)).2 b List.mem_cons_self)
    rwa [add_apply, hv', add_zero, listCone, lmapDomain_apply,
      mapDomain_apply List.cons_injective] at hσ
  rw [hu, map_zero, zero_add] at h
  exact ⟨hu, h⟩

/-- A pair `b < c` can be pushed off a cycle if the elements above `b` other than `c` are acyclic. -/
theorem exists_eq_listBoundary_add {L : Set P} {c : P} (hbc : b < c) (hb : ∀ x ∈ X, ¬ x < b)
    (hc : ∀ x ∈ X, x < c → x = b) (hL : ∀ x ∈ X, b < x → x ≠ c → x ∈ L) (hbL : ∀ x ∈ L, b < x)
    (hac : IsAcyclicSet K L) (hz : z ∈ chainsOn K X) (hz' : listBoundary K z = 0) :
    ∃ w ∈ chainsOn K (X ∪ {b, c} ∪ L), ∃ y ∈ chainsOn K ((X \ {b, c}) ∪ L),
      z = listBoundary K w + y := by
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_eq_listCone_add hb hz
  obtain ⟨u₁, -, u₀, hu₀, rfl⟩ :=
    exists_eq_listCone_add (b := c) (fun x hx hxc => hx.2.ne' (hc x hx.1 hxc)) hu
  obtain ⟨v₁, hv₁, v₀, hv₀, rfl⟩ :=
    exists_eq_listCone_add (b := c) (fun x hx hxc => hx.2 (hc x hx.1 hxc)) hv
  have hXb : {x ∈ X | b < x} ⊆ X \ {b} := fun x hx => ⟨hx.1, hx.2.ne'⟩
  have e := hz'
  rw [map_add, listBoundary_listCone, sub_add_eq_add_sub, sub_eq_neg_add, ← map_neg] at e
  have e₁ := (eq_zero_of_listCone_add_eq_zero (X := X \ {b}) (fun h => h.2 rfl)
    (add_mem (chainsOn_mono hu hXb) (listBoundary_mem_chainsOn hv)) e).2
  have e₂ : listCone K c (u₁ - listBoundary K v₁) + (u₀ + v₁ + listBoundary K v₀) = 0 := by
    rw [← e₁, map_add, map_sub, listBoundary_listCone]
    abel
  replace hu₀ : u₀ ∈ chainsOn K {x ∈ X | b < x ∧ x ≠ c} :=
    chainsOn_mono hu₀ fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  replace hv₁ : v₁ ∈ chainsOn K {x ∈ X | c < x} :=
    chainsOn_mono hv₁ fun x hx => ⟨hx.1.1, hx.2⟩
  replace hv₀ : v₀ ∈ chainsOn K (X \ {b, c}) :=
    chainsOn_mono hv₀ fun x hx => ⟨hx.1.1, fun h => h.elim hx.1.2 hx.2⟩
  have hs : ∀ {A : Set P} {v : List P →₀ K}, v ∈ chainsOn K A → (∀ x ∈ A, x ∈ X ∧ x ≠ c) →
      v ∈ chainsOn K (X \ {c}) := fun hv hA => chainsOn_mono hv hA
  obtain ⟨e₃, e₄⟩ := eq_zero_of_listCone_add_eq_zero (X := X \ {c}) (fun h => h.2 rfl)
    (add_mem (add_mem (hs hu₀ fun x hx => ⟨hx.1, hx.2.2⟩) (hs hv₁ fun x hx => ⟨hx.1, hx.2.ne'⟩))
      (listBoundary_mem_chainsOn (hs hv₀ fun x hx => ⟨hx.1, fun h => hx.2 (Or.inr h)⟩))) e₂
  obtain ⟨y, hy, hy'⟩ := hac (u₀ + v₁)
    (add_mem (chainsOn_mono hu₀ fun x hx => hL x hx.1 hx.2.1 hx.2.2)
      (chainsOn_mono hv₁ fun x hx => hL x hx.1 (hbc.trans hx.2) hx.2.ne'))
    (by rw [eq_neg_of_add_eq_zero_left e₄, map_neg, listBoundary_listBoundary, neg_zero])
  have hcv : listCone K c v₁ ∈ chainsOn K {x ∈ X ∪ {c} | b < x} :=
    listCone_mem_chainsOn hv₁ ⟨Or.inr rfl, hbc⟩ fun x hx =>
      ⟨⟨Or.inl hx.1, hbc.trans hx.2⟩, hx.2⟩
  refine ⟨listCone K b (listCone K c v₁) - listCone K b y, sub_mem
    (listCone_mem_chainsOn hcv (Or.inl (Or.inr (Or.inl rfl))) fun x hx =>
      ⟨Or.inl (hx.1.imp id Or.inr), hx.2⟩)
    (listCone_mem_chainsOn hy (Or.inl (Or.inr (Or.inl rfl))) fun x hx => ⟨Or.inr hx, hbL x hx⟩),
    v₀ + y, add_mem (chainsOn_mono hv₀ fun _ => Or.inl) (chainsOn_mono hy fun _ => Or.inr), ?_⟩
  rw [map_sub, listBoundary_listCone, listBoundary_listCone, listBoundary_listCone, hy',
    ← sub_eq_zero.1 e₃]
  simp only [map_add, map_sub]
  abel

/-- A chain of the empty set is a multiple of the empty simplex. -/
theorem listBoundary_eq_zero_of_empty (hz : z ∈ chainsOn K (∅ : Set P)) :
    listBoundary K z = 0 := by
  rw [chainsOn, supported_eq_span_single] at hz
  refine (Submodule.span_le (p := LinearMap.ker (listBoundary K))).2 ?_ hz
  rintro _ ⟨σ, hσ, rfl⟩
  obtain rfl : σ = [] := List.eq_nil_iff_forall_not_mem.2 hσ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, listBoundary_single, faces]

/-- A chain has finitely many vertices. -/
theorem exists_finite_of_mem_chainsOn (hz : z ∈ chainsOn K X) :
    ∃ Y ⊆ X, Y.Finite ∧ z ∈ chainsOn K Y := by
  refine ⟨⋃ σ ∈ z.support, {x | x ∈ σ}, Set.iUnion₂_subset fun σ hσ =>
    ((mem_supported K z).1 hz hσ).2, z.support.finite_toSet.biUnion fun σ _ => σ.finite_toSet,
    (mem_supported K z).2 fun σ hσ => ⟨((mem_supported K z).1 hz hσ).1, fun x hx =>
      Set.mem_biUnion hσ hx⟩⟩

/-- A point is acyclic. -/
theorem isAcyclicSet_singleton (t : P) : IsAcyclicSet K {t} := by
  intro z hz hz'
  have h0 : ∀ x ∈ ({t} : Set P), ¬ x < t := by
    rintro x rfl
    exact lt_irrefl x
  obtain ⟨u, hu, w, hw, rfl⟩ := exists_eq_listCone_add h0 hz
  replace hu := listBoundary_eq_zero_of_empty (chainsOn_mono (Y := ∅) hu fun x hx =>
    h0 x hx.1 (hx.1 ▸ hx.2))
  replace hw : w ∈ chainsOn K ∅ := chainsOn_mono hw fun x hx => hx.2 hx.1
  rw [map_add, listBoundary_listCone, hu, map_zero, sub_zero, listBoundary_eq_zero_of_empty hw,
    add_zero] at hz'
  subst hz'
  refine ⟨listCone K t w, listCone_mem_chainsOn hw rfl fun _ h => h.elim, ?_⟩
  rw [listBoundary_listCone, listBoundary_eq_zero_of_empty hw, map_zero, sub_zero,
    zero_add]

end Chains

/-- **Gradient fields on posets.** Let a set `X` in a poset consist of a maximal element `t` and of
disjoint pairs `up a < low a`. If every element of `X` above `up a` other than `low a` is `t` or lies
in a pair with a smaller value, and these elements form an acyclic set, then `X` is acyclic. -/
theorem isAcyclicSet_of_pairs [PartialOrder P] {X : Set P} {t : P} (ht : t ∈ X)
    (ht' : ∀ x ∈ X, ¬ t < x) {A Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] {up low : A → P}
    {v : A → Λ} (hup : ∀ a, up a ∈ X) (hlow : ∀ a, low a ∈ X) (hlt : ∀ a, up a < low a)
    (hcover : ∀ x ∈ X, x = t ∨ ∃ a, x = up a ∨ x = low a)
    (hdisj : ∀ a x, x = up a ∨ x = low a → x ≠ t ∧ ∀ a', x = up a' ∨ x = low a' → a' = a)
    (hv : ∀ a, ∀ x ∈ X, up a < x → x ≠ low a →
      x = t ∨ ∃ a', (x = up a' ∨ x = low a') ∧ v a' < v a)
    (hac : ∀ a, IsAcyclicSet K {x ∈ X | up a < x ∧ x ≠ low a}) : IsAcyclicSet K X := by
  classical
  let Z : Multiset A → Set P := fun m => {x | x = t ∨ ∃ a ∈ m, x = up a ∨ x = low a}
  have hZ : ∀ m, ∀ x ∈ Z m, x ∈ X := by
    rintro m x (rfl | ⟨a, -, rfl | rfl⟩)
    exacts [ht, hup a, hlow a]
  have hle : ∀ {a x}, x = up a ∨ x = low a → up a ≤ x := by
    rintro a x (rfl | rfl)
    exacts [le_rfl, (hlt a).le]
  have hT : ∀ (p : A → Prop) {Y : Set P}, Y.Finite →
      (∀ x ∈ Y, x = t ∨ ∃ a, (x = up a ∨ x = low a) ∧ p a) →
      ∃ T : Multiset A, (∀ a ∈ T, p a) ∧ ∀ x ∈ Y, x ∈ Z T := by
    intro p Y hY
    induction Y, hY using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨0, by simp, by simp⟩
    | @insert x Y _ _ ih =>
      intro h
      obtain ⟨T, hT, hT'⟩ := ih fun y hy => h y (Or.inr hy)
      rcases h x (Or.inl rfl) with hx | ⟨a', hx, ha'⟩
      · exact ⟨T, hT, fun y hy => hy.elim (fun e => Or.inl (e.trans hx)) (hT' y)⟩
      · refine ⟨a' ::ₘ T, Multiset.forall_mem_cons.2 ⟨ha', hT⟩, fun y hy => ?_⟩
        rcases hy with rfl | hy
        · exact Or.inr ⟨a', Multiset.mem_cons_self _ _, hx⟩
        · exact (hT' y hy).imp id fun ⟨b, hb, h⟩ => ⟨b, Multiset.mem_cons_of_mem hb, h⟩
  have key : ∀ m : Multiset A, ∀ z ∈ chainsOn K (Z m), listBoundary K z = 0 →
      ∃ w ∈ chainsOn K X, listBoundary K w = z := by
    intro m
    induction m using (InvImage.wf v (wellFounded_lt (α := Λ))).cutExpand.induction with
    | h m ih =>
      intro z hz hz'
      by_cases hm : m.toFinset.Nonempty
      · obtain ⟨a, ha, hmax⟩ := m.toFinset.exists_max_image v hm
        rw [Multiset.mem_toFinset] at ha
        have hlast : ∀ x ∈ Z m, ∀ y ∈ X, (y = up a ∨ y = low a) → x < y → y = low a ∧ x = up a := by
          rintro x (rfl | ⟨a', ha', hx⟩) y hyX hy hxy
          · exact (ht' y hyX hxy).elim
          · by_cases hya : y = low a'
            · obtain rfl := (hdisj a y hy).2 a' (Or.inr hya)
              exact ⟨hya, hx.resolve_right fun h => hxy.ne (h.trans hya.symm)⟩
            · rcases hv a' y hyX ((hle hx).trans_lt hxy) hya with h | ⟨a'', h, hlt'⟩
              · exact ((hdisj a y hy).1 h).elim
              · obtain rfl := (hdisj a y hy).2 a'' h
                exact ((hmax a' (Multiset.mem_toFinset.2 ha')).not_gt hlt').elim
        obtain ⟨w, hw, y, hy, rfl⟩ := exists_eq_listBoundary_add
          (L := {x ∈ X | up a < x ∧ x ≠ low a}) (hlt a)
          (fun x hx h => (hlt a).ne (hlast x hx _ (hup a) (Or.inl rfl) h).1)
          (fun x hx h => (hlast x hx _ (hlow a) (Or.inr rfl) h).2)
          (fun x hx h h' => ⟨hZ m x hx, h, h'⟩) (fun x hx => hx.2.1) (hac a) hz hz'
        obtain ⟨Y, hYs, hY, hyY⟩ := exists_finite_of_mem_chainsOn hy
        obtain ⟨T, hT, hYT⟩ := hT (v · < v a)
          (hY.inter_of_left {x ∈ X | up a < x ∧ x ≠ low a})
          fun x hx => hv a x hx.2.1 hx.2.2.1 hx.2.2.2
        have hDy : listBoundary K y = 0 := by
          rwa [map_add, listBoundary_listBoundary, zero_add] at hz'
        obtain ⟨w', hw', rfl⟩ := ih (m.erase a + T) ⟨T, a, hT, by
            rw [add_right_comm, add_comm (m.erase a), Multiset.singleton_add,
              Multiset.cons_erase ha]⟩ y (chainsOn_mono hyY fun x hx => by
          rcases hYs hx with ⟨h, hne⟩ | h
          · refine h.imp id fun ⟨a', ha', hx'⟩ => ⟨a', Multiset.mem_add.2 (Or.inl ?_), hx'⟩
            refine (Multiset.mem_erase_of_ne ?_).2 ha'
            rintro rfl
            exact hne hx'
          · exact (hYT x ⟨hx, h⟩).imp id fun ⟨a', ha', hx'⟩ =>
              ⟨a', Multiset.mem_add.2 (Or.inr ha'), hx'⟩) hDy
        refine ⟨w + w', add_mem (chainsOn_mono hw ?_) hw', map_add _ _ _⟩
        rintro x ((h | rfl | rfl) | h)
        exacts [hZ m x h, hup a, hlow a, h.1]
      · rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at hm
        subst hm
        obtain ⟨w, hw, rfl⟩ := isAcyclicSet_singleton t z (chainsOn_mono hz fun x hx =>
          hx.resolve_right fun ⟨a, ha, _⟩ => Multiset.notMem_zero a ha) hz'
        exact ⟨w, chainsOn_mono hw fun x hx => hx ▸ ht, rfl⟩
  intro z hz hz'
  obtain ⟨Y, hYX, hY, hzY⟩ := exists_finite_of_mem_chainsOn hz
  obtain ⟨T, -, hT⟩ := hT (fun _ => True) hY fun x hx =>
    (hcover x (hYX hx)).imp id fun ⟨a, ha⟩ => ⟨a, ha, trivial⟩
  exact key T z (chainsOn_mono hzY hT) hz'

end StatementNotions.OpenModuli
