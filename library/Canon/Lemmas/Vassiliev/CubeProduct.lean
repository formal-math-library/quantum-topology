import Canon.Lemmas.Vassiliev.Cube
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The alternating sum of a product over a cube: the term of top order

For a function `f` on the vertices of a cube, the alternating sums over the faces play the role
of the derivatives. If the alternating sums of `f` over the faces of dimension more than `p`
vanish, the alternating sums over the faces of dimension `p` do not depend on the vertex through
which the face is taken: they are the symbol of `f` in order `p`, a function of the set of the
`p` directions of the face. The Leibniz rule then gives the symbol of a product: the alternating
sum of `f * g` over a face of dimension `p + q` is the sum, over the ways of splitting its
directions into `p` and `q` of them, of the products of the symbols of `f` and of `g`
(`Vassiliev.Cube.faceSum_mul_eq_sum`); and for a product of `j` functions the alternating sum
over the whole cube is a sum over the colourings of the coordinates with `j` colours
(`Vassiliev.Cube.faceSum_prod_eq_sum`).

The first statement is read off the Leibniz formula for the alternating sum of a product over a
face, with no hypothesis on the factors (`Vassiliev.Cube.faceSum_mul`). The second one is proved
over every face, as a sum over the families of `j` pairwise disjoint sets of directions of the
face (`Vassiliev.Cube.faceSum_prod_eq_sum_splittings`); over the whole cube these families are
the families of the fibres of the colourings.
-/

namespace Vassiliev.Cube

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- **The Leibniz formula on a face of the cube.** The alternating sum of a product over the face
spanned by `s` is the sum, over the ways of giving a set `t` of the directions to the first
factor and the others to the second one, of the products of the alternating sums: that of the
first factor is taken through the vertex with the coordinates `true` in the directions of the
second one, that of the second factor through the vertex with the coordinates `false` in the
directions of the first one. -/
theorem faceSum_mul (f g : (ι → Bool) → R) (s : Finset ι) (ε : ι → Bool) :
    faceSum (f * g) s ε =
      ∑ t ∈ s.powerset,
        faceSum f t (vertex (s \ t) (s \ t) ε) * faceSum g (s \ t) (vertex t ∅ ε) := by
  induction s using Finset.induction_on generalizing f g ε with
  | empty =>
    have h : vertex (∅ : Finset ι) ∅ ε = ε := by
      funext i
      simp [vertex]
    simp [faceSum_empty, h]
  | insert i s hi ih =>
    rw [faceSum_insert_eq_diff _ hi, diff_mul, faceSum_add, ih, ih, Finset.sum_powerset_insert hi]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ⊆ s := Finset.mem_powerset.1 ht
      have hit : i ∉ t := fun h => hi (hts h)
      have his : i ∉ s \ t := fun h => hi (Finset.mem_sdiff.1 h).1
      rw [faceSum_freeze f hit, ← faceSum_insert_eq_diff g his, Finset.insert_sdiff_of_notMem s hit,
        vertex_insert_insert his, vertex_update his]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ⊆ s := Finset.mem_powerset.1 ht
      have hit : i ∉ t := fun h => hi (hts h)
      have his : i ∉ s \ t := fun h => hi (Finset.mem_sdiff.1 h).1
      rw [← faceSum_insert_eq_diff f hit, faceSum_freeze g his, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem hi, vertex_insert_of_subset hit (Finset.empty_subset t),
        vertex_update hit]

/-- **The symbol of a product of two functions on a cube.** Let the alternating sums of `f` over
the faces of dimension more than `p` vanish and those over the faces of dimension `p` be given
by `σ`, and likewise for `g`, `q` and `τ`. Then the alternating sum of `f * g` over a face
spanned by a set `s` of `p + q` directions is the sum, over the subsets `t` of `s` with `p`
elements, of `σ t * τ (s \ t)`. -/
theorem faceSum_mul_eq_sum (p q : ℕ) (f g : (ι → Bool) → R) (σ τ : Finset ι → R)
    (hf : ∀ t : Finset ι, p < t.card → ∀ ε, faceSum f t ε = 0)
    (hf' : ∀ t : Finset ι, t.card = p → ∀ ε, faceSum f t ε = σ t)
    (hg : ∀ t : Finset ι, q < t.card → ∀ ε, faceSum g t ε = 0)
    (hg' : ∀ t : Finset ι, t.card = q → ∀ ε, faceSum g t ε = τ t)
    (s : Finset ι) (hs : s.card = p + q) (ε : ι → Bool) :
    faceSum (f * g) s ε = ∑ t ∈ s.powersetCard p, σ t * τ (s \ t) := by
  rw [faceSum_mul, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hts : t ⊆ s := Finset.mem_powerset.1 ht
  have hc : (s \ t).card = s.card - t.card := Finset.card_sdiff_of_subset hts
  have hle : t.card ≤ s.card := Finset.card_le_card hts
  split_ifs with h
  · rw [hf' t h, hg' (s \ t) (by omega)]
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [hg (s \ t) (by omega), mul_zero]
    · rw [hf t h', zero_mul]

/-- If the alternating sums of `f i` over the faces of dimension more than `d i` vanish, the
alternating sums of the product of the `f i` over the faces of dimension more than the sum of
the `d i` vanish. -/
theorem faceSum_prod_eq_zero {j : ℕ} (f : Fin j → (ι → Bool) → R) (d : Fin j → ℕ)
    (hord : ∀ (i : Fin j) (t : Finset ι), d i < t.card → ∀ ε, faceSum (f i) t ε = 0)
    (t : Finset ι) (ht : ∑ i, d i < t.card) (ε : ι → Bool) :
    faceSum (fun η => ∏ i, f i η) t ε = 0 := by
  induction j generalizing t ε with
  | zero =>
    have ht' : t.Nonempty := Finset.card_pos.1 (by omega)
    simpa using faceSum_const (1 : R) ht' ε
  | succ j ih =>
    rw [Fin.sum_univ_succ] at ht
    obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (s := t)
      (n := d 0 + (∑ i : Fin j, d i.succ) + 1) (by omega)
    have e : (fun η => ∏ i, f i η) = f 0 * fun η => ∏ i : Fin j, f i.succ η := by
      funext η
      rw [Pi.mul_apply, Fin.prod_univ_succ]
    rw [e]
    refine faceSum_eq_zero_of_subset hut (fun ε' => ?_) ε
    refine faceSum_mul_eq_zero (d 0) (∑ i : Fin j, d i.succ) u _ _ hu ?_ ?_ ε'
    · intro v _ hv η
      exact hord 0 v (by omega) η
    · intro v _ hv η
      exact ih (fun i => f i.succ) (fun i => d i.succ) (fun i w hw η' => hord i.succ w hw η') v
        (by omega) η

/-- The families of `j` pairwise disjoint subsets of `s`, the `i`-th of them with `d i`
elements. -/
def splittings {j : ℕ} (s : Finset ι) (d : Fin j → ℕ) : Finset (Fin j → Finset ι) :=
  (Fintype.piFinset fun _ => s.powerset).filter fun t =>
    (∀ i, (t i).card = d i) ∧ ∀ i k, i ≠ k → Disjoint (t i) (t k)

theorem mem_splittings {j : ℕ} {s : Finset ι} {d : Fin j → ℕ} {t : Fin j → Finset ι} :
    t ∈ splittings s d ↔
      (∀ i, t i ⊆ s) ∧ (∀ i, (t i).card = d i) ∧ ∀ i k, i ≠ k → Disjoint (t i) (t k) := by
  simp [splittings]

/-- The alternating sum of a product of `j` functions over a face whose dimension is the sum of
their orders, as a sum over the ways of splitting the directions of the face among the
factors. -/
theorem faceSum_prod_eq_sum_splittings {j : ℕ} (f : Fin j → (ι → Bool) → R) (d : Fin j → ℕ)
    (σ : Fin j → Finset ι → R)
    (hord : ∀ (i : Fin j) (t : Finset ι), d i < t.card → ∀ ε, faceSum (f i) t ε = 0)
    (htop : ∀ (i : Fin j) (t : Finset ι), t.card = d i → ∀ ε, faceSum (f i) t ε = σ i t)
    (s : Finset ι) (hs : s.card = ∑ i, d i) (ε : ι → Bool) :
    faceSum (fun η => ∏ i, f i η) s ε = ∑ t ∈ splittings s d, ∏ i, σ i (t i) := by
  induction j generalizing s ε with
  | zero =>
    have hs' : s = ∅ := Finset.card_eq_zero.1 (by simpa using hs)
    subst hs'
    have h1 : splittings (∅ : Finset ι) d = Finset.univ := by
      ext t
      simp only [mem_splittings, Finset.mem_univ, iff_true]
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [h1]
    simp [faceSum_empty]
  | succ j ih =>
    have e : (fun η => ∏ i, f i η) = f 0 * fun η => ∏ i : Fin j, f i.succ η := by
      funext η
      rw [Pi.mul_apply, Fin.prod_univ_succ]
    rw [Fin.sum_univ_succ] at hs
    rw [e, faceSum_mul_eq_sum (d 0) (∑ i : Fin j, d i.succ) (f 0) _ (σ 0)
      (fun u => ∑ t ∈ splittings u (fun i : Fin j => d i.succ), ∏ i : Fin j, σ i.succ (t i))
      (hord 0) (htop 0)
      (fun u hu η => faceSum_prod_eq_zero (fun i => f i.succ) (fun i => d i.succ)
        (fun i w hw η' => hord i.succ w hw η') u hu η)
      (fun u hu η => ih (fun i => f i.succ) (fun i => d i.succ) (fun i => σ i.succ)
        (fun i w hw η' => hord i.succ w hw η') (fun i w hw η' => htop i.succ w hw η') u hu η)
      s hs ε]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => (Fin.cons x.1 x.2 : Fin (j + 1) → Finset ι))
      (fun t _ => ⟨t 0, fun i => t i.succ⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t₀, t⟩ hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard, mem_splittings] at hx
      obtain ⟨⟨h0s, h0c⟩, hts, htc, htd⟩ := hx
      rw [mem_splittings]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h0s
        · simpa using (hts i).trans Finset.sdiff_subset
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h0c
        · simpa using htc i
      · intro i k
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
        · intro h
          exact absurd rfl h
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.subset_sdiff.1 (hts k)).2.symm
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.subset_sdiff.1 (hts i)).2
        · intro h
          simp only [Fin.cons_succ]
          exact htd i k fun h' => h (by rw [h'])
    · intro t ht
      rw [mem_splittings] at ht
      obtain ⟨hts, htc, htd⟩ := ht
      rw [Finset.mem_sigma, Finset.mem_powersetCard, mem_splittings]
      refine ⟨⟨hts 0, htc 0⟩, fun i => ?_, fun i => htc i.succ, fun i k h => ?_⟩
      · exact Finset.subset_sdiff.2 ⟨hts i.succ, htd _ _ (Fin.succ_ne_zero i)⟩
      · exact htd _ _ fun h' => h (Fin.succ_injective _ h')
    · rintro ⟨t₀, t⟩ _
      simp
    · intro t _
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · rintro ⟨t₀, t⟩ _
      simp [Fin.prod_univ_succ]

/-- **The symbol of a product of functions on a cube.** Let `f i`, for `i` in `Fin j`, be
functions on the vertices of a cube such that the alternating sums of `f i` over the faces of
dimension more than `d i` vanish and those over the faces of dimension `d i` are given by
`σ i`. If the dimension of the cube is the sum of the `d i`, the alternating sum of the product
of the `f i` over the whole cube is the sum, over the colourings `c` of the coordinates with the
colours `i` such that `d i` coordinates have the colour `i`, of the products of the values of
`σ i` on the set of the coordinates of colour `i`. -/
theorem faceSum_prod_eq_sum [Fintype ι] {j : ℕ} (f : Fin j → (ι → Bool) → R) (d : Fin j → ℕ)
    (σ : Fin j → Finset ι → R)
    (hord : ∀ (i : Fin j) (t : Finset ι), d i < t.card → ∀ ε, faceSum (f i) t ε = 0)
    (htop : ∀ (i : Fin j) (t : Finset ι), t.card = d i → ∀ ε, faceSum (f i) t ε = σ i t)
    (hd : ∑ i, d i = Fintype.card ι) (ε : ι → Bool) :
    faceSum (fun η => ∏ i, f i η) Finset.univ ε =
      ∑ c : ι → Fin j,
        if ∀ i, (Finset.univ.filter fun x => c x = i).card = d i then
          ∏ i, σ i (Finset.univ.filter fun x => c x = i)
        else 0 := by
  rw [faceSum_prod_eq_sum_splittings f d σ hord htop Finset.univ (by rw [Finset.card_univ, hd]) ε,
    ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ i => Finset.univ.filter fun x => c x = i) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    rw [mem_splittings]
    refine ⟨fun i => Finset.subset_univ _, hc.2, fun i k hik => ?_⟩
    rw [Finset.disjoint_filter]
    intro x _ hx hx'
    exact hik (hx.symm.trans hx')
  · intro c _ c' _ h
    funext x
    have hx : x ∈ Finset.univ.filter fun y => c y = c x := by simp
    have h' : (Finset.univ.filter fun y => c y = c x) = Finset.univ.filter fun y => c' y = c x :=
      congrFun h (c x)
    rw [h'] at hx
    exact ((Finset.mem_filter.1 hx).2).symm
  · intro t ht
    rw [mem_splittings] at ht
    obtain ⟨-, htc, htd⟩ := ht
    have hU : Finset.univ.biUnion t = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion (fun i _ k _ hik => htd i k hik),
        Finset.sum_congr rfl (fun i _ => htc i), hd]
    have hex : ∀ x, ∃ i, x ∈ t i := by
      intro x
      have hx : x ∈ Finset.univ.biUnion t := by
        rw [hU]
        exact Finset.mem_univ x
      simpa using hx
    choose c hc using hex
    have hfib : ∀ i, (Finset.univ.filter fun x => c x = i) = t i := by
      intro i
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        exact hc x
      · intro hx
        by_contra hne
        exact Finset.disjoint_left.1 (htd _ _ hne) (hc x) hx
    refine ⟨c, ?_, funext hfib⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i => by rw [hfib, htc]⟩
  · intro c _
    rfl

end Vassiliev.Cube
