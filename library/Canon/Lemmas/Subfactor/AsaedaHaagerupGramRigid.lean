import Canon.Lemmas.Subfactor.AsaedaHaagerupGram
import Canon.Lemmas.Subfactor.HaagerupGram

/-!
# The Asaeda–Haagerup pair of graphs is determined by its numbers of paths of length two

In each graph of the Asaeda–Haagerup pair the vertices have two colours, and every edge joins
vertices of different colours. This file shows that the vertices of the second colour, with their
edges, are determined by the numbers of paths of length two between the vertices of the first
colour: a matrix `e` of natural numbers without zero rows, with columns indexed by the vertices
of the first colour and with `∑ j, e j v * e j v'` the number of paths of length two from `v` to
`v'`, is the matrix of the numbers of edges from the vertices of the second colour, for a
numbering of these by the rows.

For the first graph the first colour consists of the vertices `0, 2, 4, 6, 8, 10, 11, 13, 14`
(the bimodules over `N` and `N` of the Asaeda–Haagerup subfactor), for the second graph of the
vertices `1, 3, 5, 7, 9, 11` (the bimodules over `M` and `N`).

## Main statements

* `Subfactor.AsaedaHaagerupGram.asaedaHaagerup_rigid`: the first graph.
* `Subfactor.AsaedaHaagerupGram.asaedaHaagerupDual_rigid`: the second graph.
-/

namespace Subfactor.AsaedaHaagerupGram

open PointedGraph

section Finset

variable {κ : Type*} [DecidableEq κ]

/-- A set with two elements, one of which is `a`, is `{a, b}` with `b ≠ a`. -/
theorem exists_eq_pair {S : Finset κ} (h : S.card = 2) {a : κ} (ha : a ∈ S) :
    ∃ b, b ≠ a ∧ S = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [Finset.mem_singleton] at ha
    subst ha
    exact ⟨x, hxy, Finset.pair_comm x a⟩

/-- A set with three elements, two of which are `a` and `b`, is `{a, b, c}` with `c` different
from `a` and `b`. -/
theorem exists_eq_triple {S : Finset κ} (h : S.card = 3) {a b : κ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ S = {a, b, c} := by
  have h1 : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨c, hcb, hc⟩ := exists_eq_pair h1 (Finset.mem_erase.2 ⟨hab.symm, hb⟩)
  refine ⟨c, ?_, hcb, ?_⟩
  · have hmem : c ∈ S.erase a := by rw [hc]; simp
    exact (Finset.mem_erase.1 hmem).1
  · rw [← Finset.insert_erase ha, hc]

/-- Two sets that meet in exactly one element have a common element, and it is the only one. -/
theorem exists_mem_of_card_inter_eq_one {S T : Finset κ} (h : (S ∩ T).card = 1) :
    ∃ x, x ∈ S ∧ x ∈ T ∧ ∀ y, y ∈ S → y ∈ T → y = x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
  have hx' : x ∈ S ∩ T := by rw [hx]; exact Finset.mem_singleton_self x
  rw [Finset.mem_inter] at hx'
  refine ⟨x, hx'.1, hx'.2, fun y hyS hyT => ?_⟩
  have hy : y ∈ S ∩ T := Finset.mem_inter.2 ⟨hyS, hyT⟩
  rw [hx] at hy
  exact Finset.mem_singleton.1 hy

/-- Two sets that do not meet have no common element. -/
theorem not_mem_of_card_inter_eq_zero {S T : Finset κ} (h : (S ∩ T).card = 0) {x : κ}
    (hx : x ∈ S) : x ∉ T := fun hT =>
  Finset.notMem_empty x (Finset.card_eq_zero.1 h ▸ Finset.mem_inter.2 ⟨hx, hT⟩)

end Finset

section Matrix

variable {m : ℕ} {V : Type*} {U : Type*} [Fintype U]

/-- The columns of a matrix of natural numbers whose scalar products are given, each column with
scalar square at most `3`, are the indicators of finite sets of rows; the scalar products are the
cardinalities of the intersections. -/
theorem exists_finset_columns (e : Fin m → V → ℕ) (g : V → V → ℕ)
    (hgram : ∀ v v', ∑ j, e j v * e j v' = g v v') (hdiag : ∀ v, g v v ≤ 3) :
    ∃ S : V → Finset (Fin m), (∀ j v, e j v = if j ∈ S v then 1 else 0) ∧
      ∀ v v', (S v ∩ S v').card = g v v' := by
  have h : ∀ v, ∃ T : Finset (Fin m), (∀ j, e j v = if j ∈ T then 1 else 0) ∧
      T.card = ∑ j, e j v * e j v :=
    fun v => HaagerupGram.exists_finset_of_sum_sq_le_three (fun j => e j v)
      (by rw [hgram]; exact hdiag v)
  choose S hS _ using h
  refine ⟨S, fun j v => hS v j, fun v v' => ?_⟩
  rw [← hgram, ← HaagerupGram.sum_indicator_mul_indicator]
  exact Finset.sum_congr rfl fun j _ => by rw [hS v j, hS v' j]

/-- Let `A` be a matrix with entries `0` and `1` whose rows vanish outside the indices `w` with
`p w`, and let `t` number the rows of `e`, injectively on these indices. If `e` has no zero row
and its columns are the indicators of the images under `t` of the supports of the columns of `A`,
then `e` is `A`, for the numbering of its rows by the indices with `p`. -/
theorem exists_equiv_of_image (e : Fin m → V → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (A : U → V → ℕ) (hA : ∀ w v, A w v ≤ 1) (p : U → Prop)
    (hp : ∀ w v, A w v ≠ 0 → p w)
    (S : V → Finset (Fin m)) (hS : ∀ j v, e j v = if j ∈ S v then 1 else 0)
    (t : U → Fin m) (ht : ∀ w w', p w → p w' → t w = t w' → w = w')
    (hSt : ∀ v, S v = (Finset.univ.filter fun w => A w v ≠ 0).image t) :
    ∃ σ : Fin m ≃ {w // p w}, ∀ j v, e j v = A (σ j) v := by
  have hinj : Function.Injective fun w : {w // p w} => t w :=
    fun w w' h => Subtype.ext (ht w w' w.2 w'.2 h)
  have hsurj : Function.Surjective fun w : {w // p w} => t w := by
    intro j
    obtain ⟨v, hv⟩ := hrow j
    have hj : j ∈ S v := by
      by_contra hj
      exact hv (by rw [hS j v, if_neg hj])
    rw [hSt v, Finset.mem_image] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    exact ⟨⟨w, hp w v (Finset.mem_filter.1 hw).2⟩, hwj⟩
  refine ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).symm, fun j v => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj j
  have hw : (Equiv.ofBijective _ ⟨hinj, hsurj⟩).symm (t w) = w :=
    (Equiv.ofBijective _ ⟨hinj, hsurj⟩).symm_apply_apply w
  rw [hw, hS, hSt v]
  have h1 := hA w v
  by_cases h0 : A w v = 0
  · rw [if_neg, h0]
    intro hmem
    obtain ⟨w', hw', hww'⟩ := Finset.mem_image.1 hmem
    have hpw' : p w' := hp w' v (Finset.mem_filter.1 hw').2
    rw [ht w' w hpw' w.2 hww'] at hw'
    exact (Finset.mem_filter.1 hw').2 h0
  · rw [if_pos
      (Finset.mem_image.2 ⟨w.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩, rfl⟩)]
    omega

end Matrix

/-! ### The first graph -/

/-- The number of the vertices `1, 3, 5, 7, 9, 12` of the first graph, in this order. -/
def oddIndex : Fin 15 → Fin 6 := ![0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 0, 5, 0, 0]

/-- The numbering `oddIndex` separates the vertices `1, 3, 5, 7, 9, 12`. -/
theorem oddIndex_injective (w w' : Fin 15)
    (hw : w ∉ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15)))
    (hw' : w' ∉ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15)))
    (h : oddIndex w = oddIndex w') : w = w' := by
  revert w w'
  decide

/-- **The first graph of the Asaeda–Haagerup pair is determined by its paths of length two.** A
matrix `e` of natural numbers without zero rows, with columns indexed by the vertices
`0, 2, 4, 6, 8, 10, 11, 13, 14` of the graph, such that `∑ j, e j v * e j v'` is the number of
paths of length two from `v` to `v'`, is the matrix of the numbers of edges from the vertices
`1, 3, 5, 7, 9, 12`, for a numbering of these by the rows. -/
theorem asaedaHaagerup_rigid (m : ℕ)
    (e : Fin m →
      {v : Fin 15 // v ∈ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' =
      ∑ w, asaedaHaagerup.adj v w * asaedaHaagerup.adj v' w) :
    ∃ σ : Fin m ≃
        {w : Fin 15 // w ∉ ({0, 2, 4, 6, 8, 10, 11, 13, 14} : Finset (Fin 15))},
      ∀ j v, e j v = asaedaHaagerup.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, asaedaHaagerup.adj v w * asaedaHaagerup.adj v' w) hgram (by decide)
  -- the sizes of the columns and of their intersections
  have c0 : (S ⟨0, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c2 : (S ⟨2, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c4 : (S ⟨4, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c6 : (S ⟨6, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c8 : (S ⟨8, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c10 : (S ⟨10, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c11 : (S ⟨11, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c13 : (S ⟨13, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c14 : (S ⟨14, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have i0_2 : (S ⟨0, by decide⟩ ∩ S ⟨2, by decide⟩).card = 1 := by rw [hcard]; decide
  have i0_4 : (S ⟨0, by decide⟩ ∩ S ⟨4, by decide⟩).card = 0 := by rw [hcard]; decide
  have i2_4 : (S ⟨2, by decide⟩ ∩ S ⟨4, by decide⟩).card = 1 := by rw [hcard]; decide
  have i2_6 : (S ⟨2, by decide⟩ ∩ S ⟨6, by decide⟩).card = 0 := by rw [hcard]; decide
  have i4_6 : (S ⟨4, by decide⟩ ∩ S ⟨6, by decide⟩).card = 1 := by rw [hcard]; decide
  have i2_11 : (S ⟨2, by decide⟩ ∩ S ⟨11, by decide⟩).card = 0 := by rw [hcard]; decide
  have i4_11 : (S ⟨4, by decide⟩ ∩ S ⟨11, by decide⟩).card = 1 := by rw [hcard]; decide
  have i6_11 : (S ⟨6, by decide⟩ ∩ S ⟨11, by decide⟩).card = 1 := by rw [hcard]; decide
  have i2_8 : (S ⟨2, by decide⟩ ∩ S ⟨8, by decide⟩).card = 0 := by rw [hcard]; decide
  have i4_8 : (S ⟨4, by decide⟩ ∩ S ⟨8, by decide⟩).card = 0 := by rw [hcard]; decide
  have i6_8 : (S ⟨6, by decide⟩ ∩ S ⟨8, by decide⟩).card = 1 := by rw [hcard]; decide
  have i11_8 : (S ⟨11, by decide⟩ ∩ S ⟨8, by decide⟩).card = 0 := by rw [hcard]; decide
  have i6_10 : (S ⟨6, by decide⟩ ∩ S ⟨10, by decide⟩).card = 0 := by rw [hcard]; decide
  have i8_10 : (S ⟨8, by decide⟩ ∩ S ⟨10, by decide⟩).card = 1 := by rw [hcard]; decide
  have i4_13 : (S ⟨4, by decide⟩ ∩ S ⟨13, by decide⟩).card = 0 := by rw [hcard]; decide
  have i11_13 : (S ⟨11, by decide⟩ ∩ S ⟨13, by decide⟩).card = 1 := by rw [hcard]; decide
  have i4_14 : (S ⟨4, by decide⟩ ∩ S ⟨14, by decide⟩).card = 0 := by rw [hcard]; decide
  have i11_14 : (S ⟨11, by decide⟩ ∩ S ⟨14, by decide⟩).card = 1 := by rw [hcard]; decide
  -- the column of `0` is `{a}`
  obtain ⟨a, h0⟩ := Finset.card_eq_one.1 c0
  have ha0 : a ∈ S ⟨0, by decide⟩ := by rw [h0]; exact Finset.mem_singleton_self a
  -- the column of `2` is `{a, b}`
  have ha2 : a ∈ S ⟨2, by decide⟩ := by
    obtain ⟨x, hx0, hx2, -⟩ := exists_mem_of_card_inter_eq_one i0_2
    rw [h0, Finset.mem_singleton] at hx0
    exact hx0 ▸ hx2
  obtain ⟨b, hba, h2⟩ := exists_eq_pair c2 ha2
  have hb2 : b ∈ S ⟨2, by decide⟩ := by rw [h2]; simp
  -- the column of `4` is `{b, c}`
  have ha4 : a ∉ S ⟨4, by decide⟩ := not_mem_of_card_inter_eq_zero i0_4 ha0
  have hb4 : b ∈ S ⟨4, by decide⟩ := by
    obtain ⟨x, hx2, hx4, -⟩ := exists_mem_of_card_inter_eq_one i2_4
    rw [h2, Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact absurd hx4 ha4
    · exact hx4
  obtain ⟨c, hcb, h4⟩ := exists_eq_pair c4 hb4
  have hc4 : c ∈ S ⟨4, by decide⟩ := by rw [h4]; simp
  have hca : c ≠ a := fun h => ha4 (h ▸ hc4)
  -- the column of `6` is `{c, d}`
  have ha6 : a ∉ S ⟨6, by decide⟩ := not_mem_of_card_inter_eq_zero i2_6 ha2
  have hb6 : b ∉ S ⟨6, by decide⟩ := not_mem_of_card_inter_eq_zero i2_6 hb2
  have hc6 : c ∈ S ⟨6, by decide⟩ := by
    obtain ⟨x, hx4, hx6, -⟩ := exists_mem_of_card_inter_eq_one i4_6
    rw [h4, Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl
    · exact absurd hx6 hb6
    · exact hx6
  obtain ⟨d, hdc, h6⟩ := exists_eq_pair c6 hc6
  have hd6 : d ∈ S ⟨6, by decide⟩ := by rw [h6]; simp
  have hda : d ≠ a := fun h => ha6 (h ▸ hd6)
  have hdb : d ≠ b := fun h => hb6 (h ▸ hd6)
  -- the column of `11` is `{c, f}`
  have ha11 : a ∉ S ⟨11, by decide⟩ := not_mem_of_card_inter_eq_zero i2_11 ha2
  have hb11 : b ∉ S ⟨11, by decide⟩ := not_mem_of_card_inter_eq_zero i2_11 hb2
  have hc11 : c ∈ S ⟨11, by decide⟩ := by
    obtain ⟨x, hx4, hx11, -⟩ := exists_mem_of_card_inter_eq_one i4_11
    rw [h4, Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl
    · exact absurd hx11 hb11
    · exact hx11
  have hd11 : d ∉ S ⟨11, by decide⟩ := by
    obtain ⟨x, -, -, hx⟩ := exists_mem_of_card_inter_eq_one i6_11
    intro h
    exact hdc ((hx d hd6 h).trans (hx c hc6 hc11).symm)
  obtain ⟨f, hfc, h11⟩ := exists_eq_pair c11 hc11
  have hf11 : f ∈ S ⟨11, by decide⟩ := by rw [h11]; simp
  have hfa : f ≠ a := fun h => ha11 (h ▸ hf11)
  have hfb : f ≠ b := fun h => hb11 (h ▸ hf11)
  have hfd : f ≠ d := fun h => hd11 (h ▸ hf11)
  -- the column of `8` is `{d, g}`
  have ha8 : a ∉ S ⟨8, by decide⟩ := not_mem_of_card_inter_eq_zero i2_8 ha2
  have hb8 : b ∉ S ⟨8, by decide⟩ := not_mem_of_card_inter_eq_zero i4_8 hb4
  have hc8 : c ∉ S ⟨8, by decide⟩ := not_mem_of_card_inter_eq_zero i4_8 hc4
  have hf8 : f ∉ S ⟨8, by decide⟩ := not_mem_of_card_inter_eq_zero i11_8 hf11
  have hd8 : d ∈ S ⟨8, by decide⟩ := by
    obtain ⟨x, hx6, hx8, -⟩ := exists_mem_of_card_inter_eq_one i6_8
    rw [h6, Finset.mem_insert, Finset.mem_singleton] at hx6
    rcases hx6 with rfl | rfl
    · exact absurd hx8 hc8
    · exact hx8
  obtain ⟨g, hgd, h8⟩ := exists_eq_pair c8 hd8
  have hg8 : g ∈ S ⟨8, by decide⟩ := by rw [h8]; simp
  have hga : g ≠ a := fun h => ha8 (h ▸ hg8)
  have hgb : g ≠ b := fun h => hb8 (h ▸ hg8)
  have hgc : g ≠ c := fun h => hc8 (h ▸ hg8)
  have hgf : g ≠ f := fun h => hf8 (h ▸ hg8)
  -- the column of `10` is `{g}`
  have h10 : S ⟨10, by decide⟩ = {g} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 c10
    obtain ⟨y, hy8, hy10, -⟩ := exists_mem_of_card_inter_eq_one i8_10
    have hd10 : d ∉ S ⟨10, by decide⟩ := not_mem_of_card_inter_eq_zero i6_10 hd6
    rw [h8, Finset.mem_insert, Finset.mem_singleton] at hy8
    rcases hy8 with rfl | rfl
    · exact absurd hy10 hd10
    · rw [hx, Finset.mem_singleton] at hy10
      rw [hx, hy10]
  -- the columns of `13` and `14` are `{f}`
  have h13 : S ⟨13, by decide⟩ = {f} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 c13
    obtain ⟨y, hy11, hy13, -⟩ := exists_mem_of_card_inter_eq_one i11_13
    have hc13 : c ∉ S ⟨13, by decide⟩ := not_mem_of_card_inter_eq_zero i4_13 hc4
    rw [h11, Finset.mem_insert, Finset.mem_singleton] at hy11
    rcases hy11 with rfl | rfl
    · exact absurd hy13 hc13
    · rw [hx, Finset.mem_singleton] at hy13
      rw [hx, hy13]
  have h14 : S ⟨14, by decide⟩ = {f} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 c14
    obtain ⟨y, hy11, hy14, -⟩ := exists_mem_of_card_inter_eq_one i11_14
    have hc14 : c ∉ S ⟨14, by decide⟩ := not_mem_of_card_inter_eq_zero i4_14 hc4
    rw [h11, Finset.mem_insert, Finset.mem_singleton] at hy11
    rcases hy11 with rfl | rfl
    · exact absurd hy14 hc14
    · rw [hx, Finset.mem_singleton] at hy14
      rw [hx, hy14]
  -- the rows `a, b, c, d, g, f` are the vertices `1, 3, 5, 7, 9, 12`
  have hx : Function.Injective ![a, b, c, d, g, f] := by
    have key : ∀ i j : Fin 6, i < j → ![a, b, c, d, g, f] i ≠ ![a, b, c, d, g, f] j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact hba.symm | exact hca.symm | exact hda.symm | exact hga.symm | exact hfa.symm
        | exact hcb.symm | exact hdb.symm | exact hgb.symm | exact hfb.symm
        | exact hdc.symm | exact hgc.symm | exact hfc.symm
        | exact hgd.symm | exact hfd.symm | exact hgf
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact key i j h' h
    · exact key j i h' h.symm
  refine exists_equiv_of_image e hrow (fun w v => asaedaHaagerup.adj w v) (by decide) _
    (fun w v h => (asaedaHaagerup_bipartite v w (by rwa [asaedaHaagerup.adj_comm])).1 v.2) S hS
    (fun w => ![a, b, c, d, g, f] (oddIndex w))
    (fun w w' hw hw' h => oddIndex_injective w w' hw hw' (hx h)) ?_
  rintro ⟨v, hv⟩
  have hv' := hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 0 ≠ 0) =
        {1} by decide, Finset.image_singleton]
    rfl
  · rw [h2, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 2 ≠ 0) =
        {1, 3} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h4, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 4 ≠ 0) =
        {3, 5} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h6, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 6 ≠ 0) =
        {5, 7} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h8, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 8 ≠ 0) =
        {7, 9} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h10, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 10 ≠ 0) =
        {9} by decide, Finset.image_singleton]
    rfl
  · rw [h11, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 11 ≠ 0) =
        {5, 12} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h13, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 13 ≠ 0) =
        {12} by decide, Finset.image_singleton]
    rfl
  · rw [h14, show (Finset.univ.filter fun w : Fin 15 => asaedaHaagerup.adj w 14 ≠ 0) =
        {12} by decide, Finset.image_singleton]
    rfl

/-! ### The second graph -/

/-- The number of the vertices `0, 2, 4, 6, 8, 10` of the second graph, in this order. -/
def dualEvenIndex : Fin 12 → Fin 6 := ![0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0]

/-- The numbering `dualEvenIndex` separates the vertices `0, 2, 4, 6, 8, 10`. -/
theorem dualEvenIndex_injective (w w' : Fin 12)
    (hw : w ∉ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)))
    (hw' : w' ∉ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)))
    (h : dualEvenIndex w = dualEvenIndex w') : w = w' := by
  revert w w'
  decide

/-- **The second graph of the Asaeda–Haagerup pair is determined by its paths of length two.** A
matrix `e` of natural numbers without zero rows, with columns indexed by the vertices
`1, 3, 5, 7, 9, 11` of the graph, such that `∑ j, e j v * e j v'` is the number of paths of
length two from `v` to `v'`, is the matrix of the numbers of edges from the vertices
`0, 2, 4, 6, 8, 10`, for a numbering of these by the rows. -/
theorem asaedaHaagerupDual_rigid (m : ℕ)
    (e : Fin m → {v : Fin 12 // v ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' =
      ∑ w, asaedaHaagerupDual.adj v w * asaedaHaagerupDual.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 12 // w ∉ ({1, 3, 5, 7, 9, 11} : Finset (Fin 12))},
      ∀ j v, e j v = asaedaHaagerupDual.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, asaedaHaagerupDual.adj v w * asaedaHaagerupDual.adj v' w) hgram (by decide)
  -- the sizes of the columns and of their intersections
  have c1 : (S ⟨1, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c3 : (S ⟨3, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c5 : (S ⟨5, by decide⟩).card = 3 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c7 : (S ⟨7, by decide⟩).card = 2 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c9 : (S ⟨9, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have c11 : (S ⟨11, by decide⟩).card = 1 := by
    rw [← Finset.inter_self (S _), hcard]; decide
  have i7_9 : (S ⟨7, by decide⟩ ∩ S ⟨9, by decide⟩).card = 1 := by rw [hcard]; decide
  have i7_11 : (S ⟨7, by decide⟩ ∩ S ⟨11, by decide⟩).card = 1 := by rw [hcard]; decide
  have i9_11 : (S ⟨9, by decide⟩ ∩ S ⟨11, by decide⟩).card = 0 := by rw [hcard]; decide
  have i5_11 : (S ⟨5, by decide⟩ ∩ S ⟨11, by decide⟩).card = 1 := by rw [hcard]; decide
  have i5_9 : (S ⟨5, by decide⟩ ∩ S ⟨9, by decide⟩).card = 0 := by rw [hcard]; decide
  have i5_7 : (S ⟨5, by decide⟩ ∩ S ⟨7, by decide⟩).card = 1 := by rw [hcard]; decide
  have i3_5 : (S ⟨3, by decide⟩ ∩ S ⟨5, by decide⟩).card = 1 := by rw [hcard]; decide
  have i3_7 : (S ⟨3, by decide⟩ ∩ S ⟨7, by decide⟩).card = 0 := by rw [hcard]; decide
  have i1_3 : (S ⟨1, by decide⟩ ∩ S ⟨3, by decide⟩).card = 1 := by rw [hcard]; decide
  have i1_5 : (S ⟨1, by decide⟩ ∩ S ⟨5, by decide⟩).card = 0 := by rw [hcard]; decide
  have i1_7 : (S ⟨1, by decide⟩ ∩ S ⟨7, by decide⟩).card = 0 := by rw [hcard]; decide
  have i1_9 : (S ⟨1, by decide⟩ ∩ S ⟨9, by decide⟩).card = 0 := by rw [hcard]; decide
  -- the column of `9` is `{p}`
  obtain ⟨p, h9⟩ := Finset.card_eq_one.1 c9
  have hp9 : p ∈ S ⟨9, by decide⟩ := by rw [h9]; exact Finset.mem_singleton_self p
  -- the column of `7` is `{p, q}`
  have hp7 : p ∈ S ⟨7, by decide⟩ := by
    obtain ⟨x, hx7, hx9, -⟩ := exists_mem_of_card_inter_eq_one i7_9
    rw [h9, Finset.mem_singleton] at hx9
    exact hx9 ▸ hx7
  obtain ⟨q, hqp, h7⟩ := exists_eq_pair c7 hp7
  have hq7 : q ∈ S ⟨7, by decide⟩ := by rw [h7]; simp
  -- the column of `11` is `{q}`
  have hp11 : p ∉ S ⟨11, by decide⟩ := not_mem_of_card_inter_eq_zero i9_11 hp9
  have hq11 : q ∈ S ⟨11, by decide⟩ := by
    obtain ⟨x, hx7, hx11, -⟩ := exists_mem_of_card_inter_eq_one i7_11
    rw [h7, Finset.mem_insert, Finset.mem_singleton] at hx7
    rcases hx7 with rfl | rfl
    · exact absurd hx11 hp11
    · exact hx11
  have h11 : S ⟨11, by decide⟩ = {q} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 c11
    rw [hx, Finset.mem_singleton] at hq11
    rw [hx, hq11]
  -- the column of `5` contains `q` and not `p`
  have hq5 : q ∈ S ⟨5, by decide⟩ := by
    obtain ⟨x, hx5, hx11, -⟩ := exists_mem_of_card_inter_eq_one i5_11
    rw [h11, Finset.mem_singleton] at hx11
    exact hx11 ▸ hx5
  have hp5 : p ∉ S ⟨5, by decide⟩ := fun h => not_mem_of_card_inter_eq_zero i5_9 h hp9
  -- the columns of `3` and `5` have one common element `r`, and the column of `5` is `{q, r, t}`
  have hp3 : p ∉ S ⟨3, by decide⟩ := fun h => not_mem_of_card_inter_eq_zero i3_7 h hp7
  have hq3 : q ∉ S ⟨3, by decide⟩ := fun h => not_mem_of_card_inter_eq_zero i3_7 h hq7
  obtain ⟨r, hr3, hr5, hr⟩ := exists_mem_of_card_inter_eq_one i3_5
  have hrq : r ≠ q := fun h => hq3 (h ▸ hr3)
  have hrp : r ≠ p := fun h => hp5 (h ▸ hr5)
  obtain ⟨t, htq, htr, h5⟩ := exists_eq_triple c5 hq5 hr5 hrq.symm
  have ht5 : t ∈ S ⟨5, by decide⟩ := by rw [h5]; simp
  have htp : t ≠ p := fun h => hp5 (h ▸ ht5)
  have ht3 : t ∉ S ⟨3, by decide⟩ := fun h => htr (hr t h ht5)
  -- the column of `3` is `{r, u}`
  obtain ⟨u, hur, h3⟩ := exists_eq_pair c3 hr3
  have hu3 : u ∈ S ⟨3, by decide⟩ := by rw [h3]; simp
  have hu5 : u ∉ S ⟨5, by decide⟩ := fun h => hur (hr u hu3 h)
  have huq : u ≠ q := fun h => hq3 (h ▸ hu3)
  have hup : u ≠ p := fun h => hp3 (h ▸ hu3)
  have hut : u ≠ t := fun h => hu5 (h ▸ ht5)
  -- the column of `1` is `{u, z}`
  have hr1 : r ∉ S ⟨1, by decide⟩ := fun h => not_mem_of_card_inter_eq_zero i1_5 h hr5
  have hu1 : u ∈ S ⟨1, by decide⟩ := by
    obtain ⟨x, hx1, hx3, -⟩ := exists_mem_of_card_inter_eq_one i1_3
    rw [h3, Finset.mem_insert, Finset.mem_singleton] at hx3
    rcases hx3 with rfl | rfl
    · exact absurd hx1 hr1
    · exact hx1
  obtain ⟨z, hzu, h1⟩ := exists_eq_pair c1 hu1
  have hz1 : z ∈ S ⟨1, by decide⟩ := by rw [h1]; simp
  have hzr : z ≠ r := fun h => not_mem_of_card_inter_eq_zero i1_5 hz1 (h ▸ hr5)
  have hzq : z ≠ q := fun h => not_mem_of_card_inter_eq_zero i1_5 hz1 (h ▸ hq5)
  have hzt : z ≠ t := fun h => not_mem_of_card_inter_eq_zero i1_5 hz1 (h ▸ ht5)
  have hzp : z ≠ p := fun h => not_mem_of_card_inter_eq_zero i1_9 hz1 (h ▸ hp9)
  -- the rows `z, u, r, q, p, t` are the vertices `0, 2, 4, 6, 8, 10`
  have hx : Function.Injective ![z, u, r, q, p, t] := by
    have key : ∀ i j : Fin 6, i < j → ![z, u, r, q, p, t] i ≠ ![z, u, r, q, p, t] j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact hzu | exact hzr | exact hzq | exact hzp | exact hzt
        | exact hur | exact huq | exact hup | exact hut
        | exact hrq | exact hrp | exact htr.symm
        | exact hqp | exact htq.symm | exact htp.symm
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact key i j h' h
    · exact key j i h' h.symm
  refine exists_equiv_of_image e hrow (fun w v => asaedaHaagerupDual.adj w v) (by decide) _
    (fun w v h => (asaedaHaagerupDual_bipartite v w (by rwa [asaedaHaagerupDual.adj_comm])).1 v.2)
    S hS (fun w => ![z, u, r, q, p, t] (dualEvenIndex w))
    (fun w w' hw hw' h => dualEvenIndex_injective w w' hw hw' (hx h)) ?_
  rintro ⟨v, hv⟩
  have hv' := hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 1 ≠ 0) =
        {2, 0} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h3, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 3 ≠ 0) =
        {4, 2} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h5, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 5 ≠ 0) =
        {6, 4, 10} by decide, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h7, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 7 ≠ 0) =
        {8, 6} by decide, Finset.image_insert, Finset.image_singleton]
    rfl
  · rw [h9, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 9 ≠ 0) =
        {8} by decide, Finset.image_singleton]
    rfl
  · rw [h11, show (Finset.univ.filter fun w : Fin 12 => asaedaHaagerupDual.adj w 11 ≠ 0) =
        {6} by decide, Finset.image_singleton]
    rfl

end Subfactor.AsaedaHaagerupGram
