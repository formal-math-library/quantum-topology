import Canon.Lemmas.RootSystem.ArtinFraction
import Canon.Lemmas.RepresentationTheory.CellAction.Forest
import Canon.Lemmas.Soergel.Cartan.CellModule

/-!
# The letters of a Cartan datum of finite type form a forest

In finite type the symmetric form `d i * a i j` is positive definite. A cycle of edges or a path
between two multiple edges gives an integral vector of non-positive norm, so the pairings satisfy
`CellAction.Weights.IsForest` with the entries of the Coxeter matrix as lengths.

* `Soergel.isForest_cartanWeights`: the forest of a Cartan datum of finite type.
-/

open CellAction

noncomputable section

namespace Soergel

open QuantumGroup

variable {n : ℕ} (C : CartanDatum (Fin n))

/-- The norm of the vector with the coefficients `y` on the letters of a list. -/
def listForm (y : Fin n → ℤ) (L : List (Fin n)) : ℤ :=
  (L.map fun i => (L.map fun j => y i * C.pairing i j * y j).sum).sum

theorem pairing_comm (i j : Fin n) : C.pairing i j = C.pairing j i := C.symm i j

theorem listForm_cons (y : Fin n → ℤ) (c : Fin n) (L : List (Fin n)) :
    listForm C y (c :: L) = 2 * C.d c * y c ^ 2 +
      2 * (L.map fun j => y c * C.pairing c j * y j).sum + listForm C y L := by
  have e : (L.map fun i => y i * C.pairing i c * y c).sum =
      (L.map fun j => y c * C.pairing c j * y j).sum :=
    congrArg List.sum (List.map_congr_left fun i _ => by rw [pairing_comm]; ring)
  simp only [listForm, List.map_cons, List.sum_cons, List.sum_map_add, e]
  rw [show C.pairing c c = C.d c * 2 by rw [CartanDatum.pairing, C.cartan_diag]]
  ring

theorem pairing_nonpos {i j : Fin n} (h : i ≠ j) : C.pairing i j ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j h)

theorem sum_pairing_nonpos {y : Fin n → ℤ} (hy : ∀ i, 0 ≤ y i) {c : Fin n} {L : List (Fin n)}
    (hc : c ∉ L) : (L.map fun j => y c * C.pairing c j * y j).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [List.mem_cons, not_or] at hc
    rw [List.map_cons, List.sum_cons]
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hy c) (pairing_nonpos C hc.1)) (hy d)
    linarith [ih hc.2]

/-- An edge has twice its pairing at most minus both symmetrisers. -/
theorem two_mul_pairing_le {i j : Fin n} (h : i ≠ j) (h0 : C.cartan i j ≠ 0) :
    2 * C.pairing i j ≤ -(C.d i : ℤ) - C.d j := by
  have h1 : C.cartan i j ≤ -1 := by have := C.cartan_nonpos i j h; omega
  have h2 : C.cartan j i ≤ -1 := by
    have := C.cartan_nonpos j i h.symm
    have : C.cartan j i ≠ 0 := fun e => h0 (by
      have := C.symm i j
      rw [e, mul_zero, mul_eq_zero] at this
      exact this.resolve_left (by exact_mod_cast (C.d_pos i).ne'))
    omega
  have e1 : C.pairing i j ≤ -(C.d i : ℤ) := by
    have := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (C.d i))
    rw [CartanDatum.pairing]; linarith
  have e2 : C.pairing i j ≤ -(C.d j : ℤ) := by
    have := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg (C.d j))
    rw [CartanDatum.pairing, C.symm i j]; linarith
  linarith

/-- Along a path with the weight `T` on all letters but the last. -/
theorem listForm_path_le {y : Fin n → ℤ} (hy : ∀ i, 0 ≤ y i) {T : ℤ} {b : Fin n} :
    ∀ (l : List (Fin n)) (hl : l ≠ []), (l ++ [b]).Nodup →
      (l ++ [b]).IsChain (fun i j => C.cartan i j ≠ 0) → (∀ i ∈ l, y i = T) →
      listForm C y (l ++ [b]) ≤ C.d (l.head hl) * T ^ 2 +
        (C.d (l.getLast hl) * T ^ 2 + 2 * T * C.pairing (l.getLast hl) b * y b +
          2 * C.d b * y b ^ 2)
  | [c], _, _, _, hT => by
    simp only [List.singleton_append, List.head_cons, List.getLast_singleton, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, listForm, hT c (List.mem_singleton_self c)]
    rw [show C.pairing b b = C.d b * 2 by rw [CartanDatum.pairing, C.cartan_diag],
      show C.pairing c c = C.d c * 2 by rw [CartanDatum.pairing, C.cartan_diag],
      pairing_comm C b c]
    exact le_of_eq (by ring)
  | c :: d :: l, _, hnd, hch, hT => by
    have ih := listForm_path_le hy (d :: l) (List.cons_ne_nil _ _) (List.nodup_cons.1 hnd).2
      (List.isChain_cons_cons.1 hch).2 fun i hi => hT i (List.mem_cons_of_mem _ hi)
    have hcd : c ≠ d := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
    have hedge := two_mul_pairing_le C hcd (List.isChain_cons_cons.1 hch).1
    have hrest : ((l ++ [b]).map fun j => y c * C.pairing c j * y j).sum ≤ 0 :=
      sum_pairing_nonpos C hy fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h)
    simp only [List.head_cons, List.getLast_cons_cons, List.cons_append] at ih ⊢
    rw [listForm_cons, List.map_cons, List.sum_cons, hT c List.mem_cons_self,
      hT d (List.mem_cons_of_mem _ List.mem_cons_self)]
    rw [hT c List.mem_cons_self] at hrest
    nlinarith [mul_le_mul_of_nonneg_left hedge (mul_self_nonneg T)]

variable {C} (hfin : C.cartan.IsFiniteTypeCartan)

include hfin in
theorem listForm_pos {y : Fin n → ℤ} {L : List (Fin n)} (hL : L.Nodup) {c : Fin n} (hc : c ∈ L)
    (hy : y c ≠ 0) : 0 < listForm C y L := by
  classical
  have hpos := Cluster.sum_mul_pos_of_posDef
    (Cluster.posDef_diagonal_mul_of_minors_pos
      (d := fun i => (C.d i : ℤ)) (fun i => by exact_mod_cast C.d_pos i) C.symm hfin.2)
    (x := fun i => if i ∈ L then y i else 0) (fun h => hy (by simpa [hc] using congrFun h c))
  refine hpos.trans_eq ?_
  rw [listForm, ← List.sum_toFinset _ hL]
  simp only [← List.sum_toFinset _ hL, Matrix.diagonal_mul, CartanDatum.pairing]
  rw [← Finset.sum_subset (Finset.subset_univ L.toFinset) fun i _ hi => by
    simp [List.mem_toFinset.not.1 hi]]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset (Finset.subset_univ L.toFinset) fun j _ hj => by
    simp [List.mem_toFinset.not.1 hj]]
  exact Finset.sum_congr rfl fun j hj => by
    rw [if_pos (List.mem_toFinset.1 hi), if_pos (List.mem_toFinset.1 hj)]

include hfin in
/-- There is no cycle of edges. -/
theorem no_cycle {a b : Fin n} {l : List (Fin n)} (hnd : (a :: l ++ [b]).Nodup) (hl : l ≠ [])
    (hch : (a :: l ++ [b]).IsChain (fun i j => C.cartan i j ≠ 0)) : C.cartan a b = 0 := by
  by_contra hab
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.cons_append] at hnd hch
  obtain ⟨hac, hch'⟩ := List.isChain_cons_cons.1 hch
  have hna := (List.nodup_cons.1 hnd).1
  have hnd' := (List.nodup_cons.1 hnd).2
  set y : Fin n → ℤ := fun _ => 1
  have h := listForm_pos hfin (y := y) hnd List.mem_cons_self one_ne_zero
  have h1 := listForm_path_le C (y := y) (fun _ => zero_le_one) (c :: l') (List.cons_ne_nil _ _)
    hnd' hch' fun _ _ => rfl
  have h2 : ((c :: (l' ++ [b])).map fun j => y a * C.pairing a j * y j).sum ≤
      C.pairing a c + C.pairing a b := by
    have h3 : ((l'.map fun j => y a * C.pairing a j * y j)).sum ≤ 0 :=
      sum_pairing_nonpos C (fun _ => zero_le_one) fun h => hna (by simp [h])
    simp [y] at h3 ⊢
    linarith
  have e1 := two_mul_pairing_le C (fun e => hna (by simp [e]) : a ≠ c) hac
  have e2 := two_mul_pairing_le C (fun e => hna (by simp [e]) : a ≠ b) hab
  have hlast : (c :: l').getLast (List.cons_ne_nil _ _) ≠ b := fun e =>
    (List.nodup_append.1 (List.cons_append ▸ hnd' : ((c :: l') ++ [b]).Nodup)).2.2 b
      (e ▸ List.getLast_mem _) b (List.mem_singleton_self b) rfl
  have e3 := two_mul_pairing_le C hlast (by
    have := (List.isChain_append.1 (List.cons_append ▸ hch' :
      ((c :: l') ++ [b]).IsChain _)).2.2
    exact this _ (by simp [List.getLast?_eq_some_getLast]) b rfl)
  rw [listForm_cons] at h
  simp only [List.head_cons, List.cons_append, y] at h h1 h2
  norm_num at h h1 h2
  linarith

include hfin in
/-- No path joins two multiple edges. -/
theorem one_multiple {a b : Fin n} {l : List (Fin n)} (hl : l ≠ []) (hnd : (a :: l ++ [b]).Nodup)
    (hch : (a :: l ++ [b]).IsChain (fun i j => C.cartan i j ≠ 0))
    (hA : 2 ≤ C.cartan a (l.head hl) * C.cartan (l.head hl) a)
    (hB : 2 ≤ C.cartan (l.getLast hl) b * C.cartan b (l.getLast hl)) : False := by
  classical
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.cons_append] at hnd hch
  obtain ⟨-, hch'⟩ := List.isChain_cons_cons.1 hch
  have hna := (List.nodup_cons.1 hnd).1
  have hnd' := (List.nodup_cons.1 hnd).2
  set e := (c :: l').getLast hl with he
  have hmem : e ∈ c :: l' := List.getLast_mem _
  have hbl : b ∉ c :: l' := fun h => (List.nodup_append.1 (List.cons_append ▸ hnd' :
    ((c :: l') ++ [b]).Nodup)).2.2 b h b (List.mem_singleton_self b) rfl
  have hal : a ∉ c :: l' := fun h => hna (by rcases List.mem_cons.1 h with h | h <;> simp [h])
  have hab : a ≠ b := fun h => hna (by simp [h])
  have hac : a ≠ c := fun h => hal (by simp [h])
  have heb : e ≠ b := fun h => hbl (h ▸ hmem)
  have hsq : ∀ i j, C.pairing i j ^ 2 = C.cartan i j * C.cartan j i * (C.d i * C.d j) :=
      fun i j => by
    rw [pow_two]
    nth_rewrite 2 [pairing_comm]
    simp only [CartanDatum.pairing]
    ring
  set T : ℤ := 4 * C.d a * C.d b
  set y : Fin n → ℤ := fun i => if i = a then -2 * C.pairing a c * C.d b
    else if i = b then -2 * C.pairing e b * C.d a else T
  have hy : ∀ i, 0 ≤ y i := fun i => by
    have h1 := pairing_nonpos C hac
    have h2 := pairing_nonpos C heb
    simp only [y]
    split_ifs <;> [nlinarith [Int.natCast_nonneg (C.d b)]; nlinarith [Int.natCast_nonneg (C.d a)];
      positivity]
  have hya : y a = -2 * C.pairing a c * C.d b := by simp [y]
  have hyb : y b = -2 * C.pairing e b * C.d a := by simp [y, hab.symm]
  have hyl : ∀ i ∈ c :: l', y i = T := fun i hi => by
    have h1 : i ≠ a := fun h => hal (h ▸ hi)
    have h2 : i ≠ b := fun h => hbl (h ▸ hi)
    simp [y, h1, h2]
  have hT : T ≠ 0 := by
    have := C.d_pos a; have := C.d_pos b; positivity
  have h := listForm_pos hfin (y := y) hnd (c := c) (by simp) (by rw [hyl c (by simp)]; exact hT)
  have h1 := listForm_path_le C hy (c :: l') hl hnd' hch' hyl
  have h2 : ((c :: (l' ++ [b])).map fun j => y a * C.pairing a j * y j).sum ≤
      y a * C.pairing a c * T := by
    have h3 : ((l' ++ [b]).map fun j => y a * C.pairing a j * y j).sum ≤ 0 :=
      sum_pairing_nonpos C hy fun h => hna (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons, hyl c List.mem_cons_self]
    linarith
  rw [listForm_cons] at h
  simp only [List.head_cons, List.cons_append, ← he] at h1 h hA hB
  rw [hya] at h h2
  rw [hyb] at h1
  have ga : 0 ≤ (C.d a : ℤ) * C.d b ^ 2 := by positivity
  have gb : 0 ≤ (C.d b : ℤ) * C.d a ^ 2 := by positivity
  have pa : 2 * ((C.d a : ℤ) * C.d c) ≤ C.pairing a c ^ 2 := by
    rw [hsq]; exact mul_le_mul_of_nonneg_right hA (by positivity)
  have pb : 2 * ((C.d e : ℤ) * C.d b) ≤ C.pairing e b ^ 2 := by
    rw [hsq]; exact mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left pa ga, mul_le_mul_of_nonneg_left pb gb]

variable (k : Type) [Field k] [CharZero k]

include hfin in
/-- The pairings of a Cartan datum of finite type form a forest. -/
theorem isForest_cartanWeights :
    (cartanWeights k C).IsForest fun a b => C.coxeterMatrix a b := by
  have hent : ∀ a b, (cartanWeights k C).entry a b ≠ 0 ↔ C.cartan a b ≠ 0 := fun a b => by
    simp [cartanWeights]
  have hchain : ∀ {L : List (Fin n)}, L.IsChain (fun x y => (cartanWeights k C).entry x y ≠ 0) →
      L.IsChain (fun x y => C.cartan x y ≠ 0) := fun h => h.imp fun x y => (hent x y).1
  have hmult : ∀ {a b}, (cartanWeights k C).IsMultiple a b → a ≠ b ∧
      (C.cartan a b * C.cartan b a = 2 ∨ C.cartan a b * C.cartan b a = 3) := by
    rintro a b ⟨⟨hne, h1, h2⟩, hns⟩
    have hlt := (CartanDatum.isFiniteType_of_isFiniteTypeCartan hfin).cartan_mul_cartan_lt_four hne
    have n1 := C.cartan_nonpos a b hne
    have n2 := C.cartan_nonpos b a hne.symm
    have h1' := (hent a b).1 h1
    have h2' := (hent b a).1 h2
    have hpos : 0 < C.cartan a b * C.cartan b a :=
      mul_pos_of_neg_of_neg (by omega) (by omega)
    refine ⟨hne, ?_⟩
    by_contra hcon
    have hone : C.cartan a b * C.cartan b a = 1 := by omega
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hone with ⟨h, -⟩ | ⟨h, h'⟩
    · omega
    · exact hns ⟨hne, by simp [cartanWeights, h], by simp [cartanWeights, h']⟩
  have hcox : ∀ {a b}, a ≠ b → (C.cartan a b * C.cartan b a = 2 → C.coxeterMatrix a b = 4) ∧
      (C.cartan a b * C.cartan b a = 3 → C.coxeterMatrix a b = 6) := fun {a b} hne => by
    constructor <;> intro h <;>
      simp only [CartanDatum.coxeterMatrix, Matrix.of_apply, if_neg hne, h] <;> norm_num
  refine
    { symm := fun {a b} h => ?_, noCycle := fun hnd hl hch => ?_
      oneMultiple := fun hl hnd hch hA hB => ?_, three_le := fun h => ?_, len_comm := fun _ => ?_
      pairSeq_ne_zero := fun {a b} h => ?_, pairSeq_len := fun {a b} h => ?_ }
  · simp only [cartanWeights, Int.cast_eq_zero] at h ⊢
    have := C.symm a b
    rw [h, mul_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast (C.d_pos b).ne')
  · simpa [cartanWeights] using no_cycle hfin hnd hl (hchain hch)
  · have hA' := (hmult hA).2
    have hB' := (hmult hB).2
    exact one_multiple hfin hl hnd (hchain hch) (by omega) (by omega)
  · obtain ⟨hne, h | h⟩ := hmult h
    · rw [(hcox hne).1 h]; norm_num
    · rw [(hcox hne).2 h]; norm_num
  · exact C.coxeterMatrix.symmetric _ _
  all_goals
    obtain ⟨hne, hp | hp⟩ := hmult h
  · intro i hi hlt
    rw [(hcox hne).1 hp] at hlt
    have hc : (cartanWeights k C).edgeConst a b = 1 := by
      rw [Weights.edgeConst, cartanWeights, ← Int.cast_mul, hp]; norm_num
    rw [hc]
    interval_cases i <;> norm_num [pairSeq]
  · intro i hi hlt
    rw [(hcox hne).2 hp] at hlt
    have hc : (cartanWeights k C).edgeConst a b = 1 / 3 := by
      rw [Weights.edgeConst, cartanWeights, ← Int.cast_mul, hp]; norm_num
    rw [hc]
    interval_cases i <;> norm_num [pairSeq]
  · rw [(hcox hne).1 hp,
      show (cartanWeights k C).edgeConst a b = 1 by
        rw [Weights.edgeConst, cartanWeights, ← Int.cast_mul, hp]; norm_num]
    norm_num [pairSeq]
  · rw [(hcox hne).2 hp,
      show (cartanWeights k C).edgeConst a b = 1 / 3 by
        rw [Weights.edgeConst, cartanWeights, ← Int.cast_mul, hp]; norm_num]
    norm_num [pairSeq]

end Soergel
