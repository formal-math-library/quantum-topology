import Canon.Lemmas.WFoam.StrandMap.Fold

/-!
# The fold on wheels and trees

Tails move freely on a stretch without heads, so the fold of a wheel or of a tree depends on
the word only through its image under `x₀ ↦ -x`, `x₁ ↦ x`. Lie polynomials of degree at least
two have the image zero.

## Main results

* `WFoamB.StrandWords.fold_wheelMap`: the fold of wheels.
* `WFoamB.StrandWords.fold_treeMap_eq_zero`: the trees of degree at least two fold to zero.
-/

namespace WFoamB

open Diagram

namespace StrandWords

attribute [local instance] LieRing.ofAssociativeRing

open StrandDiagram (tailWords wordsOn)
open ArrowAlgebra (fold foldLin)

variable {K : Type*} [Field K]

/-- A stretch of tails on one strand may be permuted. -/
theorem of_eq_of_perm_middle {D D' : StrandDiagram 1} (A B : List Letter) {l l' : List ℕ}
    (hl : l.Perm l') (h : D.1 0 = A ++ l.map Sum.inl ++ B)
    (h' : D'.1 0 = A ++ l'.map Sum.inl ++ B) :
    ArrowAlgebra.of K D = ArrowAlgebra.of K D' := by
  let a : Words 1 := fun _ => FreeMonoid.ofList A
  let b : Words 1 := fun _ => FreeMonoid.ofList B
  have hE : ∀ (E : StrandDiagram 1) (u : List ℕ), E.1 0 = A ++ u.map Sum.inl ++ B →
      ArrowAlgebra.of K E = wordClass K (a * tailWord (fun _ => (0 : Fin 1)) u * b) := by
    intro E u hu
    rw [← wordClass_diagram]
    refine congrArg (wordClass K) (funext fun i => ?_)
    apply FreeMonoid.toList.injective
    change E.1 i = toLists (a * tailWord (fun _ => (0 : Fin 1)) u * b) i
    rw [toLists_mul, toLists_mul, toLists_tailWord, Subsingleton.elim i 0, hu]
    simp [a, b, toLists]
  have e := cls_tailProd_perm hl (fun _ => (0 : Fin 1)) (K := K) (MonoidAlgebra.single a 1)
    (MonoidAlgebra.single b 1)
  simpa only [tailProd_eq_single, MonoidAlgebra.single_mul_single, mul_one, cls_single, one_smul,
    ← hE D l h, ← hE D' l' h'] using e

variable [CharZero K]

/-- The fold depends on a stretch of tails at the start of the strands through its size and the
number of the tails on the first strand. -/
theorem fold_of_eq_of_perm_tails {D D' : StrandDiagram 2} {T T' : Fin 2 → List ℕ}
    (X : Fin 2 → List Letter) (h : ∀ i, D.1 i = (T i).map Sum.inl ++ X i)
    (h' : ∀ i, D'.1 i = (T' i).map Sum.inl ++ X i) (hp : (T 0 ++ T 1).Perm (T' 0 ++ T' 1)) :
    fold K (ArrowAlgebra.of K D) =
      (-1 : K) ^ ((T 0).length + (T' 0).length) • fold K (ArrowAlgebra.of K D') := by
  have hf : ∀ (E : StrandDiagram 2) (U : Fin 2 → List ℕ), (∀ i, E.1 i = (U i).map Sum.inl ++ X i) →
      ∃ F : StrandDiagram 1, F.1 0 = (X 0).reverse ++ ((U 0).reverse ++ U 1).map Sum.inl ++ X 1 ∧
        fold K (ArrowAlgebra.of K E) =
          (-1 : K) ^ ((U 0).length + (X 0).length) • ArrowAlgebra.of K F := by
    intro E U hU
    refine ⟨(E.reverseOn ![true, false]).reword ![[0, 1]], ?_, ?_⟩
    · rw [StrandDiagram.reword_val ArrowAlgebra.isRewiring_foldRewire,
        StrandDiagram.reverseOn_val]
      simp [hU, List.map_append]
    · change ArrowAlgebra.foldLin K _ = _
      rw [foldLin, LinearMap.comp_apply, ArrowAlgebra.switchStrands_of, map_smul,
        ArrowAlgebra.reword_of]
      simp [StrandDiagram.endsOn, List.finRange_succ, List.filter_cons, hU]
  obtain ⟨F, hF, e⟩ := hf D T h
  obtain ⟨F', hF', e'⟩ := hf D' T' h'
  have hl : ((T 0).reverse ++ T 1).Perm ((T' 0).reverse ++ T' 1) :=
    (((List.reverse_perm _).append_right _).trans hp).trans
      ((List.reverse_perm _).symm.append_right _)
  rw [e, e', of_eq_of_perm_middle _ _ hl hF hF', smul_smul, ← pow_add,
    show (T 0).length + (T' 0).length + ((T' 0).length + (X 0).length) =
      ((T 0).length + (X 0).length) + ((T' 0).length + (T' 0).length) by omega,
    pow_add _ ((T 0).length + (X 0).length),
    (Even.neg_one_pow ⟨_, rfl⟩ : (-1 : K) ^ ((T' 0).length + (T' 0).length) = 1), mul_one]

variable (K) in
/-- The letters after folding: the first strand runs backwards. -/
noncomputable def foldLetters : FreeAlgebra K (Fin 2) →ₐ[K] FreeAlgebra K (Fin 1) :=
  FreeAlgebra.lift K ![-FreeAlgebra.ι K 0, FreeAlgebra.ι K 0]

omit [CharZero K] in
theorem foldLetters_basis (v : List (Fin 2)) :
    foldLetters K (FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList v)) =
      (-1 : K) ^ v.count 0 •
        FreeAlgebra.basisFreeMonoid K (Fin 1) (FreeMonoid.ofList (List.replicate v.length 0)) := by
  simp only [foldLetters, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
    FreeMonoid.toList_ofList, map_list_prod, List.map_map, List.map_replicate, List.prod_replicate]
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ' (FreeAlgebra.ι K (0 : Fin 1))]
    fin_cases a <;> simp [pow_succ]

omit [CharZero K] in
theorem length_filter_range_getElem? (v : List (Fin 2)) (a : Fin 2) :
    ((List.range v.length).filter fun p => v[p]? = some a).length = v.count a := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append, List.count_append, ← ih]
    congr 1
    · exact congrArg List.length (List.filter_congr fun p hp => by
        rw [List.getElem?_append_left (List.mem_range.1 hp)])
    · simp [List.count_singleton, List.filter_cons]
      split_ifs <;> simp_all

/-- The lists of tails of a word and of the word without `0` have the same content. -/
theorem filter_tails_perm (v : List (Fin 2)) {L : ℕ} (hL : L ≤ v.length) :
    (((List.range L).filter fun p => v[p]? = some 0) ++
      (List.range L).filter fun p => v[p]? = some 1).Perm (List.range L) := by
  rw [List.filter_congr (p := fun p => decide (v[p]? = some 1))
    (q := fun p => !decide (v[p]? = some 0)) fun p hp => ?_]
  · exact List.filter_append_perm _ _
  · obtain ⟨x, hx⟩ : ∃ x, v[p]? = some x :=
      ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le (List.mem_range.1 hp) hL)⟩
    rw [hx]
    fin_cases x <;> simp

/-- The fold of a diagram with the tails of a word below other ends. -/
theorem fold_of_tailWords {D D' : StrandDiagram 2} (v : List (Fin 2)) {L : ℕ} (hL : L ≤ v.length)
    (X : Fin 2 → List Letter) (h : ∀ i, D.1 i = tailWords v L i ++ X i)
    (h' : ∀ i, D'.1 i = tailWords (List.replicate v.length 1) L i ++ X i) :
    fold K (ArrowAlgebra.of K D) =
      (-1 : K) ^ ((List.range L).filter fun p => v[p]? = some 0).length •
        fold K (ArrowAlgebra.of K D') := by
  have e0 : ((List.range L).filter fun p => (List.replicate v.length (1 : Fin 2))[p]? = some 0) =
      [] :=
    List.filter_eq_nil_iff.2 fun p hp => by
      simp [lt_of_lt_of_le (List.mem_range.1 hp) hL]
  have e := fold_of_eq_of_perm_tails (K := K) X
    (T := fun i => (List.range L).filter fun p => v[p]? = some i)
    (T' := fun i => (List.range L).filter fun p => (List.replicate v.length (1 : Fin 2))[p]? = some i)
    h h' ((filter_tails_perm v hL).trans
      (filter_tails_perm _ (by rwa [List.length_replicate])).symm)
  rwa [e0, List.length_nil, Nat.add_zero] at e

/-- The fold of a tree depends on the folded word. -/
theorem fold_of_tree (j : Fin 2) (v : List (Fin 2)) :
    fold K (ArrowAlgebra.of K (StrandDiagram.tree j v)) = (-1 : K) ^ v.count 0 •
      fold K (ArrowAlgebra.of K (StrandDiagram.tree j (List.replicate v.length 1))) := by
  rw [← length_filter_range_getElem? v 0]
  exact fold_of_tailWords v le_rfl (wordsOn j ((List.range v.length).map Sum.inr))
    (fun i => congrFun (StrandDiagram.tree_val j v).1 i)
    fun i => by rw [(StrandDiagram.tree_val j _).1, List.length_replicate]

theorem fold_placeHom_one (x : ArrowAlgebra K 1) :
    fold K (ArrowAlgebra.placeHom K ![1] (Function.injective_of_subsingleton _) x) = x := by
  change foldLin K _ = x
  rw [foldLin, LinearMap.comp_apply, ArrowAlgebra.switchStrands_placeHom,
    show ((![true, false] : Fin 2 → Bool) ∘ ![1]) = fun _ => false by decide,
    ArrowAlgebra.switchStrands_false, ArrowAlgebra.placeHom_apply, ArrowAlgebra.reword_reword']
  exact (ArrowAlgebra.reword_congr _ (by decide) x).trans (ArrowAlgebra.reword_id' x)

theorem fold_placeHom_zero (x : ArrowAlgebra K 1) :
    fold K (ArrowAlgebra.placeHom K ![0] (Function.injective_of_subsingleton _) x) =
      ArrowAlgebra.switchStrands K (fun _ => true) x := by
  change foldLin K _ = _
  rw [foldLin, LinearMap.comp_apply, ArrowAlgebra.switchStrands_placeHom,
    show ((![true, false] : Fin 2 → Bool) ∘ ![0]) = fun _ => true by decide,
    ArrowAlgebra.placeHom_apply, ArrowAlgebra.reword_reword']
  exact (ArrowAlgebra.reword_congr _ (by decide) _).trans (ArrowAlgebra.reword_id' _)

omit [CharZero K] in
theorem tailSign_of_all {n : ℕ} (D : StrandDiagram n) :
    ArrowAlgebra.tailSign K (fun _ => true) (ArrowAlgebra.of K D) =
      (-1 : K) ^ D.degree • ArrowAlgebra.of K D := by
  rw [ArrowAlgebra.tailSign_of, StrandDiagram.tailsOn, List.filter_eq_self.2 fun i _ => rfl]
  exact congrArg (fun k : ℕ => (-1 : K) ^ k • _) (countP_isLeft_ends D)

/-- Reversing all strands multiplies a wheel by the sign of its length. -/
theorem switchStrands_wheelClass {n : ℕ} (v : List (Fin n)) :
    ArrowAlgebra.switchStrands K (fun _ => true) (wheelClass K v) =
      (-1 : K) ^ v.length • wheelClass K v := by
  have ht : ArrowAlgebra.tailSign K (fun _ => true) (wheelClass K v) =
      (-1 : K) ^ v.length • wheelClass K v := by
    rw [wheelClass, map_list_sum, List.smul_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [Function.comp_apply, Function.comp_apply, map_smul, tailSign_of_all,
      degree_wheelTerms v t ht, smul_comm]
  have h : adjoint K (wheelClass K v) = wheelClass K v := adjoint_wheelClass v
  rw [adjoint, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ht, map_smul] at h
  conv_rhs => rw [← h]
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- The fold of a wheel. -/
theorem fold_wheelClass (v : List (Fin 2)) :
    fold K (wheelClass K v) =
      (-1 : K) ^ v.count 0 • wheelClass K (List.replicate v.length (0 : Fin 1)) := by
  have h1 : ∀ u : List (Fin 2), fold K (wheelClass K (u ++ [1])) = (-1 : K) ^ u.count 0 •
      fold K (wheelClass K (List.replicate (u.length + 1) (1 : Fin 2))) := by
    intro u
    rw [List.replicate_succ', wheelClass, wheelClass, map_list_sum, map_list_sum, List.map_map,
      List.map_map, StrandDiagram.wheelTerms_append, StrandDiagram.wheelTerms_append,
      List.length_replicate, sum_map_flatMap, sum_map_flatMap, List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun so hso => ?_)
    have hp := StrandDiagram.wheel_letters_perm u hso
    have hp' := ((List.perm_append_singleton (Sum.inl u.length)
      (so.2.map Sum.inr : List Letter)).symm.append_left
        ((List.range u.length).map Sum.inl)).trans hp
    have hterm : ∀ x : List Letter, ((List.range u.length).map Sum.inl ++ x).Perm
        ((List.range (u.length + 1)).map Sum.inl ++ (List.range (u.length + 1)).map Sum.inr) →
        fold K (ArrowAlgebra.of K (StrandDiagram.ofWord fun q =>
          tailWords (u ++ [1]) u.length q ++ wordsOn 1 x q)) =
          (-1 : K) ^ u.count 0 • fold K (ArrowAlgebra.of K (StrandDiagram.ofWord fun q =>
            tailWords (List.replicate u.length (1 : Fin 2) ++ [1]) u.length q ++
              wordsOn 1 x q)) := by
      intro x hx
      have e : ((List.range u.length).filter fun p => (u ++ [1])[p]? = some 0).length =
          u.count 0 := by
        rw [← length_filter_range_getElem?]
        exact congrArg List.length (List.filter_congr fun p hp => by
          rw [List.getElem?_append_left (List.mem_range.1 hp)])
      rw [← e]
      refine fold_of_tailWords (u ++ [1]) (by simp) (wordsOn 1 x) (fun i => ?_) fun i => ?_
      · rw [StrandDiagram.ofWord_val
          (StrandDiagram.isValid_tailWords_append (u ++ [1]) 1 (L := u.length) (by simp) hx).1.2]
      · rw [StrandDiagram.ofWord_val (StrandDiagram.isValid_tailWords_append
          (List.replicate u.length (1 : Fin 2) ++ [1]) 1 (L := u.length) (by simp) hx).1.2,
          List.length_append, List.length_singleton, List.replicate_succ']
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, map_smul, smul_add, hterm _ hp, hterm _ hp', smul_comm ((-1 : K) ^ u.count 0)]
  have h2 : ∀ d, fold K (wheelClass K (List.replicate d (1 : Fin 2))) =
      wheelClass K (List.replicate d (0 : Fin 1)) := fun d => by
    have e := fold_placeHom_one (wheelClass K (List.replicate d (0 : Fin 1)))
    rwa [placeHom_wheelClass (Function.injective_of_subsingleton _), List.map_replicate] at e
  by_cases hv : (1 : Fin 2) ∈ v
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
    have e : (s ++ 1 :: t).rotate (s.length + 1) = t ++ s ++ [1] := by
      rw [show s ++ 1 :: t = (s ++ [1]) ++ t by simp,
        show s.length + 1 = (s ++ [(1 : Fin 2)]).length by simp, List.rotate_append_length_eq,
        List.append_assoc]
    rw [← wheelClass_rotate (s ++ 1 :: t) (s.length + 1), e, h1, h2]
    congr 1
    · simp [List.count_append, Nat.add_comm]
    · simp [Nat.add_comm, Nat.add_left_comm]
  · have e : v = List.replicate v.length 0 := List.eq_replicate_of_mem fun x hx => by
      fin_cases x
      · rfl
      · exact absurd hx hv
    have e' := fold_placeHom_zero (wheelClass K (List.replicate v.length (0 : Fin 1)))
    rw [placeHom_wheelClass (Function.injective_of_subsingleton _), List.map_replicate,
      switchStrands_wheelClass, List.length_replicate] at e'
    conv_lhs => rw [e]
    rw [e, List.count_replicate_self]
    simpa using e'

/-- **The fold of wheels.** -/
theorem fold_wheelMap (p : FreeAlgebra K (Fin 2)) :
    fold K (wheelMap K p) = wheelMap K (foldLetters K p) :=
  LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin 2)).ext fun w => by
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, wheelMap_basis, foldLetters_basis,
        map_smul, fold_wheelClass] :
    (fold K).toLinearMap ∘ₗ wheelMap K = wheelMap K ∘ₗ (foldLetters K).toLinearMap) p

/-- The fold of a tree with a homogeneous word depends on the folded word. -/
theorem fold_treeMap (j : Fin 2) :
    ∃ M : FreeAlgebra K (Fin 1) →ₗ[K] ArrowAlgebra K 1, ∀ p : FreeAlgebra K (Fin 2),
      fold K (treeMap K j p) = M (foldLetters K p) := by
  let M : FreeAlgebra K (Fin 1) →ₗ[K] ArrowAlgebra K 1 :=
    (FreeAlgebra.basisFreeMonoid K (Fin 1)).constr K fun v =>
      fold K (ArrowAlgebra.of K (StrandDiagram.tree j
        (List.replicate (FreeMonoid.toList v).length 1)))
  suffices h : (fold K).toLinearMap ∘ₗ treeMap K j = M ∘ₗ (foldLetters K).toLinearMap from
    ⟨M, fun p => LinearMap.congr_fun h p⟩
  refine (FreeAlgebra.basisFreeMonoid K (Fin 2)).ext fun w => ?_
  obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, treeMap_basis, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, foldLetters_basis, map_smul, Module.Basis.constr_basis,
    FreeMonoid.toList_ofList, List.length_replicate, fold_of_tree]

omit [CharZero K] in
/-- The folded Lie polynomials are multiples of the letter. -/
theorem exists_foldLetters_eq_smul {p : FreeAlgebra K (Fin 2)} (hp : p ∈ liePolynomials K 2) :
    ∃ c : K, foldLetters K p = c • FreeAlgebra.ι K 0 := by
  refine exists_eq_smul_ι_of_mem_liePolynomials_one ?_
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [foldLetters, FreeAlgebra.lift_ι_apply]
    fin_cases i
    · exact neg_mem (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩)
    · exact LieSubalgebra.subset_lieSpan ⟨0, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact SMulMemClass.smul_mem r hx
  | lie x y _ _ hx hy =>
    have e : foldLetters K ⁅x, y⁆ = ⁅foldLetters K x, foldLetters K y⁆ := by
      simp [Ring.lie_def]
    rw [e]
    exact LieSubalgebra.lie_mem _ hx hy

omit [CharZero K] in
theorem foldLetters_mem_gradedPart {d : ℕ} {p : FreeAlgebra K (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin 2) d) :
    foldLetters K p ∈ FreeAlgebra.gradedPart K (Fin 1) d := by
  let x : Fin 2 → FreeAlgebra.gradedPart K (Fin 1) 1 :=
    ![⟨-FreeAlgebra.ι K 0, neg_mem (FreeAlgebra.ι_mem_gradedPart_one 0)⟩,
      ⟨FreeAlgebra.ι K 0, FreeAlgebra.ι_mem_gradedPart_one 0⟩]
  have e : foldLetters K = FreeAlgebra.lift K fun i => (x i : FreeAlgebra K (Fin 1)) :=
    congrArg _ (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [e]
  exact KV.lift_mem_of_mem_gradedPart x hp

/-- The trees of degree at least two fold to zero. -/
theorem fold_treeMap_eq_zero {d : ℕ} (hd : d ≠ 1) {p : FreeAlgebra K (Fin 2)}
    (hl : p ∈ liePolynomials K 2) (hg : p ∈ FreeAlgebra.gradedPart K (Fin 2) d) (j : Fin 2) :
    fold K (treeMap K j p) = 0 := by
  obtain ⟨M, hM⟩ := fold_treeMap (K := K) j
  obtain ⟨c, hc⟩ := exists_foldLetters_eq_smul hl
  have h := FreeAlgebra.repr_eq_zero_of_mem_gradedPart (foldLetters_mem_gradedPart hg)
    (w := FreeMonoid.of (0 : Fin 1)) (by rw [FreeMonoid.length_of]; exact Ne.symm hd)
  have e : FreeAlgebra.basisFreeMonoid K (Fin 1) (FreeMonoid.of 0) = FreeAlgebra.ι K 0 := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [hc, map_smul, ← e, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h
  rw [hM, hc, h, zero_smul, map_zero]

end StrandWords

end WFoamB
