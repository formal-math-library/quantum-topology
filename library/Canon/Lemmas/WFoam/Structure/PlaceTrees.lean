import Canon.Lemmas.WFoam.Structure.TreeSeries
import Canon.Lemmas.WFoam.Eval.Series

/-!
# Trees and wheels drawn on some of the strands

Drawing strand `i` on strand `f i` renames the letters of trees and wheels by `f`.

## Main results

* `WFoamB.StrandWords.placeHom_treeMap`, `WFoamB.StrandWords.placeHom_wheelMap`.
* `WFoamB.StrandWords.placeSeries_treeSeries`, `WFoamB.StrandWords.placeSeries_wheelSum`.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)

namespace WFoamB

namespace StrandWords

variable {n m : ℕ} {K : Type*} [Field K] {f : Fin n → Fin m}

variable (K) in
/-- The renaming of the letters of polynomials. -/
noncomputable def renameLetters (f : Fin n → Fin m) :
    FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin m) :=
  FreeAlgebra.lift K fun i => FreeAlgebra.ι K (f i)

theorem renameLetters_basis (f : Fin n → Fin m) (v : List (Fin n)) :
    renameLetters K f (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) =
      FreeAlgebra.basisFreeMonoid K (Fin m) (FreeMonoid.ofList (v.map f)) := by
  simp only [renameLetters, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
    FreeMonoid.toList_ofList, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp

theorem renameLetters_mem_gradedPart (f : Fin n → Fin m) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ gradedPart K (Fin n) d) : renameLetters K f p ∈ gradedPart K (Fin m) d :=
  KV.lift_mem_of_mem_gradedPart
    (fun i => ⟨FreeAlgebra.ι K (f i), FreeAlgebra.ι_mem_gradedPart_one (f i)⟩) hp

theorem flatMap_collect (hf : Function.Injective f) (w : Fin n → List (ℕ ⊕ ℕ))
    (w' : Fin m → List (ℕ ⊕ ℕ)) (h₁ : ∀ i, w' (f i) = w i)
    (h₂ : ∀ q, (∀ i, f i ≠ q) → w' q = []) (q : Fin m) : (collect f q).flatMap w = w' q := by
  by_cases h : ∃ i, f i = q
  · obtain ⟨i, rfl⟩ := h
    rw [collect_apply hf, h₁, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [collect_of_notMem fun i hi => h ⟨i, hi⟩, h₂ q fun i hi => h ⟨i, hi⟩, List.flatMap_nil]

theorem tailWords_map (hf : Function.Injective f) (v : List (Fin n)) (L : ℕ) (i : Fin n) :
    StrandDiagram.tailWords (v.map f) L (f i) = StrandDiagram.tailWords v L i := by
  unfold StrandDiagram.tailWords
  congr 1
  refine List.filter_congr fun p _ => ?_
  rw [List.getElem?_map]
  rcases v[p]? with _ | x
  · simp
  · simp [hf.eq_iff]

theorem tailWords_map_of_ne (v : List (Fin n)) (L : ℕ) {q : Fin m} (hq : ∀ i, f i ≠ q) :
    StrandDiagram.tailWords (v.map f) L q = [] := by
  unfold StrandDiagram.tailWords
  rw [List.filter_eq_nil_iff.2 fun p _ => ?_, List.map_nil]
  rw [List.getElem?_map]
  rcases v[p]? with _ | x
  · simp
  · simp [hq x]

theorem wordsOn_map (hf : Function.Injective f) (l i : Fin n) (x : List (ℕ ⊕ ℕ)) :
    StrandDiagram.wordsOn (f l) x (f i) = StrandDiagram.wordsOn l x i := by
  unfold StrandDiagram.wordsOn
  by_cases h : i = l
  · rw [if_pos h, if_pos (congrArg f h)]
  · rw [if_neg h, if_neg fun e => h (hf e)]

theorem wordsOn_map_of_ne (l : Fin n) (x : List (ℕ ⊕ ℕ)) {q : Fin m} (hq : ∀ i, f i ≠ q) :
    StrandDiagram.wordsOn (f l) x q = [] :=
  if_neg fun e => hq l e.symm

theorem reword_tree (hf : Function.Injective f) (j : Fin n) (v : List (Fin n)) :
    (StrandDiagram.tree j v).reword (collect f) = StrandDiagram.tree (f j) (v.map f) := by
  refine Subtype.ext ?_
  rw [StrandDiagram.reword_val (isRewiring_collect f), (StrandDiagram.tree_val _ _).1,
    (StrandDiagram.tree_val _ _).1, List.length_map]
  funext q
  refine flatMap_collect hf _ (fun r => _ ++ _) (fun i => ?_) (fun r hr => ?_) q
  · rw [tailWords_map hf, wordsOn_map hf]
  · rw [tailWords_map_of_ne v _ hr, wordsOn_map_of_ne j _ hr]
    rfl

/-- A tree drawn on some of the strands. -/
theorem placeHom_treeMap (hf : Function.Injective f) (j : Fin n) (p : FreeAlgebra K (Fin n)) :
    ArrowAlgebra.placeHom K f hf (treeMap K j p) = treeMap K (f j) (renameLetters K f p) :=
  LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => by
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, renameLetters_basis,
        treeMap_basis, ArrowAlgebra.placeHom_of, reword_tree hf] :
    (ArrowAlgebra.placeHom K f hf).toLinearMap ∘ₗ treeMap K j =
      treeMap K (f j) ∘ₗ (renameLetters K f).toLinearMap) p

theorem reword_wheelTerm (hf : Function.Injective f) (u : List (Fin n)) (l : Fin n)
    {so : ℤ × List ℕ} (hso : so ∈ StrandDiagram.combOrders u.length) (x : List (ℕ ⊕ ℕ))
    (hx : x = so.2.map Sum.inr ++ [Sum.inl u.length] ∨
      x = Sum.inl u.length :: so.2.map Sum.inr) :
    (StrandDiagram.ofWord fun q => StrandDiagram.tailWords (u ++ [l]) u.length q ++
        StrandDiagram.wordsOn l x q).reword (collect f) =
      StrandDiagram.ofWord fun q => StrandDiagram.tailWords ((u ++ [l]).map f) u.length q ++
        StrandDiagram.wordsOn (f l) x q := by
  have hp : ((List.range u.length).map Sum.inl ++ x).Perm
      ((List.range (u.length + 1)).map Sum.inl ++ (List.range (u.length + 1)).map Sum.inr) := by
    rcases hx with rfl | rfl
    · exact StrandDiagram.wheel_letters_perm u hso
    · exact ((List.perm_append_singleton _ _).symm.append_left _).trans
        (StrandDiagram.wheel_letters_perm u hso)
  have hv : ArrowWord.IsValid (fun q => StrandDiagram.tailWords (u ++ [l]) u.length q ++
      StrandDiagram.wordsOn l x q) :=
    (StrandDiagram.isValid_tailWords_append (u ++ [l]) l (L := u.length) (by simp) hp).1.2
  have hv' : ArrowWord.IsValid (fun q => StrandDiagram.tailWords ((u ++ [l]).map f) u.length q ++
      StrandDiagram.wordsOn (f l) x q) :=
    (StrandDiagram.isValid_tailWords_append ((u ++ [l]).map f) (f l) (L := u.length) (by simp)
      hp).1.2
  refine Subtype.ext ?_
  rw [StrandDiagram.reword_val (isRewiring_collect f), StrandDiagram.ofWord_val hv,
    StrandDiagram.ofWord_val hv']
  funext q
  refine flatMap_collect hf _ (fun r => _ ++ _) (fun i => ?_) (fun r hr => ?_) q
  · rw [tailWords_map hf, wordsOn_map hf]
  · rw [tailWords_map_of_ne _ _ hr, wordsOn_map_of_ne l _ hr]
    rfl

/-- A wheel drawn on some of the strands. -/
theorem placeHom_wheelClass (hf : Function.Injective f) (v : List (Fin n)) :
    ArrowAlgebra.placeHom K f hf (wheelClass K v) = wheelClass K (v.map f) := by
  rcases List.eq_nil_or_concat v with rfl | ⟨u, l, rfl⟩
  · simp [wheelClass, StrandDiagram.wheelTerms]
  rw [List.concat_eq_append, wheelClass, wheelClass, map_list_sum, List.map_map,
    StrandDiagram.wheelTerms_append,
    show (u ++ [l]).map f = u.map f ++ [f l] by simp, StrandDiagram.wheelTerms_append,
    List.length_map, sum_map_flatMap, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun so hso => ?_)
  simp only [List.map_cons, List.map_nil, Function.comp_apply, map_smul, ArrowAlgebra.placeHom_of,
    reword_wheelTerm hf u l hso _ (Or.inl rfl), reword_wheelTerm hf u l hso _ (Or.inr rfl),
    show (u ++ [l]).map f = u.map f ++ [f l] by simp]

/-- A series of trees drawn on some of the strands. -/
theorem placeSeries_treeSeries (hf : Function.Injective f) {a : Fin n → KV.Ass K (Fin n)}
    {a' : Fin m → KV.Ass K (Fin m)}
    (h₁ : ∀ i d, component (gradedPart K (Fin m)) d (a' (f i)) =
      renameLetters K f (component (gradedPart K (Fin n)) d (a i)))
    (h₂ : ∀ q, (∀ i, f i ≠ q) → a' q = 0) :
    ArrowAlgebra.placeSeries K f hf (treeSeries a) = treeSeries a' := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_placeSeries, component_treeSeries, component_treeSeries, map_sum]
  simp only [placeHom_treeMap hf, ← h₁]
  refine ((Finset.sum_map Finset.univ ⟨f, hf⟩
    (fun q => treeMap K q (component (gradedPart K (Fin m)) d (a' q)))).symm.trans ?_)
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
  rw [h₂ q fun i hi => hq (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩), map_zero, map_zero]

variable [CharZero K]

omit [CharZero K] in
theorem placeHom_wheelMap (hf : Function.Injective f) (p : FreeAlgebra K (Fin n)) :
    ArrowAlgebra.placeHom K f hf (wheelMap K p) = wheelMap K (renameLetters K f p) :=
  LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => by
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, renameLetters_basis,
        wheelMap_basis, placeHom_wheelClass hf] :
    (ArrowAlgebra.placeHom K f hf).toLinearMap ∘ₗ wheelMap K =
      wheelMap K ∘ₗ (renameLetters K f).toLinearMap) p

/-- A series of wheels drawn on some of the strands. -/
theorem placeSeries_wheelSum (hf : Function.Injective f) {g : KV.Ass K (Fin n)}
    {g' : KV.Ass K (Fin m)} (h : ∀ d, component (gradedPart K (Fin m)) d g' =
      renameLetters K f (component (gradedPart K (Fin n)) d g)) :
    ArrowAlgebra.placeSeries K f hf (ArrowAlgebra.wheelsOfTr (KV.tr.mk g)) =
      ArrowAlgebra.wheelsOfTr (KV.tr.mk g') := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebra.component_placeSeries, component_wheelSum, component_wheelSum,
    placeHom_wheelMap hf, h]

end StrandWords

end WFoamB
