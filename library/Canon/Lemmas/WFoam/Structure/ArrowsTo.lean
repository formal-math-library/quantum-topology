import Canon.Lemmas.WFoam.Structure.PlaceTrees
import Canon.Lemmas.WFoam.Structure.TreeSeriesExp
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# Trees and wheels against the arrows to a further strand

On `n + 1` strands the arrows from the first `n` strands to the last one generate a free
algebra, by evaluating noncommutative series at them. Trees on the first `n` strands act on it
by their tangential automorphism and wheels on these strands commute with it; this is the
algebra of the R4 equation (Bar-Natan–Dancso II, Section 4.5).

## Main definitions

* `WFoamB.StrandWords.arrowsTo`: the arrows from the first strands to the last one.

## Main results

* `WFoamB.StrandWords.placeSeries_exp_treeSeries_mul_evalGen`: trees act by their automorphism.
* `WFoamB.StrandWords.placeSeries_vertex_mul_evalGen`: so does `e^b e^{uD}`.
-/

open GradedCompletion (component exp adLeft)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The arrow from strand `i` to the last strand. -/
noncomputable def arrowsTo (i : Fin n) : ArrowAlgebra.degreePart K (n + 1) 1 :=
  ⟨treeMap K (Fin.last n) (FreeAlgebra.ι K i.castSucc),
    treeMap_mem_degreePart (FreeAlgebra.ι_mem_gradedPart_one _) _⟩

/-- The partial map of strands that forgets the last one. -/
def forgetLast (n : ℕ) : Fin (n + 1) → Option (Fin n) :=
  Fin.lastCases none some

theorem strandSum_forgetLast (l : Fin n) :
    strandSum K (forgetLast n) l = Ass.gen l.castSucc := by
  unfold strandSum
  rw [Finset.sum_eq_single l.castSucc]
  · intro i hi hne
    obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
    induction i using Fin.lastCases with
    | last => simp [forgetLast] at hi
    | cast i =>
      simp only [forgetLast, Fin.lastCases_castSucc, Option.some.injEq] at hi
      exact absurd (by rw [hi]) hne
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [forgetLast]⟩) h

theorem component_subst_forgetLast (f : Ass K (Fin n)) (d : ℕ) :
    component (gradedPart K (Fin (n + 1))) d (subst (strandSum K (forgetLast n)) f) =
      renameLetters K Fin.castSucc (component (gradedPart K (Fin n)) d f) := by
  have h : strandSum K (forgetLast n) = fun l : Fin n =>
      FreeAlgebra.lift K (Ass.gen : Fin (n + 1) → Ass K (Fin (n + 1)))
        (FreeAlgebra.ι K l.castSucc) := funext fun l => by
    rw [strandSum_forgetLast, FreeAlgebra.lift_ι_apply]
  rw [h]
  exact Ass.component_subst_lift_gen (fun l => FreeAlgebra.ι_mem_gradedPart_one _) f d

/-- A series of trees on the first strands, drawn among one more. -/
theorem placeSeries_treeSeries_castSucc (a : Fin n → Ass K (Fin n)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) (treeSeries a) =
      treeSeries (ins (forgetLast n) a) := by
  refine placeSeries_treeSeries (Fin.castSucc_injective n) (fun i d => ?_) fun q hq => ?_
  · rw [ins_apply_of_eq_some a (l := i) (by simp [forgetLast]), component_subst_forgetLast]
  · induction q using Fin.lastCases with
    | last => exact ins_apply_of_eq_none a (by simp [forgetLast])
    | cast q => exact absurd rfl (hq q)

theorem ins_forgetLast_mem_lie {a : Fin n → Ass K (Fin n)} (ha : ∀ k, a k ∈ lie K (Fin n))
    (k : Fin (n + 1)) : ins (forgetLast n) a k ∈ lie K (Fin (n + 1)) := by
  induction k using Fin.lastCases with
  | last =>
    rw [ins_apply_of_eq_none a (by simp [forgetLast])]
    exact LieSubalgebra.zero_mem _
  | cast i =>
    rw [ins_apply_of_eq_some a (l := i) (by simp [forgetLast]), mem_lie_iff]
    intro d
    rw [component_subst_forgetLast]
    refine LieSubalgebra.lieSpan_induction (R := K) (p := fun p _ =>
      renameLetters K Fin.castSucc p ∈ liePolynomials K (n + 1)) ?_ ?_ ?_ ?_ ?_
      (mem_lie_iff.1 (ha i) d)
    · rintro _ ⟨j, rfl⟩
      rw [renameLetters, FreeAlgebra.lift_ι_apply]
      exact LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
    · simp
    · intro p q _ _ hp hq
      rw [map_add]
      exact LieSubalgebra.add_mem _ hp hq
    · intro r p _ hp
      rw [map_smul]
      exact LieSubalgebra.smul_mem _ r hp
    · intro p q _ _ hp hq
      rw [Ring.lie_def, map_sub, map_mul, map_mul]
      exact LieSubalgebra.lie_mem _ hp hq

/-- A derivation that moves only the last letter kills the series in the first letters. -/
theorem tupleDer_single_last_subst (g : Ass K (Fin (n + 1))) (f : Ass K (Fin n)) :
    tupleDer (Pi.single (Fin.last n) g) (subst (strandSum K (forgetLast n)) f) = 0 := by
  have hs : ∀ l, tupleDer (Pi.single (Fin.last n) g) (Ass.gen (l : Fin n).castSucc) = 0 := fun l => by
    rw [tupleDer_gen, Pi.single_eq_of_ne (Fin.castSucc_ne_last l), mul_zero, zero_mul, sub_zero]
  refine LinearMap.congr_fun (linearMap_ext_of_lift_gen
    (T := tupleDer (Pi.single (Fin.last n) g) ∘ₗ subst (strandSum K (forgetLast n))) (T' := 0)
    (fun _ _ h => tupleDer_mem_degreeGE _ (subst_mem_degreeGE _ h))
    (fun _ _ _ => Submodule.zero_mem _) fun p => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, subst_one,
      tupleDer_one, smul_zero]
  | grade1 l =>
    rw [FreeAlgebra.lift_ι_apply, subst_gen_of_coeff_nil (coeff_nil_strandSum _ l),
      strandSum_forgetLast, hs]
  | mul p q hp hq => rw [map_mul, subst_mul, tupleDer_mul, hp, hq, zero_mul, mul_zero, add_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]

/-- Trees on one strand multiply as their words when the later tails avoid that strand. -/
theorem treeMap_basis_append {m : ℕ} (j : Fin m) (v v' : List (Fin m)) (hv' : j ∉ v') :
    treeMap K j (FreeAlgebra.basisFreeMonoid K (Fin m) (FreeMonoid.ofList (v ++ v'))) =
      treeMap K j (FreeAlgebra.basisFreeMonoid K (Fin m) (FreeMonoid.ofList v)) *
        treeMap K j (FreeAlgebra.basisFreeMonoid K (Fin m) (FreeMonoid.ofList v')) := by
  obtain ⟨c, u, hu, -, -, e⟩ := exists_colour_list (fun _ => j) ∅ (v ++ v')
  obtain ⟨u₁, u₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨h₁, h₂, hd⟩ := List.nodup_append.1 hu
  have hc : ∀ l : List ℕ, l.Nodup → Complete (tailWord c l * headWord j l) := fun l hl =>
    complete_of_letters_eq (S := l.toFinset) (by
      rw [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_tailWord,
        letters_headWord, endsOf, List.toFinset_val, hl.dedup])
  rw [← e, treeMap_basis, treeMap_basis, treeMap_basis, ← wordClass_tree hu c j,
    ← wordClass_tree h₁ c j, ← wordClass_tree h₂ c j,
    ← wordClass_mul K (hc u₁ h₁) (hc u₂ h₂) fun b hb hb' => by
      rw [← Multiset.mem_coe, Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add,
        letters_tailWord, letters_headWord] at hb hb'
      simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_coe, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hb hb'
      exact hd b hb b hb' rfl]
  congr 1
  have hcm : Commute (headWord j u₁) (tailWord c u₂) := by
    unfold headWord tailWord
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact commute_lift_point (fun e => hv' (List.mem_map.2 ⟨b, hb, e.symm⟩)) _ _
  rw [show tailWord c (u₁ ++ u₂) = tailWord c u₁ * tailWord c u₂ by
      rw [tailWord, List.map_append, List.prod_append]; rfl,
    show headWord j (u₁ ++ u₂) = headWord j u₁ * headWord j u₂ by
      rw [headWord, FreeMonoid.ofList_append, map_mul]; rfl,
    mul_assoc, mul_assoc, ← mul_assoc (headWord j u₁), hcm.eq, ← mul_assoc (tailWord c u₂)]

/-- The value of a series at the arrows to the last strand is its trees with head there. -/
theorem treeSeries_single_last_eq_evalGen (f : Ass K (Fin n)) :
    treeSeries (Pi.single (Fin.last n) (subst (strandSum K (forgetLast n)) f)) =
      Ass.evalGen (arrowsTo K) f := by
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen, component_treeSeries, Finset.sum_eq_single (Fin.last n)
    (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, component_subst_forgetLast]
  refine LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => ?_ :
    treeMap K (Fin.last n) ∘ₗ (renameLetters K Fin.castSucc).toLinearMap =
      (FreeAlgebra.lift K fun i => (arrowsTo K i : ArrowAlgebra K (n + 1))).toLinearMap) _
  obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [renameLetters_basis]
  conv_rhs => rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
    FreeMonoid.toList_ofList, map_list_prod, List.map_map]
  induction v with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, treeMap_basis]
    change ArrowAlgebra.of K _ = 1
    rw [show StrandDiagram.tree (Fin.last n) ([] : List (Fin (n + 1))) = 1 from Subtype.ext (by
        rw [(StrandDiagram.tree_val _ _).1]
        funext q
        simp [StrandDiagram.tailWords, StrandDiagram.wordsOn]
        rfl),
      ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one]
  | cons i v ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, Function.comp_apply,
      FreeAlgebra.lift_ι_apply, ← List.singleton_append, treeMap_basis_append _ _ _ (fun h => by
        obtain ⟨k, -, e⟩ := List.mem_map.1 h
        exact Fin.castSucc_ne_last k e)]
    congr 1
    change treeMap K (Fin.last n) _ = treeMap K (Fin.last n) (FreeAlgebra.ι K i.castSucc)
    congr 1
    simp [FreeAlgebra.basisFreeMonoid_apply]

theorem evalGen_arrowsTo_gen (i : Fin n) :
    Ass.evalGen (arrowsTo K) (Ass.gen i) =
      treeSeries (Pi.single (Fin.last n) (Ass.gen i.castSucc)) := by
  rw [← treeSeries_single_last_eq_evalGen, subst_gen_of_coeff_nil (coeff_nil_strandSum _ i),
    strandSum_forgetLast]

variable [CharZero K]

/-- Trees on the first strands act on the arrows to the last one by their automorphism. -/
theorem placeSeries_exp_treeSeries_mul_evalGen {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (g : Ass K (Fin n)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n) (exp (treeSeries a)) *
        Ass.evalGen (arrowsTo K) g =
      Ass.evalGen (arrowsTo K) (tanExp a g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
          (exp (treeSeries a)) := by
  have hu := treeSeries_mem_degreeGE_one (ins_forgetLast_mem_lie ha)
  have hx : ∀ i, adLeft (treeSeries (ins (forgetLast n) a))
      (Ass.evalGen (arrowsTo K) (Ass.gen i)) =
      Ass.evalGen (arrowsTo K) (Ass.gen i * a i - a i * Ass.gen i) := by
    intro i
    have e := lie_treeSeries (ins_forgetLast_mem_lie ha)
      (b := Pi.single (Fin.last n) (Ass.gen i.castSucc)) fun k => by
        induction k using Fin.lastCases with
        | last => rw [Pi.single_eq_same]; exact gen_mem_lie _
        | cast k =>
          rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
          exact LieSubalgebra.zero_mem _
    rw [evalGen_arrowsTo_gen]
    refine e.trans ?_
    rw [← tupleDer_gen, ← treeSeries_single_last_eq_evalGen]
    congr 1
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [Pi.single_eq_same, Pi.single_eq_same, ins_apply_of_eq_none a (by simp [forgetLast]),
        map_zero, mul_zero, zero_mul, sub_zero, sub_zero, add_zero, ← strandSum_forgetLast i,
        ← tupleDer_ins_subst, subst_gen_of_coeff_nil (coeff_nil_strandSum _ i)]
    | cast k =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last k),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last k),
        ins_apply_of_eq_some a (l := k) (by simp [forgetLast]), tupleDer_single_last_subst,
        map_zero, mul_zero, zero_mul, sub_zero, add_zero]
  have hpl : ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
      (exp (treeSeries a)) = exp (treeSeries (ins (forgetLast n) a)) := by
    rw [← placeSeries_treeSeries_castSucc]
    exact GradedCompletion.map_exp _ _ _
  rw [hpl, GradedCompletion.exp_mul_eq_expOp_adLeft_mul_exp hu, tanExp_eq_expOp]
  congr 1
  exact (GradedCompletion.map_expOp (T := (Ass.evalGen (arrowsTo K)).toLinearMap)
    (fun _ _ h => Ass.evalGen_mem_degreeGE _ h) (raisesDegree_tupleDer_completion a)
    (fun f => (apply_evalGen_eq_evalGen_tupleDer (arrowsTo K) a
      (GradedCompletion.adLeft_mul _) (GradedCompletion.raisesDegree_adLeft hu) hx f).symm) g).symm

/-- Wheels on the first strands commute with the arrows to the last one. -/
theorem commute_placeSeries_wheelSum_evalGen (b : tr K (Fin n)) (g : Ass K (Fin n)) :
    Commute (ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
      (ArrowAlgebra.wheelsOfTr b)) (Ass.evalGen (arrowsTo K) g) := by
  obtain ⟨f, rfl⟩ := tr.mk_surjective b
  rw [placeSeries_wheelSum (Fin.castSucc_injective n) (component_subst_forgetLast f)]
  set w := ArrowAlgebra.wheelsOfTr (tr.mk (subst (strandSum K (forgetLast n)) f))
  have hw : w ∈ GradedCompletion.degreeGE (ArrowAlgebra.degreePart K (n + 1)) 1 :=
    wheelSum_mem_degreeGE_one _
  have hx : ∀ i, adLeft w (Ass.evalGen (arrowsTo K) (Ass.gen i)) =
      Ass.evalGen (arrowsTo K) (Ass.gen i * (0 : Fin n → Ass K (Fin n)) i -
        (0 : Fin n → Ass K (Fin n)) i * Ass.gen i) := by
    intro i
    have e := lie_treeSeries_wheelSum (a := Pi.single (Fin.last n) (Ass.gen i.castSucc))
      (fun k => by
        induction k using Fin.lastCases with
        | last => rw [Pi.single_eq_same]; exact gen_mem_lie _
        | cast k =>
          rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
          exact LieSubalgebra.zero_mem _) (subst (strandSum K (forgetLast n)) f)
    rw [tupleDer_single_last_subst, map_zero, map_zero, Ring.lie_def, sub_eq_zero] at e
    rw [evalGen_arrowsTo_gen, GradedCompletion.adLeft_apply, ← e, sub_self]
    simp
  have h := apply_evalGen_eq_evalGen_tupleDer (arrowsTo K) (0 : Fin n → Ass K (Fin n))
    (GradedCompletion.adLeft_mul w) (GradedCompletion.raisesDegree_adLeft hw) hx g
  rw [tupleDer_zero, LinearMap.zero_apply, map_zero, GradedCompletion.adLeft_apply,
    sub_eq_zero] at h
  exact h

/-- The vertex value `e^b e^{uD}` acts on the arrows to a further strand by `e^D`. -/
theorem placeSeries_vertex_mul_evalGen {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (b : tr K (Fin n)) (g : Ass K (Fin n)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
        (exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a)) * Ass.evalGen (arrowsTo K) g =
      Ass.evalGen (arrowsTo K) (tanExp a g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
          (exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a)) := by
  have hb : component (ArrowAlgebra.degreePart K (n + 1)) 0
      (ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
        (ArrowAlgebra.wheelsOfTr b)) = 0 := by
    rw [ArrowAlgebra.component_placeSeries,
      GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one b) 0 Nat.one_pos, map_zero]
  have hc : Commute (ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
      (exp (ArrowAlgebra.wheelsOfTr b))) (Ass.evalGen (arrowsTo K) (tanExp a g)) := by
    rw [show ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective n)
        (exp (ArrowAlgebra.wheelsOfTr b)) = exp (ArrowAlgebra.placeSeries K Fin.castSucc
          (Fin.castSucc_injective n) (ArrowAlgebra.wheelsOfTr b)) from
      GradedCompletion.map_exp _ _ _]
    exact GradedCompletion.commute_exp_left hb (commute_placeSeries_wheelSum_evalGen b _)
  rw [map_mul, mul_assoc, placeSeries_exp_treeSeries_mul_evalGen ha, ← mul_assoc, hc.eq, mul_assoc]

end StrandWords

end WFoamB
