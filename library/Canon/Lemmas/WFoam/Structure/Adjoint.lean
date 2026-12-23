import Canon.Lemmas.WFoam.Structure.TreeSeriesExp
import Canon.Lemmas.WFoam.StrandMap.Switch
import Canon.Lemmas.WFoam.Eval.Series
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# The adjoint of trees and wheels

Reversing all strands, with a sign for every tail (the map `*` of Bar-Natan–Dancso II,
Section 4.5), is antimultiplicative, fixes the wheels and sends the upper trees to minus the
lower trees. So `V V*` of `V = e^b e^{uD}` is the exponential of the wheels `2 b - j(D)`.

## Main definitions

* `WFoamB.StrandWords.adjoint`: the map `*`, on arrow diagrams.

## Main results

* `WFoamB.StrandWords.adjoint_treeMap`, `WFoamB.StrandWords.adjoint_wheelMap`.
* `WFoamB.StrandWords.adjointSeries_exp`: `*` commutes with the exponential.
* `WFoamB.StrandWords.vertex_mul_adjointSeries`: the product `V V*`.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Reversing words -/

/-- The words of all strands read downwards. -/
def revWords (w : Words n) : Words n := fun i => FreeMonoid.ofList (toLists w i).reverse

theorem revWords_mul (w w' : Words n) : revWords (w * w') = revWords w' * revWords w := by
  funext i
  change FreeMonoid.ofList (toLists (w * w') i).reverse = _
  rw [toLists_mul, List.reverse_append, FreeMonoid.ofList_append]
  rfl

theorem revWords_point (i : Fin n) (x : Letter) : revWords (point i x) = point i x := by
  funext k
  change FreeMonoid.ofList (toLists (point i x) k).reverse = point i x k
  conv_rhs => rw [show point i x k = FreeMonoid.ofList (toLists (point i x) k) from rfl]
  rw [toLists_point]
  split_ifs <;> rfl

theorem letters_revWords_perm (w : Words n) : (letters (revWords w)).Perm (letters w) :=
  List.Perm.flatMap_left _ fun i _ => List.reverse_perm (toLists w i)

variable (K) in
/-- Reverse all strands, with the sign `-1` for every tail. -/
noncomputable def adjoint : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n :=
  ArrowAlgebra.switchStrands K (fun _ => true) ∘ₗ
    (ArrowAlgebra.tailSign K fun _ => true).toLinearMap

theorem countP_isLeft_ends (D : StrandDiagram n) :
    (ArrowWord.ends D.1).countP Sum.isLeft = D.degree := by
  refine ((D.2 : (ArrowWord.ends D.1).Perm _).countP_eq _).trans ?_
  change ((List.range D.degree).flatMap _).countP _ = D.degree
  have h : ∀ l : List ℕ, (l.flatMap fun a => [Sum.inl a, Sum.inr a]).countP
      (Sum.isLeft : ℕ ⊕ ℕ → Bool) = l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.countP_append, ih]; simp [List.countP_cons, Nat.add_comm]
  exact (h _).trans List.length_range

theorem adjoint_of (D : StrandDiagram n) :
    adjoint K (ArrowAlgebra.of K D) =
      (-1 : K) ^ D.degree • ArrowAlgebra.of K (D.reverseOn fun _ => true) := by
  have h1 : StrandDiagram.tailsOn (fun _ => true) D = D.degree := by
    unfold StrandDiagram.tailsOn
    rw [List.filter_eq_self.2 fun i _ => rfl]
    exact countP_isLeft_ends D
  have h2 : Even (StrandDiagram.endsOn (fun _ => true) D) := by
    unfold StrandDiagram.endsOn
    rw [List.filter_eq_self.2 fun i _ => rfl]
    refine ⟨D.degree, ((D.2 : (ArrowWord.ends D.1).Perm _).length_eq).trans ?_⟩
    change ((List.range D.degree).flatMap _).length = _
    have h : ∀ l : List ℕ, (l.flatMap fun a => [Sum.inl a, Sum.inr a] : List (ℕ ⊕ ℕ)).length =
        l.length + l.length := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, ih]; omega
    exact (h _).trans (by rw [List.length_range])
  rw [adjoint, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ArrowAlgebra.tailSign_of, map_smul,
    ArrowAlgebra.switchStrands_of, h1, h2.neg_one_pow, one_smul]

theorem adjoint_wordClass (w : Words n) :
    adjoint K (wordClass K w) =
      (-1 : K) ^ (letters w).countP Sum.isLeft • wordClass K (revWords w) := by
  by_cases hc : Complete w
  swap
  · rw [wordClass_of_not_complete K hc, wordClass_of_not_complete K
      (mt (complete_iff_of_perm (letters_revWords_perm w)).1 hc), map_zero, smul_zero]
  have hv := isValid_number hc
  have hc' : Complete (revWords w) := (complete_iff_of_perm (letters_revWords_perm w)).2 hc
  have he : ArrowWord.rename (number w) (toLists (revWords w)) =
      fun i => (ArrowWord.rename (number w) (toLists w) i).reverse := by
    funext i
    exact List.map_reverse
  have hv' : ArrowWord.IsValid (ArrowWord.rename (number w) (toLists (revWords w))) := by
    rw [he]
    have h := StrandDiagram.reverseOn_val (fun _ => true)
      (show StrandDiagram n from ⟨_, hv⟩)
    simp only [if_true] at h
    exact h ▸ (StrandDiagram.reverseOn (fun _ => true) (show StrandDiagram n from ⟨_, hv⟩)).2
  have hdeg : (StrandDiagram.ofWord (ArrowWord.rename (number w) (toLists w))).degree =
      (letters w).countP Sum.isLeft := by
    rw [← countP_isLeft_ends, StrandDiagram.ofWord_val hv, letters_rename, List.countP_map]
    exact List.countP_congr fun x _ => by cases x <;> simp
  rw [wordClass_eq_of_rename K hc' (number w) hv', wordClass_eq_of_rename K hc (number w) hv,
    adjoint_of, hdeg]
  congr 2
  refine Subtype.ext ?_
  rw [StrandDiagram.reverseOn_val, StrandDiagram.ofWord_val hv, StrandDiagram.ofWord_val hv', he]
  rfl

variable (K) in
/-- Reverse all strands of combinations of words, with the sign `-1` for every tail. -/
noncomputable def revAlg : WordAlg K n →ₗ[K] WordAlg K n :=
  Finsupp.linearCombination K (fun w : Words n => MonoidAlgebra.single (revWords w)
    ((-1 : K) ^ (letters w).countP Sum.isLeft)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem revAlg_single (w : Words n) (r : K) :
    revAlg K (MonoidAlgebra.single w r) =
      MonoidAlgebra.single (revWords w) (r * (-1) ^ (letters w).countP Sum.isLeft) := by
  simp [revAlg, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem adjoint_cls (x : WordAlg K n) : adjoint K (cls K x) = cls K (revAlg K x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w r =>
    rw [cls_single, map_smul, adjoint_wordClass, revAlg_single, cls_single, smul_smul]

theorem revAlg_mul (x y : WordAlg K n) : revAlg K (x * y) = revAlg K y * revAlg K x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, mul_add, hx, hx']
  | single w r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, add_mul, hy, hy']
    | single w' r' =>
      rw [MonoidAlgebra.single_mul_single, revAlg_single, revAlg_single, revAlg_single,
        MonoidAlgebra.single_mul_single, revWords_mul, (letters_mul_perm w w').countP_eq,
        List.countP_append, pow_add]
      congr 1
      ring

theorem revAlg_tail (i : Fin n) (a : ℕ) : revAlg K (tail K i a) = -tail K i a := by
  rw [tail, revAlg_single, revWords_point, letters_point, ← MonoidAlgebra.single_neg]
  simp

theorem revAlg_head (i : Fin n) (a : ℕ) : revAlg K (head K i a) = head K i a := by
  rw [head, revAlg_single, revWords_point, letters_point]
  simp

theorem revAlg_one : revAlg K (1 : WordAlg K n) = 1 := by
  rw [MonoidAlgebra.one_def, revAlg_single, letters_one,
    show revWords (1 : Words n) = 1 from funext fun _ => rfl]
  simp

theorem revAlg_tailProd (c : ℕ → Fin n) (l : List ℕ) :
    revAlg K (tailProd K c l) = (-1 : K) ^ l.length • tailProd K c l.reverse := by
  induction l with
  | nil => rw [tailProd_nil, revAlg_one, List.reverse_nil, tailProd_nil]; simp
  | cons a l ih =>
    rw [tailProd_cons, revAlg_mul, ih, revAlg_tail, List.reverse_cons, tailProd_append,
      tailProd_cons, tailProd_nil, mul_one, List.length_cons, pow_succ, mul_smul, neg_one_smul,
      smul_mul_assoc, mul_neg]

/-- Reversed brackets of heads. -/
theorem revAlg_heads (i : Fin n) {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) :
    revAlg K (heads K i X) = -((-1 : K) ^ S.card • heads K i X) := by
  induction hX with
  | gen a => rw [heads_gen, revAlg_head, Finset.card_singleton, pow_one, neg_one_smul, neg_neg]
  | @br S T X Y hd _ _ hX hY =>
    rw [map_br, br, map_sub, revAlg_mul, revAlg_mul, hX, hY, Finset.card_union_of_disjoint hd,
      pow_add, mul_smul]
    simp only [neg_mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub, neg_sub]
    simp only [smul_smul, mul_comm]
  | zero S => simp
  | add _ _ h h' => rw [map_add, map_add, h, h', smul_add, neg_add]
  | smul r _ h => rw [map_smul, map_smul, h, smul_comm, smul_neg]

/-! ### The adjoint of trees and wheels -/

/-- The adjoint of a tree is minus the lowered tree. -/
theorem adjoint_treeMap {d : ℕ} {p : FreeAlgebra K (Fin n)} (hp : p ∈ lieColour K n d)
    (j : Fin n) : adjoint K (treeMap K j p) = -lowerMap K j p := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p q _ _ h h' => simp only [map_add, h, h', neg_add]
  | smul r p _ h => simp only [map_smul, h, smul_neg]
  | mem p hp =>
    obtain ⟨S, c, X, -, hX, rfl⟩ := hp
    rw [← cls_treeRep c j hX, adjoint_cls, treeRep, revAlg_mul, revAlg_heads j hX,
      revAlg_tailProd, Finset.length_toList, neg_mul, smul_mul_smul_comm, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul, map_neg,
      cls_lowerTree c j hX (List.reverse_perm _)]

/-- The adjoint is antimultiplicative. -/
theorem adjoint_mul (x y : ArrowAlgebra K n) :
    adjoint K (x * y) = adjoint K y * adjoint K x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, mul_add, ha, hb]
  | hof r D =>
    induction y using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, add_mul, ha, hb]
    | hof r' E =>
      simp only [map_smul, smul_mul_smul_comm, mul_comm r r']
      congr 1
      set w : Words n := fun i => FreeMonoid.ofList (D.1 i) with hw
      set σ : ℕ → ℕ := (· + D.degree)
      set w' : Words n := relabelHom σ fun i => FreeMonoid.ofList (E.1 i)
      have hσ : Function.Injective σ := fun a b h => Nat.add_right_cancel h
      have eD : wordClass K w = ArrowAlgebra.of K D := wordClass_diagram K D
      have eE : wordClass K w' = ArrowAlgebra.of K E := by
        rw [wordClass_relabelHom hσ]
        exact wordClass_diagram K E
      have hcD : Complete w := ⟨ArrowWord.IsValid.nodup D.2, fun a =>
        (ArrowWord.IsValid.mem_ends D.2 (Sum.inl a)).trans
          (ArrowWord.IsValid.mem_ends D.2 (Sum.inr a)).symm⟩
      have hcE : Complete w' := by
        refine ⟨?_, fun a => ?_⟩
        · rw [letters_relabelHom]
          exact (ArrowWord.IsValid.nodup E.2).map (hσ.sumMap hσ)
        · rw [letters_relabelHom]
          constructor <;> intro ha <;> obtain ⟨z, hz, e⟩ := List.mem_map.1 ha <;> cases z <;>
            simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq] at e <;> subst e
          · exact List.mem_map.2 ⟨_, (ArrowWord.IsValid.mem_ends E.2 (Sum.inr _)).2
              ((ArrowWord.IsValid.mem_ends E.2 (Sum.inl _)).1 hz), rfl⟩
          · exact List.mem_map.2 ⟨_, (ArrowWord.IsValid.mem_ends E.2 (Sum.inl _)).2
              ((ArrowWord.IsValid.mem_ends E.2 (Sum.inr _)).1 hz), rfl⟩
      have hd : ∀ a, Sum.inl a ∈ letters w → Sum.inl a ∉ letters w' := by
        intro a ha hb
        rw [letters_relabelHom] at hb
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hb
        cases z with
        | inr b => simp at e
        | inl b =>
          obtain rfl : b + D.degree = a := Sum.inl.inj e
          exact absurd ((ArrowWord.IsValid.mem_ends D.2 (Sum.inl _)).1 ha)
            (Nat.not_lt.2 (Nat.le_add_left _ _))
      have hcD' : Complete (revWords w) :=
        (complete_iff_of_perm (letters_revWords_perm w)).2 hcD
      have hcE' : Complete (revWords w') :=
        (complete_iff_of_perm (letters_revWords_perm w')).2 hcE
      rw [← eD, ← eE, ← wordClass_mul K hcD hcE hd, adjoint_wordClass, adjoint_wordClass,
        adjoint_wordClass, revWords_mul, (letters_mul_perm w w').countP_eq, List.countP_append,
        wordClass_mul K hcE' hcD' fun a ha hb => hd a ((letters_revWords_perm w).mem_iff.1 hb)
          ((letters_revWords_perm w').mem_iff.1 ha),
        smul_mul_smul_comm, ← pow_add, Nat.add_comm]

variable [CharZero K]

/-- The adjoint fixes the wheels. -/
theorem adjoint_wheelClass (v : List (Fin n)) : adjoint K (wheelClass K v) = wheelClass K v := by
  rcases List.eq_nil_or_concat v with rfl | ⟨v₀, x, rfl⟩
  · simp [wheelClass, StrandDiagram.wheelTerms]
  rw [List.concat_eq_append]
  obtain ⟨c, w, hw, -, -, e⟩ := exists_colour_list (fun _ => x) ∅ (v₀ ++ [x])
  obtain ⟨u, a', rfl, eu, ea⟩ := List.map_eq_append_iff.1 e
  obtain ⟨a, rfl, -⟩ := List.map_eq_singleton_iff.1 ea
  obtain ⟨hu, -, hua⟩ := List.nodup_append.1 hw
  have hau : a ∉ u := fun h => hua a h a (List.mem_singleton_self a) rfl
  rw [← e, ← wheelWord_eq hw c, wheelWord, adjoint_cls, revAlg_mul, revAlg_tailProd, br, map_sub,
    revAlg_mul, revAlg_mul, revAlg_tail, revAlg_heads _ (lieOn_comb hw),
    Finset.card_insert_of_notMem (by simpa using hau), List.toFinset_card_of_nodup hu, neg_mul_neg,
    neg_mul_neg]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, smul_smul, ← pow_add]
  rw [show u.length + (u.length + 1) = 2 * u.length + 1 by omega, pow_succ, pow_mul, neg_one_sq,
    one_pow, one_mul, neg_one_smul, ← map_neg, ← neg_mul, neg_sub, ← br]
  have w' := cls_wheel_tailProd (lieOn_comb (K := K) hw) (Finset.mem_insert_self a _) c (c a)
    (l := u.reverse) (by simpa using hau) 1 1
  have p := cls_tailProd_perm (List.reverse_perm u) c (K := K) 1
    (br (heads K (c a) (comb K u a)) (tail K (c a) a))
  rw [one_mul, one_mul] at p
  rw [one_mul, mul_one, br, map_sub, sub_eq_zero] at w'
  rw [w', p]

/-- The adjoint fixes the wheels. -/
theorem adjoint_wheelMap (p : FreeAlgebra K (Fin n)) : adjoint K (wheelMap K p) = wheelMap K p :=
  LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => by
      obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
      simp only [LinearMap.comp_apply, wheelMap_basis, adjoint_wheelClass] :
    adjoint K ∘ₗ wheelMap K = wheelMap K) p

/-! ### The series -/

variable (K) in
/-- The adjoint on series. -/
noncomputable def adjointSeries (X : ArrowAlgebra.Series K n) : ArrowAlgebra.Series K n :=
  ArrowAlgebra.switchSeries K (fun _ => true) (ArrowAlgebra.tailSignSeries K (fun _ => true) X)

omit [CharZero K] in
theorem component_adjointSeries (X : ArrowAlgebra.Series K n) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (adjointSeries K X) =
      adjoint K (component (ArrowAlgebra.degreePart K n) d X) := by
  rw [adjointSeries, ArrowAlgebra.component_switchSeries, ArrowAlgebra.component_tailSignSeries]
  rfl

omit [CharZero K] in
theorem adjointSeries_mul (X Y : ArrowAlgebra.Series K n) :
    adjointSeries K (X * Y) = adjointSeries K Y * adjointSeries K X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_adjointSeries, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, adjoint_mul, component_adjointSeries]

omit [CharZero K] in
theorem adjointSeries_one : adjointSeries K (1 : ArrowAlgebra.Series K n) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_adjointSeries, GradedCompletion.component_one]
  split_ifs
  · have h : cls K (1 : WordAlg K n) = (1 : ArrowAlgebra K n) := by
      rw [MonoidAlgebra.one_def, cls_single, one_smul]
      exact (wordClass_diagram K (1 : StrandDiagram n)).trans
        (by rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one])
    rw [← h, adjoint_cls, revAlg_one]
  · exact map_zero _

/-- The adjoint commutes with the exponential. -/
theorem adjointSeries_exp (X : ArrowAlgebra.Series K n) :
    adjointSeries K (exp X) = exp (adjointSeries K X) := by
  have hpow : ∀ m : ℕ, adjointSeries K (X ^ m) = adjointSeries K X ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, adjointSeries_one]
    | succ m ih => rw [pow_succ, adjointSeries_mul, ih, pow_succ']
  refine GradedCompletion.ext fun d => ?_
  rw [component_adjointSeries, GradedCompletion.component_exp, GradedCompletion.component_exp,
    map_sum]
  simp only [map_smul, ← component_adjointSeries, hpow]

omit [CharZero K] in
/-- The adjoint of a series of trees is minus the lowered trees. -/
theorem adjointSeries_treeSeries {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) :
    adjointSeries K (treeSeries a) = -lowerSeries a := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_adjointSeries, component_treeSeries, map_neg, component_lowerSeries, map_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => adjoint_treeMap (component_mem_lieColour (ha j) d) j

/-- The adjoint fixes a series of wheels. -/
theorem adjointSeries_wheelSum (b : KV.tr K (Fin n)) :
    adjointSeries K (ArrowAlgebra.wheelsOfTr b) = ArrowAlgebra.wheelsOfTr b := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  refine GradedCompletion.ext fun d => ?_
  rw [component_adjointSeries, component_wheelSum, adjoint_wheelMap]

/-- The product of `V = e^b e^{uD}` with its adjoint. -/
theorem vertex_mul_adjointSeries {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) (b : KV.tr K (Fin n)) :
    exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a) *
        adjointSeries K (exp (ArrowAlgebra.wheelsOfTr b) * exp (treeSeries a)) =
      exp (ArrowAlgebra.wheelsOfTr ((2 : K) • b - KV.jac a)) := by
  have hneg : ∀ k, (-a) k ∈ KV.lie K (Fin n) := fun k => neg_mem (ha k)
  have hu := GradedCompletion.mem_degreeGE.1 (treeSeries_mem_degreeGE_one ha) 0 Nat.one_pos
  have hw : ∀ x : KV.tr K (Fin n),
      component (ArrowAlgebra.degreePart K n) 0 (ArrowAlgebra.wheelsOfTr x) = 0 := fun x =>
    GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one x) 0 Nat.one_pos
  obtain ⟨f, hf⟩ := KV.tr.mk_surjective (KV.jac (-a))
  obtain ⟨E, hE⟩ := KV.tr.exists_tanExp_lift a
  have hjac : E (KV.jac (-a)) = -KV.jac a := by
    have h := KV.jac_add_smul a 1 (-1) (E := E) (by simpa using hE)
    rw [add_neg_cancel, zero_smul, KV.jac_zero, one_smul] at h
    rw [show ((-1 : K) • a) = -a from funext fun i => neg_one_smul K (a i)] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hmid : exp (treeSeries a) * exp (-lowerSeries a) =
      exp (ArrowAlgebra.wheelsOfTr (-KV.jac a)) := by
    have hc : exp (treeSeries a) * exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) =
        exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.tanExp a f))) * exp (treeSeries a) := by
      have h := GradedCompletion.exp_mul_eq_expOp_adLeft_mul_exp (treeSeries_mem_degreeGE_one ha)
        (exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)))
      rw [h, GradedCompletion.expOp_exp (GradedCompletion.adLeft_mul _)
        (GradedCompletion.raisesDegree_adLeft (treeSeries_mem_degreeGE_one ha)) (hw _),
        KV.tanExp_eq_expOp]
      congr 2
      exact (GradedCompletion.map_expOp (T := ArrowAlgebra.wheelsOfTr ∘ₗ KV.tr.mk)
        (fun _ _ h => wheelSum_mk_mem_degreeGE h) (KV.raisesDegree_tupleDer_completion a)
        (fun g => wheelSum_tupleDer ha g) f).symm
    rw [← map_neg, exp_lowerSeries hneg, map_neg treeSeries, ← hf, ← mul_assoc, hc, mul_assoc,
      GradedCompletion.exp_mul_exp_neg hu, mul_one, ← hE, hf, hjac]
  have hcomm : ∀ x y : KV.tr K (Fin n),
      Commute (ArrowAlgebra.wheelsOfTr x) (ArrowAlgebra.wheelsOfTr y) := fun x y => by
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, lie_wheelSum_wheelSum]
  rw [adjointSeries_mul, adjointSeries_exp, adjointSeries_exp, adjointSeries_treeSeries ha,
    adjointSeries_wheelSum, mul_assoc, ← mul_assoc (exp (treeSeries a)), hmid,
    ← GradedCompletion.exp_add (hw _) (hw _) (hcomm _ _), ← map_add,
    ← GradedCompletion.exp_add (hw _) (hw _) (hcomm _ _), ← map_add, two_smul]
  congr 2
  abel

end StrandWords

end WFoamB
