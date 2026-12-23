/-
Monomials in the generators of the nodes are independent modulo the radical of the form.
-/
import Canon.Lemmas.QuantumAffine.Transfer.BorelCoproduct
import Canon.Lemmas.QuantumAffine.Transfer.WordCoproduct

/-!
# The kernel of the evaluation of affine words

With a coproduct on the Borel algebra, a combination of words whose value is zero lies in the
radical of the form.

## Main statements

* `QuantumAffine.Loop.IsHopfSetting.mem_radical_of_evalRev_eq_zero`.
-/

open Module TensorProduct Finsupp

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C) in
/-- The weight and the degree of a multiset of nodes. -/
noncomputable def affineWeight (ν : Multiset (Option I)) : (I → ℤ) × ℤ :=
  ((ν.map (nodeRoot C)).sum, (ν.map nodeDegree).sum)

/-- The weight and degree of the letters of a word. -/
theorem affineWeight_coe (w : List (Option I)) :
    affineWeight C (w : Multiset (Option I)) =
      ((w.map (nodeRoot C)).sum, (w.map nodeDegree).sum) := by
  simp [affineWeight]

/-- Weight and degree determine a multiset of nodes. -/
theorem affineWeight_injective : Function.Injective (affineWeight C) := fun ν ν' => by
  refine Quotient.inductionOn₂ ν ν' fun w w' h => ?_
  rw [Multiset.quot_mk_to_coe, Multiset.quot_mk_to_coe, affineWeight_coe, affineWeight_coe,
    Prod.mk.injEq] at h
  exact coe_eq_of_weight_eq h.1 h.2

/-- Weight and degree of no node. -/
@[simp]
theorem affineWeight_zero : affineWeight C (0 : Multiset (Option I)) = 0 := by
  simp [affineWeight]

/-- The hypotheses on a datum of the affine diagram, a pair at the node `0` and a coproduct. -/
structure IsHopfSetting (D : CartanDatum (Option I)) (e₀ : borel C q) (f₀ : QuantumLoop C q)
    (Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q) : Prop where
  /-- The datum is of finite type. -/
  finite : C.IsFiniteType
  /-- The parameter is generic. -/
  generic : ¬ IsOfFinOrder q
  /-- The generators of the node `0`. -/
  nodePair : IsNodeZeroPair C q e₀ f₀
  /-- The coproduct. -/
  coproduct : IsBorelCoproduct e₀ Δ
  /-- The affine datum has the form of the lattice of finite weights. -/
  pairing_eq : ∀ o o', D.pairing o o' = C.form (nodeRoot C o) (C.toWeight (nodeRoot C o'))

variable {D : CartanDatum (Option I)} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}

/-- The finite root lattice as lattice datum of the affine diagram. -/
noncomputable def nodeLattice
    (hD : ∀ o o', D.pairing o o' = C.form (nodeRoot C o) (C.toWeight (nodeRoot C o'))) :
    LatticeDatum D (I → ℤ) :=
  ⟨(nodeRoot C, fun o => AddMonoidHom.mk' (fun μ => C.form μ (C.toWeight (nodeRoot C o)))
      fun μ ν => C.form_add_left μ ν _), fun i j => (hD i j).symm⟩

/-- The value of a word at the generators, read from the right, lies in its piece. -/
theorem prod_reverse_mem_borelPiece (hpair : IsNodeZeroPair C q e₀ f₀) (w : List (Option I)) :
    (w.reverse.map (nodeE C q e₀)).prod ∈
      borelPiece C q (affineWeight C (w : Multiset (Option I))) := by
  have h := prod_nodeE_mem_borelPiece hpair w.reverse
  rwa [List.map_reverse, List.map_reverse, List.map_reverse, List.sum_reverse, List.sum_reverse,
    ← List.map_reverse, ← affineWeight_coe] at h

/-- The value of an element of one weight lies in its piece. -/
theorem evalRev_mem_borelPiece (hpair : IsNodeZeroPair C q e₀ f₀) {ν : Multiset (Option I)}
    {x : List (Option I) →₀ ℂ} (hx : x ∈ Words.wt ℂ ν) :
    Words.evalRev (nodeE C q e₀) x ∈ borelPiece C q (affineWeight C ν) := by
  refine Submodule.mem_comap.1 (Words.wt_le_comap (Words.evalRev (nodeE C q e₀))
    (borelPiece C q (affineWeight C ν)) ν (fun w hw => ?_) hx)
  rw [Words.evalRev_single, one_smul, ← hw]
  exact prod_reverse_mem_borelPiece hpair w

omit [Fintype I] in
/-- The coefficient of a letter is the left derivation at the empty word. -/
theorem derL_apply_nil_eq (o : Option I) (y : List (Option I) →₀ ℂ) :
    Words.derL q D o y [] = y [o] := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single w c =>
    rw [Words.derL_single]
    rcases w with - | ⟨j, - | ⟨l, w⟩⟩
    · simp [Words.derLWord]
    · rcases eq_or_ne j o with rfl | h
      · simp [Words.derLWord]
      · simp [Words.derLWord, h]
    · rcases eq_or_ne j o with rfl | h
      · simp [Words.derLWord, Words.consL_apply_nil, Finsupp.single_eq_of_ne]
      · simp [Words.derLWord, h, Words.consL_apply_nil, Finsupp.single_eq_of_ne]

omit [Fintype I] in
/-- The left derivation is the part of the twisted coproduct with a single letter on the right. -/
theorem rid_map_lapply_singleton (o : Option I) (x : List (Option I) →₀ ℂ) :
    TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id (lapply [o]) (Words.comulW q D x)) =
      Words.derL q D o x := by
  conv_rhs => rw [← Words.comulW_counit (q := q) (C := D) (Words.derL q D o x), Words.comulW_derL,
    TensorProduct.map_map]
  rw [show (lapply [] : (List (Option I) →₀ ℂ) →ₗ[ℂ] ℂ) ∘ₗ Words.derL q D o = lapply [o] from
    LinearMap.ext (derL_apply_nil_eq o)]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The counit law on the left. -/
theorem lid_map_lapply_nil (x : List (Option I) →₀ ℂ) :
    TensorProduct.lid ℂ _ (TensorProduct.map (lapply []) LinearMap.id (Words.comulW q D x)) =
        x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    rw [Words.comulW_single, map_smul, map_smul]
    suffices h : TensorProduct.lid ℂ _ (TensorProduct.map (lapply []) LinearMap.id
        (Words.comulWWord q D w)) = single w 1 by rw [h, smul_single, smul_eq_mul, mul_one]
    induction w with
    | nil => simp [Words.comulWWord]
    | cons j w ih =>
      have key : ∀ z : (List (Option I) →₀ ℂ) ⊗[ℂ] (List (Option I) →₀ ℂ),
          TensorProduct.lid ℂ _ (TensorProduct.map (lapply []) LinearMap.id
              (Words.comulStep q D j z)) =
            Words.consL j (TensorProduct.lid ℂ _
              (TensorProduct.map (lapply []) LinearMap.id z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Words.comulStep_tmul, Words.consL_apply_nil]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [Words.comulWWord, key, ih, Words.consL_single]

namespace IsHopfSetting

variable (H : IsHopfSetting D e₀ f₀ Δ)
include H

/-- The index set is nonempty. -/
theorem nonempty : Nonempty I :=
  let ⟨_, j, _⟩ := H.nodePair
  ⟨j⟩

/-- **No generator of a node vanishes.** -/
theorem nodeE_ne_zero (o : Option I) : nodeE C q e₀ o ≠ 0 := by
  have hC := H.finite
  have hq := H.generic
  intro h
  cases o with
  | some i =>
    exact toLoop_x_pos_pow_ne_zero hC hq i 0 1 (by rw [pow_one]; exact congrArg Subtype.val h)
  | none =>
    obtain ⟨l, j, hpath, ⟨c, hc⟩, -, -⟩ := H.nodePair
    have hq' : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
    have hX : ∀ i, toLoop C q (x C q (-1) i 1) ≠ 0 := fun i => by
      simpa using toLoop_x_neg_pow_ne_zero hC hq i 1 1
    obtain ⟨-, h0, -⟩ :=
      (degreeOne_lowering (π := toLoop C q) toLoop_cHalf hC hq').foldr_F hC hX j l hpath.1
    have h1 : (c : ℂ) • toLoop C q (eZero C q l j) = 0 := by
      rw [← hc]
      exact congrArg Subtype.val h
    rw [smul_eq_zero, or_iff_right c.ne_zero, toLoop_eZero, Units.mul_left_eq_zero] at h1
    exact h0 h1

/-- The coproduct of the value of a combination of words times a monomial in the `k_i`. -/
theorem coproduct_evalRev_mul (x : List (Option I) →₀ ℂ) (a : I → ℤ) :
    Δ (Words.evalRev (nodeE C q e₀) x * kBorel C q a) =
      Words.evalPair (nodeLattice H.pairing_eq) (nodeE C q e₀) (kBorel C q)
          (Words.comulW q D x) * (kBorel C q a ⊗ₜ kBorel C q a) := by
  rw [map_mul, H.coproduct.kBorel, Words.map_evalRev_eq_evalPair (R := nodeLattice H.pairing_eq)
    (nodeE C q e₀) (kBorel C q) kBorel_add kBorel_zero
    (kBorel_mul_nodeE H.nodePair) Δ H.coproduct.nodeE]

/-- The part of a tensor of words whose second factor is one given letter. -/
theorem map_pieceProj_evalPair (o : Option I)
    (z : (List (Option I) →₀ ℂ) ⊗[ℂ] (List (Option I) →₀ ℂ)) :
    TensorProduct.map LinearMap.id (pieceProj C q (affineWeight C {o}))
        (Words.evalPair (nodeLattice H.pairing_eq) (nodeE C q e₀) (kBorel C q) z) =
      (Words.evalRev (nodeE C q e₀)
          (TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id (lapply [o]) z)) *
        kBorel C q (nodeRoot C o)) ⊗ₜ nodeE C q e₀ o := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, add_tmul, ha, hb]
  | tmul a b =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [tmul_add, map_add, add_mul, add_tmul, hb, hb']
    | single w c =>
      rw [Words.evalPair_tmul_single, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        pieceProj_of_mem_ite H.nodePair H.finite H.generic
          (prod_reverse_mem_borelPiece H.nodePair w)]
      rcases eq_or_ne w [o] with rfl | hw
      · simp [Words.rootSum, smul_tmul', nodeLattice, LatticeDatum.root]
      · have hne : affineWeight C (w : Multiset (Option I)) ≠ affineWeight C {o} := fun h =>
          hw (by simpa using affineWeight_injective h)
        rw [if_neg hne]
        simp [Finsupp.single_eq_of_ne hw.symm]

/-- **A combination of words of one weight with value zero lies in the radical.** -/
theorem mem_radical_of_evalRev_eq_zero {ν : Multiset (Option I)}
    {x : List (Option I) →₀ ℂ} (hx : x ∈ Words.wt ℂ ν)
    (h0 : Words.evalRev (nodeE C q e₀) x = 0) : x ∈ Words.radical q D := by
  induction hn : Multiset.card ν using Nat.strong_induction_on generalizing ν x with
  | _ n ih =>
  subst hn
  rw [Words.mem_radical]
  intro y
  rw [Words.form_symm]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', add_zero]
  | single w c =>
    rcases w with - | ⟨o, w⟩
    · rw [Words.form_nil]
      rcases eq_or_ne ν 0 with rfl | hν
      · have h1 : Words.evalRev (nodeE C q e₀) x = x [] • 1 := by
          conv_lhs => rw [Words.eq_single_nil_of_mem_wt_zero hx]
          simp
        rw [h0, eq_comm, smul_eq_zero] at h1
        rw [h1.resolve_right ?_, mul_zero]
        intro h
        exact H.nodeE_ne_zero none (by rw [← mul_one (nodeE C q e₀ none), h, mul_zero])
      · rw [Words.apply_nil_of_mem_wt hx hν, mul_zero]
    · rw [← Words.consL_single, Words.form_consL]
      by_cases ho : o ∈ ν
      · obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem ho
        have hder : Words.evalRev (nodeE C q e₀) (Words.derL q D o x) = 0 := by
          have h1 : Δ (Words.evalRev (nodeE C q e₀) x * kBorel C q 0) = 0 := by
            rw [h0, zero_mul, map_zero]
          rw [H.coproduct_evalRev_mul, kBorel_zero, ← Algebra.TensorProduct.one_def, mul_one] at h1
          have h2 := congrArg
            (TensorProduct.map LinearMap.id (pieceProj C q (affineWeight C {o}))) h1
          rw [H.map_pieceProj_evalPair, rid_map_lapply_singleton, map_zero] at h2
          obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ (H.nodeE_ne_zero o)
          have h3 := congrArg (TensorProduct.rid ℂ _)
            (congrArg (TensorProduct.map LinearMap.id φ) h2)
          simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul,
            map_zero, smul_eq_zero, hφ, false_or] at h3
          calc Words.evalRev (nodeE C q e₀) (Words.derL q D o x)
              = Words.evalRev (nodeE C q e₀) (Words.derL q D o x) * kBorel C q (nodeRoot C o) *
                  kBorel C q (-nodeRoot C o) := by rw [mul_assoc, kBorel_mul_neg, mul_one]
            _ = 0 := by rw [h3, zero_mul]
        have hrad := ih (Multiset.card ν') (by simp) (Words.derL_mem_wt q D hx) hder rfl
        rw [Words.form_symm, (Words.mem_radical q D).1 hrad, mul_zero]
      · rw [Words.derL_eq_zero_of_notMem q D hx ho, map_zero, mul_zero]

end IsHopfSetting

end QuantumGroup.QuantumAffine.Loop
