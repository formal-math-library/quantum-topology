/-
The weight spaces of the idempotented quantum group inside `f ⊗ f`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedLeadingTerm
import Canon.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Lemmas.QuantumGroup.LusztigTwisted
import Canon.QuantumGroup.IdempotentedCanonical

/-!
# The filtration of a weight space of `U̇` and its image in `f ⊗ f`

For `u ↦ u (1 ⊗ 1)` the products `E_v F_u 1_ζ` with `u` shorter than `m` and of weight `μ - ζ`
span exactly the preimage of the tensors `a ⊗ b` of homogeneous elements of weights `ν`, `ν'`
with `ν'` of degree less than `m` and `ζ + ν - ν' = μ`.

## Main definitions and results

* `QuantumGroup.Udot.TensorRep.layerSpan`: the span of these tensors.
* `QuantumGroup.Udot.TensorRep.layerWords`: the span of these products.
* `QuantumGroup.Udot.TensorRep.map_layerWords`: the second is mapped onto the first.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The tensors `a ⊗ b` of homogeneous elements of weights `ν`, `ν'` with `ζ + ν = μ + ν'` and
`ν'` of degree less than `m`: their span. -/
noncomputable def layerSpan (ζ μ : X) (m : ℕ) :
    Submodule (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span (RatFunc ℚ) {t | ∃ (ν ν' : I →₀ ℕ) (a b : LusztigAlgebraB C),
    a ∈ LusztigAlgebraB.weightSpace C ν ∧ b ∈ LusztigAlgebraB.weightSpace C ν' ∧ ν'.degree < m ∧
    ζ + Finsupp.linearCombination ℕ α ν = μ + Finsupp.linearCombination ℕ α ν' ∧
    t = a ⊗ₜ[RatFunc ℚ] b}

/-- The span of the products `E_v F_u 1_ζ` of weight `μ - ζ` with `u` shorter than `m`. -/
noncomputable def layerWords (ζ μ : X) (m : ℕ) :
    Submodule (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate ζ) :=
  Submodule.span (RatFunc ℚ) {z | ∃ v u : List I, u.length < m ∧
    ζ + wt α (sortedWord 1 v u) = μ ∧
    z = mkFrom C α h (RatFunc ℚ) indeterminate ζ (word (RatFunc ℚ) (sortedWord 1 v u))}

theorem layerSpan_zero (ζ μ : X) : layerSpan C α ζ μ 0 = ⊥ := by
  rw [layerSpan, Submodule.span_eq_bot]
  rintro _ ⟨_, _, _, _, -, -, hd, -⟩
  exact absurd hd (Nat.not_lt_zero _)

theorem layerSpan_mono (ζ μ : X) {m m' : ℕ} (hm : m ≤ m') :
    layerSpan C α ζ μ m ≤ layerSpan C α ζ μ m' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨ν, ν', a, b, ha, hb, hd, hw, rfl⟩
  exact ⟨ν, ν', a, b, ha, hb, hd.trans_le hm, hw, rfl⟩

theorem layerWords_mono (ζ μ : X) {m m' : ℕ} (hm : m ≤ m') :
    layerWords C α h ζ μ m ≤ layerWords C α h ζ μ m' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨v, u, hu, hw, rfl⟩
  exact ⟨v, u, hu.trans_le hm, hw, rfl⟩

theorem layerWords_le_homSubmodule (ζ μ : X) (m : ℕ) :
    layerWords C α h ζ μ m ≤ homSubmodule C α h (RatFunc ℚ) indeterminate ζ μ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, u, -, hw, rfl⟩
  exact Submodule.subset_span ⟨_, hw, rfl⟩

/-- Every element of the weight space lies in a step of the filtration. -/
theorem exists_mem_layerWords (ζ μ : X) {z : From C α h (RatFunc ℚ) indeterminate ζ}
    (hz : z ∈ homSubmodule C α h (RatFunc ℚ) indeterminate ζ μ) :
    ∃ m, z ∈ layerWords C α h ζ μ m :=
  sortedWord_induction C α h (RatFunc ℚ) indeterminate ζ μ 1
    (P := fun z => ∃ m, z ∈ layerWords C α h ζ μ m)
    (fun v u hw => ⟨u.length + 1, Submodule.subset_span ⟨v, u, Nat.lt_succ_self _, hw, rfl⟩⟩)
    ⟨0, zero_mem _⟩
    (fun _ _ ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨max m m', add_mem
      (layerWords_mono C α h ζ μ (le_max_left m m') hm)
      (layerWords_mono C α h ζ μ (le_max_right m m') hm')⟩)
    (fun c _ ⟨m, hm⟩ => ⟨m, Submodule.smul_mem _ c hm⟩) hz

/-- The weight of a sorted word is that of its first list minus that of its second. -/
theorem wt_sortedWord_add (v u : List I) :
    wt α (sortedWord 1 v u) + Finsupp.linearCombination ℕ α (LusztigFree.weight u) =
      Finsupp.linearCombination ℕ α (LusztigFree.weight v) := by
  induction v with
  | nil =>
    induction u with
    | nil => simp [sortedWord, wt, LusztigFree.weight_nil]
    | cons j u ih =>
      rw [sortedWord_nil_cons, wt_cons, LusztigFree.weight_cons, map_add,
        Finsupp.linearCombination_single, one_smul, Units.val_neg, Units.val_one, neg_one_smul]
      rw [← ih]
      abel
  | cons i v ih =>
    rw [sortedWord_cons, wt_cons, LusztigFree.weight_cons, map_add,
      Finsupp.linearCombination_single, one_smul, Units.val_one, one_smul, ← ih, add_assoc]

/-- `τ_i⁻¹` preserves the weight spaces. -/
theorem twistInv_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) : LusztigAlgebraB.twistInv C i x ∈ LusztigAlgebraB.weightSpace C ν := by
  refine LusztigAlgebraB.weightSpace_induction C
    (P := fun x => LusztigAlgebraB.twistInv C i x ∈ LusztigAlgebraB.weightSpace C ν) (fun w hw => ?_)
    (by rw [map_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.1 (LusztigFree.twistInv_word_mem_span C i w)
  rw [twistInv_mk, ← hc, map_smul]
  exact Submodule.smul_mem _ c (hw ▸ mk_word_mem_weightSpace C w)

/-- `E_i` applied to `a ⊗ b` is `θ_i a ⊗ b` modulo tensors with a shorter second factor. -/
theorem eOp_tmul_sub_mem_layerSpan (ζ μ : X) (i : I) {ν ν' : I →₀ ℕ} {a b : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) (hb : b ∈ LusztigAlgebraB.weightSpace C ν')
    (hw : ζ + Finsupp.linearCombination ℕ α ν = μ + Finsupp.linearCombination ℕ α ν') :
    eOp C h ζ i (a ⊗ₜ[RatFunc ℚ] b) - (theta C i * a) ⊗ₜ[RatFunc ℚ] b ∈
      layerSpan C α ζ (μ + α i) ν'.degree := by
  rw [eOp_tmul, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ ?_
  rw [derTw_apply]
  by_cases hν : ν' i = 0
  · rw [der_eq_zero_of_mem_weightSpace C i (twistInv_mem_weightSpace C i hb) hν,
      TensorProduct.tmul_zero]
    exact zero_mem _
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, ν' = ρ + Finsupp.single i 1 :=
      ⟨ν' - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    refine Submodule.subset_span ⟨ν, ρ, _, _, LusztigAlgebraB.twist_mem_weightSpace C i ha,
      der_mem_weightSpace C i (twistInv_mem_weightSpace C i hb), ?_, ?_, rfl⟩
    · rw [map_add, Finsupp.degree_single]
      exact Nat.lt_succ_self _
    · rw [hw, map_add, Finsupp.linearCombination_single, one_smul]
      abel

/-- `E_i` moves a step of the filtration to the step of the shifted weight. -/
theorem eOp_mem_layerSpan (ζ μ : X) (i : I) {m : ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : t ∈ layerSpan C α ζ μ m) :
    eOp C h ζ i t ∈ layerSpan C α ζ (μ + α i) m := by
  unfold layerSpan at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨ν, ν', a, b, ha, hb, hd, hw, rfl⟩ := ht
    have h1 := layerSpan_mono C α ζ (μ + α i) hd.le
      (eOp_tmul_sub_mem_layerSpan C α h ζ μ i ha hb hw)
    have h2 : (theta C i * a) ⊗ₜ[RatFunc ℚ] b ∈ layerSpan C α ζ (μ + α i) m := by
      refine Submodule.subset_span ⟨Finsupp.single i 1 + ν, ν', _, _,
        mul_mem_weightSpace C (theta_mem_weightSpace C i) ha, hb, hd, ?_, rfl⟩
      rw [map_add, Finsupp.linearCombination_single, one_smul, add_left_comm, hw]
      abel
    have h3 := add_mem h1 h2
    rwa [sub_add_cancel] at h3
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- `E_v F_u (1 ⊗ 1) ≡ θ_v ⊗ θ_u` modulo tensors with a shorter second factor. -/
theorem rep_sortedWord_sub_mem (ζ : X) (v u : List I) :
    rep C h ζ (word (RatFunc ℚ) (sortedWord 1 v u)) (vac C) -
      mk C (LusztigFree.word v) ⊗ₜ[RatFunc ℚ] mk C (LusztigFree.word u) ∈
        layerSpan C α ζ (ζ + wt α (sortedWord 1 v u)) u.length := by
  induction v with
  | nil =>
    rw [show sortedWord 1 [] u = u.map fun j => ((-1 : ℤˣ), j) from rfl, rep_word_neg_vac,
      LusztigFree.word_nil, map_one, sub_self]
    exact zero_mem _
  | cons i v ih =>
    have hw : ζ + wt α (sortedWord 1 (i :: v) u) = ζ + wt α (sortedWord 1 v u) + α i := by
      rw [sortedWord_cons, wt_cons, Units.val_one, one_smul]
      abel
    have h1 := eOp_mem_layerSpan C α h ζ _ i ih
    rw [map_sub] at h1
    have h2 := eOp_tmul_sub_mem_layerSpan C α h ζ (ζ + wt α (sortedWord 1 v u)) i
      (mk_word_mem_weightSpace C v) (mk_word_mem_weightSpace C u)
      (by rw [← wt_sortedWord_add α v u, add_assoc])
    rw [LusztigFree.degree_weight] at h2
    rw [hw, sortedWord_cons, word_cons, map_mul, Module.End.mul_apply, rep_ι_one,
      LusztigFree.word_cons, map_mul, mk_ι]
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- The products `E_v F_u 1_ζ` as plus-minus elements. -/
theorem plusMinus_word (ζ : X) (v u : List I) :
    plusMinus C α h ζ (LusztigFree.word v) (LusztigFree.word u) =
      mkFrom C α h (RatFunc ℚ) indeterminate ζ (word (RatFunc ℚ) (sortedWord 1 v u)) := by
  have hs : ∀ (e : ℤˣ) (w : List I), side e (LusztigFree.word w) =
      word (RatFunc ℚ) (w.map fun i => (e, i)) := by
    intro e w
    induction w with
    | nil => rw [LusztigFree.word_nil, map_one, List.map_nil, word_nil]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, side, FreeAlgebra.lift_ι_apply, ← side, ih,
        List.map_cons, word_cons]
  rw [plusMinus, hs, hs, ← word_append]
  rfl

/-- `x⁺ y⁻ (1 ⊗ 1) ≡ x ⊗ y` modulo tensors with a shorter second factor, for `x`, `y` of weights
`ν`, `ν'`. -/
theorem toTensor_sub_tmul_mem_layerSpan (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    {ν ν' : I →₀ ℕ} {x y : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ w : List I, LusztigFree.weight w = ν ∧ a = LusztigFree.word w})
    (hy : y ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ w : List I, LusztigFree.weight w = ν' ∧ a = LusztigFree.word w})
    {μ : X} (hw : ζ + Finsupp.linearCombination ℕ α ν = μ + Finsupp.linearCombination ℕ α ν') :
    plusMinus C α h ζ x y ∈ layerWords C α h ζ μ (ν'.degree + 1) ∧
      toTensor C α h hα ζ (plusMinus C α h ζ x y) - mk C x ⊗ₜ[RatFunc ℚ] mk C y ∈
        layerSpan C α ζ μ ν'.degree := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl, rfl⟩ := hy
      have hμ : ζ + wt α (sortedWord 1 v u) = μ := by
        refine add_right_cancel
          (b := Finsupp.linearCombination ℕ α (LusztigFree.weight u)) ?_
        rw [← hw, add_assoc, wt_sortedWord_add]
      refine ⟨?_, ?_⟩
      · rw [plusMinus_word, LusztigFree.degree_weight]
        exact Submodule.subset_span ⟨v, u, Nat.lt_succ_self _, hμ, rfl⟩
      · rw [plusMinus_word, toTensor_mkFrom, LusztigFree.degree_weight, ← hμ]
        exact rep_sortedWord_sub_mem C α h ζ v u
    | zero =>
      simp only [plusMinus, map_zero, mul_zero, TensorProduct.tmul_zero, sub_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | add y y' _ _ hy hy' =>
      simp only [plusMinus, map_add, mul_add, TensorProduct.tmul_add] at hy hy' ⊢
      rw [add_sub_add_comm]
      exact ⟨add_mem hy.1 hy'.1, add_mem hy.2 hy'.2⟩
    | smul c y _ hy =>
      simp only [plusMinus, map_smul, mul_smul_comm, mkFrom_smul, TensorProduct.tmul_smul]
        at hy ⊢
      rw [← smul_sub]
      exact ⟨Submodule.smul_mem _ c hy.1, Submodule.smul_mem _ c hy.2⟩
  | zero =>
    simp only [plusMinus, map_zero, zero_mul, TensorProduct.zero_tmul, sub_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  | add x x' _ _ hx hx' =>
    simp only [plusMinus, map_add, add_mul, TensorProduct.add_tmul] at hx hx' ⊢
    rw [add_sub_add_comm]
    exact ⟨add_mem hx.1 hx'.1, add_mem hx.2 hx'.2⟩
  | smul c x _ hx =>
    simp only [plusMinus, map_smul, smul_mul_assoc, mkFrom_smul, ← TensorProduct.smul_tmul']
      at hx ⊢
    rw [← smul_sub]
    exact ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2⟩

/-- `u ↦ u (1 ⊗ 1)` maps each step of the filtration onto the corresponding span of tensors. -/
theorem map_layerWords (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ μ : X) (m : ℕ) :
    (layerWords C α h ζ μ m).map (toTensor C α h hα ζ) = layerSpan C α ζ μ m := by
  refine le_antisymm ?_ ?_
  · refine (Submodule.map_span_le _ _ _).2 ?_
    rintro _ ⟨v, u, hu, hw, rfl⟩
    rw [toTensor_mkFrom]
    have h1 := layerSpan_mono C α ζ _ hu.le (rep_sortedWord_sub_mem C α h ζ v u)
    rw [hw] at h1
    have h2 : mk C (LusztigFree.word v) ⊗ₜ[RatFunc ℚ] mk C (LusztigFree.word u) ∈
        layerSpan C α ζ μ m :=
      Submodule.subset_span ⟨_, _, _, _, mk_word_mem_weightSpace C v,
        mk_word_mem_weightSpace C u, by rwa [LusztigFree.degree_weight],
        by rw [← hw, add_assoc, wt_sortedWord_add], rfl⟩
    have h3 := add_mem h1 h2
    rwa [sub_add_cancel] at h3
  · induction m with
    | zero => rw [layerSpan_zero]; exact bot_le
    | succ m ih =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨ν, ν', a, b, ha, hb, hd, hw, rfl⟩
      have key : ∀ v u : List I, LusztigFree.weight v = ν → LusztigFree.weight u = ν' →
          mk C (LusztigFree.word v) ⊗ₜ[RatFunc ℚ] mk C (LusztigFree.word u) ∈
            (layerWords C α h ζ μ (m + 1)).map (toTensor C α h hα ζ) := by
        intro v u hv hu
        obtain ⟨hmem, hsub⟩ := toTensor_sub_tmul_mem_layerSpan C α h hα ζ
          (Submodule.subset_span ⟨v, hv, rfl⟩) (Submodule.subset_span ⟨u, hu, rfl⟩) hw
        obtain ⟨z, hz, hze⟩ := ih (layerSpan_mono C α ζ μ (Nat.lt_succ_iff.1 hd) hsub)
        refine ⟨_, sub_mem (layerWords_mono C α h ζ μ hd hmem)
          (layerWords_mono C α h ζ μ m.le_succ hz), ?_⟩
        rw [map_sub, hze, sub_sub_cancel]
      refine LusztigAlgebraB.weightSpace_induction C
        (P := fun a => a ⊗ₜ[RatFunc ℚ] b ∈
          (layerWords C α h ζ μ (m + 1)).map (toTensor C α h hα ζ))
        (fun v hv => ?_) (by rw [TensorProduct.zero_tmul]; exact zero_mem _)
        (fun x y hx hy => by rw [TensorProduct.add_tmul]; exact add_mem hx hy)
        (fun c x hx => by rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c hx) ha
      refine LusztigAlgebraB.weightSpace_induction C
        (P := fun b => mk C (LusztigFree.word v) ⊗ₜ[RatFunc ℚ] b ∈
          (layerWords C α h ζ μ (m + 1)).map (toTensor C α h hα ζ))
        (fun u hu => key v u hv hu) (by rw [TensorProduct.tmul_zero]; exact zero_mem _)
        (fun x y hx hy => by rw [TensorProduct.tmul_add]; exact add_mem hx hy)
        (fun c x hx => by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c hx) hb

end TensorRep

end Udot

end QuantumGroup
