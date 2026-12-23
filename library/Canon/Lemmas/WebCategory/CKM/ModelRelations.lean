/-
The relations of merges, splits and rungs hold in the exterior algebra model.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Rung
import Canon.Lemmas.WebCategory.CKM.ModelWebs

/-!
# Associativity, bigons and squares in the model

For each of these relations the two sides have the same operator on the states of the source.
The square relations assume that no quantum integer `[j + 1]` is a zero divisor.

* `Skein.CKM.modelOp_rungE`, `Skein.CKM.modelOp_rungF`: the rung webs act as the rungs.
* `Skein.CKM.modelOp_mergeAssoc`, `Skein.CKM.modelOp_splitAssoc`: the associativity laws.
* `Skein.CKM.modelOp_bigon`, `Skein.CKM.modelOp_bigon'`: the two bigons.
* `Skein.CKM.modelOp_squareRemoval`, `Skein.CKM.modelOp_squareSwitch`: the square relations.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs TensorProduct
open Skein.PlanarWebSignature

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- A state of a strand in range is the state of a subset of the right size. -/
theorem exists_strandState {a : ℕ} (ha : a ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n a) s) :
    ∃ T : Finset (Fin n), T.card = a ∧ s = strandState n a T := by
  by_cases h : 0 < a ∧ a < n
  · rw [strand_of_mem h] at hs
    match s, hs with
    | [T], .cons hT .nil => exact ⟨T, hT, (strandState_of_mem h T).symm⟩
  · have he : strand n a = [] := dif_neg h
    rw [he, List.forall₂_nil_left_iff] at hs
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · exact ⟨∅, card_empty, by rw [hs, strandState_of_notMem h]⟩
    · obtain rfl : a = n := by omega
      exact ⟨univ, by rw [card_univ, Fintype.card_fin], by rw [hs, strandState_of_notMem h]⟩

/-- A state of two strands is the state of a pair of subsets. -/
theorem exists_pairState {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n a ++ strand n b) s) :
    ∃ S T : Finset (Fin n), S.card = a ∧ T.card = b ∧
      s = strandState n a S ++ strandState n b T := by
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := forall₂_append_left hs
  obtain ⟨S, hS, rfl⟩ := exists_strandState ha h₁
  obtain ⟨T, hT, rfl⟩ := exists_strandState hb h₂
  exact ⟨S, T, hS, hT, rfl⟩

/-- A state of three strands is the state of a triple of subsets. -/
theorem exists_tripleState {a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n a ++ strand n b ++ strand n c) s) :
    ∃ S T U : Finset (Fin n), S.card = a ∧ T.card = b ∧ U.card = c ∧
      s = strandState n a S ++ strandState n b T ++ strandState n c U := by
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := forall₂_append_left hs
  obtain ⟨S, T, hS, hT, rfl⟩ := exists_pairState ha hb h₁
  obtain ⟨U, hU, rfl⟩ := exists_strandState hc h₂
  exact ⟨S, T, U, hS, hT, hU, rfl⟩

/-- The span of the pairs of wedges of sizes `a` and `b`. -/
noncomputable def pairSpan (a b : ℕ) :
    Submodule K ((Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) :=
  Submodule.span K ((fun p : Finset (Fin n) × Finset (Fin n) => bas p.1 ⊗ₜ[K] bas p.2) ''
    {p | p.1.card = a ∧ p.2.card = b})

/-- A pair of wedges lies in the span of its sizes. -/
theorem bas_tmul_mem_pairSpan {a b : ℕ} {S T : Finset (Fin n)} (hS : S.card = a)
    (hT : T.card = b) :
    (bas S ⊗ₜ[K] bas T : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) ∈ pairSpan a b :=
  Submodule.subset_span ⟨(S, T), ⟨hS, hT⟩, rfl⟩

/-- Linear maps which agree on the pairs of wedges of given sizes agree on their span. -/
theorem eq_of_mem_pairSpan {M : Type*} [AddCommMonoid M] [Module K M] {a b : ℕ}
    {f g : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K) →ₗ[K] M}
    (h : ∀ S T : Finset (Fin n), S.card = a → T.card = b →
      f (bas S ⊗ₜ bas T) = g (bas S ⊗ₜ bas T))
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    f z = g z := by
  refine LinearMap.eqOn_span ?_ hz
  rintro _ ⟨⟨S, T⟩, hp, rfl⟩
  exact h S T hp.1 hp.2

/-- A split lies in the span of its sizes. -/
theorem split_mem_pairSpan {a b : ℕ} {S : Finset (Fin n)} (hS : S.card = a + b) :
    split v a (bas S) ∈ pairSpan a b := by
  rw [split_bas, splitBas]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_)
  obtain ⟨hT, hc⟩ := mem_powersetCard.1 hT
  exact bas_tmul_mem_pairSpan hc (by rw [card_sdiff_of_subset hT, hS, hc, Nat.add_sub_cancel_left])

/-- A rung from the second factor changes the sizes. -/
theorem rungE_mem_pairSpan {a b r : ℕ}
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    QuantumGroup.ExteriorWebs.rungE v r z ∈ pairSpan (a + r) (b - r) := by
  refine (Submodule.span_le (p := (pairSpan (a + r) (b - r)).comap
    (QuantumGroup.ExteriorWebs.rungE v r))).2 ?_ hz
  rintro _ ⟨⟨S, T⟩, ⟨hS, hT⟩, rfl⟩
  dsimp only at hS hT ⊢
  rw [SetLike.mem_coe, Submodule.mem_comap, rungE_bas]
  refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ ?_
  obtain ⟨hU, hc⟩ := mem_powersetCard.1 hU
  exact bas_tmul_mem_pairSpan
    (by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hU)]; omega)
    (by rw [card_sdiff_of_subset (hU.trans sdiff_subset)]; omega)

/-- A rung from the first factor changes the sizes. -/
theorem rungF_mem_pairSpan {a b r : ℕ}
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    QuantumGroup.ExteriorWebs.rungF v r z ∈ pairSpan (a - r) (b + r) := by
  refine (Submodule.span_le (p := (pairSpan (a - r) (b + r)).comap
    (QuantumGroup.ExteriorWebs.rungF v r))).2 ?_ hz
  rintro _ ⟨⟨S, T⟩, ⟨hS, hT⟩, rfl⟩
  dsimp only at hS hT ⊢
  rw [SetLike.mem_coe, Submodule.mem_comap, rungF_bas]
  refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ ?_
  obtain ⟨hU, hc⟩ := mem_powersetCard.1 hU
  exact bas_tmul_mem_pairSpan
    (by rw [card_sdiff_of_subset (hU.trans sdiff_subset)]; omega)
    (by rw [card_union_of_disjoint (disjoint_sdiff_self_left.mono_left hU)]; omega)

/-- A rung cannot move more letters than there are, nor beyond `n`. -/
theorem rungE_eq_zero {a b r : ℕ} (h : b < r ∨ n < a + r)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    QuantumGroup.ExteriorWebs.rungE v r z = 0 := by
  refine eq_of_mem_pairSpan (g := 0) (fun S T hS hT => ?_) hz
  rw [rungE_bas, powersetCard_eq_empty.2 ?_, sum_empty, LinearMap.zero_apply]
  have h1 : (T \ S).card ≤ T.card := card_le_card sdiff_subset
  have h2 : (T \ S).card ≤ Sᶜ.card := card_le_card fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
  rw [card_compl, Fintype.card_fin] at h2
  have h3 := card_le_univ S
  have h4 := card_le_univ T
  rw [Fintype.card_fin] at h3 h4
  omega

/-- A rung cannot move more letters than there are, nor beyond `n`. -/
theorem rungF_eq_zero {a b r : ℕ} (h : a < r ∨ n < b + r)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    QuantumGroup.ExteriorWebs.rungF v r z = 0 := by
  refine eq_of_mem_pairSpan (g := 0) (fun S T hS hT => ?_) hz
  rw [rungF_bas, powersetCard_eq_empty.2 ?_, sum_empty, LinearMap.zero_apply]
  have h1 : (S \ T).card ≤ S.card := card_le_card sdiff_subset
  have h2 : (S \ T).card ≤ Tᶜ.card := card_le_card fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
  rw [card_compl, Fintype.card_fin] at h2
  have h3 := card_le_univ S
  have h4 := card_le_univ T
  rw [Fintype.card_fin] at h3 h4
  omega

/-- Tensors of three wedges as combinations of states of three strands. -/
noncomputable def tripleState (n a b c : ℕ) :
    (Finset (Fin n) →₀ K) ⊗[K] ((Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) →ₗ[K]
      (List (Finset (Fin n)) →₀ K) :=
  TensorProduct.lift (Finsupp.linearCombination K fun S =>
    embed K (strandState n a S) [] ∘ₗ pairState n b c)

/-- A wedge beside a tensor of two. -/
theorem tripleState_bas_tmul (a b c : ℕ) (S : Finset (Fin n))
    (z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) :
    tripleState n a b c (bas S ⊗ₜ[K] z) = embed K (strandState n a S) [] (pairState n b c z) := by
  simp [tripleState, bas]

/-- A tensor of two beside a wedge. -/
theorem tripleState_assoc (a b c : ℕ) (U : Finset (Fin n))
    (z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) :
    tripleState n a b c (TensorProduct.assoc K _ _ _ (z ⊗ₜ[K] bas U)) =
      embed K [] (strandState n c U) (pairState n a b z) := by
  suffices h : (tripleState n a b c ∘ₗ (TensorProduct.assoc K _ _ _).toLinearMap) ∘ₗ
      (TensorProduct.mk K _ _).flip (bas U) =
      embed K [] (strandState n c U) ∘ₗ pairState n a b from LinearMap.congr_fun h z
  refine tensor_hom_ext fun S T => ?_
  simp [tripleState_bas_tmul, List.append_assoc]

/-- A wedge on the right of a combination of wedges. -/
theorem pairState_tmul_bas (a b : ℕ) (w : Finset (Fin n) →₀ K) (U : Finset (Fin n)) :
    pairState n a b (w ⊗ₜ[K] bas U) = embed K [] (strandState n b U) (toState n a w) := by
  suffices h : pairState n a b ∘ₗ (TensorProduct.mk K _ _).flip (bas U) =
      embed K [] (strandState n b U) ∘ₗ toState n a from LinearMap.congr_fun h w
  refine hom_ext fun S => ?_
  simp

/-- A wedge on the left of a combination of wedges. -/
theorem pairState_bas_tmul (a b : ℕ) (S : Finset (Fin n)) (w : Finset (Fin n) →₀ K) :
    pairState n a b (bas S ⊗ₜ[K] w) = embed K (strandState n a S) [] (toState n b w) := by
  suffices h : pairState n a b ∘ₗ TensorProduct.mk K _ _ (bas S) =
      embed K (strandState n a S) [] ∘ₗ toState n b from LinearMap.congr_fun h w
  refine hom_ext fun T => ?_
  simp

/-- The merge web on tensors of wedges of the right sizes. -/
theorem modelOp_mergeWeb_pair {a b : ℕ} (h : a + b ≤ n)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    modelOp v (mergeWeb K a b) (pairState n a b z) = toState n (a + b) (mul v z) := by
  refine eq_of_mem_pairSpan (f := (modelOp v (mergeWeb K a b)).comp (pairState n a b))
    (g := (toState n (a + b)).comp (mul v)) (fun S T hS hT => ?_) hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairState_bas, mul_bas,
    modelOp_mergeWeb v h hS hT]

/-- The split web with a strand on its right. -/
theorem modelOp_whisk_split_left {a b : ℕ} (c : ℕ) (h : a + b ≤ n) {S U : Finset (Fin n)}
    (hS : S.card = a + b) :
    modelOp v (whisk K [] (strand n c) (splitWeb K a b))
        (Finsupp.single (strandState n (a + b) S ++ strandState n c U) 1) =
      tripleState n a b c (TensorProduct.assoc K _ _ _ (split v a (bas S) ⊗ₜ[K] bas U)) := by
  rw [show Finsupp.single (strandState n (a + b) S ++ strandState n c U) (1 : K) =
      embed K [] (strandState n c U) (Finsupp.single (strandState n (a + b) S) 1) by simp,
    modelOp_whisk v (l := []) (r := strand n c) _ rfl (length_strandState c U),
    modelOp_splitWeb v h hS, tripleState_assoc]

/-- The split web with a strand on its left. -/
theorem modelOp_whisk_split_right (a : ℕ) {b c : ℕ} (h : b + c ≤ n) {S U : Finset (Fin n)}
    (hU : U.card = b + c) :
    modelOp v (whisk K (strand n a) [] (splitWeb K b c))
        (Finsupp.single (strandState n a S ++ strandState n (b + c) U) 1) =
      tripleState n a b c (bas S ⊗ₜ[K] split v b (bas U)) := by
  rw [show Finsupp.single (strandState n a S ++ strandState n (b + c) U) (1 : K) =
      embed K (strandState n a S) [] (Finsupp.single (strandState n (b + c) U) 1) by simp,
    modelOp_whisk v (l := strand n a) (r := []) _ (length_strandState a S) rfl,
    modelOp_splitWeb v h hU, tripleState_bas_tmul]

/-- The merge web with a strand on its right. -/
theorem modelOp_whisk_merge_left {a b : ℕ} (c : ℕ) (h : a + b ≤ n) {S T U : Finset (Fin n)}
    (hS : S.card = a) (hT : T.card = b) :
    modelOp v (whisk K [] (strand n c) (mergeWeb K a b))
        (Finsupp.single (strandState n a S ++ strandState n b T ++ strandState n c U) 1) =
      pairState n (a + b) c (mulBas v S T ⊗ₜ[K] bas U) := by
  rw [show Finsupp.single (strandState n a S ++ strandState n b T ++ strandState n c U) (1 : K) =
      embed K [] (strandState n c U)
        (Finsupp.single (strandState n a S ++ strandState n b T) 1) by simp,
    modelOp_whisk v (l := []) (r := strand n c) _ rfl (length_strandState c U),
    modelOp_mergeWeb v h hS hT, pairState_tmul_bas]

/-- The merge web with a strand on its left. -/
theorem modelOp_whisk_merge_right (a : ℕ) {b c : ℕ} (h : b + c ≤ n) {S T U : Finset (Fin n)}
    (hT : T.card = b) (hU : U.card = c) :
    modelOp v (whisk K (strand n a) [] (mergeWeb K b c))
        (Finsupp.single (strandState n a S ++ strandState n b T ++ strandState n c U) 1) =
      pairState n a (b + c) (bas S ⊗ₜ[K] mulBas v T U) := by
  rw [show Finsupp.single (strandState n a S ++ strandState n b T ++ strandState n c U) (1 : K) =
      embed K (strandState n a S) []
        (Finsupp.single (strandState n b T ++ strandState n c U) 1) by simp,
    modelOp_whisk v (l := strand n a) (r := []) _ (length_strandState a S) rfl,
    modelOp_mergeWeb v h hT hU, pairState_bas_tmul]

/-- The rung web to the left acts as the rung from the second factor. -/
theorem modelOp_rungE {r a b : ℕ} (hb : b ≤ n)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    modelOp v (rungE (n := n) K r a b) (pairState n a b z) =
      pairState n (a + r) (b - r) (QuantumGroup.ExteriorWebs.rungE v r z) := by
  unfold rungE
  split_ifs with h
  · rw [rungE_eq_zero v h hz, map_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨c, rfl⟩ : ∃ c, b = r + c := ⟨b - r, by omega⟩
  rw [Nat.add_sub_cancel_left]
  refine eq_of_mem_pairSpan (f := (modelOp v _).comp (pairState n a (r + c)))
    (g := (pairState n (a + r) c).comp (QuantumGroup.ExteriorWebs.rungE v r))
    (fun S T hS hT => ?_) hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairState_bas, modelOp_mul,
    modelOp_whisk_split_right v a hb hT, QuantumGroup.ExteriorWebs.rungE, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.lTensor_tmul]
  refine eq_of_mem_pairSpan
    (f := (modelOp v _).comp ((tripleState n a r c).comp (TensorProduct.mk K _ _ (bas S))))
    (g := (pairState n (a + r) c).comp (((mul v).rTensor _).comp
      ((TensorProduct.assoc K _ _ _).symm.toLinearMap.comp (TensorProduct.mk K _ _ (bas S)))))
    (fun U W hU hW => ?_) (split_mem_pairSpan v hT)
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, tripleState_bas_tmul, pairState_bas,
    embed_single, List.append_nil, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, mul_bas]
  rw [← List.append_assoc]
  exact modelOp_whisk_merge_left v c (by omega) hS hU

/-- The rung web to the right acts as the rung from the first factor. -/
theorem modelOp_rungF {s a b : ℕ} (ha : a ≤ n)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    modelOp v (rungF (n := n) K s a b) (pairState n a b z) =
      pairState n (a - s) (b + s) (QuantumGroup.ExteriorWebs.rungF v s z) := by
  unfold rungF
  split_ifs with h
  · rw [rungF_eq_zero v h hz, map_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + s := ⟨a - s, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_comm b s]
  refine eq_of_mem_pairSpan (f := (modelOp v _).comp (pairState n (c + s) b))
    (g := (pairState n c (s + b)).comp (QuantumGroup.ExteriorWebs.rungF v s))
    (fun S T hS hT => ?_) hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairState_bas, modelOp_mul,
    modelOp_whisk_split_left v b ha hS, QuantumGroup.ExteriorWebs.rungF, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, splitTail_bas v (by omega),
    show S.card - s = c by omega]
  refine eq_of_mem_pairSpan
    (f := (modelOp v _).comp ((tripleState n c s b).comp
      ((TensorProduct.assoc K _ _ _).toLinearMap.comp ((TensorProduct.mk K _ _).flip (bas T)))))
    (g := (pairState n c (s + b)).comp (((mul v).lTensor _).comp
      ((TensorProduct.assoc K _ _ _).toLinearMap.comp ((TensorProduct.mk K _ _).flip (bas T)))))
    (fun U W hU hW => ?_) (split_mem_pairSpan v hS)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, tripleState_bas_tmul, pairState_bas,
    embed_single, List.append_nil, LinearMap.lTensor_tmul, mul_bas]
  rw [← List.append_assoc]
  exact modelOp_whisk_merge_right v c (by omega) hW hT

/-- Merging is associative in the model. -/
theorem modelOp_mergeAssoc {a b c : ℕ} (h : a + b + c ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n a ++ strand n b ++ strand n c) s) :
    modelOp v (whisk K [] (strand n c) (mergeWeb K a b) * mergeWeb K (a + b) c -
      whisk K (strand n a) [] (mergeWeb K b c) * mergeWeb K a (b + c))
      (Finsupp.single s 1) = 0 := by
  obtain ⟨S, T, U, hS, hT, hU, rfl⟩ := exists_tripleState (by omega) (by omega) (by omega) hs
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, modelOp_mul,
    modelOp_whisk_merge_left v c (by omega) hS hT, modelOp_whisk_merge_right v a (by omega) hT hU]
  have h₁ : mulBas v S T ⊗ₜ[K] (bas U : Finset (Fin n) →₀ K) ∈ pairSpan (a + b) c := by
    rw [mulBas]
    split_ifs with hd
    · rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _
        (bas_tmul_mem_pairSpan (by rw [card_union_of_disjoint hd, hS, hT]) hU)
    · rw [zero_tmul]; exact zero_mem _
  have h₂ : (bas S : Finset (Fin n) →₀ K) ⊗ₜ[K] mulBas v T U ∈ pairSpan a (b + c) := by
    rw [mulBas]
    split_ifs with hd
    · rw [tmul_smul]
      exact Submodule.smul_mem _ _
        (bas_tmul_mem_pairSpan hS (by rw [card_union_of_disjoint hd, hT, hU]))
    · rw [tmul_zero]; exact zero_mem _
  rw [modelOp_mergeWeb_pair v h h₁, modelOp_mergeWeb_pair v (by omega) h₂, mul_assoc_bas,
    Nat.add_assoc]

/-- Splitting is coassociative in the model. -/
theorem modelOp_splitAssoc {a b c : ℕ} (h : a + b + c ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n (a + b + c)) s) :
    modelOp v (splitWeb K (a + b) c * whisk K [] (strand n c) (splitWeb K a b) -
      splitWeb K a (b + c) * whisk K (strand n a) [] (splitWeb K b c))
      (Finsupp.single s 1) = 0 := by
  obtain ⟨S, hS, rfl⟩ := exists_strandState h hs
  have hS' : S.card = a + (b + c) := by omega
  have e₁ := modelOp_splitWeb v (a := a + b) (b := c) h hS
  have e₂ := modelOp_splitWeb v (a := a) (b := b + c) (by omega) hS'
  rw [← Nat.add_assoc] at e₂
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, modelOp_mul, e₁, e₂]
  have k₁ : modelOp v (whisk K [] (strand n c) (splitWeb K a b))
        (pairState n (a + b) c (split v (a + b) (bas S))) =
      tripleState n a b c (TensorProduct.assoc K _ _ _
        ((split v a).rTensor _ (split v (a + b) (bas S)))) :=
    eq_of_mem_pairSpan (f := (modelOp v _).comp (pairState n (a + b) c))
      (g := (tripleState n a b c).comp ((TensorProduct.assoc K _ _ _).toLinearMap.comp
        ((split v a).rTensor _)))
      (fun U W hU hW => by
        simp only [LinearMap.comp_apply, pairState_bas, LinearEquiv.coe_coe,
          LinearMap.rTensor_tmul]
        exact modelOp_whisk_split_left v c (by omega) hU)
      (split_mem_pairSpan v hS)
  have k₂ : modelOp v (whisk K (strand n a) [] (splitWeb K b c))
        (pairState n a (b + c) (split v a (bas S))) =
      tripleState n a b c ((split v b).lTensor _ (split v a (bas S))) :=
    eq_of_mem_pairSpan (f := (modelOp v _).comp (pairState n a (b + c)))
      (g := (tripleState n a b c).comp ((split v b).lTensor _))
      (fun U W hU hW => by
        simp only [LinearMap.comp_apply, pairState_bas, LinearMap.lTensor_tmul]
        exact modelOp_whisk_split_right v a (by omega) hW)
      (split_mem_pairSpan v hS')
  rw [k₁, k₂]
  exact congrArg _ (LinearMap.congr_fun (split_comp_split v b a) (bas S)).symm

/-- The first bigon in the model. -/
theorem modelOp_bigon {a b : ℕ} (h : a + b ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n (a + b)) s) :
    modelOp v (splitWeb K a b * mergeWeb K a b - qBinomial v (a + b) a • 1)
      (Finsupp.single s 1) = 0 := by
  obtain ⟨S, hS, rfl⟩ := exists_strandState h hs
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, modelOp_splitWeb v h hS,
    modelOp_mergeWeb_pair v h (split_mem_pairSpan v hS), mul_split, hS, map_smul, toState_bas,
    map_smul, LinearMap.smul_apply, modelOp, stateOp_one, LinearMap.id_apply]

/-- The second bigon in the model. -/
theorem modelOp_bigon' {k : ℕ} (l : Label n) (h : k + l.1 ≤ n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk (strand n k) s) :
    modelOp v (layer K [] (.cup (downward l)) (strand n k) *
          whisk K [downward l] [] (mergeWeb K l.1 k) *
        whisk K [downward l] [] (splitWeb K l.1 k) *
      layer K [] (.cap (downward l)) (strand n k) - qBinomial v (n - k) l.1 • 1)
      (Finsupp.single s 1) = 0 := by
  obtain ⟨S, hS, rfl⟩ := exists_strandState (by omega) hs
  have hl : 0 < l.1 ∧ l.1 < n := l.2
  have key : ∀ T : Finset (Fin n), T.card = l.1 →
      modelOp v (layer K [] (.cap (downward l)) (strand n k))
        (modelOp v (whisk K [downward l] [] (splitWeb K l.1 k))
          (modelOp v (whisk K [downward l] [] (mergeWeb K l.1 k))
            (Finsupp.single ([T, T] ++ strandState n k S) 1))) =
        toState n k (TensorProduct.lid K (Finset (Fin n) →₀ K)
          (TensorProduct.map (Finsupp.lapply T) LinearMap.id
            (split v l.1 (mul v (bas T ⊗ₜ[K] bas S))))) := by
    intro T hT
    rw [show Finsupp.single ([T, T] ++ strandState n k S) (1 : K) =
        embed K [T] [] (Finsupp.single (strandState n l.1 T ++ strandState n k S) 1) by
          simp [strandState_of_mem hl],
      modelOp_whisk v (l := [_]) (r := []) _ rfl rfl,
      modelOp_mergeWeb v (by omega) hT hS, mul_bas, mulBas]
    split_ifs with hd
    swap
    · simp
    have hW : (T ∪ S).card = l.1 + k := by rw [card_union_of_disjoint hd, hT, hS]
    rw [map_smul, toState_bas, map_smul, map_smul, modelOp_whisk v (l := [_]) (r := []) _ rfl rfl,
      modelOp_splitWeb v (by omega) hW]
    simp only [map_smul]
    congr 1
    refine eq_of_mem_pairSpan (f := (modelOp v _).comp ((embed K [T] []).comp (pairState n l.1 k)))
      (g := (toState n k).comp ((TensorProduct.lid K _).toLinearMap.comp
        (TensorProduct.map (Finsupp.lapply T) LinearMap.id)))
      (fun U W hU hW => ?_) (split_mem_pairSpan v hW)
    simp only [LinearMap.comp_apply, pairState_bas, embed_single, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, Finsupp.lapply_apply, LinearMap.id_apply,
      map_smul, toState_bas, bas_apply, strandState_of_mem hl, List.append_nil]
    rw [show [T] ++ ([U] ++ strandState n k W) = [] ++ [T, U] ++ strandState n k W by simp,
      modelOp_layer v (l := []) _ rfl (length_strandState k W)]
    by_cases hTU : T = U
    · subst hTU
      simp [pieceOp, capWeight]
    · simp [pieceOp, hTU, Ne.symm hTU]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, modelOp_mul, modelOp_mul,
    show strandState n k S = [] ++ [] ++ strandState n k S by simp,
    modelOp_layer v (l := []) _ rfl (length_strandState k S), List.nil_append, List.nil_append]
  simp only [pieceOp, map_sum, map_smul, embed_single, List.nil_append]
  have hc : ∀ T ∈ (univ : Finset (Fin n)).powersetCard l.1,
      cupWeight v (downward l) T • modelOp v (layer K [] (.cap (downward l)) (strand n k))
        (modelOp v (whisk K [downward l] [] (splitWeb K l.1 k))
          (modelOp v (whisk K [downward l] [] (mergeWeb K l.1 k))
            (Finsupp.single ([T, T] ++ strandState n k S) 1))) =
      toState n k (((v ^ (-pivotExp T) : Kˣ) : K) • TensorProduct.lid K (Finset (Fin n) →₀ K)
        (TensorProduct.map (Finsupp.lapply T) LinearMap.id
          (split v l.1 (mul v (bas T ⊗ₜ[K] bas S))))) := fun T hT => by
    rw [key T (mem_powersetCard.1 hT).2, map_smul]
    rfl
  rw [sum_congr rfl hc, ← map_sum, loop_left, card_compl, Fintype.card_fin, hS, map_smul,
    toState_bas, LinearMap.smul_apply, modelOp, stateOp_one, LinearMap.id_apply]

variable (hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)))
include hq

/-- The square switch on tensors of wedges of given sizes. -/
theorem rungE_rungF_of_mem {a b : ℕ} (r s : ℕ)
    {z : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)} (hz : z ∈ pairSpan a b) :
    QuantumGroup.ExteriorWebs.rungE v r (QuantumGroup.ExteriorWebs.rungF v s z) =
      ∑ t ∈ range (min r s + 1), qBinomialInt v ((a : ℤ) - b + r - s) t •
        QuantumGroup.ExteriorWebs.rungF v (s - t)
          (QuantumGroup.ExteriorWebs.rungE v (r - t) z) := by
  refine (eq_of_mem_pairSpan
    (f := (QuantumGroup.ExteriorWebs.rungE v r).comp (QuantumGroup.ExteriorWebs.rungF v s))
    (g := ∑ t ∈ range (min r s + 1), qBinomialInt v ((a : ℤ) - b + r - s) t •
      (QuantumGroup.ExteriorWebs.rungF v (s - t)).comp
        (QuantumGroup.ExteriorWebs.rungE v (r - t)))
    (fun S T hS hT => ?_) hz).trans ?_
  · rw [LinearMap.comp_apply, rungE_rungF v hq, hS, hT]
    simp
  · simp

/-- Square removal in the model. -/
theorem modelOp_squareRemoval {a b r s : ℕ} (ha : a ≤ n) (hb : b + (r + s) ≤ n)
    {t : List (Finset (Fin n))} (ht : List.Forall₂ stateOk (strand n a ++ strand n b) t) :
    modelOp v (rungF K s a b * rungF K r (a - s) (b + s) -
      qBinomial v (r + s) r • rungF K (r + s) a b) (Finsupp.single t 1) = 0 := by
  obtain ⟨S, T, hS, hT, rfl⟩ := exists_pairState ha (by omega) ht
  have hz : (bas S ⊗ₜ[K] bas T : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) ∈
      pairSpan a b := bas_tmul_mem_pairSpan hS hT
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, map_smul, LinearMap.smul_apply,
    ← pairState_bas a b S T, modelOp_rungF v ha hz,
    modelOp_rungF v (by omega) (rungF_mem_pairSpan v hz), modelOp_rungF v ha hz,
    rungF_comp_rungF v hq, map_smul, show a - s - r = a - (r + s) by omega,
    show b + s + r = b + (r + s) by omega]

/-- The square switch in the model. -/
theorem modelOp_squareSwitch {a b r s a' b' : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h₁ : a' + s = a + r) (h₂ : b' + r = b + s) {t : List (Finset (Fin n))}
    (ht : List.Forall₂ stateOk (strand n a ++ strand n b) t) :
    modelOp v (rungF K s a b * rungE K r (a - s) (b + s) -
      ∑ i ∈ range (min r s + 1), qBinomialInt v ((a : ℤ) - b + r - s) i •
        (rungE K (r - i) a b * rungF K (s - i) (a + (r - i)) (b - (r - i))))
      (Finsupp.single t 1) = 0 := by
  obtain ⟨S, T, hS, hT, rfl⟩ := exists_pairState ha hb ht
  have hz : (bas S ⊗ₜ[K] bas T : (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) ∈
      pairSpan a b := bas_tmul_mem_pairSpan hS hT
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply, modelOp_mul,
    ← pairState_bas a b S T, modelOp_rungF v ha hz]
  have hL : modelOp v (rungE K r (a - s) (b + s))
        (pairState n (a - s) (b + s) (QuantumGroup.ExteriorWebs.rungF v s (bas S ⊗ₜ bas T))) =
      pairState n a' b' (QuantumGroup.ExteriorWebs.rungE v r
        (QuantumGroup.ExteriorWebs.rungF v s (bas S ⊗ₜ bas T))) := by
    by_cases h : s ≤ a ∧ b + s ≤ n
    · rw [modelOp_rungE v h.2 (rungF_mem_pairSpan v hz), show a - s + r = a' by omega,
        show b + s - r = b' by omega]
    · rw [rungF_eq_zero v (by omega) hz]
      simp only [map_zero]
  rw [hL, rungE_rungF_of_mem v hq r s hz, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [map_smul, map_smul, LinearMap.smul_apply, modelOp_mul, modelOp_rungE v hb hz]
  congr 1
  by_cases h : r - i ≤ b ∧ a + (r - i) ≤ n
  · rw [modelOp_rungF v h.2 (rungE_mem_pairSpan v hz)]
    by_cases h' : s - i ≤ a + (r - i)
    · rw [show a + (r - i) - (s - i) = a' by omega, show b - (r - i) + (s - i) = b' by omega]
    · rw [rungF_eq_zero v (Or.inl (by omega)) (rungE_mem_pairSpan v hz)]
      simp only [map_zero]
  · rw [rungE_eq_zero v (by omega) hz]
    simp only [map_zero]

end Skein.CKM
