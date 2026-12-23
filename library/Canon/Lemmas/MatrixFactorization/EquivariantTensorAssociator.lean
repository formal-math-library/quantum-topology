/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.OblomkovRozansky.PushInvariants

/-!
# Tensor products and pullbacks of equivariant factorizations

The tensor product is associative, pullback commutes with it, and two pullbacks in succession are
a pullback along the composite.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.EquivariantFactorization.isConstantMap_assoc`.
* `MatrixFactorization.EquivariantFactorization.isConstantMap_pullback_tensor`,
  `MatrixFactorization.EquivariantFactorization.isConstantMap_pullback_pullback`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ ℓ' ℓ'' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace.Morphism

variable {S'' : BorelSpace G R₀ n ℓ''} {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ}
  {W : Type} [AddCommGroup W] [Module ℂ W]

omit [Module ℂ W] in
/-- Pulling back twice is pulling back along the composite. -/
theorem comap_comap_of_comp (ψ : Morphism S'' S') (φ : Morphism S' S) (χ : Morphism S'' S)
    (hf : ∀ z, χ.toFun z = φ.toFun (ψ.toFun z))
    (hc : ∀ k, χ.copies k = ψ.copies (φ.copies k))
    (m : Finset (Root n ℓ) → S.Point → W) : ψ.comap (φ.comap m) = χ.comap m := by
  classical
  have hmap : ∀ U : Finset (Root n ℓ), U.map (Root.mapCopy χ.copies) =
      (U.map (Root.mapCopy φ.copies)).map (Root.mapCopy ψ.copies) := fun U => by
    rw [Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun a => Root.ext (hc a.copy) rfl rfl
  funext T z
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy χ.copies)
  · obtain ⟨U, rfl⟩ := h
    conv_lhs => rw [hmap]
    simp only [comap, Forms.comap_apply_map, hf]
  · push Not at h
    refine Eq.trans ?_ (congrFun (Forms.comap_apply_of_forall_ne χ.toFun m h) z).symm
    rw [comap]
    by_cases h' : ∃ U' : Finset (Root n ℓ'), T = U'.map (Root.mapCopy ψ.copies)
    · obtain ⟨U', rfl⟩ := h'
      rw [Forms.comap_apply_map]
      show φ.comap m U' (ψ.toFun z) = 0
      rw [comap, Forms.comap_apply_of_forall_ne _ _ fun U hU => h U (by rw [hmap, hU])]
      rfl
    · push Not at h'
      rw [Forms.comap_apply_of_forall_ne _ _ h']

end BorelSpace.Morphism

namespace EquivariantFactorization

variable {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ} {F F' F'' : S.Point → ℂ}
  (A : MixedFactorization S F) (B : MixedFactorization S F')
  (C : MixedFactorization S F'')

/-- Pullback commutes with the tensor product. -/
theorem isConstantMap_pullback_tensor (φ : BorelSpace.Morphism S' S) :
    IsConstantMap (φ.pullbackObj (tensorObj A B)) (tensorObj (φ.pullbackObj A) (φ.pullbackObj B))
      (LinearMap.id : A.carrier ⊗[ℂ] B.carrier →ₗ[ℂ] A.carrier ⊗[ℂ] B.carrier) where
  map_rep _ _ := rfl
  map_sign _ := rfl
  map_total (t : A.carrier ⊗[ℂ] B.carrier) T z := by
    have key : φ.comap (tensorTotal A B (Forms.single ∅ fun _ => t)) =
        tensorTotal (φ.pullbackObj A) (φ.pullbackObj B) (φ.comap (Forms.single ∅ fun _ => t)) := by
      have hρ := BorelSpace.isRationalRep_tprod A.rational B.rational
      have hρ' := BorelSpace.isRationalRep_tprod (φ.isRationalRep_pullRep A.rational)
        (φ.isRationalRep_pullRep B.rational)
      have h0 : φ.comap (0 : Finset (Root n ℓ) → S.Point → A.carrier ⊗[ℂ] B.carrier) = 0 :=
        map_zero (AddMonoidHom.mk' φ.comap (Forms.comap_add φ.toFun))
      refine BorelSpace.eq_of_tensor_const A.sign (fun m => φ.comap (tensorTotal A B m))
        (fun m => tensorTotal (φ.pullbackObj A) (φ.pullbackObj B) (φ.comap m))
        ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_) (fun u v => ?_) t
      · exact (congrArg _ (totalOp_zero hρ _ _)).trans h0
      · exact (congrArg _ h0).trans (totalOp_zero hρ' _ _)
      · exact (congrArg _ (totalOp_add_of_mem hρ _ _ ha hb)).trans (Forms.comap_add _ _ _)
      · exact (congrArg _ (Forms.comap_add _ _ _)).trans (totalOp_add_of_mem hρ' _ _
          (φ.comap_mem_cochains ha) (φ.comap_mem_cochains hb))
      have hu := BorelSpace.const_mem_cochains (S := S) u
      have hv := BorelSpace.const_mem_cochains (S := S) v
      have hmul := Forms.comap_mul φ.toFun (Root.mapCopy_strictMono (n := n) φ.copies)
        (TensorProduct.mk ℂ A.carrier B.carrier) A.sign
      refine (congrArg φ.comap (totalOp_tensor A B hu hv)).trans ?_
      refine Eq.trans ?_ (congrArg _ (hmul _ _).symm)
      refine Eq.trans ?_ (totalOp_tensor (φ.pullbackObj A) (φ.pullbackObj B)
        (φ.comap_mem_cochains hu) (φ.comap_mem_cochains hv)).symm
      refine (Forms.comap_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact (hmul _ _).trans (congrArg (fun m => Forms.tensor A.sign m _)
          (φ.comap_totalOp A.rational _ _ hu).symm)
      · exact (hmul _ _).trans (congrArg₂ (Forms.tensor A.sign) (φ.comap_totalSign A.sign _)
          (φ.comap_totalOp B.rational _ _ hv).symm)
    have e := φ.comap_single_empty (S := S) t
    refine Eq.trans ?_ ((congrFun (congrFun key T) z).trans
      (congrFun (congrFun (congrArg (tensorTotal (φ.pullbackObj A) (φ.pullbackObj B)) e) T) z))
    have h := φ.comap_totalOp (tensorObj A B).rational (tensorObj A B).sign (tensorObj A B).diff
      (BorelSpace.const_mem_cochains (S := S) (W := A.carrier ⊗[ℂ] B.carrier) t)
    exact (congrFun (congrFun (congrArg (fun m => S'.totalOp (φ.pullRep (tensorObj A B).rep)
      (tensorObj A B).sign (φ.comap (tensorObj A B).diff) m) e.symm) T) z).trans
      (congrFun (congrFun h T) z)

/-- Two pullbacks in succession are the pullback along the composite. -/
theorem isConstantMap_pullback_pullback {S'' : BorelSpace G R₀ n ℓ''}
    (ψ : BorelSpace.Morphism S'' S') (φ : BorelSpace.Morphism S' S)
    (χ : BorelSpace.Morphism S'' S) (hf : ∀ z, χ.toFun z = φ.toFun (ψ.toFun z))
    (hc : ∀ k, χ.copies k = ψ.copies (φ.copies k)) :
    IsConstantMap (ψ.pullbackObj (φ.pullbackObj A)) (χ.pullbackObj A)
      (LinearMap.id : A.carrier →ₗ[ℂ] A.carrier) where
  map_rep h v := by
    show A.rep (restrictHom G n φ.copies (restrictHom G n ψ.copies h)) v =
      A.rep (restrictHom G n χ.copies h) v
    congr 2
    exact Prod.ext rfl (Prod.ext (funext fun k => congrArg h.2.1 (hc k).symm) rfl)
  map_sign _ := rfl
  map_total (v : A.carrier) T z := by
    have hv := BorelSpace.const_mem_cochains (S := S) v
    have h₁ := φ.comap_totalOp A.rational A.sign A.diff hv
    have h₂ := ψ.comap_totalOp (φ.isRationalRep_pullRep A.rational) A.sign (φ.comap A.diff)
      (φ.comap_mem_cochains hv)
    have h₃ := χ.comap_totalOp A.rational A.sign A.diff hv
    rw [h₁, ψ.comap_comap_of_comp φ χ hf hc, ψ.comap_comap_of_comp φ χ hf hc] at h₂
    have h₄ := (h₂.trans (ψ.comap_comap_of_comp φ χ hf hc _)).trans h₃.symm
    rw [χ.comap_single_empty v] at h₄
    show S''.totalOp (ψ.pullRep (φ.pullRep A.rep)) A.sign (ψ.comap (φ.comap A.diff))
      (Forms.single ∅ fun _ => v) T z = _
    rw [ψ.comap_comap_of_comp φ χ hf hc]
    exact congrFun (congrFun h₄ T) z

theorem pow_apply_sign (k : ℕ) (a : A.carrier) : A.sign ((A.sign ^ k) a) =
    (A.sign ^ k) (A.sign a) := by
  rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply]

/-- Associativity of the exterior product of forms. -/
theorem map_assoc_tensor (x : Finset (Root n ℓ) → S.Point → A.carrier)
    (y : Finset (Root n ℓ) → S.Point → B.carrier) (w : Finset (Root n ℓ) → S.Point → C.carrier) :
    (fun T z => TensorProduct.assoc ℂ A.carrier B.carrier C.carrier
        (Forms.tensor (tensorSign A B) (Forms.tensor A.sign x y) w T z)) =
      Forms.tensor A.sign x (Forms.tensor B.sign y w) := by
  refine Eq.trans ?_ (Forms.mul_assoc'
    (B₁ := TensorProduct.mk ℂ A.carrier B.carrier)
    (B₂ := (TensorProduct.mk ℂ (A.carrier ⊗[ℂ] B.carrier) C.carrier).compr₂
      (TensorProduct.assoc ℂ A.carrier B.carrier C.carrier).toLinearMap)
    (B₃ := TensorProduct.mk ℂ B.carrier C.carrier)
    (B₄ := TensorProduct.mk ℂ A.carrier (B.carrier ⊗[ℂ] C.carrier))
    (σ₁ := A.sign) (σ₂ := B.sign) (σ₁₂ := tensorSign A B) (fun a b c => by simp)
    (fun a b => by simp [tensorSign]) x y w)
  funext T z
  simp [Forms.tensor, Forms.mul, map_sum]

/-- **Associativity of the tensor product.** -/
theorem isConstantMap_assoc :
    IsConstantMap (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
      (TensorProduct.assoc ℂ A.carrier B.carrier C.carrier).toLinearMap where
  map_rep h (t : (A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier) := by
    show TensorProduct.assoc ℂ _ _ _ ((A.rep.tprod B.rep).tprod C.rep h t) =
      A.rep.tprod (B.rep.tprod C.rep) h (TensorProduct.assoc ℂ _ _ _ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [Representation.tprod_apply]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
    | add t t' ht ht' => simp only [map_add, ht, ht']
  map_sign (t : (A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier) := by
    show TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (tensorSign A B) C.sign t) =
      TensorProduct.map A.sign (tensorSign B C) (TensorProduct.assoc ℂ _ _ _ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [tensorSign]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
    | add t t' ht ht' => simp only [map_add, ht, ht']
  map_total (t : (A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier) T z := by
    let M := TensorProduct.assoc ℂ A.carrier B.carrier C.carrier
    let R : (Finset (Root n ℓ) → S.Point → (A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier) → _ :=
      fun m => fun T z => M (m T z)
    have hρ := BorelSpace.isRationalRep_tprod (tensorObj A B).rational C.rational
    have hρ' := BorelSpace.isRationalRep_tprod A.rational (tensorObj B C).rational
    have hR : ∀ a b, R (a + b) = R a + R b := fun a b =>
      funext fun T => funext fun z => M.map_add (a T z) (b T z)
    have hR0 : R 0 = 0 := funext fun T => funext fun z => M.map_zero
    have hRm : ∀ m ∈ S.cochains ((A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier),
        R m ∈ S.cochains (A.carrier ⊗[ℂ] (B.carrier ⊗[ℂ] C.carrier)) := fun m hm T =>
      linearMap_comp_mem_regularMaps M.toLinearMap (hm T)
    have prod : ∀ {x y w}, x ∈ S.cochains A.carrier → y ∈ S.cochains B.carrier →
        w ∈ S.cochains C.carrier →
        R (tensorTotal (tensorObj A B) C (Forms.tensor (tensorSign A B)
          (Forms.tensor A.sign x y) w)) =
        tensorTotal A (tensorObj B C) (Forms.tensor A.sign x (Forms.tensor B.sign y w)) := by
      intro x y w hx hy hw
      have hxy := BorelSpace.tensor_mem_cochains (σ := A.sign) hx hy
      have hyw := BorelSpace.tensor_mem_cochains (σ := B.sign) hy hw
      have hsign : Forms.totalSign (tensorSign A B) (Forms.tensor A.sign x y) =
          Forms.tensor A.sign (Forms.totalSign A.sign x) (Forms.totalSign B.sign y) := by
        funext T z
        simp only [Forms.totalSign, Forms.tensor, Forms.mul, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hcard : T.card = U.card + (T \ U).card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
        simp only [map_smul, TensorProduct.mk_apply, tensorSign, TensorProduct.map_tmul,
          pow_apply_sign A]
        simp only [LinearMap.smul_apply, TensorProduct.mk_apply, smul_smul]
        congr 1
        rw [hcard, pow_add]
        ring
      refine (congrArg R ((totalOp_tensor (tensorObj A B) C hxy hw).trans
        (congrArg₂ (· + ·) (congrArg (fun m => Forms.tensor (tensorSign A B) m w)
          (totalOp_tensor A B hx hy)) (congrArg (fun m => Forms.tensor (tensorSign A B) m _)
            hsign)))).trans ?_
      refine Eq.trans ?_ (((totalOp_tensor A (tensorObj B C) hx hyw).trans (congrArg₂ (· + ·) rfl
        (congrArg (fun m => Forms.tensor A.sign _ m) (totalOp_tensor B C hy hw)))).symm)
      simp only [Forms.tensor, Forms.add_mul]
      exact ((hR _ _).trans (congrArg (· + _) (hR _ _))).trans ((add_assoc _ _ _).trans
        ((congrArg₂ (· + ·) (map_assoc_tensor A B C _ _ _) (congrArg₂ (· + ·)
          (map_assoc_tensor A B C _ _ _) (map_assoc_tensor A B C _ _ _))).trans
            (congrArg₂ (· + ·) rfl (Forms.mul_add _ _ _ _ _).symm)))
    have key : R (tensorTotal (tensorObj A B) C (Forms.single ∅ fun _ => t)) =
        tensorTotal A (tensorObj B C) (R (Forms.single ∅ fun _ => t)) := by
      refine BorelSpace.eq_of_tensor_const (tensorSign A B)
        (fun m => R (tensorTotal (tensorObj A B) C m))
        (fun m => tensorTotal A (tensorObj B C) (R m))
        ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_) (fun u c => ?_) t
      · exact (congrArg R (totalOp_zero hρ _ _)).trans hR0
      · exact (congrArg _ hR0).trans (totalOp_zero hρ' _ _)
      · exact (congrArg R (totalOp_add_of_mem hρ _ _ ha hb)).trans (hR _ _)
      · exact (congrArg _ (hR a b)).trans (totalOp_add_of_mem hρ' _ _ (hRm a ha) (hRm b hb))
      have hc := BorelSpace.const_mem_cochains (S := S) c
      let E : (Finset (Root n ℓ) → S.Point → A.carrier ⊗[ℂ] B.carrier) → _ :=
        fun m => Forms.tensor (tensorSign A B) m (Forms.single ∅ fun _ => c)
      have hEm : ∀ m ∈ S.cochains (A.carrier ⊗[ℂ] B.carrier),
          E m ∈ S.cochains ((A.carrier ⊗[ℂ] B.carrier) ⊗[ℂ] C.carrier) := fun m hm =>
        BorelSpace.tensor_mem_cochains hm hc
      have hE : ∀ a b, E (a + b) = E a + E b := fun a b => Forms.add_mul _ _ _ _ _
      have hE0 : E 0 = 0 := Forms.zero_mul _ _ _
      refine BorelSpace.eq_of_tensor_const A.sign
        (fun m => R (tensorTotal (tensorObj A B) C (E m)))
        (fun m => tensorTotal A (tensorObj B C) (R (E m)))
        ?_ ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_) (fun a b => ?_) u
      · exact (congrArg (fun m => R (tensorTotal (tensorObj A B) C m)) hE0).trans
          ((congrArg R (totalOp_zero hρ _ _)).trans hR0)
      · exact (congrArg (fun m => tensorTotal A (tensorObj B C) (R m)) hE0).trans
          ((congrArg _ hR0).trans (totalOp_zero hρ' _ _))
      · exact (congrArg (fun m => R (tensorTotal (tensorObj A B) C m)) (hE a b)).trans
          ((congrArg R (totalOp_add_of_mem hρ _ _ (hEm a ha) (hEm b hb))).trans (hR _ _))
      · exact (congrArg (fun m => tensorTotal A (tensorObj B C) (R m)) (hE a b)).trans
          ((congrArg _ (hR _ _)).trans (totalOp_add_of_mem hρ' _ _ (hRm _ (hEm a ha))
            (hRm _ (hEm b hb))))
      refine (prod (BorelSpace.const_mem_cochains a) (BorelSpace.const_mem_cochains b) hc).trans
        (congrArg _ ?_)
      exact (map_assoc_tensor A B C _ _ _).symm
    refine (congrFun (congrFun key T) z).trans (congrFun (congrFun
      (congrArg (tensorTotal A (tensorObj B C))
        (show R (Forms.single ∅ fun _ => t) = Forms.single ∅ fun _ => M t from ?_)) T) z)
    funext T z
    by_cases hT : T = ∅
    · subst hT; simp [R, Forms.single_apply_self]
    · simp [R, Forms.single_apply_ne hT]

end EquivariantFactorization

end MatrixFactorization
