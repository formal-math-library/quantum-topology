import Canon.Published5.FilteredBialgebra
import Canon.Published5.GradedOperations

/-!
# The laws of the associated graded algebra, coalgebra and bialgebra

The operations that the associated graded space of a filtered algebra, coalgebra or bialgebra `A`
inherits from `A` make it an algebra, a coalgebra or a bialgebra.

## Main results

* `Published5.IsFilteredAlgebra.grMul_symbol`: the product of classes.
* `Published5.IsFilteredCoalgebra.grComul_symbol_of_eq_sum`: the coproduct of a class.
* `Published5.IsFilteredAlgebra.grMul_assoc`, `Published5.IsFilteredCoalgebra.grComul_coassoc`:
  product and coproduct are associative and coassociative.
* `Published5.IsFilteredBialgebra.grComul_grMul`: the coproduct is multiplicative.
* `Published5.HasFilteredCounit.grCounit_rTensor_comp_grComul`,
  `Published5.HasFilteredCounit.grCounit_lTensor_comp_grComul`: the laws of the counit.
-/

noncomputable section

open TensorProduct

universe u v

namespace Published5

variable {K : Type u} {A : Type v} [Field K]

/-- The product of a tensor product of algebras, in terms of the two products. -/
theorem tensor_mul_eq_map₂ {R B C : Type*} [CommRing R] [Ring B] [Algebra R B] [Ring C]
    [Algebra R C] (z w : B ⊗[R] C) :
    z * w = TensorProduct.map₂ (LinearMap.mul R B) (LinearMap.mul R C) z w := by
  change Algebra.TensorProduct.mul z w = _
  rw [Algebra.TensorProduct.mul]

section Product

namespace IsFilteredAlgebra

variable [Ring A] [Algebra K A] {F : VectorSpaceFiltration K A}

theorem mul_mem_step (hF : IsFilteredAlgebra F) {p q : ℕ} {a b : A} (ha : a ∈ step F p)
    (hb : b ∈ step F q) : a * b ∈ step F (p + q) :=
  hF.mul_le p q (Submodule.mul_mem_mul ha hb)

variable (hF : IsFilteredAlgebra F)

theorem grMul_symbol (p q : ℕ) (a : step F p) (b : step F q) :
    hF.grMul (symbol F p a) (symbol F q b) = symbol F (p + q) ⟨a * b, hF.mul_mem_step a.2 b.2⟩ := by
  rw [grMul, TensorProduct.curry_apply, LinearMap.comp_apply, gradedTensor_symbol, gradedMap_symbol]
  rfl

theorem grMul_assoc (x y z : F.AssocGraded) :
    hF.grMul (hF.grMul x y) z = hF.grMul x (hF.grMul y z) := by
  induction x using symbol_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | symbol p a =>
    induction y using symbol_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | symbol q b =>
      induction z using symbol_induction with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | symbol r c =>
        rw [grMul_symbol, grMul_symbol, grMul_symbol, grMul_symbol]
        exact symbol_congr (add_assoc p q r) (mul_assoc _ _ _) _ _

theorem one_grMul (x : F.AssocGraded) : hF.grMul (symbol F 0 ⟨1, hF.one_mem⟩) x = x := by
  induction x using symbol_induction with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | symbol n a =>
    rw [grMul_symbol]
    exact symbol_congr (zero_add n) (one_mul _) _ _

theorem grMul_one (x : F.AssocGraded) : hF.grMul x (symbol F 0 ⟨1, hF.one_mem⟩) = x := by
  induction x using symbol_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | symbol n a =>
    rw [grMul_symbol]
    exact symbol_congr (add_zero n) (mul_one _) _ _

/-- The class of a product in `A ⊗ A` is the product of the classes. -/
theorem isTensorSymbol_mul {m n : ℕ} {x y : A ⊗[K] A}
    {z w : F.AssocGraded ⊗[K] F.AssocGraded} (hx : IsTensorSymbol F m x z)
    (hy : IsTensorSymbol F n y w) :
    IsTensorSymbol F (m + n) (x * y) (TensorProduct.map₂ hF.grMul hF.grMul z w) := by
  refine hx.induction (P := fun x z => IsTensorSymbol F (m + n) (x * y)
    (TensorProduct.map₂ hF.grMul hF.grMul z w)) ?_ ?_ ?_
  · rw [zero_mul, map_zero, LinearMap.zero_apply]
    exact isTensorSymbol_zero _
  · intro x x' z z' h h'
    rw [add_mul, map_add, LinearMap.add_apply]
    exact h.add h'
  · intro p q hpq a b
    refine hy.induction (P := fun y w => IsTensorSymbol F (m + n) (_ * y)
      (TensorProduct.map₂ hF.grMul hF.grMul _ w)) ?_ ?_ ?_
    · rw [mul_zero, map_zero]
      exact isTensorSymbol_zero _
    · intro y y' w w' h h'
      rw [mul_add, map_add]
      exact h.add h'
    · intro p' q' hpq' a' b'
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map₂_apply_tmul,
        TensorProduct.map_tmul, grMul_symbol, grMul_symbol]
      exact isTensorSymbol_tmul (by omega) ⟨a.1 * a'.1, hF.mul_mem_step a.2 a'.2⟩
        ⟨b.1 * b'.1, hF.mul_mem_step b.2 b'.2⟩

end IsFilteredAlgebra

end Product

section Coproduct

variable [AddCommGroup A] [Module K A] {F : VectorSpaceFiltration K A}

theorem eq_of_map_leadingPart {z z' : F.AssocGraded ⊗[K] (F.AssocGraded ⊗[K] F.AssocGraded)}
    (h : ∀ p q r, TensorProduct.map (leadingPart F p)
      (TensorProduct.map (leadingPart F q) (leadingPart F r)) z = TensorProduct.map
        (leadingPart F p) (TensorProduct.map (leadingPart F q) (leadingPart F r)) z') :
    z = z' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_rTensor (leadingPart F) (eq_zero_of_leadingPart F) _ fun p => ?_
  refine eq_zero_of_forall_lTensor (ι := ℕ × ℕ)
    (fun qr => TensorProduct.map (leadingPart F qr.1) (leadingPart F qr.2))
    (fun v hv => eq_zero_of_map_leadingPart F v fun q r => hv (q, r)) _ fun qr => ?_
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, map_sub, sub_eq_zero]
  exact h p qr.1 qr.2

variable [Coalgebra K A]

namespace IsFilteredCoalgebra

variable (hF : IsFilteredCoalgebra F)

theorem gradedTensor_grComul (x : F.AssocGraded) : gradedTensor F (hF.grComul x) =
    gradedMap F (tensorSquare F) (Coalgebra.comul (R := K)) hF.comul_mem_step hF.comul_mem_nextStep
      x :=
  (LinearEquiv.ofBijective (gradedTensor F) (gradedTensor_bijective F)).apply_symm_apply _

/-- The coproduct on the quotients of a filtered coalgebra. -/
def comulQuot {n p q : ℕ} (h : p + q = n) :
    A ⧸ nextStep F n →ₗ[K] (A ⧸ nextStep F p) ⊗[K] (A ⧸ nextStep F q) :=
  (nextStep F n).liftQ
    (TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ ∘ₗ Coalgebra.comul (R := K))
    fun a ha => map_mkQ_eq_zero F p q (h ▸ hF.comul_mem_nextStep n a ha)

theorem comulQuot_comp_mkQ {n p q : ℕ} (h : p + q = n) :
    hF.comulQuot h ∘ₗ (nextStep F n).mkQ =
      TensorProduct.map (nextStep F p).mkQ (nextStep F q).mkQ ∘ₗ Coalgebra.comul (R := K) :=
  Submodule.liftQ_mkQ _ _ _

theorem map_leadingPart_comp_grComul {n p q : ℕ} (h : p + q = n) :
    TensorProduct.map (leadingPart F p) (leadingPart F q) ∘ₗ hF.grComul =
      hF.comulQuot h ∘ₗ leadingPart F n := by
  refine hom_ext_symbol F fun m a => ?_
  rw [← leadingSquare_comp_gradedTensor, LinearMap.comp_apply, LinearMap.comp_apply,
    gradedTensor_grComul, gradedMap_symbol, LinearMap.comp_apply]
  rcases eq_or_ne m n with rfl | hm
  · rw [leadingSquare_symbol F h.symm, leadingPart_symbol]
    exact (LinearMap.congr_fun (hF.comulQuot_comp_mkQ h) a.1).symm
  · rw [leadingSquare_symbol_of_ne F (h.symm ▸ hm), leadingPart_symbol_of_ne F hm, map_zero]

theorem grComul_coassoc : (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
    hF.grComul.rTensor F.AssocGraded ∘ₗ hF.grComul =
      hF.grComul.lTensor F.AssocGraded ∘ₗ hF.grComul := by
  refine LinearMap.ext fun x => eq_of_map_leadingPart fun p q r => ?_
  have hl : TensorProduct.map (leadingPart F p) (TensorProduct.map (leadingPart F q)
      (leadingPart F r)) ∘ₗ (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
        hF.grComul.rTensor F.AssocGraded ∘ₗ hF.grComul =
      (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ (hF.comulQuot (p := p) (q := q) rfl).rTensor _ ∘ₗ
        hF.comulQuot rfl ∘ₗ leadingPart F (p + q + r) := by
    rw [← LinearMap.comp_assoc, TensorProduct.map_map_comp_assoc_eq, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ (LinearMap.rTensor _ _), LinearMap.map_comp_rTensor,
      map_leadingPart_comp_grComul _ rfl, ← LinearMap.rTensor_comp_map, LinearMap.comp_assoc,
      map_leadingPart_comp_grComul _ rfl]
  have hr : TensorProduct.map (leadingPart F p) (TensorProduct.map (leadingPart F q)
      (leadingPart F r)) ∘ₗ hF.grComul.lTensor F.AssocGraded ∘ₗ hF.grComul =
      (hF.comulQuot (p := q) (q := r) rfl).lTensor _ ∘ₗ
        hF.comulQuot (add_assoc p q r).symm ∘ₗ leadingPart F (p + q + r) := by
    rw [← LinearMap.comp_assoc, LinearMap.map_comp_lTensor,
      map_leadingPart_comp_grComul _ rfl, ← LinearMap.lTensor_comp_map, LinearMap.comp_assoc,
      map_leadingPart_comp_grComul _ (add_assoc p q r).symm]
  obtain ⟨a, ha⟩ := (nextStep F (p + q + r)).mkQ_surjective (leadingPart F (p + q + r) x)
  refine (LinearMap.congr_fun hl x).trans (Eq.trans ?_ (LinearMap.congr_fun hr x).symm)
  have h1 : (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
      (hF.comulQuot (p := p) (q := q) rfl).rTensor (A ⧸ nextStep F r) ∘ₗ hF.comulQuot rfl ∘ₗ
        (nextStep F (p + q + r)).mkQ =
      (hF.comulQuot (p := q) (q := r) rfl).lTensor (A ⧸ nextStep F p) ∘ₗ
        hF.comulQuot (add_assoc p q r).symm ∘ₗ (nextStep F (p + q + r)).mkQ := by
    rw [comulQuot_comp_mkQ, comulQuot_comp_mkQ, ← LinearMap.comp_assoc _ _ (LinearMap.rTensor _ _),
      LinearMap.rTensor_comp_map, comulQuot_comp_mkQ, ← LinearMap.map_comp_rTensor,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← TensorProduct.map_map_comp_assoc_eq,
      LinearMap.comp_assoc, Coalgebra.coassoc, ← LinearMap.comp_assoc _ _ (LinearMap.lTensor _ _),
      LinearMap.lTensor_comp_map, comulQuot_comp_mkQ, ← LinearMap.comp_assoc,
      LinearMap.map_comp_lTensor]
  have h2 := LinearMap.congr_fun h1 a
  simp only [LinearMap.comp_apply, ha] at h2 ⊢
  exact h2

theorem isTensorSymbol_comul (n : ℕ) (a : step F n) :
    IsTensorSymbol F n (Coalgebra.comul (R := K) a.1) (hF.grComul (symbol F n a)) :=
  ⟨hF.comul_mem_step n a a.2, (hF.gradedTensor_grComul _).trans (gradedMap_symbol ..)⟩

/-- **The coproduct of the associated graded coalgebra on a class**, from any way to write the
coproduct of an element of degree `n` as a sum of pure tensors of total degree `n`. -/
theorem grComul_symbol_of_eq_sum {ι : Type*} (s : Finset ι) (n : ℕ) (p q : ι → ℕ)
    (h : ∀ i, p i + q i = n) (a : ∀ i, step F (p i)) (b : ∀ i, step F (q i)) (c : step F n)
    (hc : Coalgebra.comul (R := K) c.1 = ∑ i ∈ s, (a i).1 ⊗ₜ[K] (b i).1) :
    hF.grComul (symbol F n c) = ∑ i ∈ s, symbol F (p i) (a i) ⊗ₜ[K] symbol F (q i) (b i) := by
  refine (hF.isTensorSymbol_comul n c).unique ?_
  rw [hc]
  exact Finset.sum_hom_rel (isTensorSymbol_zero n) fun i _ _ hi =>
    (isTensorSymbol_tmul (h i) (a i) (b i)).add hi

end IsFilteredCoalgebra

namespace HasFilteredCounit

variable (hε : HasFilteredCounit F)

theorem grCounit_symbol_zero (a : step F 0) :
    hε.grCounit (symbol F 0 a) = Coalgebra.counit (R := K) a.1 :=
  liftSymbol_symbol ..

theorem grCounit_symbol_of_ne {n : ℕ} (h : n ≠ 0) (a : step F n) :
    hε.grCounit (symbol F n a) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  exact liftSymbol_symbol ..

/-- The counit on the quotient of a filtered coalgebra by what its factor of degree `0` divides
out. -/
def counitQuot : A ⧸ nextStep F 0 →ₗ[K] K :=
  (nextStep F 0).liftQ (Coalgebra.counit (R := K)) fun a ha => hε a ha

theorem counitQuot_comp_mkQ :
    hε.counitQuot ∘ₗ (nextStep F 0).mkQ = Coalgebra.counit (R := K) (A := A) :=
  Submodule.liftQ_mkQ _ _ _

theorem counitQuot_comp_leadingPart : hε.counitQuot ∘ₗ leadingPart F 0 = hε.grCounit := by
  refine hom_ext_symbol F fun n a => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LinearMap.comp_apply, leadingPart_symbol, grCounit_symbol_zero, ← LinearMap.comp_apply,
      counitQuot_comp_mkQ]
  · rw [LinearMap.comp_apply, leadingPart_symbol_of_ne _ hn, grCounit_symbol_of_ne _ hn, map_zero]

theorem grCounit_rTensor_comp_grComul (hF : IsFilteredCoalgebra F) :
    hε.grCounit.rTensor F.AssocGraded ∘ₗ hF.grComul = TensorProduct.mk K K F.AssocGraded 1 := by
  refine LinearMap.ext fun x => sub_eq_zero.1 ?_
  refine eq_zero_of_forall_lTensor (leadingPart F) (eq_zero_of_leadingPart F) _ fun n => ?_
  rw [map_sub, sub_eq_zero]
  have hl : (leadingPart F n).lTensor K ∘ₗ hε.grCounit.rTensor F.AssocGraded ∘ₗ hF.grComul =
      hε.counitQuot.rTensor _ ∘ₗ hF.comulQuot (zero_add n) ∘ₗ leadingPart F n := by
    rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor, ← counitQuot_comp_leadingPart,
      ← LinearMap.rTensor_comp_map, LinearMap.comp_assoc, hF.map_leadingPart_comp_grComul]
  obtain ⟨a, ha⟩ := (nextStep F n).mkQ_surjective (leadingPart F n x)
  refine (LinearMap.congr_fun hl x).trans ?_
  have h1 : hε.counitQuot.rTensor _ ∘ₗ hF.comulQuot (zero_add n) ∘ₗ (nextStep F n).mkQ =
      (nextStep F n).mkQ.lTensor K ∘ₗ TensorProduct.mk K K A 1 := by
    rw [hF.comulQuot_comp_mkQ, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map,
      counitQuot_comp_mkQ, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_assoc,
      Coalgebra.rTensor_counit_comp_comul]
  have h2 := LinearMap.congr_fun h1 a
  simp only [LinearMap.comp_apply, ha, TensorProduct.mk_apply, LinearMap.lTensor_tmul] at h2 ⊢
  exact h2

theorem grCounit_lTensor_comp_grComul (hF : IsFilteredCoalgebra F) :
    hε.grCounit.lTensor F.AssocGraded ∘ₗ hF.grComul =
      (TensorProduct.mk K F.AssocGraded K).flip 1 := by
  refine LinearMap.ext fun x => sub_eq_zero.1 ?_
  refine eq_zero_of_forall_rTensor (leadingPart F) (eq_zero_of_leadingPart F) _ fun n => ?_
  rw [map_sub, sub_eq_zero]
  have hl : (leadingPart F n).rTensor K ∘ₗ hε.grCounit.lTensor F.AssocGraded ∘ₗ hF.grComul =
      hε.counitQuot.lTensor _ ∘ₗ hF.comulQuot (add_zero n) ∘ₗ leadingPart F n := by
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor, ← counitQuot_comp_leadingPart,
      ← LinearMap.lTensor_comp_map, LinearMap.comp_assoc, hF.map_leadingPart_comp_grComul]
  obtain ⟨a, ha⟩ := (nextStep F n).mkQ_surjective (leadingPart F n x)
  refine (LinearMap.congr_fun hl x).trans ?_
  have h1 : hε.counitQuot.lTensor _ ∘ₗ hF.comulQuot (add_zero n) ∘ₗ (nextStep F n).mkQ =
      (nextStep F n).mkQ.rTensor K ∘ₗ (TensorProduct.mk K A K).flip 1 := by
    rw [hF.comulQuot_comp_mkQ, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_map,
      counitQuot_comp_mkQ, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc,
      Coalgebra.lTensor_counit_comp_comul]
  have h2 := LinearMap.congr_fun h1 a
  simp only [LinearMap.comp_apply, ha, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearMap.rTensor_tmul] at h2 ⊢
  exact h2

end HasFilteredCounit

end Coproduct

section Bialgebra

variable [Ring A] [Bialgebra K A] {F : VectorSpaceFiltration K A}

namespace IsFilteredBialgebra

variable (hF : IsFilteredBialgebra F)

theorem grComul_one : hF.grComul (symbol F 0 ⟨1, hF.one_mem⟩) =
    symbol F 0 ⟨1, hF.one_mem⟩ ⊗ₜ symbol F 0 ⟨1, hF.one_mem⟩ := by
  refine (hF.isTensorSymbol_comul 0 ⟨1, hF.one_mem⟩).unique ?_
  rw [Bialgebra.comul_one]
  exact isTensorSymbol_tmul (add_zero 0) ⟨1, hF.one_mem⟩ ⟨1, hF.one_mem⟩

theorem grComul_grMul (x y : F.AssocGraded) : hF.grComul (hF.grMul x y) =
    TensorProduct.map₂ hF.grMul hF.grMul (hF.grComul x) (hF.grComul y) := by
  induction x using symbol_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | symbol p a =>
    induction y using symbol_induction with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | symbol q b =>
      rw [hF.grMul_symbol]
      refine (hF.isTensorSymbol_comul (p + q) ⟨a.1 * b.1, hF.mul_mem_step a.2 b.2⟩).unique ?_
      rw [Bialgebra.comul_mul]
      exact hF.isTensorSymbol_mul (hF.isTensorSymbol_comul p a) (hF.isTensorSymbol_comul q b)

end IsFilteredBialgebra

namespace HasFilteredCounit

variable (hε : HasFilteredCounit F) (hF : IsFilteredAlgebra F)

theorem grCounit_one : hε.grCounit (symbol F 0 ⟨1, hF.one_mem⟩) = 1 :=
  (hε.grCounit_symbol_zero ⟨1, hF.one_mem⟩).trans Bialgebra.counit_one

theorem grCounit_grMul (x y : F.AssocGraded) :
    hε.grCounit (hF.grMul x y) = hε.grCounit x * hε.grCounit y := by
  induction x using symbol_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | symbol p a =>
    induction y using symbol_induction with
    | zero => simp only [map_zero, mul_zero]
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | symbol q b =>
      rw [hF.grMul_symbol]
      rcases eq_or_ne p 0 with rfl | hp
      · rcases eq_or_ne q 0 with rfl | hq
        · rw [hε.grCounit_symbol_zero a, hε.grCounit_symbol_zero b, ← Bialgebra.counit_mul]
          exact hε.grCounit_symbol_zero _
        · rw [grCounit_symbol_of_ne _ hq, grCounit_symbol_of_ne _ (by omega), mul_zero]
      · rw [grCounit_symbol_of_ne _ hp, grCounit_symbol_of_ne _ (by omega), zero_mul]

end HasFilteredCounit

end Bialgebra

end Published5
