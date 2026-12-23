/-
Any number of ordered loops, with classical values.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Adjoin

/-!
# Ordered loops with classical values

Loops are adjoined one after the other.  At each step a family of endomorphisms that commutes
with the morphisms is a vector on which the entries of the new loop take its values, so that the
ordered products of the entries are separated by tuples of such families.

* `ShortProofs.CharacterVariety.Model.handleColour`: the crossing of two loops, two to a handle.
* `ShortProofs.CharacterVariety.Model.exists_orderedLoops`: the model.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace ShortProofs.CharacterVariety.Model

/-- The crossing of the loops `i`, `j`: linked in one handle, unlinked otherwise. -/
def handleColour (i j : ℕ) : Bool := decide (i / 2 ≠ j / 2)

/-- For `i < j < k` the loops `i`, `k` are in different handles. -/
theorem handleColour_eq_true {i j k : ℕ} (hij : i < j) (hjk : j < k) : handleColour i k = true :=
  decide_eq_true (by omega)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type} [CommRing k] {q : kˣ}

section Contract

variable {U W B : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U] [Module.Free k U]
  [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Free k W] [Ring B] [Algebra k B]

/-- The entries of separated matrices multiply. -/
theorem entriesOf_contractRight_mul (ξ : Module.Dual k (Module.End k W))
    (η : Module.Dual k (Module.End k U)) (m : Module.End k W ⊗[k] B) (n : Module.End k U ⊗[k] B) :
    entriesOf (ChainFactorization.contractRight U B ξ (rightFactor U m * leftFactor W n)) η =
      entriesOf m ξ * entriesOf n η := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul f c =>
      simp only [rightFactor, leftFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, ChainFactorization.contractRight,
            LinearMap.rTensor_tmul]
      have h : (Module.End.lTensorAlgHom k W U e) * (Module.End.rTensorAlgHom k U W f) =
          TensorProduct.map f e :=
        LinearMap.lTensor_comp_rTensor ..
      rw [h, contractSecond_map, entriesOf_tmul, entriesOf_tmul, entriesOf_tmul, map_smul,
        smul_eq_mul, smul_mul_smul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]

end Contract

variable {B : Type 1} [Ring B] [Algebra k B] {R : RFamily G k q} (hR : IsRMatrixFamily R)

/-- The entry of a natural family at the unit object. -/
def unitEntry : NaturalFamily G k q B →ₗ[k] B :=
  LinearMap.applyₗ (R := k) (LinearMap.applyₗ (R := k) (M₂ := k) (1 : k)) ∘ₗ entriesOf ∘ₗ
    familyValue (𝟙_ (FreeLusztigRep G k q))

/-- The family `z ⊗ 1` of endomorphisms that commute with the morphisms. -/
def constFamily (z : ∀ U : FreeLusztigRep G k q, Module.End k U.obj.V)
    (hz : ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) :
    NaturalFamily G k q B :=
  ⟨fun U => z U ⊗ₜ[k] 1, fun U U' f => by
    rw [EndIntertwines, afterMap_tmul, beforeMap_tmul, hz f]⟩

theorem familyValue_constFamily (z : ∀ U : FreeLusztigRep G k q, Module.End k U.obj.V)
    (hz : ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1)
    (U : FreeLusztigRep G k q) :
    familyValue U (constFamily (B := B) z hz) = z U ⊗ₜ[k] 1 :=
  rfl

/-- The value of a natural family next to the unit object, on its left. -/
theorem productValue_unit_left (z : NaturalFamily G k q B) (W : FreeLusztigRep G k q) :
    productValue z (𝟙_ (FreeLusztigRep G k q)) W = rightFactor k (familyValue W z) := by
  let e := TensorProduct.lid k W.obj.V
  let post : (k ⊗[k] W.obj.V →ₗ[k] W.obj.V) →ₗ[k] Module.End k (k ⊗[k] W.obj.V) :=
    LinearMap.compRight k e.symm.toLinearMap (M := k ⊗[k] W.obj.V)
  have h₁ : ∀ m, post.rTensor B (afterMap B e.toLinearMap m) = m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [post, ← LinearMap.comp_assoc]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ m, post.rTensor B (beforeMap B e.toLinearMap m) = rightFactor k m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      simp only [post, beforeMap_tmul, LinearMap.rTensor_tmul, rightFactor,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      exact TensorProduct.ext' fun c u => by
        change (1 : k) ⊗ₜ[k] f (c • u) = c ⊗ₜ[k] f u
        rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := intertwines_familyValue (λ_ W).hom z
  exact (h₁ _).symm.trans ((congrArg (post.rTensor B) h).trans (h₂ _))

include hR

omit [Algebra k B] in
theorem bracket_unit_left (W : FreeLusztigRep G k q) [Algebra k B]
    (X : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    bracket (slotLeft (𝟙_ _) W)
        (scOp (R (𝟙_ _) W).1 * rightFactor (𝟙_ (FreeLusztigRep G k q)).obj.V X) z =
      bracket (slotLeft (𝟙_ _) W) (rightFactor (𝟙_ (FreeLusztigRep G k q)).obj.V X) z := by
  rw [hR.unit_left, Units.val_one, map_one, one_mul]

/-- An old entry multiplies the entry at the unit object. -/
theorem unitEntry_oldLoop (b : Bool)
    (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) (W : FreeLusztigRep G k q)
    (ξ : Module.Dual k (Module.End k W.obj.V)) (z : NaturalFamily G k q B) :
    unitEntry (entriesOf (oldLoop hR b L W) ξ z) = entriesOf (L W) ξ * unitEntry z := by
  have h := bracket_oldLoop hR b L (𝟙_ _) W z
  rw [bracket_unit_left hR, hR.unit_left, (hR.isRMatrixFamily_crossing b).unit_left, inv_one,
    Units.val_one, map_one, one_mul, mul_one, mul_one] at h
  have e := congrArg (fun m => entriesOf
    (ChainFactorization.contractRight (𝟙_ (FreeLusztigRep G k q)).obj.V B ξ m)
    (LinearMap.applyₗ (R := k) (M₂ := k) (1 : k))) h
  rw [contractRight_bracket] at e
  exact e.trans (entriesOf_contractRight_mul ξ _ _ _)

/-- The entries of the new loop take the values of a constant family. -/
theorem unitEntry_newLoop (W : FreeLusztigRep G k q) (ξ : Module.Dual k (Module.End k W.obj.V))
    (z : ∀ U : FreeLusztigRep G k q, Module.End k U.obj.V)
    (hz : ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) :
    unitEntry (entriesOf (newLoop (B := B) hR W) ξ (constFamily z hz)) = ξ (z W) • 1 := by
  have h := bracket_newLoop (B := B) hR (𝟙_ _) W (constFamily z hz)
  rw [bracket_unit_left hR, hR.unit_left, Units.val_one, map_one, one_mul,
    productValue_unit_left, familyValue_constFamily] at h
  have e := congrArg (fun m => entriesOf
    (ChainFactorization.contractRight (𝟙_ (FreeLusztigRep G k q)).obj.V B ξ m)
    (LinearMap.applyₗ (R := k) (M₂ := k) (1 : k))) h
  rw [contractRight_bracket] at e
  refine e.trans ?_
  have h1 := entriesOf_contractRight_mul (B := B) ξ (LinearMap.applyₗ (R := k) (M₂ := k) (1 : k))
    (z W ⊗ₜ[k] (1 : B)) 1
  rw [map_one, mul_one, Algebra.TensorProduct.one_def, entriesOf_tmul, entriesOf_tmul] at h1
  refine h1.trans ?_
  simp

omit hR in
/-- Operators that multiply the entry at the unit object do so in products. -/
theorem unitEntry_prod {n : ℕ} (f : Fin n → FamilyOperators G k q B) (b : Fin n → B)
    (h : ∀ i z, unitEntry (f i z) = b i * unitEntry z) (z : NaturalFamily G k q B) :
    unitEntry ((List.ofFn f).prod z) = (List.ofFn b).prod * unitEntry z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply, h,
      ih (fun i => f i.succ) (fun i => b i.succ) (fun i => h i.succ), mul_assoc]

/-- **Ordered loops with classical values.** -/
theorem exists_orderedLoops (n : ℕ) :
    ∃ (B : Type 1) (_ : Ring B) (_ : Algebra k B)
      (X : Fin n → ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B),
      (∀ i, IsLoopFamily R (X i)) ∧
      (∀ i j : Fin n, i < j → Exchange R (handleColour i j) (X i) (X j)) ∧
      ∀ z : Fin n → ∀ U : FreeLusztigRep G k q, Module.End k U.obj.V,
        (∀ i, ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U'),
          f.hom.1 ∘ₗ z i U = z i U' ∘ₗ f.hom.1) →
        ∃ χ : B →ₗ[k] k, ∀ (W : Fin n → FreeLusztigRep G k q)
          (ξ : ∀ i, Module.Dual k (Module.End k (W i).obj.V)),
          χ (List.ofFn fun i => entriesOf (X i (W i)) (ξ i)).prod = ∏ i, ξ i (z i (W i)) := by
  induction n with
  | zero =>
    exact ⟨ULift.{1} k, inferInstance, inferInstance, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, fun z _ => ⟨ULift.moduleEquiv.toLinearMap, fun W ξ => by simp⟩⟩
  | succ n ih =>
    obtain ⟨B, _, _, X, hX, hexch, hval⟩ := ih
    let X' : Fin (n + 1) → ∀ V : FreeLusztigRep G k q,
        Module.End k V.obj.V ⊗[k] FamilyOperators G k q B :=
      Fin.lastCases (newLoop hR) fun i => oldLoop hR (handleColour i n) (X i)
    have hl : X' (Fin.last n) = newLoop hR := Fin.lastCases_last ..
    have hc : ∀ i, X' (Fin.castSucc i) = oldLoop hR (handleColour i n) (X i) := fun i =>
      Fin.lastCases_castSucc ..
    refine ⟨FamilyOperators G k q B, inferInstance, inferInstance, X', fun i => ?_,
      fun i j hij => ?_, fun z hz => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact hl ▸ isLoopFamily_newLoop hR
      | cast i => exact hc i ▸ isLoopFamily_oldLoop hR _ (hX i)
    · induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hl, hc, Fin.val_last, Fin.val_castSucc]
          exact exchange_newLoop hR _ _
        | cast j =>
          rw [hc, hc, Fin.val_castSucc, Fin.val_castSucc,
            handleColour_eq_true (Fin.castSucc_lt_castSucc_iff.1 hij) j.isLt]
          exact exchange_old hR _ _ (hexch i j (Fin.castSucc_lt_castSucc_iff.1 hij))
    · obtain ⟨χ, hχ⟩ := hval (fun i => z i.castSucc) fun i => hz i.castSucc
      let z₀ : NaturalFamily G k q B := constFamily (z (Fin.last n)) (hz _)
      refine ⟨χ ∘ₗ unitEntry ∘ₗ LinearMap.applyₗ (R := k) z₀, fun W ξ => ?_⟩
      rw [List.ofFn_succ', List.prod_concat, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply, Module.End.mul_apply,
        unitEntry_prod _ (fun i => entriesOf (X i (W i.castSucc)) (ξ i.castSucc)) (fun i y => by
          rw [hc]; exact unitEntry_oldLoop hR _ _ _ _ y), hl,
        unitEntry_newLoop hR _ _ _ (hz _), mul_smul_comm, mul_one, map_smul,
        hχ (fun i => W i.castSucc) (fun i => ξ i.castSucc), Fin.prod_univ_castSucc, smul_eq_mul,
        mul_comm]

end ShortProofs.CharacterVariety.Model

end
