/-
Words as a basis of the tensor powers of a representation in a quotient category.
-/
import Canon.BraidRep.Basic
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hecke.TensorRep
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.QuantumGroup.TypeAVector.Braiding
import Canon.TensorCat.QuotientMonoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Words in the tensor powers of a representation

Let `P` be a class of representations of a bialgebra that is closed under tensor products, `J` a
tensor ideal of it and `Y` an object of the quotient by `J`, with a basis `e` of the underlying
space.  The tensor powers of `Y` are classes of representations with a basis indexed by the
words in the letters of `e`.

* `QuantumGroup.TypeAVector.wordBasis`: this basis.
* `QuantumGroup.TypeAVector.placeEnd`: an endomorphism of `Y ⊗ Y` at two neighbouring factors;
  its class is the braid generator when that of the endomorphism is the braiding.
* `QuantumGroup.TypeAVector.placeEnd_wordBasis`: the braiding of the defining representation of
  type `A` at two neighbouring factors acts on words by the exchange operator of the Hecke
  algebra.
* `QuantumGroup.TypeAVector.powerHom`: so the Hecke algebra acts on the tensor power by classes
  of homomorphisms of representations.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

open HeckeAlgebraB.TensorRep (bas op alpha beta posL posR)

noncomputable section

namespace QuantumGroup.TypeAVector

/-- Exchanging two neighbouring letters of a word commutes with putting a letter in front. -/
theorem cons_comp_swap_succ {ι : Type*} {m : ℕ} (a : ι) (w : Fin (m + 1) → ι) (i : Fin m) :
    Fin.cons a w ∘ Equiv.swap i.succ.castSucc i.succ.succ =
      Fin.cons (α := fun _ => ι) a (w ∘ Equiv.swap i.castSucc i.succ) := by
  funext p
  induction p using Fin.cases with
  | zero =>
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), Fin.cons_zero, Fin.cons_zero]
  | succ p =>
    rw [Function.comp_apply, Fin.cons_succ, Function.comp_apply, ← Fin.succ_castSucc,
      Function.Injective.swap_apply (Fin.succ_injective (m + 1)), Fin.cons_succ]

/-- The braiding of the defining representation at the first two factors, on words. -/
theorem assoc_map_vectorBraiding {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {n : ℕ} (e : Module.Basis (Fin (n + 1)) k V) (u : k) (q : kˣ)
    (a c : Fin (n + 1)) (z : W) :
    TensorProduct.assoc k V V W (TensorProduct.map (vectorBraiding e u q) LinearMap.id
        ((TensorProduct.assoc k V V W).symm (e a ⊗ₜ[k] (e c ⊗ₜ[k] z)))) =
      (u * (↑q⁻¹ : k)) • (alpha ((q : k) ^ 2) (fun _ => (q : k) ^ 2) a c • e a ⊗ₜ[k] (e c ⊗ₜ[k] z) +
        beta (q : k) a c • e c ⊗ₜ[k] (e a ⊗ₜ[k] z)) := by
  have h2 : (q : k)⁻¹ * (q : k) = 1 := inv_mul_cancel₀ q.ne_zero
  rw [Units.val_inv_eq_inv_val, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, vectorBraiding_apply,
    ← TensorProduct.smul_tmul', TensorProduct.add_tmul, map_smul, map_add]
  simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul, LinearMap.id_apply,
    smul_add, smul_smul]
  rcases lt_trichotomy a c with h | rfl | h
  · simp only [HeckeAlgebraB.TensorRep.alpha_of_lt _ _ h,
      HeckeAlgebraB.TensorRep.beta_of_lt _ h, if_neg h.ne, if_neg h.not_gt]
    match_scalars <;> field_simp
    all_goals simp
  · simp only [HeckeAlgebraB.TensorRep.alpha_self, HeckeAlgebraB.TensorRep.beta_self, if_true,
      if_neg (lt_irrefl a)]
    match_scalars
    linear_combination (-(u * (q : k))) * h2
  · simp only [HeckeAlgebraB.TensorRep.alpha_of_gt _ _ h,
      HeckeAlgebraB.TensorRep.beta_of_gt _ h, if_neg h.ne', if_pos h]
    match_scalars
    · linear_combination (-u) * h2
    · linear_combination (-(u * (q : k))) * h2

section Power

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Bialgebra k A]
  {P : ObjectProperty (Hopf.FDRep k A)} [P.IsMonoidal] {J : TensorIdeal k P.FullSubcategory}
  (Y : CategoryTheory.Quotient J.homRel)

section Words

variable {ι : Type*} (e : Module.Basis ι k Y.as.obj.V)

/-- The basis of the `m`-th tensor power indexed by the words of length `m`. -/
def wordBasis : ∀ m, Module.Basis (Fin m → ι) k (BraidRep.tensorPow Y m).as.obj.V
  | 0 => Module.Basis.singleton (Fin 0 → ι) k
  | m + 1 => (e.tensorProduct (wordBasis m)).reindex (Fin.consEquiv fun _ => ι)

/-- A word is its first letter tensor the remaining word. -/
theorem wordBasis_cons {m : ℕ} (a : ι) (w : Fin m → ι) :
    wordBasis Y e (m + 1) (Fin.cons a w) = e a ⊗ₜ[k] wordBasis Y e m w := by
  change ((e.tensorProduct (wordBasis Y e m)).reindex (Fin.consEquiv fun _ => ι))
    (Fin.consEquiv (fun _ => ι) (a, w)) = _
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.tensorProduct_apply]

end Words

/-- An endomorphism of the square at the factors `i`, `i + 1` of a tensor power. -/
def placeEnd (b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as) : ∀ m, Fin m →
    ((BraidRep.tensorPow Y (m + 1)).as ⟶ (BraidRep.tensorPow Y (m + 1)).as)
  | 0, i => i.elim0
  | m + 1, i => Fin.cases
      ((α_ Y.as Y.as (BraidRep.tensorPow Y m).as).inv ≫ b ▷ (BraidRep.tensorPow Y m).as ≫
        (α_ Y.as Y.as (BraidRep.tensorPow Y m).as).hom)
      (fun j => Y.as ◁ placeEnd b m j) i

variable {Y}

/-- The class of a placed lift of the braiding is the braid generator. -/
theorem map_placeEnd [BraidedCategory (CategoryTheory.Quotient J.homRel)]
    {b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as} (hb : J.proj.map b = (β_ Y Y).hom) :
    ∀ (m : ℕ) (i : Fin m), J.proj.map (placeEnd Y b m i) = (BraidRep.gen Y m i).hom
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change J.proj.map ((α_ Y.as Y.as (BraidRep.tensorPow Y m).as).inv ≫
        b ▷ (BraidRep.tensorPow Y m).as ≫ (α_ Y.as Y.as (BraidRep.tensorPow Y m).as).hom) =
        (BraidRep.braidFirst Y (BraidRep.tensorPow Y m)).hom
      rw [Functor.map_comp, Functor.map_comp, BraidRep.braidFirst_hom, ← hb]
      rfl
    | succ j =>
      change J.proj.map (Y.as ◁ placeEnd Y b m j) = Y ◁ (BraidRep.gen Y m j).hom
      rw [← map_placeEnd hb m j]
      rfl

variable {n : ℕ} {e : Module.Basis (Fin (n + 1)) k Y.as.obj.V} {b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as}
  {u : k} {q : kˣ}

/-- The braiding of the defining representation at two neighbouring factors is a multiple of the
exchange operator on words. -/
theorem placeEnd_wordBasis (hb : b.hom.1 = vectorBraiding e u q) :
    ∀ (m : ℕ) (i : Fin m) (w : Fin (m + 1) → Fin (n + 1)),
      (placeEnd Y b m i).hom.1 (wordBasis Y e (m + 1) w) = (u * (↑q⁻¹ : k)) •
        (alpha ((q : k) ^ 2) (fun _ => (q : k) ^ 2) (w i.castSucc) (w i.succ) •
            wordBasis Y e (m + 1) w +
          beta (q : k) (w i.castSucc) (w i.succ) •
            wordBasis Y e (m + 1) (w ∘ Equiv.swap i.castSucc i.succ))
  | 0, i, _ => i.elim0
  | m + 1, i, w => by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨a, w, rfl⟩ : ∃ a w', w = Fin.cons a w' := ⟨_, _, (Fin.cons_self_tail w).symm⟩
      obtain ⟨c, w, rfl⟩ : ∃ c w', w = Fin.cons c w' := ⟨_, _, (Fin.cons_self_tail w).symm⟩
      have hswap : Fin.cons a (Fin.cons c w) ∘ Equiv.swap (0 : Fin (m + 2)) 1 =
          Fin.cons c (Fin.cons a w) := by
        funext p
        induction p using Fin.cases with
        | zero => simp [Fin.cons_zero]
        | succ p =>
          induction p using Fin.cases with
          | zero => simp
          | succ p =>
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (by simp [Fin.ext_iff])]
            rfl
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hswap, Fin.cons_zero, Fin.cons_one]
      rw [wordBasis_cons, wordBasis_cons, wordBasis_cons, wordBasis_cons]
      have key := assoc_map_vectorBraiding e u q a c (wordBasis Y e m w)
      rw [← hb] at key
      exact key
    | succ j =>
      obtain ⟨a, w, rfl⟩ : ∃ a w', w = Fin.cons a w' := ⟨_, _, (Fin.cons_self_tail w).symm⟩
      rw [cons_comp_swap_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, wordBasis_cons,
        wordBasis_cons]
      change TensorProduct.map LinearMap.id (placeEnd Y b m j).hom.1
        (e a ⊗ₜ[k] wordBasis Y e (m + 1) w) = _
      rw [TensorProduct.map_tmul, placeEnd_wordBasis hb m j w, LinearMap.id_apply]
      simp only [TensorProduct.tmul_smul, TensorProduct.tmul_add, smul_add]
      rfl

variable (e) in
/-- Words as vectors of the tensor power. -/
def wordEquiv (m : ℕ) :
    ((Fin m → Fin (n + 1)) →₀ k) ≃ₗ[k] (BraidRep.tensorPow Y m).as.obj.V :=
  (wordBasis Y e m).repr.symm

/-- A basis word goes to its basis vector. -/
theorem wordEquiv_bas {m : ℕ} (w : Fin m → Fin (n + 1)) :
    wordEquiv e m (bas w) = wordBasis Y e m w :=
  (wordBasis Y e m).repr_symm_single_one w

/-- In the coordinates of words the braiding at two neighbouring factors is a multiple of the
exchange operator. -/
theorem conj_op_eq_placeEnd (hu : u ≠ 0) (hb : b.hom.1 = vectorBraiding e u q) (m : ℕ)
    (i : Fin m) :
    (wordEquiv e (m + 1)).conj
        (op ((q : k) ^ 2) (q : k) (fun _ => (q : k) ^ 2) i.castSucc i.succ) =
      (u⁻¹ * (q : k)) • (placeEnd Y b m i).hom.1 := by
  refine (wordBasis Y e (m + 1)).ext fun w => ?_
  rw [LinearEquiv.conj_apply_apply, ← wordEquiv_bas, LinearEquiv.symm_apply_apply,
    HeckeAlgebraB.TensorRep.op_bas, map_add, map_smul, map_smul, wordEquiv_bas, wordEquiv_bas,
    LinearMap.smul_apply, placeEnd_wordBasis hb, smul_smul]
  rw [show u⁻¹ * (q : k) * (u * (↑q⁻¹ : k)) = 1 by field_simp; simp, one_smul]

/-- Every element of the Hecke algebra acts by a homomorphism of representations. -/
theorem conj_wordRep_mem_intertwiners (hu : u ≠ 0) (hb : b.hom.1 = vectorBraiding e u q) (m : ℕ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1)) :
    (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) h) ∈
      Hopf.FDRep.intertwiners (BraidRep.tensorPow Y (m + 1)).as.obj
        (BraidRep.tensorPow Y (m + 1)).as.obj := by
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Module.End.one_eq_id,
      LinearEquiv.conj_id]
    exact Submodule.smul_mem _ r (Hopf.FDRep.id_mem_intertwiners _)
  | gen i =>
    rw [OqSL.wordRep, HeckeAlgebraB.TensorRep.rep_T]
    change (wordEquiv e (m + 1)).conj
      (op _ _ _ (⟨i.val, by omega⟩ : Fin m).castSucc (⟨i.val, by omega⟩ : Fin m).succ) ∈ _
    rw [conj_op_eq_placeEnd hu hb]
    exact Submodule.smul_mem _ _ (placeEnd Y b m _).hom.2
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    rw [map_mul, Module.End.mul_eq_comp, LinearEquiv.conj_comp]
    exact Hopf.FDRep.comp_mem_intertwiners hy hx

/-- The homomorphism of representations by which an element of the Hecke algebra acts on a
tensor power. -/
def powerLift (hu : u ≠ 0) (hb : b.hom.1 = vectorBraiding e u q) (m : ℕ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1)) :
    (BraidRep.tensorPow Y (m + 1)).as ⟶ (BraidRep.tensorPow Y (m + 1)).as :=
  ObjectProperty.homMk ⟨_, conj_wordRep_mem_intertwiners hu hb m h⟩

/-- The class of that homomorphism, as a homomorphism of algebras. -/
def powerHom (hu : u ≠ 0) (hb : b.hom.1 = vectorBraiding e u q) (m : ℕ) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + 1) →ₐ[k]
      End (BraidRep.tensorPow Y (m + 1)) where
  toFun h := J.proj.map (powerLift hu hb m h)
  map_one' := by
    refine (congrArg J.proj.map ?_).trans (J.proj.map_id _)
    ext : 1
    apply Hopf.FDRep.hom_ext
    change (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) 1) = LinearMap.id
    rw [map_one, Module.End.one_eq_id, LinearEquiv.conj_id]
  map_mul' h h' := by
    refine (congrArg J.proj.map ?_).trans
      (J.proj.map_comp (powerLift hu hb m h') (powerLift hu hb m h))
    ext : 1
    apply Hopf.FDRep.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, Hopf.FDRep.comp_val]
    refine (congrArg (fun f => (wordEquiv e (m + 1)).conj f) (map_mul _ h h')).trans ?_
    exact LinearEquiv.conj_comp _ _ _
  map_zero' := by
    refine (congrArg J.proj.map ?_).trans (J.proj.map_zero _ _)
    ext : 1
    apply Hopf.FDRep.hom_ext
    change (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) 0) = 0
    rw [map_zero, map_zero]
  map_add' h h' := by
    refine (congrArg J.proj.map ?_).trans J.proj.map_add
    ext : 1
    apply Hopf.FDRep.hom_ext
    change (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) (h + h')) =
      (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) h) +
        (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) h')
    rw [map_add, map_add]
  commutes' r := by
    refine (congrArg J.proj.map (a₂ := r • 𝟙 _) ?_).trans ?_
    · ext : 1
      apply Hopf.FDRep.hom_ext
      change (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) (algebraMap k _ r)) =
        r • LinearMap.id
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Module.End.one_eq_id,
        LinearEquiv.conj_id]
      rfl
    · rw [J.proj.map_smul, J.proj.map_id, Algebra.algebraMap_eq_smul_one]
      rfl

/-- A generator of the Hecke algebra acts as a multiple of the braid generator. -/
theorem smul_powerHom_T [BraidedCategory (CategoryTheory.Quotient J.homRel)] (hu : u ≠ 0)
    (hb : b.hom.1 = vectorBraiding e u q) (hβ : J.proj.map b = (β_ Y Y).hom) {m : ℕ}
    (i : Fin m) :
    (u * (↑q⁻¹ : k)) • powerHom hu hb m (HeckeAlgebraB.T _ _ (i : Fin (m + 1 - 1))) =
      (BraidRep.gen Y m i).hom := by
  rw [← map_placeEnd hβ m i]
  refine (J.proj.map_smul _ _).symm.trans (congrArg J.proj.map ?_)
  ext : 1
  apply Hopf.FDRep.hom_ext
  change (u * (↑q⁻¹ : k)) •
    (wordEquiv e (m + 1)).conj (OqSL.wordRep q (n + 1) (m + 1) (HeckeAlgebraB.T _ _ _)) = _
  rw [OqSL.wordRep, HeckeAlgebraB.TensorRep.rep_T]
  change (u * (↑q⁻¹ : k)) • (wordEquiv e (m + 1)).conj (op _ _ _ i.castSucc i.succ) = _
  rw [conj_op_eq_placeEnd hu hb, smul_smul,
    show u * (↑q⁻¹ : k) * (u⁻¹ * (q : k)) = 1 by field_simp; simp, one_smul]

end Power

end QuantumGroup.TypeAVector

end
