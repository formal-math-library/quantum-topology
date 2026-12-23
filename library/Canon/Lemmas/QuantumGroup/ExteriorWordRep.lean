/-
Tensor powers of the natural representation of U_q(sl_n) on words of letters.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumSchurWeyl.OperatorsCons
import Canon.QuantumGroup.ExteriorPower
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Tensor powers of the natural representation on words

The `m`-th tensor power of the exterior power `Λ^1`, bracketed to the right, is the free module
on the words of length `m`.  The generators of `U_q(sl_n)` act on it by the raising and lowering
operators and by the torus ratios of neighbouring letters.

* `QuantumGroup.exteriorPower.vectorPower`: the tensor power.
* `QuantumGroup.exteriorPower.wordEquiv`: its coordinates in the basis of words.
* `QuantumGroup.exteriorPower.wordRep_eq`: the generators are the operators on words.
-/

open CategoryTheory TensorProduct HeckeAlgebraB

namespace QuantumGroup

namespace exteriorPower

noncomputable section

variable {K : Type} [Field K] (n : ℕ) (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The tensor powers of the natural representation, bracketed to the right. -/
def vectorPower : ℕ →
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))
  | 0 => Hopf.FDRep.trivial K _
  | m + 1 => Hopf.FDRep.tensor (exteriorPower n q 1) (vectorPower m)

/-- The one-element set of a letter. -/
def letterSet (z : Fin n) : Subsets n 1 := ⟨{z}, Finset.card_singleton z⟩

/-- The letters are the one-element sets. -/
theorem letterSet_bijective : Function.Bijective (letterSet n) := by
  constructor
  · intro a b h
    exact Finset.singleton_injective (congrArg Subtype.val h)
  · rintro ⟨S, hS⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    exact ⟨a, rfl⟩

/-- The root operators on the basis vector of a letter. -/
theorem move_letterSet (x y z : Fin n) (h : x ≠ y) :
    move (K := K) 1 x y (Finsupp.single (letterSet n z) 1) =
      if z = y then Finsupp.single (letterSet n x) 1 else 0 := by
  rw [move_single, one_smul]
  split_ifs with hz
  · subst hz
    obtain ⟨T, hT, e⟩ := moved_of (K := K) 1 (x := x) (y := z) (S := letterSet n z)
      (by simp [letterSet, h])
    rw [e]
    congr 1
    exact Subtype.ext (by rw [hT]; simp [letterSet])
  · exact moved_of_not (K := K) 1 (by simp [letterSet, Ne.symm hz])

/-- The representation on letters, for the three kinds of generators. -/
theorem rep_generators (i : Fin (n - 1)) :
    rep n 1 q hq.out (Uq.E K q _ i) = move 1 (lower i) (upper i) ∧
    rep n 1 q hq.out (Uq.F K q _ i) = move 1 (upper i) (lower i) ∧
    rep n 1 q hq.out (Uq.K K q _ (Finsupp.single i 1)) = (torusUnit 1 q i).val ∧
    rep n 1 q hq.out (Uq.K K q _ (-Finsupp.single i 1)) = ((torusUnit 1 q i)⁻¹).val := by
  refine ⟨Uq.liftRootLattice_E .., Uq.liftRootLattice_F .., Uq.liftRootLattice_K_single .., ?_⟩
  exact (Uq.liftRootLattice_K ..).trans (by rw [ofAdd_neg, map_inv, Uq.torusHom_single])

/-- The exponent of a torus generator at a letter. -/
theorem torusExponent_letterSet (i : Fin (n - 1)) (z : Fin n) :
    torusExponent i (letterSet n z).1 =
      (if z = lower i then 1 else 0) - if z = upper i then 1 else 0 := by
  simp [torusExponent, letterSet, eq_comm]

/-- The torus ratio of the letters of a node. -/
abbrev ratio (m : ℕ) (i : Fin (n - 1)) : (Fin m → Fin n) → ℤ := fun g =>
  (QuantumSchurWeyl.letterCount g (lower i) : ℤ) - QuantumSchurWeyl.letterCount g (upper i)

/-- A letter and a word as a word with one more letter. -/
def consEquiv (m : ℕ) :
    (Subsets n 1 →₀ K) ⊗[K] ((Fin m → Fin n) →₀ K) ≃ₗ[K] ((Fin (m + 1) → Fin n) →₀ K) :=
  TensorProduct.congr
      (Finsupp.domLCongr (Equiv.ofBijective _ (letterSet_bijective n)).symm :
        (Subsets n 1 →₀ K) ≃ₗ[K] (Fin n →₀ K))
      (LinearEquiv.refl K _) ≪≫ₗ
    finsuppTensorFinsupp' K (Fin n) (Fin m → Fin n) ≪≫ₗ
    Finsupp.domLCongr (Fin.consEquiv fun _ : Fin (m + 1) => Fin n)

/-- A basis vector of the natural representation in front of a word. -/
theorem consEquiv_tmul {m : ℕ} (z : Fin n) (w : (Fin m → Fin n) →₀ K) :
    consEquiv n m ((Finsupp.single (letterSet n z) (1 : K)) ⊗ₜ[K] w) =
      QuantumSchurWeyl.prepend z w := by
  have h : ((Equiv.ofBijective _ (letterSet_bijective n)).symm (letterSet n z)) = z :=
    (Equiv.ofBijective _ (letterSet_bijective n)).symm_apply_apply z
  rw [consEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    Finsupp.domLCongr_single, h, LinearEquiv.refl_apply]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]
  | single f c =>
    rw [finsuppTensorFinsupp'_single_tmul_single, one_mul, Finsupp.domLCongr_single]
    simp [QuantumSchurWeyl.prepend, Fin.consEquiv]

/-- Scalars as multiples of the empty word. -/
def unitEquiv : K ≃ₗ[K] ((Fin 0 → Fin n) →₀ K) :=
  (Finsupp.uniqueLinearEquiv K K (Fin.elim0 : Fin 0 → Fin n)).symm

/-- The empty word. -/
theorem unitEquiv_one (f : Fin 0 → Fin n) : unitEquiv n (1 : K) = TensorRep.bas f := by
  rw [Subsingleton.elim f Fin.elim0]
  simp [unitEquiv, TensorRep.bas]

/-- The representation on the words of one length. -/
def wordRep : ∀ m, Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K]
    Module.End K ((Fin m → Fin n) →₀ K)
  | 0 => ((unitEquiv n).conjAlgEquiv K).toAlgHom.comp (Hopf.trivialRep K _)
  | m + 1 =>
    ((consEquiv n m).conjAlgEquiv K).toAlgHom.comp
      (Hopf.tensorRep (rep n 1 q hq.out) (wordRep m))

/-- The action of a tensor factorisation of the coproduct on a word with a first letter. -/
theorem wordRep_succ_apply {m : ℕ} (u : Uq K q (RootDatum.rootLattice (glCartan n)))
    (z : Fin n) (g : Fin m → Fin n) :
    wordRep n q (m + 1) u (TensorRep.bas (Fin.cons z g : Fin (m + 1) → Fin n)) =
      consEquiv n m (Hopf.tensorRep (rep n 1 q hq.out) (wordRep n q m) u
        (Finsupp.single (letterSet n z) (1 : K) ⊗ₜ[K] TensorRep.bas g)) := by
  rw [← QuantumSchurWeyl.prepend_bas, ← consEquiv_tmul]
  change consEquiv n m (Hopf.tensorRep _ _ u ((consEquiv n m).symm (consEquiv n m _))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The empty word is an eigenvector of every element. -/
theorem wordRep_zero_apply (u : Uq K q (RootDatum.rootLattice (glCartan n)))
    (f : Fin 0 → Fin n) :
    wordRep n q 0 u (TensorRep.bas f) = Coalgebra.counit (R := K) u • TensorRep.bas f := by
  rw [← unitEquiv_one, ← map_smul, smul_eq_mul, ← Hopf.trivialRep_apply]
  change unitEquiv n (Hopf.trivialRep K _ u ((unitEquiv n).symm (unitEquiv n 1))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The generators act on words by their operators. -/
theorem wordRep_generators (m : ℕ) (i : Fin (n - 1)) (f : Fin m → Fin n) :
    (∀ e : ℤ, e = 1 ∨ e = -1 →
      wordRep n q m (Uq.K K q _ (e • Finsupp.single i 1)) (TensorRep.bas f) =
        (q : K) ^ (e * ratio n m i f) • TensorRep.bas f) ∧
    wordRep n q m (Uq.E K q _ i) (TensorRep.bas f) =
      QuantumSchurWeyl.raise (q : K) (lower i) (upper i) (TensorRep.bas f) ∧
    wordRep n q m (Uq.F K q _ i) (TensorRep.bas f) =
      QuantumSchurWeyl.lower (q : K) (lower i) (upper i) (TensorRep.bas f) := by
  have hH := (Uq.uniqueHopfAlgebra K q
    (RootDatum.rootLattice (glCartan n))).default.2.2
  induction m with
  | zero =>
    refine ⟨fun e _ => ?_, ?_, ?_⟩
    · rw [wordRep_zero_apply]
      erw [(hH.1 _).2.1]
      simp [ratio, QuantumSchurWeyl.letterCount]
    · rw [wordRep_zero_apply, QuantumSchurWeyl.raise_bas]
      erw [(hH.2 i).2.2.1]
      simp
    · rw [wordRep_zero_apply, QuantumSchurWeyl.lower_bas]
      erw [(hH.2 i).2.2.2.1]
      simp
  | succ m ih =>
    obtain ⟨z, g, rfl⟩ : ∃ z g, f = Fin.cons z g := ⟨_, _, (Fin.cons_self_tail f).symm⟩
    obtain ⟨hK, hE, hF⟩ := ih g
    obtain ⟨rE, rF, rK, rK'⟩ := rep_generators n q i
    have hne := lower_ne_upper i
    have hroot : (RootDatum.rootLattice (glCartan n)).root i =
        Finsupp.single i 1 := rfl
    refine ⟨fun e he => ?_, ?_, ?_⟩
    · have hu : rep n 1 q hq.out (Uq.K K q _ (e • Finsupp.single i 1))
            (Finsupp.single (letterSet n z) (1 : K)) =
          (q : K) ^ (e * torusExponent i (letterSet n z).1) •
            Finsupp.single (letterSet n z) (1 : K) := by
        rcases he with rfl | rfl
        · rw [one_zsmul, rK, one_mul]
          exact (diagonal_single 1 q _ _ _).trans (by simp [Units.val_zpow_eq_zpow_val])
        · rw [neg_one_zsmul, rK', neg_one_mul]
          exact (diagonal_single 1 q _ _ _).trans (by simp [Units.val_zpow_eq_zpow_val])
      rw [wordRep_succ_apply, Hopf.tensorRep_apply]
      erw [(hH.1 _).1]
      rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, hu, hK e he]
      rw [TensorProduct.smul_tmul_smul, ← zpow_add₀ q.ne_zero, map_smul, consEquiv_tmul,
        QuantumSchurWeyl.prepend_bas, torusExponent_letterSet]
      congr 2
      simp only [ratio, QuantumSchurWeyl.letterCount_cons]
      push_cast
      ring
    · rw [wordRep_succ_apply, Hopf.tensorRep_apply]
      erw [(hH.2 i).1]
      rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
        Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply]
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, rE, map_one, Module.End.one_apply,
        move_letterSet n _ _ z hne, hE, map_add, consEquiv_tmul]
      rw [← QuantumSchurWeyl.prepend_bas, QuantumSchurWeyl.raise_prepend]
      congr 1
      split_ifs
      · have h := hK 1 (Or.inl rfl)
        rw [one_zsmul, one_mul] at h
        erw [h]
        rw [consEquiv_tmul, map_smul]
      · simp
    · rw [wordRep_succ_apply, Hopf.tensorRep_apply]
      erw [(hH.2 i).2.1]
      rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
        Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply, LinearMap.add_apply]
      have hu : rep n 1 q hq.out
            (Uq.K K q _ (-(RootDatum.rootLattice (glCartan n)).root i))
            (Finsupp.single (letterSet n z) (1 : K)) =
          (q : K) ^ (-torusExponent i (letterSet n z).1) •
            Finsupp.single (letterSet n z) (1 : K) := by
        rw [hroot, rK']
        exact (diagonal_single 1 q _ _ _).trans (by simp [Units.val_zpow_eq_zpow_val])
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, rF, map_one, Module.End.one_apply,
        move_letterSet n _ _ z hne.symm, hu, hF, map_add, ← TensorProduct.smul_tmul', map_smul,
        consEquiv_tmul]
      rw [← QuantumSchurWeyl.prepend_bas, QuantumSchurWeyl.lower_prepend q.ne_zero,
        torusExponent_letterSet]
      congr 1
      split_ifs
      · rw [consEquiv_tmul]
      · simp

/-- The generators as operators on words. -/
theorem wordRep_eq (m : ℕ) (i : Fin (n - 1)) :
    wordRep n q m (Uq.K K q _ (Finsupp.single i 1)) =
        QuantumSchurWeyl.diagonal (fun g => (q : K) ^ ratio n m i g) ∧
    wordRep n q m (Uq.E K q _ i) = QuantumSchurWeyl.raise (q : K) (lower i) (upper i) ∧
    wordRep n q m (Uq.F K q _ i) = QuantumSchurWeyl.lower (q : K) (lower i) (upper i) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine TensorRep.hom_ext_bas fun f => ?_
  · have h := (wordRep_generators n q m i f).1 1 (Or.inl rfl)
    rw [one_zsmul, one_mul] at h
    rw [h, QuantumSchurWeyl.diagonal_bas]
  · exact (wordRep_generators n q m i f).2.1
  · exact (wordRep_generators n q m i f).2.2

/-- The coordinates of a tensor power in the basis of words. -/
def wordEquiv : ∀ m, (vectorPower n q m).V ≃ₗ[K] ((Fin m → Fin n) →₀ K)
  | 0 => unitEquiv n
  | m + 1 => TensorProduct.congr (LinearEquiv.refl K _) (wordEquiv m) ≪≫ₗ consEquiv n m

/-- The coordinates are those of a homomorphism of representations. -/
theorem wordEquiv_isRepHom : ∀ m,
    Hopf.IsRepHom (vectorPower n q m).ρ (wordRep n q m) (wordEquiv n q m).toLinearMap
  | 0 => fun a => LinearMap.ext fun x => by
    exact congrArg (fun y : K => unitEquiv n (Hopf.trivialRep K _ a y))
      ((unitEquiv (K := K) n).symm_apply_apply x).symm
  | m + 1 => fun a => LinearMap.ext fun x => by
    have h := LinearMap.congr_fun
      ((Hopf.IsRepHom.id (rep n 1 q hq.out)).tensor (wordEquiv_isRepHom m) a) x
    exact (congrArg (consEquiv n m) h).trans
      (congrArg (fun y => consEquiv n m (Hopf.tensorRep (rep n 1 q hq.out) (wordRep n q m) a y))
        ((consEquiv n m).symm_apply_apply _).symm)

/-- Every node gives a pair of neighbouring letters, and every pair comes from one. -/
theorem exists_node {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    ∃ i : Fin (n - 1), lower i = a ∧ upper i = b :=
  ⟨⟨a, by omega⟩, rfl, Fin.ext hab.symm⟩

end

end exteriorPower

end QuantumGroup
