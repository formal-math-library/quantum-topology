/-
The enveloping algebra of a Cartan datum and its Chevalley generators.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.KacMoodyEnveloping
import Canon.Lemmas.QuantumGroup.Classical.Braid
import Canon.Lemmas.QuantumGroup.Classical.RootSpaces
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLift
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The Chevalley generators of an enveloping algebra

Mathlib attaches to the Cartan matrix of a Cartan datum a Lie algebra with generators `e_i`, `f_i`,
`h_i` and the relations of Chevalley and Serre.  Its enveloping algebra is the associative algebra
with these generators and relations, and the inner derivations of the `e_i` and of the `f_i` are
locally nilpotent on it.

## Main statements

* `Published3.ChevalleySerre.isChevalleyFamily`: the relations.
* `Published3.ChevalleySerre.exists_algHom`, `..hom_ext`: the universal property.
* `Published3.ChevalleySerre.adjoin_eq_top`: the `e_i`, `f_i`, `h_i` generate the algebra.
* `Published3.ChevalleySerre.exists_ad_serreE_pow_eq_zero`, `..exists_ad_serreF_pow_eq_zero`: the
  derivations `ad e_i` and `ad f_i` are locally nilpotent.
* `Published3.ChevalleySerre.eval_constantCoeff_eq`: the relations of `U_h(𝔤)` modulo `h`.
* `Published3.ChevalleySerre.exists_vectorRep`: the example of `𝔰𝔩₂`.
-/

noncomputable section

namespace Published3.ChevalleySerre

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- A bracket in an enveloping algebra is a commutator. -/
private theorem ι_lie {L : Type*} [LieRing L] [LieAlgebra k L] (x y : L) :
    UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x :=
  (LieHom.map_lie _ x y).trans (LieRing.of_associative_ring_bracket _ _)

/-- The Chevalley generators of the enveloping algebra satisfy the relations of Chevalley and
Serre. -/
theorem isChevalleyFamily :
    Classical.IsChevalleyFamily k C
      (fun i => UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
      (fun i => UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
      fun i => UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i) where
  h_mul_h i j := by rw [← sub_eq_zero, ← ι_lie, serre_lie_H_H, map_zero]
  h_mul_e i j := by rw [← ι_lie, serre_lie_H_E, Int.cast_smul_eq_zsmul, map_zsmul]
  h_mul_f i j := by rw [← ι_lie, serre_lie_H_F, Int.cast_smul_eq_zsmul, map_neg, map_zsmul]
  e_mul_f i := by rw [← ι_lie, serre_lie_E_F_self]
  e_mul_f_of_ne i j hij := by rw [← sub_eq_zero, ← ι_lie, serre_lie_E_F_of_ne k _ hij, map_zero]
  serre_e i j hij := by
    have h := congrArg (UniversalEnvelopingAlgebra.ι k) (serre_ad_E k C.cartan i j)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    rw [Classical.qSerre_one_eq_ad_pow, serreExp_eq C hij]
    exact h
  serre_f i j hij := by
    have h := congrArg (UniversalEnvelopingAlgebra.ι k) (serre_ad_F k C.cartan i j)
    rw [map_ad_pow, map_zero, LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at h
    rw [Classical.qSerre_one_eq_ad_pow, serreExp_eq C hij]
    exact h

variable {A : Type*} [Ring A] [Algebra k A]

omit [DecidableEq I] in
variable {C} in
/-- At `q = 1` Serre's relations are about iterated commutators. -/
theorem ad_pow_eq_zero {x : I → A} {i j : I} (hij : i ≠ j)
    (h : qSerre k (1 : kˣ) (C.serreExp i j) (x i) (x j) = 0) :
    (LieAlgebra.ad k A (x i) ^ ((-C.cartan i j).toNat + 1)) (x j) = 0 := by
  rw [Classical.qSerre_one_eq_ad_pow, serreExp_eq C hij] at h
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right]
  exact h

/-- **The universal property of the enveloping algebra**: elements of an algebra with the relations
of Chevalley and Serre are the images of the Chevalley generators under a homomorphism. -/
theorem exists_algHom {e f h : I → A} (hrep : Classical.IsChevalleyFamily k C e f h) :
    ∃ φ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] A,
      (∀ i, φ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) = e i) ∧
      (∀ i, φ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) = f i) ∧
      ∀ i, φ (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) = h i := by
  have hs : FurtherNotions.SerreHalf.IsChevalleySystem C.cartan e f h :=
    { lie_e_f_self := fun i => (LieRing.of_associative_ring_bracket _ _).trans (hrep.e_mul_f i)
      lie_e_f := fun i j hij => by
        rw [LieRing.of_associative_ring_bracket, hrep.e_mul_f_of_ne i j hij, sub_self]
      lie_h_e := fun i j => (LieRing.of_associative_ring_bracket _ _).trans (hrep.h_mul_e i j)
      lie_h_f := fun i j => (LieRing.of_associative_ring_bracket _ _).trans (hrep.h_mul_f i j) }
  obtain ⟨φ, hE, hF, hH⟩ := hs.exists_lieHom (K := k)
    (fun i j => by rw [LieRing.of_associative_ring_bracket, hrep.h_mul_h, sub_self])
    (fun i j hij => ad_pow_eq_zero k hij (hrep.serre_e i j hij))
    (fun i j hij => ad_pow_eq_zero k hij (hrep.serre_f i j hij))
  exact ⟨UniversalEnvelopingAlgebra.lift k φ,
    fun i => (UniversalEnvelopingAlgebra.lift_ι_apply k φ _).trans (hE i),
    fun i => (UniversalEnvelopingAlgebra.lift_ι_apply k φ _).trans (hF i),
    fun i => (UniversalEnvelopingAlgebra.lift_ι_apply k φ _).trans (hH i)⟩

variable {k C} in
/-- Two homomorphisms from the enveloping algebra that agree on the `e_i` and the `f_i` are
equal. -/
theorem hom_ext {φ ψ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] A}
    (hE : ∀ i, φ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) =
      ψ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)))
    (hF : ∀ i, φ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) =
      ψ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))) : φ = ψ := by
  refine UniversalEnvelopingAlgebra.hom_ext k
    (serre_hom_ext k C.cartan (fun i => ?_) (fun i => hE i) fun i => hF i)
  rw [← serre_lie_E_F_self, LieHom.map_lie, LieHom.map_lie]
  exact congrArg₂ _ (hE i) (hF i)

/-- The `e_i`, `f_i`, `h_i` generate the enveloping algebra. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (fun i => UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) ∪
      Set.range (fun i => UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) ∪
      Set.range fun i => UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) = ⊤ := by
  set S := Algebra.adjoin k
    (Set.range (fun i => UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) ∪
      Set.range (fun i => UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) ∪
      Set.range fun i => UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i))
  have hc := isChevalleyFamily k C
  let e : I → S := fun i => ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  let f : I → S := fun i => ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  let h : I → S := fun i => ⟨_, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have hS : Classical.IsChevalleyFamily k C e f h :=
    { h_mul_h := fun i j => Subtype.ext (hc.h_mul_h i j)
      h_mul_e := fun i j => Subtype.ext (hc.h_mul_e i j)
      h_mul_f := fun i j => Subtype.ext (hc.h_mul_f i j)
      e_mul_f := fun i => Subtype.ext (hc.e_mul_f i)
      e_mul_f_of_ne := fun i j hij => Subtype.ext (hc.e_mul_f_of_ne i j hij)
      serre_e := fun i j hij => Subtype.ext <|
        (map_qSerre S.val (1 : kˣ) _ (e i) (e j)).trans (hc.serre_e i j hij)
      serre_f := fun i j hij => Subtype.ext <|
        (map_qSerre S.val (1 : kˣ) _ (f i) (f j)).trans (hc.serre_f i j hij) }
  obtain ⟨φ, hE, hF, -⟩ := exists_algHom k C hS
  have hφ : S.val.comp φ = AlgHom.id k _ :=
    hom_ext (fun i => congrArg S.val (hE i)) fun i => congrArg S.val (hF i)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← AlgHom.id_apply (R := k) x, ← hφ]
  exact (φ x).2

/-- An inner derivation that is nilpotent on the members of a generating set is locally nilpotent.
-/
theorem exists_ad_pow_eq_zero {s : Set A} (hs : Algebra.adjoin k s = ⊤) {x : A}
    (h : ∀ y ∈ s, ∃ n, (LieAlgebra.ad k A x ^ n) y = 0) (y : A) :
    ∃ n, (LieAlgebra.ad k A x ^ n) y = 0 := by
  have hD : ∀ a b, LieAlgebra.ad k A x (a * b) =
      LieAlgebra.ad k A x a * b + a * LieAlgebra.ad k A x b := fun a b => by
    simp only [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    noncomm_ring
  have hy : y ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [pow_one, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, Algebra.commutes,
      sub_self]
  | add y z _ _ hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    refine ⟨max n m, ?_⟩
    rw [map_add, Classical.pow_apply_eq_zero_of_le _ hn (le_max_left n m),
      Classical.pow_apply_eq_zero_of_le _ hm (le_max_right n m), add_zero]
  | mul y z _ _ hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    refine ⟨n + m, ?_⟩
    rw [Classical.pow_apply_mul _ hD]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rcases le_or_gt n p.1 with h1 | h1
    · rw [Classical.pow_apply_eq_zero_of_le _ hn h1, zero_mul, smul_zero]
    · rw [Classical.pow_apply_eq_zero_of_le _ hm (by omega), mul_zero, smul_zero]

omit [DecidableEq I] in
variable {k C} in
/-- The derivation `ad e_i` is locally nilpotent on an algebra generated by elements with the
relations of Chevalley and Serre. -/
theorem exists_ad_e_pow_eq_zero {e f h : I → A} (hrep : Classical.IsChevalleyFamily k C e f h)
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range f ∪ Set.range h) = ⊤) (i : I) (y : A) :
    ∃ n, (LieAlgebra.ad k A (e i) ^ n) y = 0 := by
  have hh : ∀ j, (LieAlgebra.ad k A (e i) ^ 2) (h j) = 0 := fun j => by
    have h1 : LieAlgebra.ad k A (e i) (h j) = -(C.cartan j i • e i) := by
      rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, ← hrep.h_mul_e, neg_sub]
    rw [pow_two, Module.End.mul_apply, h1, map_neg, map_zsmul, LieAlgebra.ad_apply, lie_self,
      smul_zero, neg_zero]
  refine exists_ad_pow_eq_zero k hgen ?_ y
  rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · rcases eq_or_ne i j with rfl | hij
    · exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply, lie_self]⟩
    · exact ⟨_, ad_pow_eq_zero k hij (hrep.serre_e i j hij)⟩
  · rcases eq_or_ne i j with rfl | hij
    · refine ⟨3, ?_⟩
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
        hrep.e_mul_f, hh]
    · exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
        hrep.e_mul_f_of_ne i j hij, sub_self]⟩
  · exact ⟨2, hh j⟩

omit [DecidableEq I] in
variable {k C} in
/-- The derivation `ad f_i` is locally nilpotent on an algebra generated by elements with the
relations of Chevalley and Serre. -/
theorem exists_ad_f_pow_eq_zero {e f h : I → A} (hrep : Classical.IsChevalleyFamily k C e f h)
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range f ∪ Set.range h) = ⊤) (i : I) (y : A) :
    ∃ n, (LieAlgebra.ad k A (f i) ^ n) y = 0 := by
  refine exists_ad_e_pow_eq_zero hrep.swap (eq_top_iff.2 ?_) i y
  rw [← hgen]
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, rfl⟩))
  · rw [← neg_neg (h j)]
    exact neg_mem (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))

/-- The derivation `ad e_i` of the enveloping algebra is locally nilpotent. -/
theorem exists_ad_serreE_pow_eq_zero (i : I)
    (y : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :
    ∃ n, (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) ^ n) y = 0 :=
  exists_ad_e_pow_eq_zero (isChevalleyFamily k C) (adjoin_eq_top k C) i y

/-- The derivation `ad f_i` of the enveloping algebra is locally nilpotent. -/
theorem exists_ad_serreF_pow_eq_zero (i : I)
    (y : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :
    ∃ n, (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) ^ n) y = 0 :=
  exists_ad_f_pow_eq_zero (isChevalleyFamily k C) (adjoin_eq_top k C) i y

omit [DecidableEq I] in
variable {k C} in
/-- For elements with the relations of Chevalley and Serre the value of the constant coefficient of
a power series over the free algebra depends only on the class of the series in `U_h(𝔤)`. -/
theorem eval_constantCoeff_eq [Algebra ℚ k] (t : PowerSeries k) {e f h : I → A}
    (hrep : Classical.IsChevalleyFamily k C e f h) {p q : UhB.Pre k I}
    (hpq : UhB.mk k C t p = UhB.mk k C t q) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f h)) (PowerSeries.constantCoeff p) =
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f h)) (PowerSeries.constantCoeff q) := by
  obtain ⟨φ, hE, hF, hH⟩ := UhB.exists_algHom_modH k C t hrep
  have key : ∀ a : FreeAlgebra k (I ⊕ I ⊕ I), FreeAlgebra.lift k (Sum.elim e (Sum.elim f h)) a =
      φ (UhB.toModH k C t (UhB.mk k C t (PowerSeries.C a))) := fun a => by
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      have h1 : UhB.mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap (PowerSeries k) (UhB k C t) (PowerSeries.C c) := by
        change _ = UhB.mk k C t (UhB.preScalar k (PowerSeries.C c))
        rw [UhB.preScalar, PowerSeries.map_C]
      rw [h1, UhB.toModH_algebraMap, PowerSeries.constantCoeff_C, AlgHom.commutes, AlgHom.commutes]
    | grade1 x =>
      rw [FreeAlgebra.lift_ι_apply]
      rcases x with i | i | i
      · exact (hE i).symm
      · exact (hF i).symm
      · exact (hH i).symm
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  rw [key, key, ← UhB.toModH_mk, ← UhB.toModH_mk, hpq]

/-- **The vector representation of `𝔰𝔩₂`**: for the Cartan matrix `(2)` the Chevalley generators
have the matrix units `E₁₂`, `E₂₁` and their commutator as images in the `2 × 2` matrices. -/
theorem exists_vectorRep :
    ∃ (C : CartanDatum Unit)
      (φ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
        Matrix (Fin 2) (Fin 2) k),
      φ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan ())) = !![0, 1; 0, 0] ∧
      φ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan ())) = !![0, 0; 1, 0] ∧
      φ (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan ())) = !![1, 0; 0, -1] := by
  let C : CartanDatum Unit :=
    { cartan := fun _ _ => 2
      d := fun _ => 1
      cartan_diag := fun _ => rfl
      cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
      d_pos := fun _ => one_pos
      symm := fun _ _ => rfl }
  have h : Classical.IsChevalleyFamily k C (fun _ => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k))
      (fun _ => !![0, 0; 1, 0]) fun _ => !![1, 0; 0, -1] :=
    { h_mul_h := fun _ _ => rfl
      h_mul_e := fun _ _ => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C]
        norm_num
      h_mul_f := fun _ _ => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C]
        norm_num
      e_mul_f := fun _ => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      e_mul_f_of_ne := fun i j h => absurd (Subsingleton.elim i j) h
      serre_e := fun i j h => absurd (Subsingleton.elim i j) h
      serre_f := fun i j h => absurd (Subsingleton.elim i j) h }
  obtain ⟨φ, hE, hF, hH⟩ := exists_algHom k C h
  exact ⟨C, φ, hE (), hF (), hH ()⟩

end Published3.ChevalleySerre

end
