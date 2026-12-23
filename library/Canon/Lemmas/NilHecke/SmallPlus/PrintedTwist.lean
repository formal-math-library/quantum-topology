/-
For a = -1 the bimodule (x_1 ⋯ x_n)^m NH_{n+m} does not give the twisted restriction.
-/
import Canon.Lemmas.Checks.PDG.DerivedIsomorphisms
import Canon.Lemmas.Checks.PDG.TwistedNilHecke
import Canon.Lemmas.NilHecke.SmallPlus.BlockHom
import Canon.Lemmas.NilHecke.SmallPlus.DotSquare
import Canon.Lemmas.NilHecke.SmallPlus.Flip
import Canon.Lemmas.NilHecke.SmallPlus.Generators
import Canon.RingTheory.NilHecke.PDG.Categorification
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The twisted bimodule for `a = -1`

For the derivation `∂₁` of the nilHecke algebras the twisted restriction along the bimodule
`(x_1 ⋯ x_n)^m NH_{n+m}` takes `P⁺_{n+m}` to `P⁺_n ⊠ P⁺_m` lowered by `n m`. For `∂₋₁` it does not
(`NilHecke.not_forall_iso_box_of_neg_one`): with `n = m = 1` the image of `P⁺_2` is acyclic, as the
differential `∂ + x_1 - x_2` of `k[x_1, x_2]` has a contraction by division by `x_1`
(`NilHecke.exists_commutator_eq_one`).
-/

open CategoryTheory Limits MvPolynomial PDG
open scoped TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M : Mod A}

/-- A p-DG module with a linear operator `L` of degree `-δ` such that `∂ L - L ∂ = 1` is zero in
the derived category. -/
theorem isZero_toDerived_of_commutator {L : Module.End k M.carrier} (hL : M.d * L - L * M.d = 1)
    (hdeg : ∀ i, ∀ m ∈ M.grading i, L m ∈ M.grading (i - δ)) : IsZero (toDerived M) := by
  have hpow : ∀ (n : ℕ) (i : ℤ), ∀ m ∈ M.grading i, (L ^ n) m ∈ M.grading (i - n * δ) := by
    intro n
    induction n with
    | zero => intro i m hm; simpa using hm
    | succ n ih =>
      intro i m hm
      rw [pow_succ', Module.End.mul_apply, show i - ((n + 1 : ℕ) : ℤ) * δ = i - n * δ - δ by
        push_cast; ring]
      exact hdeg _ _ (ih i m hm)
  have hid : IsNullHomotopic k (M := M) (N := M) fun m => m := by
    refine ⟨-L ^ (p - 1), fun i m hm => neg_mem ?_, fun m => ?_⟩
    · have := hpow (p - 1) i m hm
      rwa [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one] at this
    · have := (LinearMap.sum_apply _ _ m).symm.trans (LinearMap.congr_fun
        (PComplex.sum_homotopy_of_commutator_eq_one Fact.out (CharP.cast_eq_zero k p) M.d hL) m)
      rw [← Finset.sum_range_reflect] at this
      refine this.symm.trans (Finset.sum_congr rfl fun i hi => ?_)
      rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.mp hi; omega]
      rfl
  exact Checks.PDGDerived.isZero_toDerived_iff.1.2 ⟨0, fun _ _ _ => zero_mem _,
    fun _ => (map_zero M.d).symm, hid.neg.congr fun m => by simp,
    IsNullHomotopic.zero.congr fun _ => Subsingleton.elim _ _⟩

/-- A p-DG module is not zero in the derived category if a linear form that kills the boundaries
does not kill some cycle. -/
theorem not_isZero_toDerived {x : M.carrier} (hx : M.d x = 0) (f : M.carrier →ₗ[k] k)
    (hf : ∀ m, f (M.d m) = 0) (h : f x ≠ 0) : ¬ IsZero (toDerived M) := fun h0 => by
  obtain ⟨g, -, -, ⟨s, -, hs⟩, -⟩ := Checks.PDGDerived.isZero_toDerived_iff.1.1 h0
  have e : g 0 - x = _ := hs x
  rw [map_zero, zero_sub] at e
  refine h (neg_eq_zero.1 ?_)
  rw [← map_neg, e, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro (_ | i) -
  · have := (Fact.out : p.Prime).two_le
    rw [show p - 1 - 0 = (p - 2) + 1 by omega, pow_succ, Module.End.mul_apply, hx, map_zero,
      map_zero, map_zero, map_zero]
  · rw [pow_succ', Module.End.mul_apply, hf]

end PDG

namespace NilHecke

universe u

section Contraction

variable {k σ : Type*} [CommRing k] {i j : σ}

/-- Division by a variable commutes with multiplication by another one. -/
theorem mul_X_divMonomial_of_ne (h : j ≠ i) (f : MvPolynomial σ k) :
    (f * X j).divMonomial (Finsupp.single i 1) = f.divMonomial (Finsupp.single i 1) * X j := by
  classical
  ext b
  have hb : ((Finsupp.single i 1 : σ →₀ ℕ) + b) j = b j := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, zero_add]
  simp only [coeff_divMonomial, coeff_mul_X', Finsupp.mem_support_iff, hb]
  split_ifs with h1
  · rw [add_tsub_assoc_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h1))]
  · rfl

/-- For the derivation `D` with `D x = x²` on the variables, `D + x_i - x_j` has an operator `L`
that lowers degrees and whose commutator with it is `1`. -/
theorem exists_commutator_eq_one (hij : j ≠ i)
    {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)} (hD : ∀ l, D (X l) = X l ^ 2) :
    ∃ L : Module.End k (MvPolynomial σ k),
      (D.toLinearMap + LinearMap.mulLeft k (X i - X j)) * L -
          L * (D.toLinearMap + LinearMap.mulLeft k (X i - X j)) = 1 ∧
        ∀ (w d : ℤ) (f : MvPolynomial σ k), IsWeightedHomogeneous (fun _ => w) f d →
          IsWeightedHomogeneous (fun _ => w) (L f) (d - w) := by
  classical
  let Q : Module.End k (MvPolynomial σ k) :=
    { toFun := fun f => f.divMonomial (Finsupp.single i 1)
      map_add' := fun f g => add_divMonomial f g _
      map_smul' := fun c f => by ext; simp }
  have hi : ∀ f, Q (f * X i) = f := fun f => mul_X_divMonomial f i
  have hne : ∀ {l}, l ≠ i → ∀ f, Q (f * X l) = Q f * X l := fun h f => mul_X_divMonomial_of_ne h f
  have hC : ∀ c, Q (C c) = 0 := fun c => by
    ext b
    refine (coeff_divMonomial _ _ _).trans ?_
    rw [coeff_C, if_neg, coeff_zero]
    exact fun h => absurd (DFunLike.congr_fun h i) (by simp; omega)
  have key : ∀ f, Q (D f + (X i - X j) * f) = D (Q f) + (X i - X j) * Q f + f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [derivation_C, zero_add, hC, map_zero, mul_zero, add_zero, zero_add, sub_mul, map_sub,
        mul_comm, hi, mul_comm, hne hij, hC, zero_mul, sub_zero]
    | add f g hf hg =>
      rw [map_add D, mul_add, add_add_add_comm, map_add Q, hf, hg, map_add Q, map_add D]
      ring
    | mul_X f l hf =>
      have h : D (f * X l) + (X i - X j) * (f * X l) =
          (D f + (X i - X j) * f + f * X l) * X l := by
        rw [Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
        ring
      rw [h]
      by_cases hl : l = i
      · subst hl
        rw [hi, hi]
      · rw [hne hl, map_add, hf, hne hl, Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
        ring
  refine ⟨-Q, LinearMap.ext fun f => ?_, fun w d f hf =>
    (weightedHomogeneousSubmodule k (fun _ => w) (d - w)).neg_mem fun b hb => ?_⟩
  · show D (-Q f) + (X i - X j) * -Q f - -Q (D f + (X i - X j) * f) = f
    rw [key, map_neg]
    ring
  · have h := hf (d := Finsupp.single i 1 + b) fun h => hb ((coeff_divMonomial _ _ _).trans h)
    rw [map_add, Finsupp.weight_single, one_smul] at h
    rw [← h, add_sub_cancel_left]

end Contraction

/-- **The bimodule of `a = 1` is wrong for `a = -1`.** Over the field with `p` elements, `p` odd,
let the nilHecke algebras have the derivation `∂₋₁`. It is not true that for `n + m < p` the derived
twisted restriction along the bimodule `(x_1 ⋯ x_n)^m NH_{n+m}`, whose generator has the
differential `m (x_1 + ⋯ + x_n)` (`Checks.TwistedNilHecke.exists_twisted_iso`), takes `P⁺_{n+m}` to
`P⁺_n ⊠ P⁺_m` lowered by `n m`: for `n = m = 1` it takes `P⁺_2` to zero. -/
theorem not_forall_iso_box_of_neg_one (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ¬ ∀ (n m : ℕ) (A : ℕ → Alg (ZMod p) p 2)
      (φ : ∀ r, StrandAlgebra (ZMod p) r ≃ₐ[ZMod p] (A r).carrier) (P : ∀ r, Mod (A r))
      (e : ∀ r, (P r).carrier ≃ₗ[ZMod p] MvPolynomial (Fin r) (ZMod p))
      (ι : PDG.AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
      (hι : IsTwist ι (φ (n + m) ((m : ZMod p) • ∑ i : Fin n, dot (ZMod p) (Fin.castAdd m i))))
      (F : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m))),
      n + m < p → (∀ r, IsNilHeckePDG (-1) (A r) (φ r)) →
      (∀ r, IsPolynomialModule (φ r) (fun i => -((i : ℕ) : ZMod p)) (P r) (e r)) →
      IsJuxtaposition (φ n) (φ m) (φ (n + m)) ι → IsDerivedTwistedRestriction ι hι F →
      Nonempty (F.obj (toDerived (P (n + m))) ≅
        toDerived (((P n).box (P m)).shift (-((n * m : ℕ) : ℤ)))) := by
  intro H
  let k := ZMod p
  have hA : ∀ n, IsNilHeckePDG (-1 : k) (dotSquareAlg k p n) (strandFlip k n) := fun n =>
    ⟨fun d => (map_strandFlip_strandGrading k n d).symm,
      strandDerivation_strandFlip_dot dotSquareD_dot,
      strandDerivation_strandFlip_crossing dotSquareD_crossing⟩
  have hP : ∀ n, IsPolynomialModule (A := dotSquareAlg k p n) (strandFlip k n)
      (fun i => -((i : ℕ) : k)) (balancedPoly k p n)
      (renameEquiv k Fin.revPerm).toLinearEquiv := fun n => by
    refine ⟨fun i v => ?_, fun j v => ?_, fun v => ?_, fun d v => ?_⟩
    · change rename Fin.rev (strandRepHom k n (strandFlip k n (dot k i)) v) =
        X i * rename Fin.rev v
      rw [rename_rev_strandRep_strandFlip strandRepHom_dot strandRepHom_crossing, strandRepHom_dot]
      rfl
    · change (X (leftStrand j) - X (rightStrand j)) *
          rename Fin.rev (strandRepHom k n (strandFlip k n (crossing k j)) v) =
        rename Fin.rev v - rename (Equiv.swap (leftStrand j) (rightStrand j)) (rename Fin.rev v)
      rw [rename_rev_strandRep_strandFlip strandRepHom_dot strandRepHom_crossing]
      exact strandRepHom_crossing j _
    · change rename Fin.rev (balancedD k n v) =
        mkDerivation k (fun i => X i ^ 2) (rename Fin.rev v) +
          (∑ i : Fin n, C (-((i : ℕ) : k)) * X i) * rename Fin.rev v
      rw [← rename_rev_mkDerivation, ← rename_rev_weight, ← map_mul, ← map_add]
      rfl
    · exact (balancedPoly_grading_iff k n d v).trans
        (forall_mem_support_rename_rev (fun s => 2 * s - (n.choose 2 : ℤ) = d) v).symm
  obtain ⟨ι, hι⟩ := exists_blockHom (k := k) (p := p) (n := 1) (m := 1) (N := 1 + 1) (o := 1)
    (o' := 0) (by omega) (by omega) (.inr (by omega))
  have h1 : ι.toNonUnitalAlgHom 1 = 1 := (hι 1 1).trans (by rw [map_one, map_one, one_mul])
  have hJ : IsJuxtaposition (A := dotSquareAlg k p 1) (B := dotSquareAlg k p 1)
      (C := dotSquareAlg k p (1 + 1)) (strandFlip k 1) (strandFlip k 1) (strandFlip k (1 + 1))
      ι := by
    refine ⟨⟨-1, hA 1, hA 1, hA (1 + 1)⟩, fun i => ?_, fun j => j.elim0, fun i => ?_,
      fun j => j.elim0, h1⟩
    · refine (congrArg (fun a => ι.toNonUnitalAlgHom (a ⊗ₜ[k] 1)) (strandFlip_dot k i)).trans ?_
      refine (hι _ _).trans ?_
      rw [map_one, mul_one, strandShift_dot, strandFlip_dot]
      refine congrArg (dot k) (Fin.ext ?_)
      simp only [blockStrand, Fin.val_rev, Fin.val_castAdd]
      omega
    · refine (congrArg (fun a => ι.toNonUnitalAlgHom (1 ⊗ₜ[k] a)) (strandFlip_dot k i)).trans ?_
      refine (hι _ _).trans ?_
      rw [map_one, one_mul, strandShift_dot, strandFlip_dot]
      refine congrArg (dot k) (Fin.ext ?_)
      simp only [blockStrand, Fin.val_rev, Fin.val_natAdd]
      omega
  have := Fact.mk h1
  obtain ⟨-, hc, -⟩ := Checks.TwistedNilHecke.exists_twisted_iso hJ (IsTwist.zero ι)
  obtain ⟨D, G, hGP, hG, hcard, -⟩ := exists_balancedFrame k p (SmallQuantumRing.q p) hp
  obtain ⟨F, hF, ⟨j⟩⟩ := G.exists_isDerivedTwistedRestriction
    (Ground.bijective_algebraMap k p 2) hG hcard ι hc
  rw [hGP] at j
  obtain ⟨i⟩ := H 1 1 (fun r => dotSquareAlg k p r) (fun r => strandFlip k r)
    (fun r => balancedPoly k p r) _ ι hc F hp hA hP hJ hF
  let R := balancedPoly k p (1 + 1)
  let N := R.twistedRestrict ι _ hc
  let V := Mod.regular (Ground.alg k p 2)
  obtain ⟨r⟩ := R.nonempty_tensorMod_regular_iso (Ground.bijective_algebraMap k p 2)
  obtain ⟨r'⟩ := N.nonempty_tensorMod_regular_iso (Ground.bijective_algebraMap k p 2)
  have hN : IsZero (toDerived N) := by
    obtain ⟨L, hL, hdeg⟩ := exists_commutator_eq_one (i := (1 : Fin (1 + 1))) (j := 0) (by decide)
      (mkDerivation_X k fun l => (X l ^ 2 : MvPolynomial (Fin (1 + 1)) k))
    have hw : (∑ i : Fin (1 + 1), C (((i : ℕ) : k) + 1 - ((1 + 1 : ℕ) : k)) * X i) + X 1 =
        (X 1 - X 0 : MvPolynomial (Fin (1 + 1)) k) := by
      have h2 : (C (2 : k) : MvPolynomial (Fin (1 + 1)) k) = 2 := map_ofNat C 2
      rw [Fin.sum_univ_two]
      simp [h2]
      ring
    have hd : N.d = (mkDerivation k fun l => X l ^ 2).toLinearMap +
        LinearMap.mulLeft k (X 1 - X 0) :=
      LinearMap.ext fun (f : MvPolynomial (Fin (1 + 1)) k) => by
        show balancedD k (1 + 1) f + strandRepHom k (1 + 1) (strandFlip k (1 + 1)
          (((1 : ℕ) : k) • ∑ i : Fin 1, dot k (Fin.castAdd 1 i))) f =
            mkDerivation k (fun l => X l ^ 2) f + (X 1 - X 0) * f
        rw [map_smul, map_smul, map_sum, map_sum, Fin.sum_univ_one, strandFlip_dot,
          strandRepHom_dot, ← hw, Nat.cast_one, one_smul, add_mul, ← add_assoc]
        rfl
    refine isZero_toDerived_of_commutator (L := L) ((congrArg
      (fun T : Module.End k (MvPolynomial (Fin (1 + 1)) k) => T * L - L * T) hd).trans hL)
        fun i f hf => ?_
    have := hdeg 2 _ f hf
    rwa [add_sub_right_comm] at this
  refine not_isZero_toDerived (M := ((balancedPoly k p 1).box (balancedPoly k p 1)).shift _)
    (x := (1 : MvPolynomial (Fin 1) k) ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k)) ?_
    ((LinearMap.mul' k k).comp (TensorProduct.map (lcoeff k 0) (lcoeff k 0))) ?_ ?_
    (hN.of_iso (i.symm ≪≫ F.mapIso (toDerivedIso r.symm ≪≫ (R.derivedTensorIso V).symm) ≪≫
      j.app (toDerived V) ≪≫ N.derivedTensorIso V ≪≫ toDerivedIso r'))
  · have h : balancedD k 1 1 = 0 := by simp [balancedD]
    show balancedD k 1 1 ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k) +
      (1 : MvPolynomial (Fin 1) k) ⊗ₜ[k] balancedD k 1 1 = 0
    rw [h, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  · have h : ∀ P : MvPolynomial (Fin 1) k, lcoeff k 0 (balancedD k 1 P) = 0 := fun P => by
      show constantCoeff (balancedD k 1 P) = 0
      induction P using MvPolynomial.induction_on with
      | C c => simp [balancedD]
      | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
      | mul_X P i hP => simp [balancedD]
    intro (t : MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k)
    show LinearMap.mul' k k (TensorProduct.map (lcoeff k 0) (lcoeff k 0)
      (TensorProduct.map (balancedD k 1) LinearMap.id t +
        TensorProduct.map LinearMap.id (balancedD k 1) t)) = 0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [add_add_add_comm, hs, ht, add_zero]
    | tmul P Q => simp only [map_add, TensorProduct.map_tmul, h, LinearMap.mul'_apply]; simp
  · show coeff 0 (1 : MvPolynomial (Fin 1) k) * coeff 0 (1 : MvPolynomial (Fin 1) k) ≠ 0
    simp

end NilHecke

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
