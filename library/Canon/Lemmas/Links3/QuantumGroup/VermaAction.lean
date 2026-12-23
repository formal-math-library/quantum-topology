/-
The enveloping algebra of a Cartan datum acts on the half of the quantum group at parameter one.
-/
import Canon.Lemmas.Links3.QuantumGroup.PositiveHalf
import Canon.Lemmas.FurtherNotions.MathlibLinks.KacMoodyEnveloping
import Canon.Lemmas.QuantumGroup.Classical.Braid
import Mathlib.Algebra.DualNumber

/-!
# Verma modules on the half at parameter one

At `q = 1` the quantum Serre relations are Serre's relations.  The Lie algebra of a Cartan datum
acts on the algebra that they present: `f_i` multiplies by `θ_i` on the left, and `1` is a highest
weight vector.

An operator on this algebra with a given value at `1` and given commutators with the left
multiplications is an algebra map to dual numbers over the operators, so that only the quantum Serre
relations between its values have to be checked.

## Main statement

* `Published3.QuantumGroup.PositiveHalf.existsUnique_vermaAction`.
-/

noncomputable section

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum FurtherNotions.SerreHalf

namespace Published3.QuantumGroup.PositiveHalf

section DualNumbers

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- A bracket in an enveloping algebra is a commutator. -/
private theorem ι_lie {L : Type*} [LieRing L] [LieAlgebra k L] (x y : L) :
    UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x :=
  (LieHom.map_lie _ x y).trans (LieRing.of_associative_ring_bracket _ _)

/-- At `q = 1` the quantum Serre element is an iterated bracket. -/
private theorem qSerre_one (n d : ℕ) (x y : R) :
    qSerre k ((1 : kˣ) ^ d) n x y = (LieAlgebra.ad k R x ^ n) y := by
  rw [one_pow, Classical.qSerre_one_eq_ad_pow, LieAlgebra.ad_eq_lmul_left_sub_lmul_right]
  rfl

/-- The `f_i` satisfy the quantum Serre relations at `q = 1` in the enveloping algebra. -/
theorem qSerre_one_serreF {k I : Type*} [Field k] [DecidableEq I] {C : CartanDatum I} {i j : I}
    (hij : i ≠ j) :
    qSerre k ((1 : kˣ) ^ C.d i) (C.serreExp i j)
      (UniversalEnvelopingAlgebra.ι k (lieAlgebra.serreF k C.cartan i))
      (UniversalEnvelopingAlgebra.ι k (lieAlgebra.serreF k C.cartan j)) = 0 := by
  rw [qSerre_one, lieAlgebra.serreExp_eq C hij, ← map_ad_pow, lieAlgebra.serre_ad_F, map_zero]

/-- The commutator of dual numbers over a noncommutative ring. -/
private theorem lie_inl_add_inr (x y z t : R) :
    ⁅(TrivSqZeroExt.inl x + TrivSqZeroExt.inr y : DualNumber R),
      TrivSqZeroExt.inl z + TrivSqZeroExt.inr t⁆ =
      TrivSqZeroExt.inl ⁅x, z⁆ + TrivSqZeroExt.inr (⁅x, t⁆ + ⁅y, z⁆) := by
  apply TrivSqZeroExt.ext
  · simp [LieRing.of_associative_ring_bracket]
  · simp [LieRing.of_associative_ring_bracket]
    abel

/-- Serre's element of two dual numbers whose derivatives are multiples of them. -/
private theorem qSerre_zsmul (x z : R) (a b : ℤ) (n d : ℕ) :
    qSerre k ((1 : kˣ) ^ d) n (TrivSqZeroExt.inl x + TrivSqZeroExt.inr (a • x) : DualNumber R)
      (TrivSqZeroExt.inl z + TrivSqZeroExt.inr (b • z)) =
      TrivSqZeroExt.inl (qSerre k ((1 : kˣ) ^ d) n x z) +
        TrivSqZeroExt.inr ((b + n * a) • qSerre k ((1 : kˣ) ^ d) n x z) := by
  simp only [qSerre_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ⁅x, (LieAlgebra.ad k R x ^ n) z⁆ = (LieAlgebra.ad k R x ^ (n + 1)) z := by
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, lie_inl_add_inr, lie_smul,
      smul_lie, h1, ← add_smul]
    congr 3
    push_cast
    ring

/-- Serre's element of two dual numbers when the derivative of the first is a Cartan element of its
`𝔰𝔩₂`. -/
private theorem qSerre_inl_add_inr {h x z : R} {a : ℤ} (hx : h * x - x * h = (-2 : ℤ) • x)
    (hz : h * z - z * h = (-a) • z) {n : ℕ} (hn : (n : ℤ) = 1 - a) (hn0 : n ≠ 0) (d : ℕ) :
    qSerre k ((1 : kˣ) ^ d) n (TrivSqZeroExt.inl x + TrivSqZeroExt.inr h : DualNumber R)
      (TrivSqZeroExt.inl z) = TrivSqZeroExt.inl (qSerre k ((1 : kˣ) ^ d) n x z) := by
  have key : ∀ m : ℕ, (LieAlgebra.ad k (DualNumber R)
        (TrivSqZeroExt.inl x + TrivSqZeroExt.inr h) ^ (m + 1)) (TrivSqZeroExt.inl z) =
      TrivSqZeroExt.inl ((LieAlgebra.ad k R x ^ (m + 1)) z) +
        TrivSqZeroExt.inr ((-((m + 1) * (a + m)) : ℤ) • (LieAlgebra.ad k R x ^ m) z) := by
    intro m
    induction m with
    | zero =>
      have h' := lie_inl_add_inr x h z 0
      rw [TrivSqZeroExt.inr_zero, add_zero, lie_zero, zero_add,
        LieRing.of_associative_ring_bracket h z, hz] at h'
      rw [zero_add, pow_one, LieAlgebra.ad_apply, h']
      simp
    | succ m ih =>
      have h1 : ⁅x, (LieAlgebra.ad k R x ^ m) z⁆ = (LieAlgebra.ad k R x ^ (m + 1)) z := by
        rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
      have h2 : ⁅x, (LieAlgebra.ad k R x ^ (m + 1)) z⁆ =
          (LieAlgebra.ad k R x ^ (m + 1 + 1)) z := by
        rw [pow_succ' _ (m + 1), Module.End.mul_apply, LieAlgebra.ad_apply]
      rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, lie_inl_add_inr,
        lie_ad_pow_of_weight (c := -2) (d := -a) hx hz, lie_smul, h1, h2, ← add_smul]
      congr 3
      push_cast
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have ha : a + m = 0 := by push_cast at hn; omega
  rw [qSerre_one, qSerre_one, Nat.succ_eq_add_one, key, ha]
  simp

/-- Serre's element of two dual numbers when the derivative of the second is a Cartan element. -/
private theorem qSerre_inl {h x z : R} {b : ℤ} (hx : h * x - x * h = (-b) • x) {n : ℕ}
    (hn0 : n ≠ 0) (hb : n = 1 → b = 0) (d : ℕ) :
    qSerre k ((1 : kˣ) ^ d) n (TrivSqZeroExt.inl x : DualNumber R)
      (TrivSqZeroExt.inl z + TrivSqZeroExt.inr h) =
        TrivSqZeroExt.inl (qSerre k ((1 : kˣ) ^ d) n x z) := by
  have key : ∀ m : ℕ, (LieAlgebra.ad k (DualNumber R) (TrivSqZeroExt.inl x) ^ m)
      (TrivSqZeroExt.inl z + TrivSqZeroExt.inr h) =
      TrivSqZeroExt.inl ((LieAlgebra.ad k R x ^ m) z) +
        TrivSqZeroExt.inr ((LieAlgebra.ad k R x ^ m) h) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have h := lie_inl_add_inr x 0 ((LieAlgebra.ad k R x ^ m) z) ((LieAlgebra.ad k R x ^ m) h)
      rw [TrivSqZeroExt.inr_zero, add_zero, zero_lie, add_zero] at h
      simp only [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, h]
  have hh : (LieAlgebra.ad k R x ^ n) h = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have h1 : ⁅x, h⁆ = b • x := by
      rw [← lie_skew, LieRing.of_associative_ring_bracket, hx, neg_smul, neg_neg]
    rw [Nat.succ_eq_add_one, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, h1, map_zsmul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hb rfl, zero_smul]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [Nat.succ_eq_add_one, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, lie_self,
        map_zero, smul_zero]
  rw [qSerre_one, qSerre_one, key, hh, TrivSqZeroExt.inr_zero, add_zero]

end DualNumbers

section Half

variable {I k : Type*} [Field k] {C : CartanDatum I}

variable (k C) in
/-- The left multiplication by a generator. -/
private abbrev mulTheta (i : I) : Module.End k (PositiveHalf k 1 C) :=
  Algebra.lmul k (PositiveHalf k 1 C) (theta k 1 C i)

/-- The quantum Serre relations for the left multiplications. -/
private theorem qSerre_mulTheta {i j : I} (hij : i ≠ j) :
    qSerre k ((1 : kˣ) ^ C.d i) (C.serreExp i j) (mulTheta k C i) (mulTheta k C j) = 0 := by
  rw [← map_qSerre, qSerre_theta k 1 hij, map_zero]

/-- An operator that commutes with the left multiplications by the generators is the right
multiplication by its value at `1`. -/
private theorem apply_eq_mul {X : Module.End k (PositiveHalf k 1 C)}
    (hX : ∀ i x, X (theta k 1 C i * x) = theta k 1 C i * X x) (x : PositiveHalf k 1 C) :
    X x = x * X 1 := by
  refine induction_left (p := fun x => X x = x * X 1) (one_mul _).symm
    (fun c x hx => ?_) (fun x y hx hy => ?_) (fun i x hx => ?_) x
  · rw [map_smul, hx, smul_mul_assoc]
  · rw [map_add, hx, hy, add_mul]
  · rw [hX, hx, mul_assoc]

/-- An operator with prescribed value at `1` and prescribed commutators with the left
multiplications by the generators. -/
private theorem exists_operator (c : I → Module.End k (PositiveHalf k 1 C)) (v : PositiveHalf k 1 C)
    (hc : ∀ i j, i ≠ j → qSerre k ((1 : kˣ) ^ C.d i) (C.serreExp i j)
      (TrivSqZeroExt.inl (mulTheta k C i) + TrivSqZeroExt.inr (c i) :
        DualNumber (Module.End k (PositiveHalf k 1 C)))
      (TrivSqZeroExt.inl (mulTheta k C j) + TrivSqZeroExt.inr (c j)) = 0) :
    ∃ D : Module.End k (PositiveHalf k 1 C), D 1 = v ∧
      ∀ i x, D (theta k 1 C i * x) = theta k 1 C i * D x + c i x := by
  let f := lift k 1 C _ hc
  have hf : ∀ i, f (theta k 1 C i) = TrivSqZeroExt.inl (mulTheta k C i) + TrivSqZeroExt.inr (c i) :=
    lift_theta k 1 C _ hc
  have hfst : ∀ x, (f x).fst = Algebra.lmul k (PositiveHalf k 1 C) x := by
    have h : (TrivSqZeroExt.fstHom k _ _).comp f = Algebra.lmul k (PositiveHalf k 1 C) :=
      hom_ext fun i => by simp [hf, mulTheta]
    exact fun x => DFunLike.congr_fun h x
  refine ⟨LinearMap.applyₗ (1 : PositiveHalf k 1 C) ∘ₗ
    (TrivSqZeroExt.sndHom (Module.End k (PositiveHalf k 1 C)) _).restrictScalars k ∘ₗ
      f.toLinearMap + LinearMap.mulRight k v, ?_, fun i x => ?_⟩
  · simp
  · simp [hf, hfst, mulTheta]
    noncomm_ring

/-- The matrix of a Cartan datum is a Cartan matrix. -/
private theorem isCartanMatrix (C : CartanDatum I) : KacMoody.IsCartanMatrix C.cartan where
  diag := C.cartan_diag
  nonpos := C.cartan_nonpos
  zero_iff i j := by
    have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
    rw [← mul_eq_zero_iff_left hi, C.symm, mul_eq_zero_iff_left hj]

/-- The operators by which the `h_i` act. -/
private theorem exists_cartanOperator (i : I) (c : k) :
    ∃ D : Module.End k (PositiveHalf k 1 C), D 1 = c • 1 ∧
      ∀ j x, D (theta k 1 C j * x) =
        theta k 1 C j * D x + (-C.cartan i j) • (theta k 1 C j * x) := by
  obtain ⟨D, h1, h2⟩ := exists_operator (C := C) (fun j => (-C.cartan i j) • mulTheta k C j) (c • 1)
    fun j l hjl => by
      rw [qSerre_zsmul, qSerre_mulTheta hjl]
      simp
  exact ⟨D, h1, h2⟩

/-- The operators by which the `e_i` act. -/
private theorem exists_raisingOperator [DecidableEq I] {h : I → Module.End k (PositiveHalf k 1 C)}
    (hh : ∀ i j x, h i (theta k 1 C j * x) =
      theta k 1 C j * h i x + (-C.cartan i j) • (theta k 1 C j * x)) (i : I) :
    ∃ D : Module.End k (PositiveHalf k 1 C), D 1 = 0 ∧
      ∀ j x, D (theta k 1 C j * x) = theta k 1 C j * D x + if i = j then h i x else 0 := by
  have hh' : ∀ i j, h i * mulTheta k C j - mulTheta k C j * h i =
      (-C.cartan i j) • mulTheta k C j := fun i j =>
    LinearMap.ext fun x => sub_eq_iff_eq_add'.2 (hh i j x)
  obtain ⟨D, h1, h2⟩ := exists_operator (C := C) (fun j => if i = j then h i else 0) 0
    fun j l hjl => by
      have hn := lieAlgebra.serreExp_eq C hjl
      have hn' : (C.serreExp j l : ℤ) = 1 - C.cartan j l := by
        have := C.cartan_nonpos j l hjl
        rw [hn]
        push_cast
        omega
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_neg hjl, TrivSqZeroExt.inr_zero, add_zero,
          qSerre_inl_add_inr (a := C.cartan i l) (by rw [hh', C.cartan_diag]) (hh' i l) hn'
            (by omega), qSerre_mulTheta hjl, TrivSqZeroExt.inl_zero]
      · rw [if_neg hij, TrivSqZeroExt.inr_zero, add_zero]
        by_cases hil : i = l
        · subst hil
          rw [if_pos rfl, qSerre_inl (hh' i j) (by omega) (fun h => ?_), qSerre_mulTheta hjl,
            TrivSqZeroExt.inl_zero]
          exact ((isCartanMatrix C).zero_iff j i).1 (by omega)
        · rw [if_neg hil, TrivSqZeroExt.inr_zero, add_zero]
          have h := congrArg (TrivSqZeroExt.inlAlgHom k (Module.End k (PositiveHalf k 1 C))
            (Module.End k (PositiveHalf k 1 C))) (qSerre_mulTheta hjl)
          rw [map_qSerre, map_zero] at h
          exact h
  refine ⟨D, h1, fun j x => ?_⟩
  rw [h2]
  split_ifs <;> rfl

section Action

variable [DecidableEq I]

open UniversalEnvelopingAlgebra (ι)
open lieAlgebra (serreE serreF serreH)

/-- Operators that satisfy the relations of the Lie algebra of the Cartan datum. -/
private theorem exists_vermaAction (lam : I → k) :
    ∃ ρ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
        Module.End k (PositiveHalf k 1 C),
      (∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x) ∧
        ∀ i, ρ (ι k (serreE k C.cartan i)) 1 = 0 ∧
          ρ (ι k (serreH k C.cartan i)) 1 = lam i • 1 := by
  choose h h1 hh using fun i => exists_cartanOperator (C := C) i (lam i)
  choose e e1 he using fun i => exists_raisingOperator hh i
  let _ : LieRing (Module.End k (PositiveHalf k 1 C)) := LieRing.ofAssociativeRing
  let f : I → Module.End k (PositiveHalf k 1 C) := mulTheta k C
  have hext : ∀ {X Y : Module.End k (PositiveHalf k 1 C)}, X 1 = Y 1 →
      (∀ i, ⁅X, f i⁆ = ⁅Y, f i⁆) → X = Y := by
    intro X Y h1 h
    have h' : ∀ i x, (X - Y) (theta k 1 C i * x) = theta k 1 C i * (X - Y) x := fun i x => by
      have hx := LinearMap.congr_fun (h i) x
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        f, mulTheta, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply] at hx
      rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_sub, sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at hx
      rw [hx, add_comm]
    refine LinearMap.ext fun x => sub_eq_zero.1 ?_
    rw [← LinearMap.sub_apply, apply_eq_mul h', LinearMap.sub_apply, h1, sub_self, mul_zero]
  have hhf : ∀ i j, ⁅h i, f j⁆ = -(C.cartan i j • f j) := fun i j => LinearMap.ext fun x => by
    rw [← neg_smul]
    exact sub_eq_iff_eq_add'.2 (hh i j x)
  have hef : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0 := fun i j => LinearMap.ext fun x => by
    have := sub_eq_iff_eq_add'.2 (he i j x)
    refine Eq.trans this ?_
    split_ifs <;> rfl
  have hhh : ∀ i j, ⁅h i, h j⁆ = 0 := fun i j => hext
    (by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, h1, h1, map_smul, map_smul, h1, h1, smul_comm, sub_self]
      rfl) fun l => by
      rw [lie_lie, hhf, hhf, lie_neg, lie_neg, lie_zsmul, lie_zsmul, hhf, hhf, zero_lie]
      simp only [smul_neg, neg_neg, smul_smul, mul_comm, sub_self]
  have hhe : ∀ i j, ⁅h i, e j⁆ = C.cartan i j • e j := fun i j => hext
    (by
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, h1, e1, map_smul, map_zero, e1, smul_zero, sub_self,
        LinearMap.smul_apply, e1, smul_zero]) fun l => by
      rw [lie_lie, hhf, hef, lie_neg, lie_zsmul, zsmul_lie, hef]
      split_ifs with hjl
      · subst hjl
        rw [hhh, zero_sub, neg_neg]
      · simp
  have hs : IsChevalleySystem C.cartan e f h :=
    { lie_e_f_self := fun i => by rw [hef, if_pos rfl]
      lie_e_f := fun i j hij => by rw [hef, if_neg hij]
      lie_h_e := hhe
      lie_h_f := hhf }
  have hE : ∀ i j, i ≠ j → (LieAlgebra.ad k _ (e i) ^ ((-C.cartan i j).toNat + 1)) (e j) = 0 := by
    intro i j hij
    refine hext ?_ fun l => by
      rw [zero_lie, ← lie_skew, hs.lie_f_serre (isCartanMatrix C) hij, neg_zero]
    generalize (-C.cartan i j).toNat + 1 = n
    induction n with
    | zero => exact e1 j
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, ih, e1, LinearMap.zero_apply, map_zero, map_zero, sub_zero]
  have hF : ∀ i j, i ≠ j → (LieAlgebra.ad k _ (f i) ^ ((-C.cartan i j).toNat + 1)) (f j) = 0 :=
    fun i j hij => by
      rw [← lieAlgebra.serreExp_eq C hij, ← qSerre_one _ (C.d i)]
      exact qSerre_mulTheta hij
  obtain ⟨φ, hφe, hφf, hφh⟩ := hs.exists_lieHom hhh hE hF
  refine ⟨UniversalEnvelopingAlgebra.lift k φ, fun i x => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply, hφf]
    rfl
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply, hφe, e1]
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply, hφh, h1]

/-- How `h_i` passes `f_j` in a representation. -/
private theorem apply_h_f {V : Type*} [AddCommGroup V] [Module k V]
    (σ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k V)
    (i j : I) (v : V) :
    σ (ι k (serreH k C.cartan i)) (σ (ι k (serreF k C.cartan j)) v) =
      σ (ι k (serreF k C.cartan j)) (σ (ι k (serreH k C.cartan i)) v) -
        C.cartan i j • σ (ι k (serreF k C.cartan j)) v := by
  have h := congrArg (fun u => σ (ι k u) v) (lieAlgebra.serre_lie_H_F k C.cartan i j)
  simp only [ι_lie, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, map_neg,
    map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, Int.cast_smul_eq_zsmul]
  abel

/-- How `e_i` passes `f_j` in a representation. -/
private theorem apply_e_f {V : Type*} [AddCommGroup V] [Module k V]
    (σ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k V)
    (i j : I) (v : V) :
    σ (ι k (serreE k C.cartan i)) (σ (ι k (serreF k C.cartan j)) v) =
      σ (ι k (serreF k C.cartan j)) (σ (ι k (serreE k C.cartan i)) v) +
        if i = j then σ (ι k (serreH k C.cartan i)) v else 0 := by
  have h : σ (ι k ⁅serreE k C.cartan i, serreF k C.cartan j⁆) v =
      if i = j then σ (ι k (serreH k C.cartan i)) v else 0 := by
    split_ifs with hij
    · subst hij
      rw [lieAlgebra.serre_lie_E_F_self]
    · rw [lieAlgebra.serre_lie_E_F_of_ne k C.cartan hij, map_zero, map_zero, LinearMap.zero_apply]
  rw [← h]
  simp only [ι_lie, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]
  abel

variable {ρ ρ' : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
  Module.End k (PositiveHalf k 1 C)}

/-- How an `h_i` passes a generator when the `f_j` multiply by the `θ_j`. -/
theorem action_h_theta_mul (hf : ∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x)
    (i j : I) (x : PositiveHalf k 1 C) :
    ρ (ι k (serreH k C.cartan i)) (theta k 1 C j * x) =
      theta k 1 C j * ρ (ι k (serreH k C.cartan i)) x - C.cartan i j • (theta k 1 C j * x) := by
  simpa only [hf] using apply_h_f ρ i j x

/-- How an `e_i` passes a generator when the `f_j` multiply by the `θ_j`. -/
theorem action_e_theta_mul (hf : ∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x)
    (i j : I) (x : PositiveHalf k 1 C) :
    ρ (ι k (serreE k C.cartan i)) (theta k 1 C j * x) =
      theta k 1 C j * ρ (ι k (serreE k C.cartan i)) x +
        if i = j then ρ (ι k (serreH k C.cartan i)) x else 0 := by
  simpa only [hf] using apply_e_f ρ i j x

/-- An action for which the `f_i` multiply by the `θ_i` is determined by how the `e_i` and the `h_i`
act on `1`. -/
theorem action_ext (hf : ∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x)
    (hf' : ∀ i x, ρ' (ι k (serreF k C.cartan i)) x = theta k 1 C i * x)
    (he : ∀ i, ρ (ι k (serreE k C.cartan i)) 1 = ρ' (ι k (serreE k C.cartan i)) 1)
    (hh : ∀ i, ρ (ι k (serreH k C.cartan i)) 1 = ρ' (ι k (serreH k C.cartan i)) 1) : ρ = ρ' := by
  have hH : ∀ i, ρ (ι k (serreH k C.cartan i)) = ρ' (ι k (serreH k C.cartan i)) := fun i => by
    refine LinearMap.ext fun x => sub_eq_zero.1 ?_
    rw [← LinearMap.sub_apply, apply_eq_mul fun j x => ?_, LinearMap.sub_apply, hh, sub_self,
      mul_zero]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, action_h_theta_mul hf, action_h_theta_mul hf']
    noncomm_ring
  have hE : ∀ i, ρ (ι k (serreE k C.cartan i)) = ρ' (ι k (serreE k C.cartan i)) := fun i => by
    refine LinearMap.ext fun x => sub_eq_zero.1 ?_
    rw [← LinearMap.sub_apply, apply_eq_mul fun j x => ?_, LinearMap.sub_apply, he, sub_self,
      mul_zero]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, action_e_theta_mul hf, action_e_theta_mul hf', hH]
    noncomm_ring
  let _ : LieRing (Module.End k (PositiveHalf k 1 C)) := LieRing.ofAssociativeRing
  exact UniversalEnvelopingAlgebra.hom_ext k (lieAlgebra.serre_hom_ext k C.cartan hH hE fun i =>
    LinearMap.ext fun x => (hf i x).trans (hf' i x).symm)

/-- **The Verma module on the half at parameter one**: the enveloping algebra acts in exactly one
way such that each `f_i` multiplies by `θ_i` on the left, each `e_i` kills `1` and each `h_i`
multiplies `1` by `lam i`. -/
theorem existsUnique_vermaAction (lam : I → k) :
    ∃! ρ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
        Module.End k (PositiveHalf k 1 C),
      (∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x) ∧
        ∀ i, ρ (ι k (serreE k C.cartan i)) 1 = 0 ∧
          ρ (ι k (serreH k C.cartan i)) 1 = lam i • 1 := by
  obtain ⟨ρ, hf, hρ⟩ := exists_vermaAction (C := C) lam
  exact ⟨ρ, ⟨hf, hρ⟩, fun ρ' ⟨hf', hρ'⟩ => action_ext hf' hf
    (fun i => (hρ' i).1.trans (hρ i).1.symm) fun i => (hρ' i).2.trans (hρ i).2.symm⟩

/-- A linear map that commutes with the `e_i`, `f_i` and `h_i` is equivariant. -/
private theorem apply_action {M V : Type*} [AddCommGroup M] [Module k M] [AddCommGroup V]
    [Module k V]
    {ρ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k M}
    {σ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k V}
    {T : M →ₗ[k] V}
    (hE : ∀ i x, T (ρ (ι k (serreE k C.cartan i)) x) = σ (ι k (serreE k C.cartan i)) (T x))
    (hF : ∀ i x, T (ρ (ι k (serreF k C.cartan i)) x) = σ (ι k (serreF k C.cartan i)) (T x))
    (hH : ∀ i x, T (ρ (ι k (serreH k C.cartan i)) x) = σ (ι k (serreH k C.cartan i)) (T x))
    (u : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) (x : M) :
    T (ρ u x) = σ u (T x) := by
  let Φ := (LinearMap.prodMapAlgHom k M V).comp (ρ.prod σ)
  let g : (M × V) ≃ₗ[k] M × V := (LinearEquiv.refl k M).skewProd (LinearEquiv.refl k V) T
  let _ : LieRing (Module.End k (M × V)) := LieRing.ofAssociativeRing
  have key : ∀ u, (∀ x, T (ρ u x) = σ u (T x)) → Φ u = (g.conjAlgEquiv k).toAlgHom.comp Φ u := by
    intro u hu
    refine LinearMap.ext fun y => Prod.ext rfl ?_
    simp [Φ, g, hu]
  have h : Φ = (g.conjAlgEquiv k).toAlgHom.comp Φ :=
    UniversalEnvelopingAlgebra.hom_ext k (lieAlgebra.serre_hom_ext k C.cartan
      (fun i => key _ (hH i)) (fun i => key _ (hE i)) fun i => key _ (hF i))
  have h1 := congrArg Prod.snd (LinearMap.congr_fun (DFunLike.congr_fun h u) (x, T x))
  simpa [Φ, g] using h1.symm

/-- The universal property of the Verma module: a vector killed by every `e_i` and multiplied by
`lam i` by `h_i`, in any representation, is the image of `1` under exactly one equivariant map. -/
theorem existsUnique_linearMap {lam : I → k}
    (hf : ∀ i x, ρ (ι k (serreF k C.cartan i)) x = theta k 1 C i * x)
    (hρ : ∀ i, ρ (ι k (serreE k C.cartan i)) 1 = 0 ∧ ρ (ι k (serreH k C.cartan i)) 1 = lam i • 1)
    {V : Type*} [AddCommGroup V] [Module k V]
    (σ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k] Module.End k V) (v : V)
    (hv : ∀ i, σ (ι k (serreE k C.cartan i)) v = 0 ∧ σ (ι k (serreH k C.cartan i)) v = lam i • v) :
    ∃! T : PositiveHalf k 1 C →ₗ[k] V, T 1 = v ∧ ∀ u x, T (ρ u x) = σ u (T x) := by
  let T : PositiveHalf k 1 C →ₗ[k] V := LinearMap.applyₗ v ∘ₗ
    (σ.comp (lift k 1 C _ fun _ _ => qSerre_one_serreF)).toLinearMap
  have h1 : T 1 = v := by simp [T]
  have hF : ∀ i x, T (theta k 1 C i * x) = σ (ι k (serreF k C.cartan i)) (T x) :=
    fun i x => by simp [T, lift_theta]
  have hH : ∀ i x, T (ρ (ι k (serreH k C.cartan i)) x) = σ (ι k (serreH k C.cartan i)) (T x) := by
    intro i
    refine induction_left ?_ (fun c x hx => ?_) (fun x y hx hy => ?_) fun j x hx => ?_
    · rw [(hρ i).2, map_smul, h1, (hv i).2]
    · simp only [map_smul, hx]
    · simp only [map_add, hx, hy]
    · rw [action_h_theta_mul hf, map_sub, hF, hx, map_zsmul, hF, apply_h_f]
  have hE : ∀ i x, T (ρ (ι k (serreE k C.cartan i)) x) = σ (ι k (serreE k C.cartan i)) (T x) := by
    intro i
    refine induction_left ?_ (fun c x hx => ?_) (fun x y hx hy => ?_) fun j x hx => ?_
    · rw [(hρ i).1, map_zero, h1, (hv i).1]
    · simp only [map_smul, hx]
    · simp only [map_add, hx, hy]
    · rw [action_e_theta_mul hf, map_add, hF, hx, hF, apply_e_f, apply_ite T, hH, map_zero]
  refine ⟨T, ⟨h1, apply_action hE (fun i x => by rw [hf, hF]) hH⟩, fun T' ⟨h1', hT'⟩ => ?_⟩
  refine LinearMap.ext (induction_left (h1'.trans h1.symm) (fun c x hx => ?_)
    (fun x y hx hy => ?_) fun i x hx => ?_)
  · rw [map_smul, hx, map_smul]
  · rw [map_add, hx, hy, map_add]
  · rw [hF, ← hx, ← hT', hf]

end Action

end Half

end Published3.QuantumGroup.PositiveHalf

end
