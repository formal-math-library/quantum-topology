import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutator
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo
import Mathlib.Tactic.NoncommRing

/-!
# The comultiplication of the formal quantum group respects the relations

For a Cartan matrix `a` symmetrised by the scalings `d` the continuous extension of
`FormalQuantumGroup.comul d` sends the closed ideal of relations into the relations of the
completed tensor square, and applying it to one leg of the square keeps the relations. The same
holds for the
comultiplication of the scalings `-d`, which exchanges `K i` and `(K i)⁻¹`, as the relations do
not change when `d` changes sign.

## Main statements

* `Canon.FormalQuantumGroup.extend_comul_mem`: the relations go to the relations.
* `Canon.FormalQuantumGroup.extend_comulFirst_mem`, `extend_comulSecond_mem`: so they do when the
  comultiplication is applied to one leg of the square.
* `Canon.FormalQuantumGroup.drinfeldJimboComul_eq_comul_neg`, `drinfeldJimboComul_rel`: the
  comultiplication with the Cartan factors on the inverse side is that of `-d`.
* `Canon.FormalQuantumGroup.relationIdeal_neg`: the relations are even in `d`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A map that fixes `ℏ` and sends generators into a closed span sends the closed span into it. -/
theorem map_mem_closedSpan {S : Set (PowerSeries A)} {T : Set (PowerSeries B)}
    (f : PowerSeries A →+* PowerSeries B) (hX : f PowerSeries.X = PowerSeries.X)
    (hS : ∀ x ∈ S, f x ∈ closedSpan T) {x : PowerSeries A} (hx : x ∈ closedSpan S) :
    f x ∈ closedSpan T := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  have h : TwoSidedIdeal.span (S ∪ {PowerSeries.X ^ N}) ≤
      TwoSidedIdeal.comap f (TwoSidedIdeal.span (T ∪ {PowerSeries.X ^ N})) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    · exact (TwoSidedIdeal.mem_iInf _).1 (hS y hy) N
    · rw [map_pow, hX]
      exact TwoSidedIdeal.subset_span (Or.inr rfl)
  exact (TwoSidedIdeal.mem_comap f).1 (h ((TwoSidedIdeal.mem_iInf _).1 hx N))

/-- A series whose coefficients, as constants, lie in a closed span lies in it. -/
theorem mem_closedSpan_of_coeff {S : Set (PowerSeries A)} {x : PowerSeries A}
    (h : ∀ m, PowerSeries.C (coeff m x) ∈ closedSpan S) : x ∈ closedSpan S := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  have e : x = (∑ i ∈ Finset.range N, PowerSeries.C (coeff i x) * PowerSeries.X ^ i) +
      PowerSeries.X ^ N * PowerSeries.mk fun j ↦ coeff (j + N) x := by
    ext j
    simp only [map_add, map_sum, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      coeff_X_pow_mul']
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [e]
  refine TwoSidedIdeal.add_mem _ (sum_mem fun i _ ↦ ?_)
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))
  exact TwoSidedIdeal.mul_mem_right _ _ _ ((TwoSidedIdeal.mem_iInf _).1 (h i) N)

end Canon.HAdic

namespace Canon

/-- A factor that commutes with both arguments leaves an iterated q-commutator. -/
theorem qCommIter_mul_of_commute {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]
    (p : Rˣ) (a : ℤ) {x y u v : B} (huv : Commute u v) (hux : Commute u x) (huy : Commute u y)
    (hvx : Commute v x) (m : ℕ) :
    qCommIter p a (u * x) (v * y) m = u ^ m * v * qCommIter p a x y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu : ∀ l, Commute u (qCommIter p a x y l) := fun l ↦ by
      induction l with
      | zero => simpa using huy
      | succ l hl =>
        rw [qCommIter_succ]
        exact (hux.mul_right hl).sub_right ((hl.mul_right hux).smul_right _)
    have e : Commute u (u ^ m * v) := (Commute.self_pow u m).mul_right huv
    have hx' : Commute x (u ^ m * v) := (hux.symm.pow_right m).mul_right hvx.symm
    have h₁ : u * x * (u ^ m * v * qCommIter p a x y m) =
        u ^ (m + 1) * v * (x * qCommIter p a x y m) := by
      calc u * x * (u ^ m * v * qCommIter p a x y m)
          = u * (x * (u ^ m * v)) * qCommIter p a x y m := by simp only [mul_assoc]
        _ = _ := by rw [hx'.eq, pow_succ']; simp only [mul_assoc]
    have h₂ : u ^ m * v * qCommIter p a x y m * (u * x) =
        u ^ (m + 1) * v * (qCommIter p a x y m * x) := by
      calc u ^ m * v * qCommIter p a x y m * (u * x)
          = u ^ m * v * (qCommIter p a x y m * u) * x := by simp only [mul_assoc]
        _ = u ^ m * v * u * (qCommIter p a x y m * x) := by
            rw [← (hu m).eq]; simp only [mul_assoc]
        _ = _ := by rw [← e.eq, pow_succ']; simp only [mul_assoc]
    rw [qCommIter_succ, ih, qCommIter_succ, h₁, h₂, mul_sub, mul_smul_comm]

section Legs

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
  (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A))

/-- Applying the comultiplication to the first leg, on that leg. -/
theorem comulFirst_comp_zero :
    (comulFirst Δ).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0) =
      (PowerSeries.mapAlgHom (placeLegs ⟨![(0 : Fin 3), 1], by decide⟩)).comp Δ :=
  AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, comulFirst, tensorPowerLift_single]; rfl

/-- Applying the comultiplication to the first leg, on the other leg. -/
theorem comulFirst_comp_one :
    (comulFirst Δ).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1) =
      (legSeries (2 : Fin 3)).comp (constSeries k A) :=
  AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, comulFirst, tensorPowerLift_single]; rfl

/-- Applying the comultiplication to the second leg, on the other leg. -/
theorem comulSecond_comp_zero :
    (comulSecond Δ).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 0) =
      (legSeries (0 : Fin 3)).comp (constSeries k A) :=
  AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, comulSecond, tensorPowerLift_single]; rfl

/-- Applying the comultiplication to the second leg, on that leg. -/
theorem comulSecond_comp_one :
    (comulSecond Δ).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ A) 1) =
      (PowerSeries.mapAlgHom (placeLegs ⟨![(1 : Fin 3), 2], by decide⟩)).comp Δ :=
  AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, comulSecond, tensorPowerLift_single]; rfl

end Legs

namespace QuantumGroup

/-- Integral powers of formal exponentials. -/
theorem formalExp_zpow {k : Type*} [CommRing k] [Algebra ℚ k] (c : k) (m : ℤ) :
    formalExp c ^ m = formalExp ((m : k) * c) := by
  let f : Multiplicative k →* (PowerSeries k)ˣ :=
    MonoidHom.mk' (fun x ↦ formalExp x.toAdd) fun x y ↦ Units.ext (by
      simp [formalExp, PowerSeries.exp_mul_exp_eq_exp_add])
  have h := map_zpow f (Multiplicative.ofAdd c) m
  simpa [f, ← ofAdd_zsmul, zsmul_eq_mul] using h.symm

end QuantumGroup

namespace FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ) (a : I → I → ℤ)
  {n : ℕ}

/-- A constant in a completed tensor power of the quantum group. -/
def relConst : (⨂[k] _ : Fin n, Free I k) →ₐ[k] TensorPower a d n :=
  (tensorMk a d).comp (constSeries k _)

/-- The class of a constant series. -/
theorem tensorMk_C (x : ⨂[k] _ : Fin n, Free I k) :
    tensorMk a d (PowerSeries.C x) = relConst d a x := rfl

/-- Series with equal classes of coefficients have equal classes. -/
theorem tensorMk_congr {u v : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : mapAlgHom (relConst d a) u = mapAlgHom (relConst d a) v) :
    tensorMk a d u = tensorMk a d v := by
  refine (tensorMk_eq_tensorMk_iff).2 (HAdic.mem_closedSpan_of_coeff fun m ↦ ?_)
  have := congrArg (coeff m) h
  simp only [mapAlgHom_apply, coeff_map, RingHom.coe_coe, ← tensorMk_C] at this
  rw [map_sub, map_sub]
  exact (tensorMk_eq_tensorMk_iff).1 this

/-- Multiplication by a series of scalars. -/
theorem smul_tensorMk (s : PowerSeries k) (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    s • tensorMk a d u = tensorMk a d (scalarSeries s * u) :=
  (map_mul (tensorMk a d) _ _).symm

/-- The relators vanish in every leg. -/
theorem tensorMk_rel {r : PowerSeries (Free I k)} (h : Rel d a r) (l : Fin n) :
    tensorMk a d (legSeries l r) = 0 := by
  rw [← map_zero (tensorMk a d), tensorMk_eq_tensorMk_iff, sub_zero]
  exact HAdic.subset_closedSpan _ ⟨l, r, h, rfl⟩

/-- The inclusion of the `l`-th leg. -/
abbrev inLeg (l : Fin n) : Free I k →ₐ[k] ⨂[k] _ : Fin n, Free I k :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) l

/-- The class of a symbol in a leg. -/
abbrev symClass (l : Fin n) : Free I k →ₐ[k] TensorPower a d n := (relConst d a).comp (inLeg l)

/-- The class of `exp (ℏ d_i x / 2)` in a leg, for a symbol `x`. -/
abbrev expClass (l : Fin n) (i : I) (x : Free I k) : TensorPower a d n :=
  tensorMk a d (kSeries d i (inLeg l x))

/-- `K i` in a leg. -/
theorem legSeries_kSeries (l : Fin n) (i : I) (x : Free I k) :
    legSeries l (kSeries d i x) = kSeries d i (inLeg l x) := by
  simp [legSeries, kSeries, mapAlgHom_expSeries_apply]

/-- The class of a constant series in a leg. -/
theorem tensorMk_legSeries_C (l : Fin n) (x : Free I k) :
    tensorMk a d (legSeries l (PowerSeries.C x)) = symClass d a l x := by
  rw [legSeries_C_apply, tensorMk_C]
  rfl

/-- Symbols in different legs commute. -/
theorem commute_symClass {l l' : Fin n} (h : l ≠ l') (x y : Free I k) :
    Commute (symClass d a l x) (symClass d a l' y) :=
  (commute_singleAlgHom h x y).map (relConst d a)

/-- The classes of the `H i` commute, in equal or different legs. -/
theorem commute_symClass_H (l l' : Fin n) (i j : I) :
    Commute (symClass d a l (freeH i)) (symClass d a l' (freeH j)) := by
  rcases eq_or_ne l l' with rfl | h
  · have := tensorMk_rel d a (Rel.H_H (a := a) (d := d) i j) l
    rw [tensorMk_legSeries_C, map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · exact commute_symClass d a h _ _

/-- An exponential commutes with a constant that commutes with its argument. -/
theorem commute_expClass {l : Fin n} {i : I} {x : Free I k} {y : ⨂[k] _ : Fin n, Free I k}
    (h : Commute (symClass d a l x) (relConst d a y)) :
    Commute (expClass d a l i x) (relConst d a y) := by
  rw [Commute, SemiconjBy, ← tensorMk_C, ← map_mul, ← map_mul]
  refine tensorMk_congr d a ?_
  rw [map_mul, map_mul, kSeries, mapAlgHom_expSeries_apply, mapAlgHom_apply, map_C, RingHom.coe_coe,
    map_smul]
  exact expSeries_commute_of_coeff fun m ↦ by
    rw [coeff_C]; split_ifs
    exacts [h.smul_left (half d i), Commute.zero_right _]

/-- The exponentials of the `± H i` commute. -/
theorem commute_expClass_expClass (l l' : Fin n) (i j : I) (s t : ℤ) :
    Commute (expClass d a l i (s • freeH i)) (expClass d a l' j (t • freeH j)) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  refine tensorMk_congr d a ?_
  simp only [map_mul, kSeries, mapAlgHom_expSeries_apply, map_smul, map_zsmul]
  have hc := (((commute_symClass_H d a l l' i j).smul_left s).smul_right t).smul_left (half d i)
  simp only [AlgHom.comp_apply] at hc
  rw [← expSeries_add_of_commute (hc.smul_right _),
    ← expSeries_add_of_commute (hc.smul_right _).symm, add_comm]

/-- An exponential passes an eigenvector of the commutator with its argument. -/
theorem expClass_mul_gen {l : Fin n} {i : I} {x y : Free I k} {m : ℤ}
    (h : symClass d a l x * symClass d a l y = symClass d a l y * symClass d a l x + (m : k) •
      symClass d a l y) :
    expClass d a l i x * symClass d a l y =
      ((q d i ^ m : (PowerSeries k)ˣ) : PowerSeries k) • (symClass d a l y * expClass d a l i x) :=
        by
  have e : (half d i • symClass d a l x) * symClass d a l y = symClass d a l y * (half d i •
      symClass d a l x) +
      ((m : k) * half d i) • symClass d a l y := by
    rw [smul_mul_assoc, h, smul_add, mul_smul_comm, smul_smul, mul_comm (half d i)]
  rw [q, QuantumGroup.formalExp_zpow, AlgHom.comp_apply, ← tensorMk_C, ← map_mul, ← map_mul,
    smul_tensorMk]
  refine tensorMk_congr d a ?_
  rw [map_mul, map_mul, map_mul, mapAlgHom_scalarSeries, kSeries, mapAlgHom_expSeries_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, map_smul]
  exact expSeries_mul_C e

/-- `[H i, E j] = a_ij E j` in a leg. -/
theorem symClass_H_mul_E (l : Fin n) (i j : I) :
    symClass d a l (freeH i) * symClass d a l (freeE j) =
      symClass d a l (freeE j) * symClass d a l (freeH i) + (a i j : k) • symClass d a l (freeE j)
          := by
  have := tensorMk_rel d a (Rel.H_E (a := a) (d := d) i j) l
  rw [tensorMk_legSeries_C] at this
  simp only [map_sub, map_mul, map_smul, map_add, sub_sub, sub_eq_zero] at this
  exact this

/-- `[H i, F j] = -a_ij F j` in a leg. -/
theorem symClass_H_mul_F (l : Fin n) (i j : I) :
    symClass d a l (freeH i) * symClass d a l (freeF j) =
      symClass d a l (freeF j) * symClass d a l (freeH i) + (-a i j : k) • symClass d a l (freeF j)
          := by
  have := tensorMk_rel d a (Rel.H_F (a := a) (d := d) i j) l
  rw [tensorMk_legSeries_C] at this
  simp only [map_add, map_sub, map_mul, map_smul] at this
  rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← sub_eq_zero, ← this]
  abel

/-- `[-H i, F j] = a_ij F j` in a leg. -/
theorem symClass_negH_mul_F (l : Fin n) (i j : I) :
    symClass d a l (-freeH i) * symClass d a l (freeF j) =
      symClass d a l (freeF j) * symClass d a l (-freeH i) + (a i j : k) • symClass d a l (freeF j)
          := by
  rw [map_neg, neg_mul, symClass_H_mul_F, mul_neg, neg_add, neg_smul, neg_neg]

/-- `[-H i, E j] = -a_ij E j` in a leg. -/
theorem symClass_negH_mul_E (l : Fin n) (i j : I) :
    symClass d a l (-freeH i) * symClass d a l (freeE j) =
      symClass d a l (freeE j) * symClass d a l (-freeH i) + (-a i j : k) • symClass d a l (freeE
          j) := by
  rw [map_neg, neg_mul, symClass_H_mul_E, mul_neg, neg_add, neg_smul]

/-- `K i E j = q_i ^ a_ij E j K i` in a leg. -/
theorem expClass_mul_E (l : Fin n) (i j : I) :
    expClass d a l i (freeH i) * symClass d a l (freeE j) =
      ((q d i ^ a i j : (PowerSeries k)ˣ) : PowerSeries k) •
        (symClass d a l (freeE j) * expClass d a l i (freeH i)) :=
  expClass_mul_gen d a (symClass_H_mul_E d a l i j)

/-- `K i F j = q_i ^ (-a_ij) F j K i` in a leg. -/
theorem expClass_mul_F (l : Fin n) (i j : I) :
    expClass d a l i (freeH i) * symClass d a l (freeF j) =
      ((q d i ^ (-a i j) : (PowerSeries k)ˣ) : PowerSeries k) •
        (symClass d a l (freeF j) * expClass d a l i (freeH i)) :=
  expClass_mul_gen d a (by rw [Int.cast_neg]; exact symClass_H_mul_F d a l i j)

/-- `(K i)⁻¹ F j = q_i ^ a_ij F j (K i)⁻¹` in a leg. -/
theorem expClass'_mul_F (l : Fin n) (i j : I) :
    expClass d a l i (-freeH i) * symClass d a l (freeF j) =
      ((q d i ^ a i j : (PowerSeries k)ˣ) : PowerSeries k) •
        (symClass d a l (freeF j) * expClass d a l i (-freeH i)) :=
  expClass_mul_gen d a (symClass_negH_mul_F d a l i j)

/-- `(K i)⁻¹ E j = q_i ^ (-a_ij) E j (K i)⁻¹` in a leg. -/
theorem expClass'_mul_E (l : Fin n) (i j : I) :
    expClass d a l i (-freeH i) * symClass d a l (freeE j) =
      ((q d i ^ (-a i j) : (PowerSeries k)ˣ) : PowerSeries k) •
        (symClass d a l (freeE j) * expClass d a l i (-freeH i)) :=
  expClass_mul_gen d a (by rw [Int.cast_neg]; exact symClass_negH_mul_E d a l i j)

/-- An algebra map to a quotient sends a Serre element to an iterated q-commutator. -/
theorem map_serre {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra (PowerSeries k) B]
    (f : PowerSeries A →+* B)
    (hf : ∀ s, f (scalarSeries s) = algebraMap (PowerSeries k) B s)
    (x : I → PowerSeries A) {i j : I} (h : a i j ≤ 0) :
    f (serre d a x i j) =
      qCommIter (q d i) (a i j) (f (x i)) (f (x j)) (1 - a i j).toNat := by
  have h0 : a i j + ((1 - a i j).toNat : ℤ) - 1 = 0 := by omega
  rw [qCommIter_eq_sum, h0, serre, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, hf, map_mul, map_mul, map_pow, map_pow, Algebra.smul_def]
  simp

/-- The comultiplication of `H i`. -/
theorem comul_freeH (i : I) :
    comul d (freeH i) = PowerSeries.C (inLeg 0 (freeH i) + inLeg 1 (freeH i)) := by
  simp [comul, freeH, legSeries_C_apply]

/-- The comultiplication of `E i`. -/
theorem tensorMk_comul_E (i : I) :
    tensorMk a d (comul d (freeE i)) =
      symClass d a 0 (freeE i) + expClass d a 0 i (freeH i) * symClass d a 1 (freeE i) := by
  rw [comul, freeE, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, legSeries_kSeries,
    map_add, map_mul, legSeries_C_apply, legSeries_C_apply, tensorMk_C, tensorMk_C]
  rfl

/-- The comultiplication of `F i`. -/
theorem tensorMk_comul_F (i : I) :
    tensorMk a d (comul d (freeF i)) =
      symClass d a 0 (freeF i) * expClass d a 1 i (-freeH i) + symClass d a 1 (freeF i) := by
  rw [comul, freeF, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr, legSeries_kSeries,
    map_add, map_mul, legSeries_C_apply, legSeries_C_apply, tensorMk_C, tensorMk_C]
  rfl

/-- The comultiplication of `H i`, in the square. -/
theorem tensorMk_comul_H (i : I) :
    tensorMk a d (comul d (freeH i)) = symClass d a 0 (freeH i) + symClass d a 1 (freeH i) := by
  rw [comul_freeH, tensorMk_C, map_add]
  rfl

/-- The commutator of `E i` and `F j` in a leg. -/
theorem symClass_E_F (l : Fin n) (i j : I) [Decidable (i = j)] :
    symClass d a l (freeE i) * symClass d a l (freeF j) - symClass d a l (freeF j) * symClass d a l
        (freeE i) =
      if i = j then tensorMk a d (kRatio d i (inLeg l (freeH i))) else 0 := by
  have := tensorMk_rel d a (Rel.E_F (a := a) (d := d) i j) l
  split_ifs with hij
  · rw [if_pos hij, map_sub, map_sub, tensorMk_legSeries_C, sub_eq_zero, legSeries,
      mapAlgHom_kRatio] at this
    rw [map_sub, map_mul, map_mul] at this
    exact this
  · rw [if_neg hij, sub_zero, tensorMk_legSeries_C, map_sub, map_mul, map_mul] at this
    exact this

/-- The class of `(K - K⁻¹) / (q - q⁻¹)` of a sum of two legs. -/
theorem tensorMk_kRatio_add (i : I) :
    tensorMk a d (kRatio d i (inLeg (0 : Fin 2) (freeH i) + inLeg 1 (freeH i))) =
      tensorMk a d (kRatio d i (inLeg 0 (freeH i))) * expClass d a 1 i (-freeH i) +
        expClass d a 0 i (freeH i) * tensorMk a d (kRatio d i (inLeg 1 (freeH i))) := by
  rw [kRatio_add d i (commute_singleAlgHom (by decide) _ _), map_add, map_mul, map_mul]
  rw [expClass, expClass, map_neg (inLeg (1 : Fin 2))]

section Relations

variable {d a}
  (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hdiag : ∀ i, a i i = 2) (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

include hsym in
/-- For symmetrised scalings `q_i ^ a_ij = q_j ^ a_ji`. -/
theorem q_zpow_symm (i j : I) : q d i ^ a i j = q d j ^ a j i := by
  rw [q, q, QuantumGroup.formalExp_zpow, QuantumGroup.formalExp_zpow]
  congr 1
  simp only [half]
  linear_combination algebraMap ℚ k (1 / 2) * hsym i j

include hsym hdiag hoff

/-- The comultiplication of a relator is a relation of the completed square. -/
theorem extend_comul_rel {r : PowerSeries (Free I k)} (hr : Rel d a r) :
    HAdic.extend (comul d) r ∈ relationIdeal d a 2 := by
  classical
  rw [← sub_zero (HAdic.extend (comul d) r), ← tensorMk_eq_tensorMk_iff, map_zero]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases hr with
  | H_H i j =>
    rw [HAdic.extend_apply_C]
    simp only [map_sub, map_mul, tensorMk_comul_H]
    exact sub_eq_zero.2 (((commute_symClass_H d a 0 0 i j).add_right (commute_symClass_H d a 0 1 i
        j)).add_left
      ((commute_symClass_H d a 1 0 i j).add_right (commute_symClass_H d a 1 1 i j))).eq
  | H_E i j =>
    rw [HAdic.extend_apply_C]
    simp only [map_sub, map_mul, map_smul, tensorMk_comul_H, tensorMk_comul_E]
    have hK : ∀ l, Commute (expClass d a 0 j (freeH j)) (symClass d a (n := 2) l (freeH i)) :=
      fun l ↦ commute_expClass d a (commute_symClass_H d a 0 l j i)
    rw [sub_eq_zero, sub_eq_iff_eq_add']
    simp only [add_mul, mul_add, ← mul_assoc, smul_add]
    rw [← (hK 0).eq, ← (hK 1).eq, mul_assoc _ (symClass d a 0 (freeH i)),
      (commute_symClass d a h01 (freeH i) (freeE j)).eq, mul_assoc _ (symClass d a 1 (freeH i)),
      symClass_H_mul_E, (commute_symClass d a h10 (freeH i) (freeE j)).eq, symClass_H_mul_E]
    simp only [mul_add, mul_smul_comm, mul_assoc]
    abel
  | H_F i j =>
    rw [HAdic.extend_apply_C]
    simp only [map_add, map_sub, map_mul, map_smul, tensorMk_comul_H, tensorMk_comul_F]
    have hK : ∀ l, Commute (expClass d a 1 j (-freeH j)) (symClass d a (n := 2) l (freeH i)) :=
      fun l ↦ commute_expClass d a (by rw [map_neg]; exact (commute_symClass_H d a 1 l j
          i).neg_left)
    simp only [add_mul, mul_add, ← mul_assoc, smul_add]
    rw [mul_assoc (symClass d a 0 (freeF j)) _ (symClass d a 0 (freeH i)), (hK 0).eq,
      mul_assoc (symClass d a 0 (freeF j)) _ (symClass d a 1 (freeH i)), (hK 1).eq,
      symClass_H_mul_F, symClass_H_mul_F, (commute_symClass d a h01 (freeH i) (freeF j)).eq,
      ← mul_assoc (symClass d a 0 (freeF j)) (symClass d a 1 (freeH i)),
      (commute_symClass d a h10 (freeH i) (freeF j)).eq]
    simp only [add_mul, neg_smul, neg_mul, smul_mul_assoc, mul_assoc]
    abel
  | E_F i j =>
    have hKE : ∀ m, Commute (expClass d a 1 j (-freeH j)) (symClass d a (0 : Fin 2) m) :=
      fun m ↦ commute_expClass d a (commute_symClass d a h10 _ _)
    have hKF : ∀ m, Commute (expClass d a 0 i (freeH i)) (symClass d a (1 : Fin 2) m) :=
      fun m ↦ commute_expClass d a (commute_symClass d a h01 _ _)
    have cross : expClass d a 0 i (freeH i) * symClass d a 1 (freeE i) *
          (symClass d a 0 (freeF j) * expClass d a 1 j (-freeH j)) =
        symClass d a 0 (freeF j) * expClass d a 1 j (-freeH j) *
          (expClass d a 0 i (freeH i) * symClass d a (1 : Fin 2) (freeE i)) := by
      have hKK : Commute (expClass d a 1 j (-freeH j)) (expClass d a (0 : Fin 2) i (freeH i)) := by
        simpa using commute_expClass_expClass d a (1 : Fin 2) 0 j i (-1) 1
      have hL : expClass d a 1 j (-freeH j) * symClass d a (1 : Fin 2) (freeE i) =
          ((q d i ^ (-a i j) : (PowerSeries k)ˣ) : PowerSeries k) •
            (symClass d a 1 (freeE i) * expClass d a 1 j (-freeH j)) := by
        rw [expClass'_mul_E, zpow_neg, zpow_neg, q_zpow_symm hsym]
      calc expClass d a 0 i (freeH i) * symClass d a 1 (freeE i) *
            (symClass d a 0 (freeF j) * expClass d a 1 j (-freeH j))
          = expClass d a 0 i (freeH i) * (symClass d a 1 (freeE i) * symClass d a 0 (freeF j)) *
              expClass d a 1 j (-freeH j) := by simp only [mul_assoc]
        _ = expClass d a 0 i (freeH i) * symClass d a 0 (freeF j) *
              (symClass d a 1 (freeE i) * expClass d a 1 j (-freeH j)) := by
            rw [(commute_symClass d a h10 (freeE i) (freeF j)).eq]; simp only [mul_assoc]
        _ = symClass d a 0 (freeF j) * expClass d a 0 i (freeH i) *
              (expClass d a 1 j (-freeH j) * symClass d a 1 (freeE i)) := by
            rw [hL, expClass_mul_F, smul_mul_assoc, mul_smul_comm]
        _ = _ := by
            simp only [mul_assoc]
            rw [← mul_assoc (expClass d a 0 i (freeH i)), ← hKK.eq, mul_assoc]
    have hcomm : tensorMk a d (comul d (freeE i)) * tensorMk a d (comul d (freeF j)) -
          tensorMk a d (comul d (freeF j)) * tensorMk a d (comul d (freeE i)) =
        (symClass d a 0 (freeE i) * symClass d a 0 (freeF j) - symClass d a 0 (freeF j) * symClass
          d a 0 (freeE i)) *
            expClass d a 1 j (-freeH j) +
          expClass d a 0 i (freeH i) * (symClass d a 1 (freeE i) * symClass d a 1 (freeF j) -
            symClass d a 1 (freeF j) * symClass d a 1 (freeE i)) := by
      simp only [tensorMk_comul_E, tensorMk_comul_F, mul_add, add_mul, cross, sub_mul, mul_sub]
      rw [(commute_symClass d a h01 (freeE i) (freeF j)).eq,
        mul_assoc (symClass d a 0 (freeF j)) (expClass d a 1 j (-freeH j)) (symClass d a 0 (freeE
            i)),
        (hKE (freeE i)).eq, ← mul_assoc (symClass d a 1 (freeF j)) (expClass d a 0 i (freeH i)),
        ← (hKF (freeF j)).eq]
      simp only [mul_assoc]
      abel
    rw [symClass_E_F, symClass_E_F] at hcomm
    rw [map_sub, HAdic.extend_apply_C, map_sub]
    simp only [map_sub, map_mul]
    rw [hcomm]
    split_ifs with hij
    · subst hij
      rw [extend_kRatio d (comul d) i (comul_freeH d i), tensorMk_kRatio_add, sub_self]
    · simp
  | serre_E i j hij =>
    have hn : (1 - a i j).toNat = (-a i j).toNat + 1 := by have := hoff i j hij; omega
    have ha : a i j = -((-a i j).toNat : ℤ) := by have := hoff i j hij; omega
    let f : PowerSeries (Free I k) →+* TensorPower a d 2 :=
      (tensorMk a d).toRingHom.comp (HAdic.extend (comul d)).toRingHom
    have hf : ∀ s, f (scalarSeries s) = algebraMap (PowerSeries k) (TensorPower a d 2) s := fun s ↦
      congrArg (tensorMk a d) (HAdic.extend_scalarSeries (comul d) s)
    have hz : ∀ l : Fin 2, qCommIter (q d i) (a i j) (symClass d a l (freeE i)) (symClass d a l
        (freeE j))
        (1 - a i j).toNat = 0 := fun l ↦ by
      have e := map_serre d a ((tensorMk a d).toRingHom.comp (legSeries l).toRingHom)
        (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s))
        (fun m ↦ PowerSeries.C (freeE m)) (hoff i j hij)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        tensorMk_legSeries_C] at e
      exact e.symm.trans (tensorMk_rel d a (Rel.serre_E i j hij) l)
    have hK : ∀ m m', Commute (expClass d a 0 m (freeH m)) (symClass d a (1 : Fin 2) m') :=
      fun m _ ↦ commute_expClass d a (commute_symClass d a h01 _ _)
    have hKK : Commute (expClass d a 0 i (freeH i)) (expClass d a (0 : Fin 2) j (freeH j)) := by
      simpa using commute_expClass_expClass d a (0 : Fin 2) 0 i j 1 1
    have hE : ∀ m m', expClass d a 0 m (freeH m) * symClass d a 1 (freeE m) *
          symClass d a (0 : Fin 2) (freeE m')
        = ((q d m ^ a m m' : (PowerSeries k)ˣ) : PowerSeries k) •
          (symClass d a 0 (freeE m') * (expClass d a 0 m (freeH m) * symClass d a 1 (freeE m))) :=
            fun m m' ↦ by
      rw [mul_assoc, (commute_symClass d a h10 (freeE m) (freeE m')).eq, ← mul_assoc,
          expClass_mul_E,
        smul_mul_assoc, mul_assoc]
    change f (serre d a _ i j) = 0
    rw [map_serre d a f hf _ (hoff i j hij)]
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      HAdic.extend_apply_C, tensorMk_comul_E, add_comm (symClass d a (0 : Fin 2) _)]
    rw [hn, qCommIter_add _ ha (by simpa [hdiag] using hE i i) (hE i j)
      (by rw [hE, q_zpow_symm hsym]), qCommIter_mul_of_commute _ _ hKK (hK i _) (hK i _) (hK j _),
      ← hn, hz, hz, mul_zero, add_zero]
  | serre_F i j hij =>
    have hn : (1 - a i j).toNat = (-a i j).toNat + 1 := by have := hoff i j hij; omega
    have ha : a i j = -((-a i j).toNat : ℤ) := by have := hoff i j hij; omega
    let f : PowerSeries (Free I k) →+* TensorPower a d 2 :=
      (tensorMk a d).toRingHom.comp (HAdic.extend (comul d)).toRingHom
    have hf : ∀ s, f (scalarSeries s) = algebraMap (PowerSeries k) (TensorPower a d 2) s := fun s ↦
      congrArg (tensorMk a d) (HAdic.extend_scalarSeries (comul d) s)
    have hz : ∀ l : Fin 2, qCommIter (q d i) (a i j) (symClass d a l (freeF i)) (symClass d a l
        (freeF j))
        (1 - a i j).toNat = 0 := fun l ↦ by
      have e := map_serre d a ((tensorMk a d).toRingHom.comp (legSeries l).toRingHom)
        (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s))
        (fun m ↦ PowerSeries.C (freeF m)) (hoff i j hij)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        tensorMk_legSeries_C] at e
      exact e.symm.trans (tensorMk_rel d a (Rel.serre_F i j hij) l)
    have hK : ∀ m m', Commute (expClass d a 1 m (-freeH m)) (symClass d a (0 : Fin 2) m') :=
      fun m _ ↦ commute_expClass d a (commute_symClass d a h10 _ _)
    have hKK : Commute (expClass d a 1 i (-freeH i)) (expClass d a (1 : Fin 2) j (-freeH j)) := by
      simpa using commute_expClass_expClass d a (1 : Fin 2) 1 i j (-1) (-1)
    have hF : ∀ m m', expClass d a 1 m (-freeH m) * symClass d a 0 (freeF m) *
          symClass d a (1 : Fin 2) (freeF m')
        = ((q d m ^ a m m' : (PowerSeries k)ˣ) : PowerSeries k) •
          (symClass d a 1 (freeF m') * (expClass d a 1 m (-freeH m) * symClass d a 0 (freeF m))) :=
            fun m m' ↦ by
      rw [mul_assoc, (commute_symClass d a h01 (freeF m) (freeF m')).eq, ← mul_assoc,
          expClass'_mul_F,
        smul_mul_assoc, mul_assoc]
    change f (serre d a _ i j) = 0
    rw [map_serre d a f hf _ (hoff i j hij)]
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      HAdic.extend_apply_C, tensorMk_comul_F, ← (hK _ _).eq]
    rw [hn, qCommIter_add _ ha (by simpa [hdiag] using hF i i) (hF i j)
      (by rw [hF, q_zpow_symm hsym]), qCommIter_mul_of_commute _ _ hKK (hK i _) (hK i _) (hK j _),
      ← hn, hz, hz, mul_zero, zero_add]

/-- The comultiplication sends the closed ideal of relations into that of the square. -/
theorem extend_comul_mem {u : PowerSeries (Free I k)} (hu : u ∈ definingIdeal a d) :
    HAdic.extend (comul d) u ∈ relationIdeal d a 2 :=
  HAdic.map_mem_closedSpan (HAdic.extend (comul d)).toRingHom (HAdic.extend_X _)
    (fun _ hr ↦ extend_comul_rel hsym hdiag hoff hr) hu

omit hsym hdiag hoff in
/-- Placing the square in two legs of a higher power keeps the relations. -/
theorem mapAlgHom_placeLegs_mem {m : ℕ} (σ : Fin m ↪ Fin n)
    {u : PowerSeries (⨂[k] _ : Fin m, Free I k)} (hu : u ∈ relationIdeal d a m) :
    mapAlgHom (placeLegs σ) u ∈ relationIdeal d a n :=
  HAdic.map_mem_closedSpan (mapAlgHom (placeLegs σ)).toRingHom
    (by simp [mapAlgHom_apply, PowerSeries.map_X])
    (by
      rintro _ ⟨i, r, hr, rfl⟩
      exact HAdic.subset_closedSpan _ ⟨σ i, r, hr, (HAdic.mapAlgHom_placeLegs_legSeries σ i
          r).symm⟩)
    hu

omit hsym hdiag hoff in
/-- A comultiplication which respects the relations keeps them when applied to one leg of the
square. -/
theorem extend_oneLeg_comul_mem
    {Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hΔ : ∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2)
    {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hu : u ∈ relationIdeal d a 2) :
    HAdic.extend (comulFirst Δ) u ∈ relationIdeal d a 3 ∧
      HAdic.extend (comulSecond Δ) u ∈ relationIdeal d a 3 := by
  constructor
  · refine HAdic.map_mem_closedSpan (HAdic.extend (comulFirst Δ)).toRingHom (HAdic.extend_X _) ?_ hu
    rintro _ ⟨i, r, hr, rfl⟩
    show HAdic.extend (comulFirst Δ) (legSeries i r) ∈ relationIdeal d a 3
    rw [legSeries, HAdic.extend_map_right]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [comulFirst_comp_zero, HAdic.extend_map_left]
      exact mapAlgHom_placeLegs_mem _ (hΔ r hr)
    · rw [comulFirst_comp_one, legSeries, HAdic.extend_map_left,
        ← AlgHom.comp_id (constSeries k (Free I k)), HAdic.extend_constSeries_comp]
      exact HAdic.subset_closedSpan _ ⟨2, r, hr, by ext; simp [legSeries, mapAlgHom_apply]⟩
  · refine HAdic.map_mem_closedSpan (HAdic.extend (comulSecond Δ)).toRingHom
      (HAdic.extend_X _) ?_ hu
    rintro _ ⟨i, r, hr, rfl⟩
    show HAdic.extend (comulSecond Δ) (legSeries i r) ∈ relationIdeal d a 3
    rw [legSeries, HAdic.extend_map_right]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [comulSecond_comp_zero, legSeries, HAdic.extend_map_left,
        ← AlgHom.comp_id (constSeries k (Free I k)), HAdic.extend_constSeries_comp]
      exact HAdic.subset_closedSpan _ ⟨0, r, hr, by ext; simp [legSeries, mapAlgHom_apply]⟩
    · rw [comulSecond_comp_one, HAdic.extend_map_left]
      exact mapAlgHom_placeLegs_mem _ (hΔ r hr)

/-- The comultiplication in the first leg keeps the relations. -/
theorem extend_comulFirst_mem {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hu : u ∈ relationIdeal d a 2) :
    HAdic.extend (comulFirst (comul d)) u ∈ relationIdeal d a 3 :=
  (extend_oneLeg_comul_mem (fun _ hr ↦ extend_comul_rel hsym hdiag hoff hr) hu).1

/-- The comultiplication in the second leg keeps the relations. -/
theorem extend_comulSecond_mem {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hu : u ∈ relationIdeal d a 2) :
    HAdic.extend (comulSecond (comul d)) u ∈ relationIdeal d a 3 :=
  (extend_oneLeg_comul_mem (fun _ hr ↦ extend_comul_rel hsym hdiag hoff hr) hu).2

end Relations

section Neg

variable {d}

/-- Changing the sign of the scalings exchanges `K` and `K⁻¹`. -/
theorem kSeries_neg_scaling {A : Type*} [Ring A] [Algebra k A] (i : I) (h : A) :
    kSeries (k := k) (-d) i h = kSeries (k := k) d i (-h) := by
  simp [kSeries, half]

/-- Changing the sign of the scalings inverts the parameters. -/
theorem q_neg (i : I) : q (-d) i = (q d i)⁻¹ :=
  Units.ext (by simp [q, half, QuantumGroup.formalExp])

/-- `(K - K⁻¹) / (q - q⁻¹)` is even in the scalings. -/
theorem kRatio_neg_scaling {A : Type*} [Ring A] [Algebra k A] (i : I) (h : A) :
    kRatio (k := k) (-d) i h = kRatio (k := k) d i h := by
  refine qDiff_mul_left_cancel d i ?_
  have e : qDiff d i = -qDiff (-d) i := by simp [qDiff, q_neg]
  rw [qDiff_mul_kRatio]
  conv_lhs => rw [e, map_neg, neg_mul, qDiff_mul_kRatio, kSeries_neg_scaling, kSeries_neg_scaling,
      neg_neg, neg_sub]

variable {a}

/-- The Serre elements are even in the scalings. -/
theorem serre_neg {A : Type*} [Ring A] [Algebra k A] (x : I → PowerSeries A) (i j : I) :
    serre (-d) a x i j = serre d a x i j := by
  simp only [serre, q_neg, qBinom_inv]

/-- The relators are even in the scalings. -/
theorem rel_neg {r : PowerSeries (Free I k)} (h : Rel d a r) : Rel (-d) a r := by
  classical
  cases h with
  | H_H i j => exact .H_H i j
  | H_E i j => exact .H_E i j
  | H_F i j => exact .H_F i j
  | E_F i j => rw [← kRatio_neg_scaling]; exact .E_F i j
  | serre_E i j h => rw [← serre_neg]; exact .serre_E i j h
  | serre_F i j h => rw [← serre_neg]; exact .serre_F i j h

/-- The relators of `-d` are those of `d`. -/
theorem rel_neg_iff {r : PowerSeries (Free I k)} : Rel (-d) a r ↔ Rel d a r :=
  ⟨fun h ↦ by simpa using rel_neg h, rel_neg⟩

/-- The ideals of relations are even in the scalings. -/
theorem relationIdeal_neg (n : ℕ) : relationIdeal (-d) a n = relationIdeal d a n := by
  simp only [relationIdeal, rel_neg_iff]

variable (d) in
/-- The comultiplication with the Cartan factors on the inverse side is that of `-d`. -/
theorem drinfeldJimboComul_eq_comul_neg :
    drinfeldJimboComul (k := k) d = comul (I := I) (-d) := by
  refine FreeAlgebra.hom_ext (funext fun x ↦ ?_)
  rcases x with i | i | i <;> simp [drinfeldJimboComul, comul, kSeries_neg_scaling]

end Neg

section DrinfeldJimbo

variable {I : Type*} (D : CartanDatum I)

/-- The scalings `2 d_i` symmetrise the Cartan matrix, and so do their negatives. -/
theorem doubledScaling_neg_symm (i j : I) :
    ((-D.doubledScaling k) i : k) * (D.a i j : k) = ((-D.doubledScaling k) j : k) * (D.a j i : k)
    := by
  have h := congrArg (fun n : ℤ ↦ algebraMap ℚ k (2 * (n : ℚ))) (D.symmetrizable i j)
  simp only [CartanDatum.doubledScaling, Pi.neg_apply, Units.val_neg, Units.coe_map,
    Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← map_intCast (algebraMap ℚ k), ← map_intCast (algebraMap ℚ k), neg_mul, neg_mul,
    ← map_mul, ← map_mul]
  rw [show (2 * (D.d i : ℚ)) * (D.a i j : ℚ) = 2 * (((D.d i : ℤ) * D.a i j : ℤ) : ℚ) by
    push_cast; ring, show (2 * (D.d j : ℚ)) * (D.a j i : ℚ) =
    2 * (((D.d j : ℤ) * D.a j i : ℤ) : ℚ) by push_cast; ring]
  exact congrArg Neg.neg h

/-- For a Cartan datum the comultiplication at `K_i = exp (ℏ d_i H_i)` respects the relations. -/
theorem drinfeldJimboComul_rel {r : PowerSeries (Free I k)}
    (hr : Rel (D.doubledScaling k) D.a r) :
    HAdic.extend (drinfeldJimboComul (D.doubledScaling k)) r ∈
      relationIdeal (D.doubledScaling k) D.a 2 := by
  rw [drinfeldJimboComul_eq_comul_neg, ← relationIdeal_neg]
  exact extend_comul_rel (doubledScaling_neg_symm D) D.a_self
    (fun _ _ h ↦ D.a_nonpos h) (rel_neg hr)

end DrinfeldJimbo

end FormalQuantumGroup

end Canon

end
