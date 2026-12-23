/-
The monomials in the divided powers of the root vectors at a value of the parameter.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.SmallQuasiR
import Canon.Lemmas.QuantumGroup.DCK.RootMonomials
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos

/-!
# The monomials in the divided powers of the root vectors

In Lusztig's form at a unit `ζ` of a field, the decreasing monomials in the divided powers of the
root vectors of a longest word span the same spaces as the products of the divided powers of the
generators, in each degree.

## Main results

* `QuantumGroup.RestrictedUq.span_dividedE`, `QuantumGroup.RestrictedUq.span_dividedF`.
* `QuantumGroup.RestrictedUq.map_dividedE_eq_zero`,
  `QuantumGroup.RestrictedUq.map_dividedF_eq_zero`: maps which kill the divided powers with
  exponents that are not divisible by `l` do so for the monomials.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I}

namespace Uq

open LusztigAlgebraB LusztigFree

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

private theorem map_ratFuncBar_vParameter :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) vParameter = genericParameter ℚ := by
  ext
  rw [Units.coe_map, MonoidHom.coe_coe, vParameter, Units.val_inv_eq_inv_val, map_inv₀,
    Units.val_mk0, ratFuncBar_X, inv_inv]

/-- **The monomials span** the integral form of the positive part. -/
theorem mem_span_integralE {x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n => (integralE hC hw n).1) := by
  set S := Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n => (integralE hC hw n).1)
  let φ := fieldChange ratFuncBar vParameter (genericParameter ℚ) (RootDatum.rootLattice C)
    map_ratFuncBar_vParameter
  have h1 (p : LusztigAlgebraB C) (hp : p ∈ pbwMonomials C w) : φ (toUq hC (star C p)) ∈ S := by
    obtain ⟨n, hn⟩ := (mem_pbwMonomials_iff_toUq_star hC w p).1 hp
    refine Submodule.subset_span ⟨n, ?_⟩
    rw [hn]
    change pbwDividedE _ _ _ _ _ _ _ _ = φ (pbwDividedE _ _ _ _ _ _ _ _)
    unfold pbwDividedE
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    congr 3
    funext r
    rw [Function.comp_apply, fieldChange_dividedPower,
      fieldChange_rootVectorE _ inv_mk0_X_pow_ne_one, map_pow, map_ratFuncBar_vParameter]
  have h2 (y : LusztigAlgebraB C) (hy : y ∈ integralForm C) : φ (toUq hC (star C y)) ∈ S := by
    rw [← Subalgebra.mem_toSubmodule, ← span_laurent_pbwMonomials hC hw] at hy
    induction hy using Submodule.span_induction with
    | mem p hp => exact h1 p hp
    | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      have h3 : φ (toUq hC (star C ((c : RatFunc ℚ) • a))) =
          ratFuncBar (c : RatFunc ℚ) • φ (toUq hC (star C a)) := by
        rw [map_smul, map_smul, fieldChange_smul]
      exact h3 ▸ Submodule.smul_mem S ⟨_, ratFuncBar_mem_laurentSubalgebra c.2⟩ ha
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ integralForm C, φ (toUq hC y) = x := by
    unfold lusztigFormPos lusztigFormPosOver at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, n, rfl⟩ := hx
      refine ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩, ?_⟩
      rw [toUq_dividedPower, toUq_theta, fieldChange_dividedPower, fieldChange_E, map_pow]
      have h3 : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) =
          (genericParameter ℚ)⁻¹ := by
        ext
        rw [Units.coe_map, MonoidHom.coe_coe, Units.val_inv_eq_inv_val, Units.val_mk0, ratFuncBar_X]
      rw [h3, inv_pow, dividedPower_inv]
    | algebraMap a =>
      refine ⟨algebraMap (laurentSubalgebra ℤ ℚ) _ ⟨_, ratFuncBar_mem_laurentSubalgebra a.2⟩,
        Subalgebra.algebraMap_mem _ _, ?_⟩
      change φ (toUq hC (algebraMap (RatFunc ℚ) _ (ratFuncBar (a : RatFunc ℚ)))) =
        algebraMap (RatFunc ℚ) _ (a : RatFunc ℚ)
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        fieldChange_smul, map_one, ratFuncBar_ratFuncBar]
    | add a b _ _ ha hb =>
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨_, add_mem ha hb, by rw [map_add, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨_, mul_mem ha hb, by rw [map_mul, map_mul]⟩
  have h3 := star_mem_dividedPowerSubalgebra C (laurentSubalgebra ℤ ℚ) hy
  have h4 := h2 _ h3
  rwa [star_star] at h4

/-- The monomials of degree `γ` span the elements of degree `γ` of the integral form. -/
theorem mem_span_integralE_of_mem_gradedPart {γ : I →₀ ℤ}
    {x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (hγ : x ∈ gradedPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) γ) :
    x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      ((fun n => (integralE hC hw n).1) '' {n | C.wordWeight w n = γ}) := by
  suffices h : degreeProj (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) γ x ∈
      Submodule.span (laurentSubalgebra ℤ ℚ)
        ((fun n => (integralE hC hw n).1) '' {n | C.wordWeight w n = γ}) by
    rwa [degreeProj_of_mem _ _ _ hγ, if_pos rfl] at h
  have h := mem_span_integralE hC hw hx
  clear hγ hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    have h1 : (integralE hC hw n).1 ∈ gradedPart (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C) (C.wordWeight w n) :=
      pbwDividedE_mem_gradedPart_of_isFiniteType hC genericParameter_pow_ne_one w n
    rw [degreeProj_of_mem _ _ _ h1]
    split_ifs with h2
    · exact Submodule.subset_span ⟨n, h2, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    have h1 := map_smul (degreeProj (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) γ)
      (c : RatFunc ℚ) a
    exact h1 ▸ Submodule.smul_mem _ c ha

end Uq

namespace RestrictedUq

variable {k : Type*} [Field k] {ζ : kˣ} (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

omit [Fintype I] [DecidableEq I] in
private theorem dividedPower_mem_gradedPart (i : I) (n : ℕ) :
    dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n ∈
      Uq.gradedPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i (n : ℤ)) := by
  have h := SetLike.pow_mem_graded n
    (Uq.E_mem_gradedPart (k := RatFunc ℚ) (q := genericParameter ℚ)
      (R := RootDatum.rootLattice C) i)
  rw [LatticeDatum.rootLattice_root, Finsupp.smul_single, nsmul_one] at h
  exact Submodule.smul_mem _ _ h

section Reading

variable {A : Type*} [Ring A] [Algebra k A]

omit [Fintype I] [DecidableEq I] in
private theorem mul_mem_span {g : I → ℕ → A} (i : I) (n : ℕ) {γ : I →₀ ℤ} {x : A}
    (hx : x ∈ Submodule.span k {u | ∃ l : List (I × ℕ),
      (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum = γ ∧
        (l.map fun p => g p.1 p.2).prod = u}) :
    g i n * x ∈ Submodule.span k {u | ∃ l : List (I × ℕ),
      (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum = Finsupp.single i (1 * (n : ℤ)) + γ ∧
        (l.map fun p => g p.1 p.2).prod = u} := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    exact Submodule.subset_span ⟨(i, n) :: l, by simp, by simp⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

variable (Ψ : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) →+* A)
  (hsmul : ∀ (a : laurentSubalgebra ℤ ℚ) z, Ψ (a • z) = specializationHom k ζ a • Ψ z)
  {g : I → ℕ → A} (hg : ∀ i n, Ψ ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n,
      Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ = g i n)
include hsmul hg

omit [Fintype I] in
/-- The monomials go to combinations of products of the images of the divided powers. -/
private theorem map_mem_span {γ : I →₀ ℤ} (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (hz : z.1 ∈ Uq.gradedPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) γ) :
    Ψ z ∈ Submodule.span k {u | ∃ l : List (I × ℕ),
      (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum = γ ∧
        (l.map fun p => g p.1 p.2).prod = u} := by
  refine (Uq.induction_of_mem_adjoin_gradedPart
    (fun i n => dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) 1
    (fun i n => ?_)
    (fun γ x => x ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
      ∀ hx : x ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
        Ψ ⟨x, hx⟩ ∈ Submodule.span k {u | ∃ l : List (I × ℕ),
          (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum = γ ∧
            (l.map fun p => g p.1 p.2).prod = u})
    (fun γ => ⟨zero_mem _, fun _ => ?_⟩) ⟨one_mem _, fun _ => ?_⟩
    (fun γ a b ha hb => ⟨add_mem ha.1 hb.1, fun _ => ?_⟩)
    (fun γ c a ha => ⟨Subalgebra.smul_mem _ ha.1 c, fun _ => ?_⟩)
    (fun γ i n x hx => ⟨mul_mem (Algebra.subset_adjoin ⟨i, n, rfl⟩) hx.1, fun _ => ?_⟩)
    z.2 hz).2 z.2
  · exact (one_mul (n : ℤ)).symm ▸ dividedPower_mem_gradedPart i n
  · exact (map_zero Ψ).symm ▸ zero_mem _
  · exact (map_one Ψ).symm ▸ Submodule.subset_span ⟨[], rfl, rfl⟩
  · exact (map_add Ψ ⟨a, ha.1⟩ ⟨b, hb.1⟩).symm ▸ add_mem (ha.2 _) (hb.2 _)
  · exact (hsmul c ⟨a, ha.1⟩).symm ▸ Submodule.smul_mem _ _ (ha.2 _)
  · exact ((map_mul Ψ ⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ ⟨x, hx.1⟩).trans
      (congrArg (· * _) (hg i n))).symm ▸ mul_mem_span i n (hx.2 hx.1)

/-- The images of the monomials span the same space as the products of the images of the divided
powers, in each degree. -/
private theorem span_map_integralE (ν : I →₀ ℕ) :
    Submodule.span k ((fun n => Ψ (Uq.integralE hC hw n)) ''
        {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List (I × ℕ), (l.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        (l.map fun p => g p.1 p.2).prod = u} := by
  have h0 (l : List (I × ℕ)) : (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum =
      (l.map fun p => Finsupp.single p.1 p.2).sum.mapRange (↑) Nat.cast_zero := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
        Finsupp.mapRange_add fun _ _ => Nat.cast_add _ _, Finsupp.mapRange_single]
  have h1 : {u : A | ∃ l : List (I × ℕ), (l.map fun p => Finsupp.single p.1 (p.2 : ℤ)).sum =
      ν.mapRange (↑) Nat.cast_zero ∧ (l.map fun p => g p.1 p.2).prod = u} =
      {u | ∃ l : List (I × ℕ), (l.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        (l.map fun p => g p.1 p.2).prod = u} := by
    simp only [h0, (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective).eq_iff]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨n, hn, rfl⟩
    exact h1 ▸ map_mem_span Ψ hsmul hg _ (hn ▸
      Uq.pbwDividedE_mem_gradedPart_of_isFiniteType hC Uq.genericParameter_pow_ne_one w n)
  · rintro _ ⟨l, rfl, rfl⟩
    let e (p : I × ℕ) : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) :=
      ⟨dividedPowerB (genericParameter ℚ ^ C.d p.1)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) p.1) p.2,
          Algebra.subset_adjoin ⟨p.1, p.2, rfl⟩⟩
    have h2 : (l.map fun p => g p.1 p.2).prod = Ψ (l.map e).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun p _ => (hg p.1 p.2).symm)
    have h3 : (l.map e).prod.1 ∈ Uq.gradedPart (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)
          ((l.map fun p => Finsupp.single p.1 p.2).sum.mapRange (↑) Nat.cast_zero) := by
      rw [← h0, SubmonoidClass.coe_list_prod, List.map_map]
      exact SetLike.list_prod_map_mem_graded l _ _ fun p _ => dividedPower_mem_gradedPart p.1 p.2
    have h4 : ∀ (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
        y ∈ Submodule.span (laurentSubalgebra ℤ ℚ) ((fun n => (Uq.integralE hC hw n).1) ''
          {n | C.wordWeight w n =
            (l.map fun p => Finsupp.single p.1 p.2).sum.mapRange (↑) Nat.cast_zero}) →
        ∃ hy : y ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C),
          Ψ ⟨y, hy⟩ ∈ Submodule.span k ((fun n => Ψ (Uq.integralE hC hw n)) ''
            {n | C.wordWeight w n =
              (l.map fun p => Finsupp.single p.1 p.2).sum.mapRange (↑) Nat.cast_zero}) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, hn, rfl⟩ := hy
        exact ⟨(Uq.integralE hC hw n).2, Submodule.subset_span ⟨n, hn, rfl⟩⟩
      | zero => exact ⟨zero_mem _, (map_zero Ψ).symm ▸ zero_mem _⟩
      | add a b _ _ ha hb =>
        exact ⟨add_mem ha.1 hb.1, (map_add Ψ ⟨a, ha.1⟩ ⟨b, hb.1⟩).symm ▸ add_mem ha.2 hb.2⟩
      | smul c a _ ha =>
        exact ⟨Subalgebra.smul_mem _ ha.1 c,
          (hsmul c ⟨a, ha.1⟩).symm ▸ Submodule.smul_mem _ _ ha.2⟩
    exact h2 ▸ (h4 _ (Uq.mem_span_integralE_of_mem_gradedPart hC hw (l.map e).prod.2 h3)).2

end Reading

variable (C k ζ) in
/-- The integral form of the positive part goes to Lusztig's form at `ζ`. -/
private def readE : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) →+*
    RestrictedUq (RootDatum.rootLattice C) k ζ :=
  (ofLusztigForm _ k ζ).comp (Subalgebra.inclusion (S := Uq.lusztigFormPos ℤ ℚ
    (RootDatum.rootLattice C)) (T := Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
      (Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx))).toRingHom

variable (C k ζ) in
/-- The same map after the Chevalley involution. -/
private def readF : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) →+*
    RestrictedUq (RootDatum.rootLattice C) k ζ :=
  (ofLusztigForm _ k ζ).comp ((((Uq.chevalleyHom (RatFunc ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C)).restrictScalars (laurentSubalgebra ℤ ℚ)).comp
      (Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)).val).codRestrict
        (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) fun x =>
          Uq.chevalleyHom_mem_lusztigForm (laurentSubalgebra ℤ ℚ)
            (Algebra.adjoin_mono (fun _ hx => Or.inl (Or.inl hx)) x.2)).toRingHom

omit [Fintype I] [DecidableEq I] in
private theorem readE_smul (a : laurentSubalgebra ℤ ℚ)
    (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    readE C k ζ (a • z) = specializationHom k ζ a • readE C k ζ z :=
  ofLusztigForm_smul (RootDatum.rootLattice C) k ζ a ⟨z.1, _⟩

omit [Fintype I] [DecidableEq I] in
private theorem readF_smul (a : laurentSubalgebra ℤ ℚ)
    (z : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    readF C k ζ (a • z) = specializationHom k ζ a • readF C k ζ z := by
  change ofLusztigForm _ k ζ (AlgHom.codRestrict _ _ _ (a • z)) = _
  rw [map_smul, ofLusztigForm_smul]
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem readF_dividedPower (i : I) (n : ℕ) :
    readF C k ζ ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n,
        Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ = F _ k ζ i n :=
  congrArg (ofLusztigForm _ k ζ) (Subtype.ext
    ((map_dividedPower (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)
        (Uq.chevalleyHom _ _ _) n).trans (by rw [Uq.chevalleyHom_E])))

/-- **The monomials in the divided powers of the root vectors** span the same space as the products
of the divided powers of the generators, in each degree. -/
theorem span_dividedE (ν : I →₀ ℕ) :
    Submodule.span k (dividedE hC hw ζ '' {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List (I × ℕ), (l.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        (l.map fun p => RestrictedUq.E _ k ζ p.1 p.2).prod = u} :=
  span_map_integralE hC hw (readE C k ζ) readE_smul (fun _ _ => rfl) ν

/-- The same for the negative part. -/
theorem span_dividedF (ν : I →₀ ℕ) :
    Submodule.span k (dividedF hC hw ζ '' {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) =
      Submodule.span k {u | ∃ l : List (I × ℕ), (l.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        (l.map fun p => RestrictedUq.F _ k ζ p.1 p.2).prod = u} :=
  span_map_integralE hC hw (readF C k ζ) readF_smul readF_dividedPower ν

variable {A : Type*} [Ring A] [Algebra k A] {l : ℕ}
  (ψ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] A) {n : Fin w.length → ℕ}
  {r : Fin w.length}

/-- Maps which kill the divided powers of the generators with exponents that are not divisible by
`l` do so for the monomials. -/
theorem map_dividedE_eq_zero (hψ : ∀ i a, ¬ l ∣ a → ψ (RestrictedUq.E _ k ζ i a) = 0)
    (hr : ¬ l ∣ n r) : ψ (dividedE hC hw ζ n) = 0 :=
  ChainFactorization.eq_zero_of_pbwDividedE (ζ := ζ) (ψ.toRingHom.comp (readE C k ζ))
    (fun a z => (congrArg ψ (readE_smul a z)).trans (map_smul ψ _ _)) hψ hC hw n hr
      (Uq.integralE hC hw n) rfl

/-- The same for the negative part. -/
theorem map_dividedF_eq_zero (hψ : ∀ i a, ¬ l ∣ a → ψ (RestrictedUq.F _ k ζ i a) = 0)
    (hr : ¬ l ∣ n r) : ψ (dividedF hC hw ζ n) = 0 :=
  ChainFactorization.eq_zero_of_pbwDividedE (ζ := ζ) (ψ.toRingHom.comp (readF C k ζ))
    (fun a z => (congrArg ψ (readF_smul a z)).trans (map_smul ψ _ _))
    (fun i a ha => (congrArg ψ (readF_dividedPower i a)).trans (hψ i a ha)) hC hw n hr
      (Uq.integralE hC hw n) rfl

end RestrictedUq

end QuantumGroup

end
