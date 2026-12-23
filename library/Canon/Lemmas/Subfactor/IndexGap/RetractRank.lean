import Canon.Lemmas.Subfactor.EvenRank

/-!
# The rank of a retract of the bimodule `M`

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N`, right linear over `N`,
and a finite family `b`, `bs` with `x = ∑ j, b j * E (bs j * x)`, and let `tr` be a trace of `M`
preserved by `E`. A retract `X` of the `N`-`N`-bimodule `M`, with maps `i : X → M` and
`q : M → X`, has the right dual basis `q (b j)`, `x ↦ E (bs j * i x)` over `N`, so its right
rank is `∑ j, tr (bs j * i (q (b j)))`.

When the idempotent `q ≫ i` of the bimodule `M` is the left multiplication by an element `p`,
the rank is `r * tr p` for `∑ j, b j * bs j = r`; when it is the right multiplication by `p`,
the rank is `tr (∑ j, b j * p * bs j)`. For `x` commuting with `N` the element
`∑ j, b j * x * bs j` commutes with `M`.

## Main results

* `Subfactor.HasRightRank.of_retract_inclusionBimodule`: the rank of a retract of `M`.
* `Subfactor.HasRightRank.of_retract_mulLeft`, `Subfactor.HasRightRank.of_retract_mulRight`:
  the ranks of the retracts cut out by left and by right multiplication.
* `Subfactor.sum_mul_mul_comm_of_commute`: `∑ j, b j * x * bs j` is central.
-/

open CategoryTheory TensorProduct MulOpposite

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)

include hEN hb in
/-- For `x` commuting with `N`, the element `∑ j, b j * x * bs j` commutes with `M`. -/
theorem sum_mul_mul_comm_of_commute (hb' : ∀ x, ∑ j, E (x * b j) * bs j = x) {x : M}
    (hx : ∀ n ∈ N, n * x = x * n) (m : M) :
    m * ∑ j, b j * x * bs j = (∑ j, b j * x * bs j) * m := by
  have h1 : ∀ j, m * (b j * x * bs j) = ∑ k, b k * x * (E (bs k * m * b j) * bs j) := by
    intro j
    have h2 : m * b j = ∑ k, b k * E (bs k * m * b j) := by
      conv_lhs => rw [← hb (m * b j)]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
    rw [← mul_assoc, ← mul_assoc, h2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc (b k), hx _ (hEN _)]
    simp only [mul_assoc]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, hb' (bs k * m)]
  simp only [mul_assoc]

variable (tr : M →ₗ[ℂ] ℂ) (htrE : ∀ x, tr (E x) = tr x)

include hEN hEr hb htrE in
/-- **The right rank over `N` of a retract of the bimodule `M`**: for morphisms `i : X ⟶ M` and
`q : M ⟶ X` of bimodules over `N` with `i ≫ q = 𝟙 X`, the elements `q (b j)` and the maps
`x ↦ E (bs j * i x)` form a right dual basis of `X`, of trace `∑ j, tr (bs j * i (q (b j)))`. -/
theorem HasRightRank.of_retract_inclusionBimodule {X : BimodCatB ℂ ↥N}
    (i : X ⟶ inclusionBimodule N) (q : inclusionBimodule N ⟶ X) (hiq : i ≫ q = 𝟙 X) :
    HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat
      (∑ j, tr (bs j * (inclusionBimodule.equiv N).symm
        ((@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
          ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
            (inclusionBimodule.equiv N (b j)))))) := by
  let I : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (inclusionBimodule N).toModuleCat :=
    @ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i
  let Q : (inclusionBimodule N).toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat :=
    @ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q
  have hQI : ∀ x, Q (I x) = x := fun x =>
    congrArg (fun f : X ⟶ X => (@ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f) x) hiq
  let φ : ι → X.toModuleCat →+ ↥N := fun j =>
    AddMonoidHom.mk'
      (fun x => (⟨E (bs j * (inclusionBimodule.equiv N).symm (I x)), hEN _⟩ : ↥N))
      (fun x y => Subtype.ext (by
        show E (bs j * (inclusionBimodule.equiv N).symm (I (x + y))) =
          E (bs j * (inclusionBimodule.equiv N).symm (I x)) +
            E (bs j * (inclusionBimodule.equiv N).symm (I y))
        rw [map_add, map_add, mul_add, map_add]))
  have hφ : ∀ j x, ((φ j x : ↥N) : M) = E (bs j * (inclusionBimodule.equiv N).symm (I x)) :=
    fun _ _ => rfl
  have key : IsRightDualBasis (A := ↥N) N le_rfl
      (fun j => Q (inclusionBimodule.equiv N (b j))) φ := by
    refine ⟨fun j a x => Subtype.ext ?_, fun x => ?_⟩
    · rw [hφ, Subalgebra.coe_mul, hφ, map_smul]
      show E (bs j * (inclusionBimodule.equiv N).symm
        (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • I x)) = _
      rw [inclusionBimodule.equiv_symm_smul, OneMemClass.coe_one, one_mul, unop_op, ← mul_assoc,
        hEr _ a.2]
    · have h1 : ∀ j, (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) (φ j x)) :
          ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • Q (inclusionBimodule.equiv N (b j))) =
          Q (inclusionBimodule.equiv N
            (b j * E (bs j * (inclusionBimodule.equiv N).symm (I x)))) := fun j => by
        rw [← map_smul]
        show Q (((1 : ↥N) ⊗ₜ[ℂ] op (φ j x) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) •
          inclusionBimodule.equiv N (b j)) = _
        rw [inclusionBimodule.smul_equiv, OneMemClass.coe_one, one_mul, unop_op, hφ]
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, ← map_sum, hb,
        AddEquiv.apply_symm_apply, hQI]
  have h := key.hasRightRank (TensorPowerSucc.traceRestrict N tr)
  have e : ∑ j, TensorPowerSucc.traceRestrict N tr (φ j (Q (inclusionBimodule.equiv N (b j)))) =
      ∑ j, tr (bs j * (inclusionBimodule.equiv N).symm
        (I (Q (inclusionBimodule.equiv N (b j))))) :=
    Finset.sum_congr rfl fun j _ => by
      rw [TensorPowerSucc.traceRestrict_apply, hφ, htrE]
  rwa [e] at h

variable (htr : ∀ x y, tr (x * y) = tr (y * x))

include hEN hEr hb htrE htr in
/-- **The rank of the retract cut out by a left multiplication**: if the idempotent `q ≫ i` of
the bimodule `M` is `m ↦ p * m` and `∑ j, b j * bs j = r`, the right rank of `X` over `N` is
`r * tr p`. -/
theorem HasRightRank.of_retract_mulLeft {X : BimodCatB ℂ ↥N} (i : X ⟶ inclusionBimodule N)
    (q : inclusionBimodule N ⟶ X) (hiq : i ≫ q = 𝟙 X) {p : M}
    (hp : ∀ m, (@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
      ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
        (inclusionBimodule.equiv N m)) = inclusionBimodule.equiv N (p * m))
    {r : ℂ} (hbr : ∑ j, b j * bs j = r • (1 : M)) :
    HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat
      (r * tr p) := by
  have h := HasRightRank.of_retract_inclusionBimodule hEN hEr b bs hb tr htrE i q hiq
  have e : ∑ j, tr (bs j * (inclusionBimodule.equiv N).symm
      ((@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
        ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
          (inclusionBimodule.equiv N (b j))))) = r * tr p := by
    have h1 : ∀ j, tr (bs j * (inclusionBimodule.equiv N).symm
        ((@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
          ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
            (inclusionBimodule.equiv N (b j))))) = tr (p * (b j * bs j)) := fun j => by
      rw [hp, AddEquiv.symm_apply_apply, htr, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, ← Finset.mul_sum, hbr, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul]
  rwa [e] at h

include hEN hEr hb htrE htr in
/-- **The rank of the retract cut out by a right multiplication**: if the idempotent `q ≫ i`
of the bimodule `M` is `m ↦ m * p`, the right rank of `X` over `N` is
`tr (∑ j, b j * p * bs j)`. -/
theorem HasRightRank.of_retract_mulRight {X : BimodCatB ℂ ↥N} (i : X ⟶ inclusionBimodule N)
    (q : inclusionBimodule N ⟶ X) (hiq : i ≫ q = 𝟙 X) {p : M}
    (hp : ∀ m, (@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
      ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
        (inclusionBimodule.equiv N m)) = inclusionBimodule.equiv N (m * p)) :
    HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat
      (tr (∑ j, b j * p * bs j)) := by
  have h := HasRightRank.of_retract_inclusionBimodule hEN hEr b bs hb tr htrE i q hiq
  have e : ∑ j, tr (bs j * (inclusionBimodule.equiv N).symm
      ((@ModuleCat.Hom.hom _ _ X.toModuleCat (inclusionBimodule N).toModuleCat i)
        ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat X.toModuleCat q)
          (inclusionBimodule.equiv N (b j))))) = tr (∑ j, b j * p * bs j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp, AddEquiv.symm_apply_apply, htr]
  rwa [e] at h

/-! ### The retracts cut out by an idempotent commuting with `N` -/

/-- Left multiplication by an element `p` that commutes with `N`, as an endomorphism of the
bimodule `M` over `N`. -/
noncomputable def inclusionBimodule.mulLeft (N : Subalgebra ℂ M) (p : M)
    (hpN : ∀ n ∈ N, n * p = p * n) : inclusionBimodule N ⟶ inclusionBimodule N :=
  bimodTensor.homOfPure (A := ↥N) (B := ↥N) (X := (inclusionBimodule N).toModuleCat)
    (Z := (inclusionBimodule N).toModuleCat)
    (AddMonoidHom.mk'
      (fun x => inclusionBimodule.equiv N (p * (inclusionBimodule.equiv N).symm x))
      (fun x y => by rw [map_add, mul_add, map_add]))
    (fun a c x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [inclusionBimodule.equiv_symm_smul, inclusionBimodule.smul_equiv]
      refine congrArg _ ?_
      rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← hpN _ a.2, _root_.mul_assoc (a : M) p])

/-- Left multiplication by `p`, as an endomorphism of the bimodule `M` over `N`, carries the
element of the bimodule given by `m` to the one given by `p * m`. -/
theorem inclusionBimodule.mulLeft_apply (N : Subalgebra ℂ M) (p : M)
    (hpN : ∀ n ∈ N, n * p = p * n) (m : M) :
    (@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat (inclusionBimodule N).toModuleCat
      (inclusionBimodule.mulLeft N p hpN)) (inclusionBimodule.equiv N m) =
      inclusionBimodule.equiv N (p * m) := by
  show inclusionBimodule.equiv N
    (p * (inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N m)) = _
  rw [AddEquiv.symm_apply_apply]

/-- Right multiplication by an element `p` that commutes with `N`, as an endomorphism of the
bimodule `M` over `N`. -/
noncomputable def inclusionBimodule.mulRight (N : Subalgebra ℂ M) (p : M)
    (hpN : ∀ n ∈ N, n * p = p * n) : inclusionBimodule N ⟶ inclusionBimodule N :=
  bimodTensor.homOfPure (A := ↥N) (B := ↥N) (X := (inclusionBimodule N).toModuleCat)
    (Z := (inclusionBimodule N).toModuleCat)
    (AddMonoidHom.mk'
      (fun x => inclusionBimodule.equiv N ((inclusionBimodule.equiv N).symm x * p))
      (fun x y => by rw [map_add, add_mul, map_add]))
    (fun a c x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [inclusionBimodule.equiv_symm_smul, inclusionBimodule.smul_equiv]
      refine congrArg _ ?_
      rw [_root_.mul_assoc, _root_.mul_assoc, _root_.mul_assoc, hpN _ c.unop.2,
        ← _root_.mul_assoc _ p])

/-- Right multiplication by `p`, as an endomorphism of the bimodule `M` over `N`, carries the
element of the bimodule given by `m` to the one given by `m * p`. -/
theorem inclusionBimodule.mulRight_apply (N : Subalgebra ℂ M) (p : M)
    (hpN : ∀ n ∈ N, n * p = p * n) (m : M) :
    (@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat (inclusionBimodule N).toModuleCat
      (inclusionBimodule.mulRight N p hpN)) (inclusionBimodule.equiv N m) =
      inclusionBimodule.equiv N (m * p) := by
  show inclusionBimodule.equiv N
    ((inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N m) * p) = _
  rw [AddEquiv.symm_apply_apply]

include hEN hEr hb htrE htr in
/-- **The sub-bimodule `p M` and its rank**: for an idempotent `p` of `M` commuting with `N`,
left multiplication by `p` on the bimodule `M` splits through a bimodule `X` whose right rank
over `N` is `r * tr p`, where `∑ j, b j * bs j = r`. -/
theorem exists_retract_mulLeft_hasRightRank {p : M} (hpp : p * p = p)
    (hpN : ∀ n ∈ N, n * p = p * n) {r : ℂ} (hbr : ∑ j, b j * bs j = r • (1 : M)) :
    ∃ (X : BimodCatB ℂ ↥N) (i : X ⟶ inclusionBimodule N) (q : inclusionBimodule N ⟶ X),
      i ≫ q = 𝟙 X ∧ q ≫ i = inclusionBimodule.mulLeft N p hpN ∧
      HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat
        (r * tr p) := by
  have hidem : inclusionBimodule.mulLeft N p hpN ≫ inclusionBimodule.mulLeft N p hpN =
      inclusionBimodule.mulLeft N p hpN := by
    refine @ModuleCat.hom_ext _ _ (inclusionBimodule N).toModuleCat
      (inclusionBimodule N).toModuleCat _ _ (LinearMap.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
    show (@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat
        (inclusionBimodule N).toModuleCat (inclusionBimodule.mulLeft N p hpN))
      ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat
        (inclusionBimodule N).toModuleCat (inclusionBimodule.mulLeft N p hpN))
        (inclusionBimodule.equiv N m)) = _
    rw [inclusionBimodule.mulLeft_apply, inclusionBimodule.mulLeft_apply, ← mul_assoc, hpp]
  obtain ⟨X, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split _ _ hidem
  refine ⟨X, i, q, hiq, hqi, ?_⟩
  refine HasRightRank.of_retract_mulLeft hEN hEr b bs hb tr htrE htr i q hiq (fun m => ?_) hbr
  rw [← inclusionBimodule.mulLeft_apply N p hpN m, ← hqi]
  rfl

include hEN hEr hb htrE htr in
/-- **The sub-bimodule `M p` and its rank**: for an idempotent `p` of `M` commuting with `N`,
right multiplication by `p` on the bimodule `M` splits through a bimodule `X` whose right rank
over `N` is `tr (∑ j, b j * p * bs j)`. -/
theorem exists_retract_mulRight_hasRightRank {p : M} (hpp : p * p = p)
    (hpN : ∀ n ∈ N, n * p = p * n) :
    ∃ (X : BimodCatB ℂ ↥N) (i : X ⟶ inclusionBimodule N) (q : inclusionBimodule N ⟶ X),
      i ≫ q = 𝟙 X ∧ q ≫ i = inclusionBimodule.mulRight N p hpN ∧
      HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) X.toModuleCat
        (tr (∑ j, b j * p * bs j)) := by
  have hidem : inclusionBimodule.mulRight N p hpN ≫ inclusionBimodule.mulRight N p hpN =
      inclusionBimodule.mulRight N p hpN := by
    refine @ModuleCat.hom_ext _ _ (inclusionBimodule N).toModuleCat
      (inclusionBimodule N).toModuleCat _ _ (LinearMap.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
    show (@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat
        (inclusionBimodule N).toModuleCat (inclusionBimodule.mulRight N p hpN))
      ((@ModuleCat.Hom.hom _ _ (inclusionBimodule N).toModuleCat
        (inclusionBimodule N).toModuleCat (inclusionBimodule.mulRight N p hpN))
        (inclusionBimodule.equiv N m)) = _
    rw [inclusionBimodule.mulRight_apply, inclusionBimodule.mulRight_apply, mul_assoc, hpp]
  obtain ⟨X, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split _ _ hidem
  refine ⟨X, i, q, hiq, hqi, ?_⟩
  refine HasRightRank.of_retract_mulRight hEN hEr b bs hb tr htrE htr i q hiq (fun m => ?_)
  rw [← inclusionBimodule.mulRight_apply N p hpN m, ← hqi]
  rfl

end Subfactor
