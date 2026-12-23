import Canon.Lemmas.Lie.PresentationLift
import Canon.Lemmas.Virasoro.OuterTensor

/-!
# An irreducible module of the Virasoro algebra without highest weight vectors

The functions `z ^ (k + 1 / 2)`, `k ∈ ℤ`, span a module of the Virasoro algebra on which `L_n`
acts as the vector field `-z ^ (n + 1) d/dz` and the central element by zero.  It is irreducible,
but no vector of it is a highest weight vector: already `L_1` is injective.

## Main definitions and results

* `VirasoroAlgebra.HalfLaurent`: the module, with basis `HalfLaurent.e k`.
* `VirasoroAlgebra.HalfLaurent.lie_L_e`: `L_n e_k = -(k + 1 / 2) e_{k + n}`.
* `VirasoroAlgebra.HalfLaurent.isIrreducible`.
* `VirasoroAlgebra.HalfLaurent.not_isHighestWeightVector`.
* `VirasoroAlgebra.HalfLaurent.vacuumModule_ne_top`: the descendants of a vector under the
  lowering modes do not span the module.
* `VirasoroAlgebra.HalfLaurent.sector`: the family of the trivial module, for the label `false`,
  and this module, for the label `true`.
-/

open scoped DirectSum

noncomputable section

namespace VirasoroAlgebra

/-- The space with basis `e_k`, `k ∈ ℤ`, standing for the functions `z ^ (k + 1 / 2)`. -/
def HalfLaurent : Type := ℤ →₀ ℂ

namespace HalfLaurent

/-- The additive group of the space `HalfLaurent` is that of the finitely supported functions `ℤ →
ℂ`. -/
instance : AddCommGroup HalfLaurent := inferInstanceAs (AddCommGroup (ℤ →₀ ℂ))

/-- The complex vector space structure of `HalfLaurent` is that of the finitely supported functions
`ℤ → ℂ`. -/
instance : Module ℂ HalfLaurent := inferInstanceAs (Module ℂ (ℤ →₀ ℂ))

/-- The basis vector `e_k`, the function `z ^ (k + 1 / 2)`. -/
def e (k : ℤ) : HalfLaurent := Finsupp.single k (1 : ℂ)

/-- The coefficient of `e_k` in a vector. -/
def coeff (k : ℤ) : HalfLaurent →ₗ[ℂ] ℂ := Finsupp.lapply k

/-- The coefficients of the basis vectors. -/
theorem coeff_e (j k : ℤ) : coeff j (e k) = if k = j then 1 else 0 :=
  Finsupp.single_apply

/-- The basis vectors are not zero. -/
theorem e_ne_zero (k : ℤ) : e k ≠ 0 := fun h =>
  one_ne_zero ((if_pos rfl).symm.trans ((coeff_e k k).symm.trans
    ((congrArg (coeff k) h).trans (map_zero _))))

/-- Vectors with the same coefficients are equal. -/
theorem ext {x y : HalfLaurent} (h : ∀ k, coeff k x = coeff k y) : x = y :=
  Finsupp.ext h

/-- The basis vectors span the space. -/
theorem span_range_e : Submodule.span ℂ (Set.range e) = ⊤ := by
  have h := (Finsupp.basisSingleOne (R := ℂ) (ι := ℤ)).span_eq
  rw [Finsupp.coe_basisSingleOne] at h
  exact h

/-- The operator `single k a ↦ single (k + n) (-(k + 1 / 2) a)` on finitely supported
functions. -/
def opFun (n : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun k : ℤ => Finsupp.single (k + n) (-((k : ℂ) + 1 / 2))

/-- The operator on the functions supported at one point. -/
theorem opFun_single (n k : ℤ) (a : ℂ) :
    opFun n (Finsupp.single k a) = Finsupp.single (k + n) (a * -((k : ℂ) + 1 / 2)) := by
  rw [opFun, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The values of the image of a function under the operator. -/
theorem opFun_apply (n j : ℤ) (x : ℤ →₀ ℂ) :
    opFun n x j = (-(((j - n : ℤ) : ℂ) + 1 / 2)) * x (j - n) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, mul_zero]
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single k a =>
    rw [opFun_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hk : k + n = j
    · rw [if_pos hk, if_pos (by omega), show k = j - n by omega, mul_comm]
    · rw [if_neg hk, if_neg (by omega), mul_zero]

/-- The operator `ℓ_n e_k = -(k + 1 / 2) e_{k + n}`: the vector field `-z ^ (n + 1) d/dz`. -/
def op (n : ℤ) : Module.End ℂ HalfLaurent := opFun n

/-- The operators on the basis vectors. -/
theorem op_e (n k : ℤ) : op n (e k) = (-((k : ℂ) + 1 / 2)) • e (k + n) := by
  have h : opFun n (Finsupp.single k 1) =
      (-((k : ℂ) + 1 / 2)) • Finsupp.single (k + n) (1 : ℂ) := by
    rw [opFun_single, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact h

/-- Two endomorphisms agreeing on the basis vectors are equal. -/
theorem end_ext {f g : Module.End ℂ HalfLaurent} (h : ∀ k, f (e k) = g (e k)) : f = g :=
  Finsupp.lhom_ext' fun k => LinearMap.ext_ring (h k)

/-- The coefficients of the image of a vector under `ℓ_n`. -/
theorem coeff_op (n j : ℤ) (x : HalfLaurent) :
    coeff j (op n x) = (-(((j - n : ℤ) : ℂ) + 1 / 2)) * coeff (j - n) x :=
  opFun_apply n j x

/-- The relations of the Witt algebra: `[ℓ_m, ℓ_n] = (m - n) ℓ_{m + n}`. -/
theorem op_comm (m n : ℤ) :
    op m * op n - op n * op m = ((m - n : ℤ) : ℂ) • op (m + n) := by
  refine end_ext fun k => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, op_e, map_smul,
    smul_smul]
  rw [show k + n + m = k + (m + n) by ring, show k + m + n = k + (m + n) by ring, ← sub_smul]
  congr 1
  push_cast
  ring

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The operators `ℓ_n`, and zero for the central generator, satisfy the relations of the
Virasoro algebra. -/
theorem lift_op_eq_zero (r : FreeLieAlgebra ℂ (Option ℤ)) (hr : r ∈ relations) :
    FreeLieAlgebra.lift ℂ (fun o : Option ℤ => o.elim 0 op) r = 0 := by
  rcases hr with ⟨p, rfl⟩ | ⟨n, rfl⟩
  · have h : ⁅op p.1, op p.2⁆ = ((p.1 - p.2 : ℤ) : ℂ) • op (p.1 + p.2) := op_comm p.1 p.2
    simp only [map_sub, map_smul, LieHom.map_lie, FreeLieAlgebra.lift_of_apply, Option.elim_some,
      Option.elim_none, smul_zero, h]
    rw [sub_self]
    exact sub_self (0 : Module.End ℂ HalfLaurent)
  · simp only [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, Option.elim_some, Option.elim_none]
    exact zero_lie _

/-- The representation of the Virasoro algebra on the space: `L_n` acts as `ℓ_n` and the
central element by zero. -/
def rep : VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ HalfLaurent :=
  FreeLieAlgebra.liftQuot relations (fun o : Option ℤ => o.elim 0 op) lift_op_eq_zero

/-- The action of the Virasoro algebra on `HalfLaurent` through the representation `rep`. -/
instance : LieRingModule VirasoroAlgebra HalfLaurent := LieRingModule.compLieHom HalfLaurent rep

/-- The action of the Virasoro algebra on `HalfLaurent` is complex linear. -/
instance : LieModule ℂ VirasoroAlgebra HalfLaurent := LieModule.compLieHom HalfLaurent rep

/-- The mode `L_n` acts as the operator `ℓ_n`. -/
theorem lie_L (n : ℤ) (x : HalfLaurent) : ⁅L n, x⁆ = op n x := by
  change rep (L n) x = op n x
  rw [rep, L, mk]
  exact LinearMap.congr_fun
    (FreeLieAlgebra.liftQuot_mk_of relations (fun o : Option ℤ => o.elim 0 op) lift_op_eq_zero
      (some n)) x

/-- The modes on the basis vectors: `L_n e_k = -(k + 1 / 2) e_{k + n}`. -/
theorem lie_L_e (n k : ℤ) : ⁅L n, e k⁆ = (-((k : ℂ) + 1 / 2)) • e (k + n) := by
  rw [lie_L, op_e]

/-- The basis vectors are eigenvectors of `L_0`: `L_0 e_k = -(k + 1 / 2) e_k`. -/
theorem lie_L_zero_e (k : ℤ) : ⁅L 0, e k⁆ = (-((k : ℂ) + 1 / 2)) • e k := by
  rw [lie_L_e, add_zero]

/-- The number `k + 1 / 2` is not zero for an integer `k`. -/
theorem intCast_add_half_ne_zero (k : ℤ) : (k : ℂ) + 1 / 2 ≠ 0 := by
  intro h
  have h1 : ((2 * k + 1 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination 2 * h
  have h2 : 2 * k + 1 = 0 := by exact_mod_cast h1
  omega

/-- The mode `L_1` is injective, so that no vector is a highest weight vector. -/
theorem not_isHighestWeightVector (v : HalfLaurent) (h : ℂ) : ¬ IsHighestWeightVector v h := by
  intro hv
  refine hv.1 (ext fun k => ?_)
  have h1 : coeff (k + 1) ⁅L 1, v⁆ = 0 := by rw [hv.2.2 1 one_pos, map_zero]
  rw [lie_L, coeff_op, show k + 1 - 1 = k by ring] at h1
  rw [map_zero]
  exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (intCast_add_half_ne_zero k))

/-- The space `HalfLaurent` is not zero: the basis vector `e 0` is not zero. -/
instance : Nontrivial HalfLaurent := ⟨⟨e 0, 0, e_ne_zero 0⟩⟩

/-- A submodule that contains a basis vector contains all of them. -/
theorem e_mem_of_e_mem (N : LieSubmodule ℂ VirasoroAlgebra HalfLaurent) {k : ℤ} (hk : e k ∈ N)
    (j : ℤ) : e j ∈ N := by
  have h1 : ⁅L (j - k), e k⁆ ∈ N := N.lie_mem hk
  rw [lie_L_e, show k + (j - k) = j by ring] at h1
  have h2 : e j = (-((k : ℂ) + 1 / 2))⁻¹ • (-((k : ℂ) + 1 / 2)) • e j := by
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (intCast_add_half_ne_zero k)), one_smul]
  rw [h2]
  exact N.smul_mem _ h1

/-- A nonzero submodule contains a basis vector: `L_0` separates the basis vectors. -/
theorem exists_e_mem (N : LieSubmodule ℂ VirasoroAlgebra HalfLaurent) :
    ∀ (n : ℕ) (x : HalfLaurent), x ∈ N → x ≠ 0 →
      (Finsupp.support (show ℤ →₀ ℂ from x)).card = n → ∃ k, e k ∈ N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hx0 hn
    obtain ⟨k, hk⟩ : ∃ k, coeff k x ≠ 0 := by
      by_contra hcon
      exact hx0 (ext fun k => by rw [map_zero]; exact not_not.mp fun h => hcon ⟨k, h⟩)
    let y : HalfLaurent := ⁅L 0, x⁆ + ((k : ℂ) + 1 / 2) • x
    have hy : y ∈ N := N.add_mem (N.lie_mem hx) (N.smul_mem _ hx)
    have hycoeff : ∀ j, coeff j y = ((k : ℂ) - j) * coeff j x := fun j => by
      change coeff j (⁅L 0, x⁆ + ((k : ℂ) + 1 / 2) • x) = _
      rw [map_add, map_smul, lie_L, coeff_op, sub_zero, smul_eq_mul]
      ring
    by_cases hy0 : y = 0
    · refine ⟨k, ?_⟩
      have hxe : x = coeff k x • e k := by
        refine ext fun j => ?_
        rw [map_smul, coeff_e, smul_eq_mul]
        by_cases hj : k = j
        · rw [if_pos hj, mul_one, hj]
        · rw [if_neg hj, mul_zero]
          have h1 := hycoeff j
          rw [hy0, map_zero] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left
            (sub_ne_zero.mpr fun h => hj (by exact_mod_cast h))
      have h2 : e k = (coeff k x)⁻¹ • x := by
        rw [hxe, map_smul, coeff_e, if_pos rfl, smul_eq_mul, mul_one, smul_smul,
          inv_mul_cancel₀ hk, one_smul]
      rw [h2]
      exact N.smul_mem _ hx
    · have hsub : Finsupp.support (show ℤ →₀ ℂ from y) ⊂
          Finsupp.support (show ℤ →₀ ℂ from x) := by
        refine (Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ⟨k, ?_, ?_⟩
        · rw [Finsupp.mem_support_iff] at hj ⊢
          intro h0
          exact hj ((hycoeff j).trans (by rw [show coeff j x = 0 from h0, mul_zero]))
        · exact Finsupp.mem_support_iff.mpr hk
        · rw [Finsupp.mem_support_iff, not_not]
          exact (hycoeff k).trans (by rw [sub_self, zero_mul])
      exact ih _ (hn ▸ Finset.card_lt_card hsub) y hy hy0 rfl

/-- The module of the functions `z ^ (k + 1 / 2)` is irreducible. -/
theorem isIrreducible : LieModule.IsIrreducible ℂ VirasoroAlgebra HalfLaurent := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ N, x ≠ 0 := by
    by_contra hcon
    exact hN ((LieSubmodule.eq_bot_iff N).mpr fun m hm =>
      by_contra fun hm0 => hcon ⟨m, hm, hm0⟩)
  obtain ⟨k, hk⟩ := exists_e_mem N _ x hx hx0 rfl
  have h : Submodule.span ℂ (Set.range e) ≤ (N : Submodule ℂ HalfLaurent) :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ e_mem_of_e_mem N hk j
  rw [span_range_e] at h
  exact (LieSubmodule.toSubmodule_eq_top N).mp (eq_top_iff.mpr h)

/-- The lowering modes do not raise the degree: the coefficients of a descendant vanish above
every bound for the support of the vector. -/
theorem coeff_descendant_eq_zero {v : HalfLaurent} {K : ℤ} (hK : ∀ j, K < j → coeff j v = 0)
    (l : List ℕ) : ∀ j, K < j → coeff j (descendant v l) = 0 := by
  induction l with
  | nil => exact hK
  | cons n l ih =>
    intro j hj
    rw [descendant_cons, lie_L, coeff_op, ih _ (by omega), mul_zero]

/-- No vector spans the module by its descendants under the lowering modes, although every
nonzero vector generates it. -/
theorem vacuumModule_ne_top (v : HalfLaurent) : vacuumModule v ≠ ⊤ := by
  obtain ⟨K, hK⟩ := Finset.exists_le (Finsupp.support (show ℤ →₀ ℂ from v))
  have hK' : ∀ j, K < j → coeff j v = 0 := fun j hj =>
    by_contra fun h => absurd (hK j (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hj)
  intro htop
  have h1 : vacuumModule v ≤ LinearMap.ker (coeff (K + 1)) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨l, rfl⟩
      exact coeff_descendant_eq_zero hK' l _ (by omega))
  rw [htop] at h1
  have h2 : coeff (K + 1) (e (K + 1)) = 0 := h1 Submodule.mem_top
  rw [coeff_e, if_pos rfl] at h2
  exact one_ne_zero h2

/-- The family of the trivial module, for the label `false`, and the module of the functions
`z ^ (k + 1 / 2)`, for the label `true`. -/
def sector : Bool → Type
  | false => TrivialModule
  | true => HalfLaurent

/-- The additive group of each member of the family `sector`. -/
instance : (b : Bool) → AddCommGroup (sector b)
  | false => inferInstanceAs (AddCommGroup TrivialModule)
  | true => inferInstanceAs (AddCommGroup HalfLaurent)

/-- The complex vector space structure of each member of the family `sector`. -/
instance : (b : Bool) → Module ℂ (sector b)
  | false => inferInstanceAs (Module ℂ TrivialModule)
  | true => inferInstanceAs (Module ℂ HalfLaurent)

/-- The action of the Virasoro algebra on each member of the family `sector`. -/
instance : (b : Bool) → LieRingModule VirasoroAlgebra (sector b)
  | false => inferInstanceAs (LieRingModule VirasoroAlgebra TrivialModule)
  | true => inferInstanceAs (LieRingModule VirasoroAlgebra HalfLaurent)

/-- The action of the Virasoro algebra on each member of the family `sector` is complex linear. -/
instance : ∀ b : Bool, LieModule ℂ VirasoroAlgebra (sector b)
  | false => inferInstanceAs (LieModule ℂ VirasoroAlgebra TrivialModule)
  | true => inferInstanceAs (LieModule ℂ VirasoroAlgebra HalfLaurent)

/-- Both modules of the family are irreducible. -/
theorem isIrreducible_sector : ∀ b : Bool, LieModule.IsIrreducible ℂ VirasoroAlgebra (sector b)
  | false => TrivialModule.isIrreducible
  | true => isIrreducible

end HalfLaurent

end VirasoroAlgebra
