import Canon.RingTheory.FibreAlgebra
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Ideal.Maps

/-!
# The fibre algebra as a quotient

The fibre of a `Z`-algebra `U` at a character `χ` with kernel `𝔪` is the quotient of `U` by `𝔪 U`,
and the algebra maps out of it are those out of `U` that send every element of `Z` to its value
under `χ`.

## Main results

* `Algebra.FibreAlgebra.mk_eq_zero_iff`
* `Algebra.FibreAlgebra.forall_algebraMap_iff_existsUnique`
-/

namespace Algebra.FibreAlgebra

variable {k Z U : Type*} [CommRing k] [CommRing Z] [Algebra k Z] [Ring U] [Algebra Z U]
  (χ : Z →ₐ[k] k)

/-- **The fibre algebra is `U / 𝔪 U`**, with `𝔪` the kernel of the character. -/
theorem mk_eq_zero_iff {u : U} : mk U χ u = 0 ↔ u ∈ RingHom.ker χ • (⊤ : Submodule Z U) := by
  let J : TwoSidedIdeal U := .mk' (RingHom.ker χ • (⊤ : Submodule Z U) : Submodule Z U)
    (zero_mem _) (add_mem · ·) (neg_mem ·)
    (fun {x y} hy => by
      refine Submodule.smul_induction_on hy (fun z hz w _ => ?_) fun a b ha hb => ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem_smul hz trivial
      · rw [mul_add]
        exact add_mem ha hb)
    (fun {x y} hx => by
      refine Submodule.smul_induction_on hx (fun z hz w _ => ?_) fun a b ha hb => ?_
      · rw [smul_mul_assoc]
        exact Submodule.smul_mem_smul hz trivial
      · rw [add_mul]
        exact add_mem ha hb)
  have hJ {w : U} : w ∈ J ↔ w ∈ RingHom.ker χ • (⊤ : Submodule Z U) := TwoSidedIdeal.mem_mk' ..
  have hmk : mk U χ u = 0 ↔ u ∈ TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0}) :=
    (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (by rw [sub_zero]))
  rw [hmk]
  constructor
  · refine fun h => hJ.1 (TwoSidedIdeal.mem_span_iff.1 h J ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, hJ, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem_smul hz trivial
  · intro h
    refine Submodule.smul_induction_on h (fun z hz w _ => ?_) fun a b => add_mem
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨z, hz, rfl⟩)

/-- **Algebra maps out of the fibre.**  An algebra map out of `U` sends every `z` in `Z` to the
scalar `χ z` exactly when it factors through the fibre algebra, and then it does so in one way. -/
theorem forall_algebraMap_iff_existsUnique [Algebra k U] [IsScalarTower k Z U] {B : Type*}
    [Ring B] [Algebra k B] {g : U →ₐ[k] B} :
    (∀ z, g (algebraMap Z U z) = algebraMap k B (χ z)) ↔
      ∃! h : FibreAlgebra U χ →ₐ[k] B, ∀ u, h (mk U χ u) = g u := by
  constructor
  · intro h
    have hker (u w : U) (huw : mk U χ u = mk U χ w) : g u = g w := by
      rw [← sub_eq_zero, ← map_sub] at huw ⊢
      refine Submodule.smul_induction_on ((mk_eq_zero_iff χ).1 huw) (fun z hz a _ => ?_)
        fun a b ha hb => ?_
      · rw [Algebra.smul_def, map_mul, h, show χ z = 0 from hz, map_zero, zero_mul]
      · rw [map_add, ha, hb, add_zero]
    refine ⟨{ RingCon.lift _ g.toRingHom fun u w huw => hker u w ((RingCon.eq _).2 huw) with
      commutes' := g.commutes }, fun _ => rfl, fun h' hh' => AlgHom.ext fun q => ?_⟩
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective _ q
    exact hh' u
  · rintro ⟨h, hh, -⟩ z
    have hz : mk U χ (algebraMap Z U z) = mk U χ (algebraMap k U (χ z)) := by
      rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, IsScalarTower.algebraMap_apply k Z U,
        ← map_sub, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial
    rw [← hh, hz, hh, AlgHom.commutes]

end Algebra.FibreAlgebra
