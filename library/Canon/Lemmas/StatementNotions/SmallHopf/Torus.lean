/-
The torus of the small quantum group is a finite group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The torus of the small quantum group

## Main results

* `StatementNotions.SmallHopf.K_zero`, `StatementNotions.SmallHopf.K_add`: the `K_μ` multiply like the
  coweights.
* `StatementNotions.SmallHopf.exists_K_eq`: they depend on the coweights modulo the order of `q` only.
* `StatementNotions.SmallHopf.exists_torus`: they are a finite group.
-/

universe v

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type v} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

theorem K_zero : K G q 0 = 1 :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (RestrictedUq.K_zero_eq_one ..))

theorem K_add (μ ν : Λ →+ ℤ) : K G q (μ + ν) = K G q μ * K G q ν :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (RestrictedUq.K_add_eq_mul ..) :
    (⟨_, _⟩ : G.smallSubalgebra q) =
      ⟨_, RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q μ⟩ *
        ⟨_, RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q ν⟩)

/-- The `K_μ` depend on the coweights modulo the order of `q` only. -/
theorem exists_K_eq [NeZero (orderOf q)] :
    ∃ t : (Fin (Module.finrank ℤ Λ) → ZMod (orderOf q)) → Λ →+ ℤ, ∀ μ, ∃ r,
      K G q (t r) = K G q μ := by
  let b := Module.finBasis ℤ Λ
  refine ⟨fun r => (b.constr ℤ fun j => ((r j).val : ℤ)).toAddMonoidHom, fun μ =>
    ⟨fun j => (μ (b j) : ZMod (orderOf q)), ?_⟩⟩
  have h : μ = (b.constr ℤ fun j => ((μ (b j) : ZMod (orderOf q)).val : ℤ)).toAddMonoidHom +
      orderOf q • (b.constr ℤ fun j => μ (b j) / orderOf q).toAddMonoidHom :=
    AddMonoidHom.toIntLinearMap_injective (b.ext fun j => by
      simp [b.constr_basis, ZMod.val_intCast, Int.emod_add_mul_ediv, -ZMod.natCast_val])
  conv_rhs => rw [h, K_add, ← K_pow, K_pow_orderOf, mul_one]

/-- **The torus of the small quantum group is a finite group.** -/
theorem exists_torus (hq : 0 < orderOf q) : ∃ (T : Type v) (_ : Group T) (_ : Fintype T)
    (g : T →* SmallHopf G q), Set.range g = Set.range (K G q) := by
  let g : Multiplicative (Λ →+ ℤ) →* SmallHopf G q :=
    { toFun := fun μ => K G q μ.toAdd
      map_one' := K_zero
      map_mul' := fun μ ν => K_add μ.toAdd ν.toAdd }
  have : AddGroup.FG (Λ →+ ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : Finite (Multiplicative (Λ →+ ℤ) ⧸ g.ker) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun x => ?_
    obtain ⟨μ, rfl⟩ := QuotientGroup.mk_surjective x
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨orderOf q, hq, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow]
    exact K_pow_orderOf μ.toAdd
  refine ⟨_, inferInstance, Fintype.ofFinite _, QuotientGroup.lift g.ker g fun _ h => h,
    Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨μ, rfl⟩
    obtain ⟨μ, rfl⟩ := QuotientGroup.mk_surjective μ
    exact ⟨μ.toAdd, rfl⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨QuotientGroup.mk (.ofAdd μ), rfl⟩

end StatementNotions.SmallHopf
