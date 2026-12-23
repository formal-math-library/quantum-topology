import Canon.Lemmas.QuantumGroup.DCK.Bracket
import Canon.Published3.Algebra.HamiltonianDerivation

/-!
# The derivations of the specialised quantum group

An element of the integral form of a quantum group whose class at `v = ζ` is central gives a
derivation of the algebra at `ζ`: the class of the commutator divided by `v - ζ`.  It is the
official Hamiltonian derivation of the deformation in `v`.

## Main results

* `Published3.Links.DeConciniKac.isHamiltonianDerivation_iff`.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq

namespace Published3.Links.DeConciniKac

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The class at `v = ζ` reduces the form modulo `v - ζ`. -/
theorem isReductionModulo : IsReductionModulo
    (dckLocalMk k C ζ : dckLocalForm k C ζ →+* deConciniKacSpecialization k C ζ)
    (localSMul ⟨_, paramSub_mem_regularAt⟩ 1) := by
  have key (c : dckLocalForm k C ζ) : ((localSMul ⟨_, paramSub_mem_regularAt⟩ 1 * c :
      dckLocalForm k C ζ) : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        paramSub ζ • (c : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
    rw [MulMemClass.coe_mul, coe_localSMul, OneMemClass.coe_one, smul_mul_assoc, one_mul]
  refine ⟨dckLocalMk_surjective, fun b => ⟨fun hb => ?_, ?_⟩, fun b => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero hb
    exact ⟨⟨y, hy⟩, Subtype.ext (e.trans (key ⟨y, hy⟩).symm)⟩
  · rintro ⟨c, rfl⟩
    exact dckLocalMk_eq_zero_of_eq_smul (key c)
  · refine Subtype.ext ((key b).trans ?_)
    rw [MulMemClass.coe_mul, coe_localSMul, OneMemClass.coe_one, mul_smul_comm, mul_one]
  · have h := (key c).symm.trans (congrArg Subtype.val hc)
    rw [(Subtype.ext ((smul_eq_zero_iff_right paramSub_ne_zero).1 h) : c = 0), map_zero]

/-- The derivation given by an element with a central class is the only official Hamiltonian
derivation, for the deformation with the parameter `v - ζ`. -/
theorem isHamiltonianDerivation_iff {x : dckLocalForm k C ζ} (hx : dckLocalMk k C ζ x ∈
    Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (D : deConciniKacSpecialization k C ζ → deConciniKacSpecialization k C ζ) :
    IsHamiltonianDerivation (dckLocalMk k C ζ : dckLocalForm k C ζ →+* _)
      (localSMul ⟨_, paramSub_mem_regularAt⟩ 1) x D ↔ D = dckAd x hx := by
  have key (y c : dckLocalForm k C ζ) :
      x * y - y * x = localSMul ⟨_, paramSub_mem_regularAt⟩ 1 * c ↔
        (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * y - y * x =
          paramSub ζ • (c : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
    rw [← Subtype.coe_inj, MulMemClass.coe_mul, coe_localSMul, OneMemClass.coe_one,
      smul_mul_assoc, one_mul]
    rfl
  refine ⟨fun hD => funext fun u => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := dckLocalMk_surjective u
    obtain ⟨c, hc, hDc⟩ := hD.2 y
    rw [dckAd_mk, dckPoisson_eq ((key y c).1 hc)]
    exact hDc
  · rintro rfl
    refine ⟨isReductionModulo, fun y => ?_⟩
    obtain ⟨c, hc, e⟩ := exists_dckPoisson (x := x) (y := y)
      (Subalgebra.mem_center_iff.1 hx _).symm
    exact ⟨c, (key y c).2 hc, (dckAd_mk hx y).trans e⟩

end Published3.Links.DeConciniKac
