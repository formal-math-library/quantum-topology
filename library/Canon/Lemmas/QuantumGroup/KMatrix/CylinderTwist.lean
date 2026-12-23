/-
Universal K-matrices of a coideal subalgebra are twisted cylinder twists.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.QuantumGroup.UniversalKMatrix

/-!
# Universal K-matrices as cylinder twists

A right coideal subalgebra `B` of `U_q(𝔤)` and an automorphism `φ` of the Hopf algebra `U_q(𝔤)` give
the notion of a `φ`-cylinder twist: a family of bijective linear maps `t_M : M → M^φ` on the objects
of `O_int`, linear over `B` and natural in `M`, with the fusion rule
`t_(M ⊗ N) = (t_M ⊗ 1) c_(N^φ,M) (t_N ⊗ 1) c_(M,N)`.

## Main results

* `QuantumGroup.OIntRep.exists_isUniversalKMatrix_iff_cylinderTwist`: the `φ`-cylinder twists are
  the families of operators of the `φ`-universal K-matrices.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [Fact C.IsFiniteType] {s : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **The `φ`-universal K-matrices are the `φ`-cylinder twists** (Balagović and Kolb, Remark 4.13):
for a right coideal subalgebra `B`, a family of linear maps `t_M` on the objects of `O_int` is the
family of operators of a `φ`-universal K-matrix if and only if all `t_M : M → M^φ` are bijective and
`B`-linear, the family commutes with the homomorphisms of representations, and it satisfies the
fusion rule. -/
theorem exists_isUniversalKMatrix_iff_cylinderTwist
    (φ : Uq k (s ^ C.index) (RootDatum.rootLattice C) ≃ₐc[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C))
    {B : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C))}
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B)
    (t : ∀ M : OIntRep C (s ^ C.index), M.V →ₗ[k] (M.twist φ).V) :
    (∃ K, IsUniversalKMatrix φ B K ∧ ∀ M, K.1 M = t M) ↔
      (∀ M, Function.Bijective (t M)) ∧
      (∀ M, ∀ b ∈ B, t M ∘ₗ M.ρ b = (M.twist φ).ρ b ∘ₗ t M) ∧
      (∀ (M N : OIntRep C (s ^ C.index)) (f : M.V →ₗ[k] N.V), Hopf.IsRepHom M.ρ N.ρ f →
        t N ∘ₗ f = f ∘ₗ t M) ∧
      ∀ M N : OIntRep C (s ^ C.index), t (M.tensor N) =
        (t M).rTensor N.V ∘ₗ braiding (N.twist φ) M ∘ₗ (t N).rTensor M.V ∘ₗ braiding M N := by
  constructor
  · rintro ⟨K, ⟨hu, hKB, hΔ, -⟩, hKt⟩
    obtain rfl : K.1 = t := funext hKt
    exact ⟨fun M => (Module.End.isUnit_iff _).1 ((hu.map (completion C (s ^ C.index)).val).map
      (Pi.evalMonoidHom _ M)), fun M b hb => congrFun (congrArg Subtype.val (hKB b hb)) M,
      fun M N f hf => (K.2 M N f hf).symm, hΔ⟩
  · rintro ⟨hbij, hlin, hnat, hΔ⟩
    exact ⟨⟨t, fun M N f hf => (hnat M N f hf).symm⟩, ⟨isUnit_completion fun M =>
      (Module.End.isUnit_iff _).2 (hbij M), fun b hb => Subtype.ext (funext fun M => hlin M b hb),
      hΔ, hB⟩, fun _ => rfl⟩

end QuantumGroup.OIntRep
