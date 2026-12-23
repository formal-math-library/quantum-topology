/-
The kernel of the projective modular representation of a modular category contains the
principal congruence subgroup whose level is the order of the twists.
-/
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.TensorCat.AxisLoopCongruence

/-!
# `Γ(N)` lies in the kernel of the projective modular representation

For a modular category over an algebraically closed field of characteristic zero, with `N` the
order of the diagonal matrix of the twists, `Γ(N) ≤ ker (modularRep k θ)`
(`TensorCat.IsModular.Gamma_le_ker_modularRep`).  The two families of matrices of traces of
rotation operators on which the proof rests are recorded as
`TensorCat.IsModular.exists_trace_families`.

The proof is the argument of Ng and Schauenburg, carried out inside the modular category: the
reduction `TensorCat.IsModular.exists_trace_families_of_axisLoops` is applied to the tensor
powers of the simple objects, with the turns `FrobeniusSchur.leftTurn`, `FrobeniusSchur.rightTurn`
of a tensor power around an axis as rotation operators, and
`TensorCat.IsModular.Gamma_le_ker_modularRep_of_trace_families` concludes.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups BraidRep

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

omit [CharZero k] [DecidableEq (SimpleClass C)] in
/-- **The two families of traces of rotation operators of a modular category.**  In a modular
category over an algebraically closed field there are, for every class `a` of simple objects,
matrices `ΘL a m l` and `ΘR a l m`, indexed by the classes, whose entries are the traces of the
`l`-th and `m`-th powers of endomorphisms of finite-dimensional spaces (the turns of the tensor
powers of `a` around a simple axis, on the multiplicity spaces), the `m`-th and `l`-th powers
of these endomorphisms being the ratios of twists, such that the S-matrix intertwines them,
`S * ΘL a m l = ΘR a l m * S` for `l, m ≥ 1`, and `ΘL a 1 0` is the fusion matrix of `a`. -/
theorem IsModular.exists_trace_families {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    ∃ ΘL ΘR : SimpleClass C → ℕ → ℕ → Matrix (SimpleClass C) (SimpleClass C) k,
      (∀ a m x b, 1 ≤ m → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
        (_ : Module.Finite k V) (E : Module.End k V),
        E ^ m = (twistScalar k θ x.out / twistScalar k θ b.out) • (1 : Module.End k V) ∧
          ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l)) ∧
      (∀ a l i x, 1 ≤ l → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
        (_ : Module.Finite k V) (E : Module.End k V),
        E ^ l = (twistScalar k θ x.out / twistScalar k θ i.out) • (1 : Module.End k V) ∧
          ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m)) ∧
      (∀ a m l, 1 ≤ m → 1 ≤ l → sMatrix k θ * ΘL a m l = ΘR a l m * sMatrix k θ) ∧
      ∀ a x b, ΘL a 1 0 x b = (fusionCoeff k a.out b.out x.out : k) :=
  h.exists_trace_families_of_axisLoops k (fun a m => tensorPow a.out m)
    (fun a l m => FrobeniusSchur.regroup a.out l m)
    (fun a m X => FrobeniusSchur.leftTurn θ X a.out m)
    (fun a l A => FrobeniusSchur.rightTurn θ A a.out l)
    (fun a => ⟨ρ_ a.out⟩)
    (fun a l m X _ _ => FrobeniusSchur.leftAxisLoop_regroup h.1.2 X a.out l m)
    (fun a l m A _ _ => FrobeniusSchur.rightAxisLoop_regroup h.1.2.1 A a.out l m)
    (fun a m X _ => FrobeniusSchur.leftTurn_pow_self_eq h.1.2 X a.out m)
    (fun a l A _ => FrobeniusSchur.rightTurn_pow_self h.1.2.1 A a.out l)

/-- **The congruence subgroup theorem for a modular category** (Ng and Schauenburg).  In a
modular category over an algebraically closed field of characteristic zero, let `N` be the order
of the diagonal matrix of the twists of the simple objects.  Then the principal congruence
subgroup `Γ(N)` lies in the kernel of the projective modular representation. -/
theorem IsModular.Gamma_le_ker_modularRep {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    CongruenceSubgroup.Gamma (orderOf (twistMatrix k θ)) ≤ (modularRep k θ).ker := by
  obtain ⟨ΘL, ΘR, h1, h2, h3, h4⟩ := h.exists_trace_families k
  exact h.Gamma_le_ker_modularRep_of_trace_families k ΘL ΘR h1 h2 h3 h4

end TensorCat
