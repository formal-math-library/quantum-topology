import Canon.Lemmas.Lie.Sl2VermaSubmodule
import Canon.Lie.SimpleHighestWeightModule
import Canon.Lie.VermaModule.Sanity
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for the irreducible highest weight modules of a semisimple Lie algebra

* `L(λ)` is a quotient of the Verma module `M(λ)`; the class of the generator of `M(λ)` is killed
  by the root vectors of the positive roots, the Cartan subalgebra acts on it by `λ - ρ`, and it
  generates `L(λ)`.
* `L(λ)` is irreducible exactly when the sum of the proper submodules of `M(λ)` is proper, and
  then a quotient of `M(λ)` by a submodule `N` is irreducible only when `N` is this sum.
* For `sl₂` with `e` a positive root vector, the sum of the proper submodules of `M(λ)` is
  proper, so `L(λ)` is irreducible; the vectors of `L(λ)` on which `h` acts by `λ(h) - 1` are the
  multiples of the generator, which is not zero; `L(λ)` has dimension `n + 1` when
  `λ(h) = n + 1` for a natural number `n`, and it is `M(λ)`, not finite dimensional, when
  `λ(h) - 1` is not a natural number. Such a system of positive roots exists: for `sl₂` there
  are irreducible modules `L(λ)` of every dimension `n + 1`, and one that is not finite
  dimensional.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace ShiftedSimpleModuleSanity

open LieModule Module UniversalEnvelopingAlgebra

section general

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (l : Dual K H)

/-- The class in `L(λ)` of the generator of the Verma module `M(λ)`. -/
abbrev generator : ShiftedSimpleModule H b l :=
  Submodule.Quotient.mk (Submodule.Quotient.mk 1)

/-- `L(λ)` is a quotient of the Verma module `M(λ)`. -/
theorem mkQ_surjective : Function.Surjective (vermaRadical H b l).mkQ :=
  Submodule.mkQ_surjective _

/-- The root vectors of the positive roots kill the generator of `L(λ)`. -/
theorem ι_smul_generator_of_mem_rootSpace {α : H.root} (hα : b.IsPos α) {x : L}
    (hx : x ∈ rootSpace H (α.1 : H → K)) : ι K x • generator H b l = 0 := by
  rw [← Submodule.Quotient.mk_smul,
    ShiftedVermaModuleSanity.ι_smul_generator_of_mem_rootSpace H b l hα hx,
    Submodule.Quotient.mk_zero]

/-- The Cartan subalgebra acts on the generator of `L(λ)` by `λ - ρ`. -/
theorem ι_smul_generator (h : H) :
    ι K (h : L) • generator H b l = (l - halfSumPos H b) h • generator H b l := by
  rw [← Submodule.Quotient.mk_smul, ShiftedVermaModuleSanity.ι_smul_generator H b l h,
    Submodule.Quotient.mk_smul]

/-- The generator generates `L(λ)`. -/
theorem exists_smul_generator (m : ShiftedSimpleModule H b l) :
    ∃ u : UniversalEnvelopingAlgebra K L, u • generator H b l = m := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨u, rfl⟩ := ShiftedVermaModuleSanity.exists_smul_generator H b l m
  exact ⟨u, (Submodule.Quotient.mk_smul _ _ _).symm⟩

/-- `L(λ)` is irreducible exactly when the sum of the proper submodules of `M(λ)` is a proper
submodule. -/
theorem isSimpleModule_iff :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (ShiftedSimpleModule H b l) ↔
      vermaRadical H b l ≠ ⊤ := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun hc => hc.1, fun hne => ⟨hne, fun P hP => ?_⟩⟩
  by_contra hPtop
  exact lt_irrefl _ (lt_of_lt_of_le hP (le_sSup hPtop))

/-- When the sum of the proper submodules of `M(λ)` is proper, it is the only submodule with an
irreducible quotient: `L(λ)` is the only irreducible quotient of `M(λ)`. -/
theorem eq_vermaRadical_of_isSimpleModule (hne : vermaRadical H b l ≠ ⊤)
    (N : Submodule (UniversalEnvelopingAlgebra K L) (ShiftedVermaModule H b l))
    (hN : IsSimpleModule (UniversalEnvelopingAlgebra K L) (ShiftedVermaModule H b l ⧸ N)) :
    N = vermaRadical H b l := by
  rw [isSimpleModule_iff_isCoatom] at hN
  have hle : N ≤ vermaRadical H b l := le_sSup hN.1
  by_contra hcon
  exact hne (hN.2 _ (lt_of_le_of_ne hle hcon))

/-- The sum of the proper submodules of `M(λ)` is proper exactly when it does not contain the
generator. -/
theorem vermaRadical_ne_top_iff :
    vermaRadical H b l ≠ ⊤ ↔ ShiftedVermaModuleSanity.generator H b l ∉ vermaRadical H b l := by
  refine ⟨fun hne hmem => hne (eq_top_iff.2 fun m _ => ?_), fun hmem htop => hmem (htop ▸ ?_)⟩
  · obtain ⟨u, rfl⟩ := ShiftedVermaModuleSanity.exists_smul_generator H b l m
    exact Submodule.smul_mem _ u hmem
  · exact Submodule.mem_top

end general

section sl2

open Sl2Chevalley SpecialLinear Polynomial

variable (K : Type*) [Field K] [CharZero K] (b : (rootSystem (cartan K)).Base)
  (l : Dual K (cartan K))

/-- For `sl₂` with `e` a positive root vector, the generator of `M(λ)` is not in the sum of the
proper submodules. -/
theorem generator_notMem_vermaRadical
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ShiftedVermaModuleSanity.generator (cartan K) b l ∉ vermaRadical (cartan K) b l :=
  notMem_sSup_ne_top (ShiftedVermaModuleSanity.ι_e_smul_generator K b l hb)
    (ShiftedVermaModuleSanity.ι_h_smul_generator K b l hb)
    (ShiftedVermaModuleSanity.bijective_aeval_smul_generator K b l hb)

/-- For `sl₂` with `e` a positive root vector, `L(λ)` is irreducible. -/
theorem isSimpleModule (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
      (ShiftedSimpleModule (cartan K) b l) :=
  (isSimpleModule_iff (cartan K) b l).2
    ((vermaRadical_ne_top_iff (cartan K) b l).2 (generator_notMem_vermaRadical K b l hb))

/-- For `sl₂` with `e` a positive root vector, the generator of `L(λ)` is not zero. -/
theorem generator_ne_zero (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    generator (cartan K) b l ≠ 0 := fun h0 =>
  generator_notMem_vermaRadical K b l hb ((Submodule.Quotient.mk_eq_zero _).1 h0)

/-- For `sl₂` with `e` a positive root vector, `h` acts on the generator of `L(λ)` by
`λ(h) - 1`: the highest weight is `λ - ρ`. -/
theorem ι_h_smul_generator (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ι K (h K) • generator (cartan K) b l = (l (hCartan K) - 1) • generator (cartan K) b l := by
  rw [← Submodule.Quotient.mk_smul, ShiftedVermaModuleSanity.ι_h_smul_generator K b l hb,
    Submodule.Quotient.mk_smul]

/-- For `sl₂` with `e` a positive root vector, the weight space of weight `λ - ρ` of `L(λ)` has
dimension one: a vector on which `h` acts by `λ(h) - 1` is a multiple of the generator. -/
theorem exists_eq_smul_generator_of_ι_h_smul
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (m : ShiftedSimpleModule (cartan K) b l) (hm : ι K (h K) • m = (l (hCartan K) - 1) • m) :
    ∃ c : K, m = c • generator (cartan K) b l := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hm
  obtain ⟨c, hc⟩ := exists_sub_smul_mem (ShiftedVermaModuleSanity.ι_e_smul_generator K b l hb)
    (ShiftedVermaModuleSanity.ι_h_smul_generator K b l hb)
    (ShiftedVermaModuleSanity.bijective_aeval_smul_generator K b l hb).2 _ hm
  exact ⟨c, (Submodule.Quotient.eq _).2 hc⟩

/-- For `sl₂` with `e` a positive root vector and `λ(h) = n + 1` with `n` a natural number,
`L(λ)` has dimension `n + 1`. -/
theorem finrank_eq (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (n : ℕ)
    (hl : l (hCartan K) = n + 1) :
    Module.finrank K (ShiftedSimpleModule (cartan K) b l) = n + 1 := by
  have he := ShiftedVermaModuleSanity.ι_e_smul_generator K b l hb
  have hh := ShiftedVermaModuleSanity.ι_h_smul_generator K b l hb
  rw [hl, add_sub_cancel_right] at hh
  have hbij := ShiftedVermaModuleSanity.bijective_aeval_smul_generator K b l hb
  have hrad : vermaRadical (cartan K) b l =
      Submodule.span (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
        {ι K (f K) ^ (n + 1) • ShiftedVermaModuleSanity.generator (cartan K) b l} :=
    sSup_ne_top_eq_span he hh hbij
  rw [← finrank_quotient_span he hh hbij, ← hrad]

/-- For `sl₂` with `e` a positive root vector and `λ(h) - 1` not a natural number, the Verma
module `M(λ)` has no proper submodule but zero, and `L(λ)` is not finite dimensional. -/
theorem not_finite (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    (hl : ∀ n : ℕ, l (hCartan K) ≠ n + 1) :
    vermaRadical (cartan K) b l = ⊥ ∧ ¬ Module.Finite K (ShiftedSimpleModule (cartan K) b l) := by
  have hrad : vermaRadical (cartan K) b l = ⊥ :=
    sSup_ne_top_eq_bot (ShiftedVermaModuleSanity.ι_e_smul_generator K b l hb)
      (ShiftedVermaModuleSanity.ι_h_smul_generator K b l hb)
      (ShiftedVermaModuleSanity.bijective_aeval_smul_generator K b l hb)
      fun j hj => hl j (by rw [← hj, sub_add_cancel])
  refine ⟨hrad, fun hfin => ShiftedVermaModuleSanity.not_finite K b l hb ?_⟩
  have hinj : Function.Injective ((vermaRadical (cartan K) b l).mkQ.restrictScalars K) := by
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    have h1 : m ∈ vermaRadical (cartan K) b l := (Submodule.Quotient.mk_eq_zero _).1 hm
    rwa [hrad, Submodule.mem_bot] at h1
  exact Module.Finite.of_injective _ hinj

/-- For `sl₂` there are a system of positive roots and, for every natural number `n`, a linear
form `λ` such that `L(λ)` is irreducible of dimension `n + 1`. -/
theorem exists_isSimpleModule_finrank_eq (n : ℕ) :
    ∃ (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K)),
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
          (ShiftedSimpleModule (cartan K) b l) ∧
        Module.finrank K (ShiftedSimpleModule (cartan K) b l) = n + 1 := by
  obtain ⟨b, hb⟩ := exists_base_isPos_iff K
  have hl : ((n + 1 : K) • halfSumPos (cartan K) b) (hCartan K) = n + 1 := by
    rw [LinearMap.smul_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb,
      smul_eq_mul, mul_one]
  exact ⟨b, _, isSimpleModule K b _ hb, finrank_eq K b _ hb n hl⟩

/-- For `sl₂` there are a system of positive roots and a linear form `λ` such that `L(λ)` is
irreducible and not finite dimensional. -/
theorem exists_isSimpleModule_not_finite :
    ∃ (b : (rootSystem (cartan K)).Base) (l : Dual K (cartan K)),
      IsSimpleModule (UniversalEnvelopingAlgebra K (sl (Fin 2) K))
          (ShiftedSimpleModule (cartan K) b l) ∧
        ¬ Module.Finite K (ShiftedSimpleModule (cartan K) b l) := by
  obtain ⟨b, hb⟩ := exists_base_isPos_iff K
  refine ⟨b, 0, isSimpleModule K b 0 hb, (not_finite K b 0 hb fun n hn => ?_).2⟩
  rw [LinearMap.zero_apply] at hn
  exact Nat.cast_add_one_ne_zero n hn.symm

end sl2

end ShiftedSimpleModuleSanity

end LieAlgebra.IsKilling

end
