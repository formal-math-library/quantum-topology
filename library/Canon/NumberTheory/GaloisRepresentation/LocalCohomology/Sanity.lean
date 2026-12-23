import Canon.NumberTheory.GaloisRepresentation.LocalCohomology
import Canon.NumberTheory.GaloisRepresentation.FiniteFlat.Sanity
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Topology.Instances.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

open ContinuousCohomology Matrix
open scoped Valued

set_option quotPrecheck false in
local notation "χ[" ℓ "]" => MonoidHom.comp (cyclotomicCharacter (PadicAlgCl ℓ) ℓ)
  ({ toFun σ := AlgEquiv.toRingEquiv σ, map_one' := RingEquiv.ext fun _ => rfl, map_mul' _ _ :=
    RingEquiv.ext fun _ => rfl } : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* (PadicAlgCl ℓ ≃+* PadicAlgCl ℓ))

namespace PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R]

/-- `σ ∈ I_ℓ` acts on `R(1)` as multiplication by `χ(σ)` (not trivially). -/
theorem inertiaTwist_ρ_apply (σ : inertia ℓ) (r : R) :
    (inertiaTwist ℓ R).ρ σ r = algebraMap ℤ_[ℓ] R (χ[ℓ] σ) * r :=
  rfl

variable [TopologicalSpace R] [IsTopologicalRing R]
  (hA : Continuous fun p : inertia ℓ × inertiaTwist ℓ R => (inertiaTwist ℓ R).ρ p.1 p.2)

/-- `c_ρ` is the class of a cocycle whose value at `σ ∈ I_ℓ` is the upper-right entry `c(σ)` of
`g⁻¹ρ(σ)g`, as soon as that entry is a continuous cocycle. -/
theorem extensionClass_eq (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R) (g : GL (Fin 2) R)
    (hg : _) (z : (inhomogeneousCochains _ hA).cycles 1)
    (hz : ∀ σ : inertia ℓ, (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
      ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) = (g⁻¹ * ρ σ * g).val 0 1) :
    ∃ z' : (inhomogeneousCochains _ hA).cycles 1, (∀ σ : inertia ℓ,
      (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
        ((inhomogeneousCochains _ hA).iCycles 1).hom z') (fun _ => σ) = (g⁻¹ * ρ σ * g).val 0 1) ∧
      extensionClass hA ρ g hg = ((inhomogeneousCochains _ hA).homologyπ 1).hom z' := by
  have hex : ∃ z' : (inhomogeneousCochains _ hA).cycles 1, ∀ σ : inertia ℓ,
      (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
        ((inhomogeneousCochains _ hA).iCycles 1).hom z') (fun _ => σ) = (g⁻¹ * ρ σ * g).val 0 1 :=
    ⟨z, hz⟩
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  unfold extensionClass
  exact dif_pos hex

/-- If the adapted matrices are diagonal on `I_ℓ` (the extension splits), then `c_ρ = 0`. -/
theorem extensionClass_eq_zero_of_split (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R)
    (g : GL (Fin 2) R) (hg) (hs : ∀ σ ∈ inertia ℓ, (g⁻¹ * ρ σ * g).val 0 1 = 0) :
    extensionClass hA ρ g hg = 0 := by
  classical
  unfold extensionClass
  refine dite_eq_right_iff.2 fun h => ?_
  have h0 : h.choose = 0 := by
    apply (ModuleCat.mono_iff_injective ((inhomogeneousCochains _ hA).iCycles 1)).1 inferInstance
    rw [map_zero]
    refine ContinuousMap.ext fun f => ?_
    have hf : f = fun _ => f 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hf]
    exact (h.choose_spec (f 0)).trans (hs _ (f 0).2)
  rw [h0]
  exact map_zero _

/-- `c_ρ` depends on `ρ` and the adapted basis `g` only through the matrices `g⁻¹ρ(σ)g`. -/
theorem extensionClass_congr (ρ ρ' : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R)
    (g g' : GL (Fin 2) R) (hg hg') (h : ∀ σ, g⁻¹ * ρ σ * g = g'⁻¹ * ρ' σ * g') :
    extensionClass hA ρ g hg = extensionClass hA ρ' g' hg' := by
  classical
  have key : ∀ c c' : inertia ℓ → R, c = c' →
      (if h : ∃ z : (inhomogeneousCochains _ hA).cycles 1, ∀ σ : inertia ℓ,
        (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
          ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) = c σ
        then ((inhomogeneousCochains _ hA).homologyπ 1).hom h.choose else 0) =
      (if h : ∃ z : (inhomogeneousCochains _ hA).cycles 1, ∀ σ : inertia ℓ,
        (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
          ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) = c' σ
        then ((inhomogeneousCochains _ hA).homologyπ 1).hom h.choose else 0) := by
    rintro c c' rfl
    rfl
  exact key _ _ (funext fun σ => by rw [h])

/-- The valuation map sends the Kummer class of `ℓ` to `v_ℓ(ℓ) = 1`. -/
theorem ValuationMap.map_kummer_self {ζ : ℕ → PadicAlgCl ℓ} {hζ hζ'}
    (V : ValuationMap hA ζ hζ hζ') (y : ℕ → PadicAlgCl ℓ) (a : inertia ℓ → ℤ_[ℓ])
    (z : (inhomogeneousCochains _ hA).cycles 1) (hy0 : y 0 = ℓ) (hy : ∀ n, y (n + 1) ^ ℓ = y n)
    (ha : ∀ (σ : inertia ℓ) (n : ℕ), (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (y n) =
      ζ n ^ (PadicInt.toZModPow n (a σ)).val * y n)
    (hz : ∀ σ, (show C(Fin 1 → inertia ℓ, inertiaTwist ℓ R) from
      ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) = algebraMap ℤ_[ℓ] R (a σ)) :
    V.toLinearMap (((inhomogeneousCochains _ hA).homologyπ 1).hom z) = 1 := by
  have hn : ‖(ℓ : PadicAlgCl ℓ)‖ = (ℓ : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends,
      Padic.norm_p]
  have h0 : (ℓ : PadicAlgCl ℓ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  have hv : addValuation ℓ (ℓ : PadicAlgCl ℓ) = (((1 : ℤ) : ℝ) : WithTop ℝ) := by
    rw [addValuation, AddValuation.of_apply, if_neg h0, hn, Real.logb_inv,
      Real.logb_self_eq_one (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)]
    simp
  simpa using V.map_kummer ℓ 1 y a z (fun σ _ => map_natCast σ ℓ) hv hy0 hy ha hz

/-- Over the zero ring the zero map is a valuation map: the laws are consistent there. -/
theorem ValuationMap.nonempty_of_subsingleton [Subsingleton R] (ζ : ℕ → PadicAlgCl ℓ) (hζ hζ') :
    Nonempty (ValuationMap hA ζ hζ hζ') :=
  ⟨⟨0, fun _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩⟩

end PadicAlgCl

namespace PadicAlgCl

/-- A compatible system of primitive `2ⁿ`-th roots of unity in `ℚ̄_2`: `ζ₀ = 1`, `ζ₁ = -1` and
`ζₙ₊₂` a square root of `ζₙ₊₁`. -/
def compatibleRoots : ℕ → PadicAlgCl 2
  | 0 => 1
  | 1 => -1
  | n + 2 => (IsAlgClosed.exists_pow_nat_eq (compatibleRoots (n + 1)) two_pos).choose

/-- `ζₙ₊₁² = ζₙ`. -/
theorem compatibleRoots_pow_succ (n : ℕ) : compatibleRoots (n + 1) ^ 2 = compatibleRoots n := by
  cases n with
  | zero => simp [compatibleRoots]
  | succ n => exact (IsAlgClosed.exists_pow_nat_eq (compatibleRoots (n + 1)) two_pos).choose_spec

/-- `ζₙ` is a primitive `2ⁿ`-th root of unity. -/
theorem compatibleRoots_isPrimitiveRoot (n : ℕ) :
    IsPrimitiveRoot (compatibleRoots n) (2 ^ n) := by
  induction n with
  | zero => simp [compatibleRoots]
  | succ n ih =>
    cases n with
    | zero => simpa [compatibleRoots] using IsPrimitiveRoot.neg_one 0 (by decide)
    | succ n =>
      have hpow : ∀ k, compatibleRoots (n + 2) ^ (2 ^ (k + 1)) =
          compatibleRoots (n + 1) ^ (2 ^ k) := fun k => by
        rw [pow_succ', pow_mul, compatibleRoots_pow_succ]
      rw [IsPrimitiveRoot.iff_orderOf]
      refine Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two (fun h => ?_) ?_
      · have h1 := orderOf_dvd_iff_pow_eq_one.1 h
        rw [hpow] at h1
        have h2 := ih.dvd_of_pow_eq_one _ h1
        exact absurd (Nat.le_of_dvd (pow_pos two_pos _) h2)
          (not_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n)))
      · rw [orderOf_dvd_iff_pow_eq_one, hpow]
        exact ih.pow_eq_one

/-- The action of `I_2` on `PUnit(1)` is continuous (the target is a point). -/
theorem continuous_inertiaTwist_punit :
    Continuous fun p : inertia 2 × inertiaTwist 2 PUnit.{1} =>
      (inertiaTwist 2 PUnit.{1}).ρ p.1 p.2 :=
  continuous_of_const fun _ _ => Subsingleton.elim _ _

/-- The degenerate valuation map: `ℓ = 2`, `R = PUnit` (the zero ring), `v = 0`. -/
def ValuationMap.punit : ValuationMap continuous_inertiaTwist_punit compatibleRoots
    compatibleRoots_isPrimitiveRoot compatibleRoots_pow_succ :=
  ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩

end PadicAlgCl

namespace Representation

variable {ℓ : ℕ} [Fact ℓ.Prime] {R M : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [AddCommGroup M]
  [Module R M] (ρ : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M)

/-- If `I_ℓ` acts on all of `M` by `χ`, then `M^{(-1)} = M`. -/
theorem ordinarySubmodule_eq_top
    (h : ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x, ρ σ x = algebraMap ℤ_[ℓ] R (χ[ℓ] σ) • x) :
    ρ.ordinarySubmodule = ⊤ :=
  eq_top_iff.2 fun x _ σ hσ => h σ hσ x

/-- `M^{(-1)}` contains every submodule on which `I_ℓ` acts by `χ` (it is the maximal one). -/
theorem le_ordinarySubmodule (N : Submodule R M)
    (h : ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x ∈ N, ρ σ x = algebraMap ℤ_[ℓ] R (χ[ℓ] σ) • x) :
    N ≤ ρ.ordinarySubmodule :=
  fun x hx σ hσ => h σ hσ x hx

/-- Every `f ∈ ad^{-1}ρ` satisfies `f² = 0`. -/
theorem ordinaryAdjoint_mul_self {f : Module.End R M} (hf : f ∈ ρ.ordinaryAdjoint) : f * f = 0 :=
  LinearMap.ext fun x => hf.2 _ (hf.1 x)

/-- If `M^{(-1)} = M` (so `M^{(0)} = 0`), then `ad^{-1}ρ = Hom(0, M) = 0`. -/
theorem ordinaryAdjoint_eq_bot (h : ρ.ordinarySubmodule = ⊤) : ρ.ordinaryAdjoint = ⊥ :=
  eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2
    (LinearMap.ext fun x => hf.2 x (by rw [h]; exact Submodule.mem_top))

end Representation

namespace Matrix.GeneralLinearGroup

variable {R : Type} [CommRing R]

/-- `σ` acts on `ad ρ` by `X ↦ ρ(σ) X ρ(σ)⁻¹`. -/
theorem adjointRep_ρ_apply {G : Type} [Monoid G] (ρ : G →* GL (Fin 2) R) (σ : G)
    (X : Matrix (Fin 2) (Fin 2) R) : (adjointRep ρ).ρ σ X = (ρ σ).val * X * (ρ σ)⁻¹.val :=
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℤ_[ℓ] R]

/-- For the trivial `ρ` over a discrete `R`, the zero class is semi-stable: `E_0 = M_ρ ⊕ M_ρ` is
ordinary (with `M^{(-1)} = 0`). -/
theorem zero_mem_semistableClasses_one [DiscreteTopology R]
    (hA : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ×
      adjointRep (1 : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R) => (adjointRep _).ρ p.1 p.2) :
    (0 : inhomogeneousCohomology _ hA 1) ∈
      semistableClasses (1 : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R) hA := by
  refine ⟨0, map_zero _, Representation.trivial R _ _, fun σ m m' => ?_,
    Or.inr ⟨⊥, isClosed_discrete _, fun σ x hx => ?_, fun σ _ x hx => ?_, fun σ _ x => ?_⟩⟩
  · simp
    exact Matrix.zero_mulVec _
  · rw [(Submodule.mem_bot R).1 hx, map_zero]
    exact zero_mem _
  · rw [(Submodule.mem_bot R).1 hx, map_zero, smul_zero]
  · rw [Representation.trivial_apply, sub_self]
    exact zero_mem _

variable (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R)
  (hA : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointRep ρ => (adjointRep ρ).ρ p.1 p.2)

omit [Algebra ℤ_[ℓ] R] in
/-- The class of a cocycle `ξ` whose `E_ξ`, `σ(m, m') = (ρ(σ)m, ρ(σ)m' + ξ(σ)ρ(σ)m)`, satisfies
`P` lies in the `P`-classes. -/
theorem mem_extensionClasses
    (P : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ((Fin 2 → R) × (Fin 2 → R)) → Prop)
    (z : (inhomogeneousCochains _ hA).cycles 1)
    (E : Representation R Gal(PadicAlgCl ℓ/ℚ_[ℓ]) ((Fin 2 → R) × (Fin 2 → R)))
    (hE : ∀ σ m m', E σ (m, m') = ((ρ σ).val *ᵥ m, (ρ σ).val *ᵥ m' +
      ((show C(Fin 1 → Gal(PadicAlgCl ℓ/ℚ_[ℓ]), adjointRep ρ) from
        ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) : Matrix (Fin 2) (Fin 2) R)
          *ᵥ ((ρ σ).val *ᵥ m))) (hP : P E) :
    ((inhomogeneousCochains _ hA).homologyπ 1).hom z ∈ extensionClasses ρ hA P :=
  ⟨z, rfl, E, hE, hP⟩

/-- Over the zero ring `H¹_f(G_ℓ, ad ρ)` is all of `H¹`: `M_ρ = 0` and every `E_ξ = 0` are good
(each quotient is `F(ℚ̄_ℓ)` for `F = Spec ℤ_ℓ`). -/
theorem finiteFlatClasses_eq_univ_of_subsingleton [Subsingleton R] :
    finiteFlatClasses ρ hA = Set.univ := by
  unfold finiteFlatClasses
  rw [if_pos (Representation.isGood_of_subsingleton _)]
  exact Set.eq_univ_of_forall fun c => ⟨0, (Module.subsingleton R _).elim _ _, 1,
    fun _ _ _ => Subsingleton.elim _ _, Representation.isGood_of_subsingleton _⟩

/-- `H¹_f(G_ℓ, ad ρ) ⊆ H¹_ss(G_ℓ, ad ρ)`. -/
theorem finiteFlatClasses_subset_semistableClasses :
    finiteFlatClasses ρ hA ⊆ semistableClasses ρ hA := by
  unfold finiteFlatClasses
  split_ifs
  · rintro c ⟨z, hz, E, hE, hG⟩
    exact ⟨z, hz, E, hE, Or.inl hG⟩
  · exact subset_rfl

omit [Algebra ℤ_[ℓ] R] in
/-- The class of a cocycle with values in `ad⁰ρ` (trace zero) lies in the image of `H¹(ad⁰ρ)`. -/
theorem mem_traceZeroClasses (z : (inhomogeneousCochains _ hA).cycles 1)
    (h : ∀ σ, trace ((show C(Fin 1 → Gal(PadicAlgCl ℓ/ℚ_[ℓ]), adjointRep ρ) from
      ((inhomogeneousCochains _ hA).iCycles 1).hom z) (fun _ => σ) :
        Matrix (Fin 2) (Fin 2) R) = 0) :
    ((inhomogeneousCochains _ hA).homologyπ 1).hom z ∈ traceZeroClasses ρ hA :=
  ⟨z, rfl, h⟩

variable {O : Type} (K : Type) [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Field K]
  [Algebra O K] (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) O) (ϖ : O)
  [TopologicalSpace (adjointTorsionRep K ρ)] [DiscreteTopology (adjointTorsionRep K ρ)]
  [ContinuousConstSMul O (adjointTorsionRep K ρ)]
  (hA : ∀ n : ℕ, Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointRep
      ((map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}))).comp ρ) => (adjointRep _).ρ p.1 p.2)
  (hB : Continuous fun p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) × adjointTorsionRep K ρ =>
      (adjointTorsionRep K ρ).ρ p.1 p.2)

omit [Algebra ℤ_[ℓ] R] [TopologicalSpace O] [IsTopologicalRing O]
  [TopologicalSpace (adjointTorsionRep K ρ)] [DiscreteTopology (adjointTorsionRep K ρ)]
  [ContinuousConstSMul O (adjointTorsionRep K ρ)] in
/-- `σ` acts on `ad ρ ⊗ K/O` by conjugation on the matrix factor: `σ(X ⊗ t) = ρ(σ)Xρ(σ)⁻¹ ⊗ t`. -/
theorem adjointTorsionRep_ρ_tmul (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (X : Matrix (Fin 2) (Fin 2) O)
    (t : K ⧸ (1 : Submodule O K)) :
    (adjointTorsionRep K ρ).ρ σ (X ⊗ₜ[O] t) = ((ρ σ).val * X * (ρ σ)⁻¹.val) ⊗ₜ[O] t :=
  rfl

/-- A level-`n` class in `L_n` maps into the limit along `X mod ϖⁿ ↦ X ⊗ ϖ⁻ⁿ`. -/
theorem mem_limitClasses (L : ∀ n, Set (inhomogeneousCohomology _ (hA n) 1)) (n : ℕ)
    (zn : (inhomogeneousCochains _ (hA n)).cycles 1)
    (hzn : ((inhomogeneousCochains _ (hA n)).homologyπ 1).hom zn ∈ L n)
    (z : (inhomogeneousCochains _ hB).cycles 1)
    (hz : ∀ σ (X : Matrix (Fin 2) (Fin 2) O), X.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})) =
      (show C(Fin 1 → Gal(PadicAlgCl ℓ/ℚ_[ℓ]), _) from
        ((inhomogeneousCochains _ (hA n)).iCycles 1).hom zn) (fun _ => σ) →
      (show C(Fin 1 → Gal(PadicAlgCl ℓ/ℚ_[ℓ]), _) from
        ((inhomogeneousCochains _ hB).iCycles 1).hom z) (fun _ => σ) =
        X ⊗ₜ[O] Submodule.Quotient.mk ((algebraMap O K ϖ)⁻¹ ^ n)) :
    ((inhomogeneousCochains _ hB).homologyπ 1).hom z ∈ limitClasses K ρ ϖ hA L hB :=
  ⟨n, zn, hzn, z, rfl, hz⟩

/-- The limit is monotone in the level conditions (so `H¹_f(K/O) ⊆ H¹_ss(K/O)`). -/
theorem limitClasses_mono {L L' : ∀ n, Set (inhomogeneousCohomology _ (hA n) 1)}
    (h : ∀ n, L n ⊆ L' n) : limitClasses K ρ ϖ hA L hB ⊆ limitClasses K ρ ϖ hA L' hB := by
  rintro c ⟨n, zn, hzn, rest⟩
  exact ⟨n, zn, h n hzn, rest⟩

/-- Empty level conditions give the empty limit. -/
theorem limitClasses_empty : limitClasses K ρ ϖ hA (fun _ => ∅) hB = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h

omit [TopologicalSpace O] [IsTopologicalRing O] in
/-- The class of a cocycle with values `X(σ) ⊗ t(σ)`, `tr X(σ) = 0`, lies in the image of
`H¹(G_ℓ, ad⁰ρ ⊗ K/O)` (`trace ⊗ id` kills it). -/
theorem mem_traceZeroTorsionClasses_of_tmul (z : (inhomogeneousCochains _ hB).cycles 1)
    (X : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) → Matrix (Fin 2) (Fin 2) O)
    (t : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) → K ⧸ (1 : Submodule O K))
    (hz : ∀ σ, (show C(Fin 1 → Gal(PadicAlgCl ℓ/ℚ_[ℓ]), _) from
      ((inhomogeneousCochains _ hB).iCycles 1).hom z) (fun _ => σ) = X σ ⊗ₜ[O] t σ)
    (hX : ∀ σ, trace (X σ) = 0) :
    ((inhomogeneousCochains _ hB).homologyπ 1).hom z ∈ traceZeroTorsionClasses K ρ hB :=
  ⟨z, rfl, fun σ => by
    rw [hz σ, LinearMap.rTensor_tmul, traceLinearMap_apply, hX σ, TensorProduct.zero_tmul]⟩

end Matrix.GeneralLinearGroup

namespace PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] {k Ω : Type} [Field k] [Algebra ℤ_[ℓ] k] [Field Ω] [Algebra k Ω]
  (r : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) k)

omit [Algebra ℤ_[ℓ] k] in
/-- An `r` upper triangular on `I_ℓ` is an extension with its own diagonal (`P = 1`). -/
theorem isInertiaTriangular_of_lower_eq_zero (h : ∀ σ : inertia ℓ, (r σ).val 1 0 = 0) :
    IsInertiaTriangular r (fun σ => algebraMap k Ω ((r σ).val 0 0))
      (fun σ => algebraMap k Ω ((r σ).val 1 1) : inertia ℓ → Ω) :=
  ⟨1, fun σ => by simp [Matrix.GeneralLinearGroup.map_apply, h σ]⟩

variable [Algebra k 𝓀[PadicAlgCl ℓ]]

/-- `δ = 0` for a good `r`. -/
theorem deltaInvariant_of_isGoodRep (h : IsGoodRep (χ[ℓ]) r) : deltaInvariant r = 0 := by
  simp only [deltaInvariant]
  rw [if_pos h]

/-- `δ ≠ 0` for an `r` that is not good. -/
theorem deltaInvariant_ne_zero_of_not_isGoodRep (h : ¬IsGoodRep (χ[ℓ]) r) :
    deltaInvariant r ≠ 0 := by
  simp only [deltaInvariant]
  rw [if_neg h]
  split_ifs <;> simp

omit [Algebra k 𝓀[PadicAlgCl ℓ]] in
/-- For the trivial `r : G_ℓ → GL_2(𝔽_ℓ)`, `δ ≤ 1`: if `r` is not good, `r|_{I_ℓ} ⊗ 𝔽̄_ℓ` is
`(χ^{ℓ-1}, 0; 0, 1)` with `χ^{ℓ-1} ≡ 1 mod ℓ`, the first `δ = 1` form with `a = ℓ - 1`. -/
theorem deltaInvariant_one_ne_two [Algebra ℤ_[ℓ] (ZMod ℓ)] [Algebra (ZMod ℓ) 𝓀[PadicAlgCl ℓ]] :
    deltaInvariant (1 : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) (ZMod ℓ)) ≠ 2 := by
  have h2 := (Fact.out : ℓ.Prime).two_le
  unfold deltaInvariant
  simp only
  split_ifs with h1 h3
  · simp
  · simp
  · refine absurd ⟨ℓ - 1, by omega, by omega, Or.inl ⟨1, fun σ => ?_⟩⟩ h3
    have hu : IsUnit (algebraMap ℤ_[ℓ] (ZMod ℓ) (χ[ℓ] σ)) := (χ[ℓ] σ).isUnit.map _
    refine ⟨by simp, ?_, by simp⟩
    simp only [inv_one, map_one, MonoidHom.one_apply, mul_one, Units.val_one,
      Matrix.one_apply_eq, Pi.pow_apply]
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one hu.ne_zero, map_one]

end PadicAlgCl

namespace PadicAlgCl.LCWitness

/-- `𝒪_{ℚ̄_ℓ}` with the discrete topology. -/
def Ob (ℓ : ℕ) [Fact ℓ.Prime] : Type := (𝒪[PadicAlgCl ℓ] : Subring (PadicAlgCl ℓ))

variable {ℓ : ℕ} [Fact ℓ.Prime]

instance : CommRing (Ob ℓ) :=
  inferInstanceAs (CommRing (𝒪[PadicAlgCl ℓ] : Subring (PadicAlgCl ℓ)))

instance : IsLocalRing (Ob ℓ) :=
  inferInstanceAs (IsLocalRing (𝒪[PadicAlgCl ℓ] : Subring (PadicAlgCl ℓ)))

instance : TopologicalSpace (Ob ℓ) := ⊥

instance : DiscreteTopology (Ob ℓ) := ⟨rfl⟩

instance : MulSemiringAction Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (Ob ℓ) :=
  inferInstanceAs (MulSemiringAction Gal(PadicAlgCl ℓ/ℚ_[ℓ])
    (𝒪[PadicAlgCl ℓ] : Subring (PadicAlgCl ℓ)))

/-- The underlying element of `ℚ̄_ℓ`. -/
def Ob.val (b : Ob ℓ) : PadicAlgCl ℓ :=
  Subtype.val (show (𝒪[PadicAlgCl ℓ] : Subring (PadicAlgCl ℓ)) from b)

variable (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

/-- `Gal(ℚ̄_ℓ/K) → Gal(ℚ̄_ℓ/ℚ_ℓ)`. -/
def res : Gal(PadicAlgCl ℓ/K) →* Gal(PadicAlgCl ℓ/ℚ_[ℓ]) where
  toFun g := g.restrictScalars ℚ_[ℓ]
  map_one' := rfl
  map_mul' _ _ := rfl

instance : MulSemiringAction Gal(PadicAlgCl ℓ/K) (Ob ℓ) := MulSemiringAction.compHom (Ob ℓ) (res K)

theorem Ob.ext {a b : (Ob ℓ)} (h : a.val = b.val) : a = b := Subtype.ext h

instance : ContinuousSMul Gal(PadicAlgCl ℓ/K) (Ob ℓ) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro b
  convert stabilizer_isOpen_of_isIntegral (K := K) b.val using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg Ob.val h, fun h => Ob.ext h⟩

instance : Algebra.IsInvariant (FixedPoints.subring (Ob ℓ) Gal(PadicAlgCl ℓ/K)) (Ob ℓ)
    Gal(PadicAlgCl ℓ/K) :=
  ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩

theorem map_maximalIdeal (e : (Ob ℓ) ≃+* (Ob ℓ)) :
    (IsLocalRing.maximalIdeal (Ob ℓ)).map e = IsLocalRing.maximalIdeal (Ob ℓ) :=
  IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)

/-- Residue automorphisms fixing the residues of `𝒪_{ℚ̄_ℓ}^{Gal(ℚ̄_ℓ/K)}` lift to `Gal(ℚ̄_ℓ/K)`. -/
theorem exists_lift (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
    (hσ : ∀ b : Ob ℓ, (∀ g : Gal(PadicAlgCl ℓ/K), g • b = b) →
      σ • b - b ∈ IsLocalRing.maximalIdeal (Ob ℓ)) :
    ∃ g : Gal(PadicAlgCl ℓ/K), ∀ b : Ob ℓ,
      res K g • b - σ • b ∈ IsLocalRing.maximalIdeal (Ob ℓ) := by
  let A := FixedPoints.subring (Ob ℓ) Gal(PadicAlgCl ℓ/K)
  let Q := IsLocalRing.maximalIdeal (Ob ℓ)
  let e : ((Ob ℓ) ⧸ Q) ≃+* ((Ob ℓ) ⧸ Q) := Ideal.quotientEquiv Q Q
    (MulSemiringAction.toRingEquiv _ (Ob ℓ) σ) (map_maximalIdeal _).symm
  have he : ∀ b : Ob ℓ, e (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (σ • b) := fun _ => rfl
  let φ : ((Ob ℓ) ⧸ Q) ≃ₐ[A ⧸ Q.under A] ((Ob ℓ) ⧸ Q) := AlgEquiv.ofRingEquiv (f := e) (by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, he, Ideal.Quotient.eq]
    exact hσ a a.2)
  obtain ⟨⟨g, _⟩, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G :=
    Gal(PadicAlgCl ℓ/K)) (Q.under A) Q φ
  refine ⟨g, fun b => ?_⟩
  have := DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
  rw [Ideal.Quotient.stabilizerHom_apply] at this
  exact Ideal.Quotient.eq.1 this

theorem smul_mem_maximalIdeal (τ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) {x : (Ob ℓ)}
    (hx : x ∈ IsLocalRing.maximalIdeal (Ob ℓ)) : τ • x ∈ IsLocalRing.maximalIdeal (Ob ℓ) := by
  rw [← map_maximalIdeal (MulSemiringAction.toRingEquiv _ (Ob ℓ) τ)]
  exact Ideal.mem_map_of_mem _ hx

/-- If `I_ℓ` fixes `y ∈ K`, an automorphism trivial on the residues of `𝒪_{ℚ̄_ℓ}^{Gal(ℚ̄_ℓ/K)}`
fixes `y`. -/
theorem apply_eq_of_residue {y : PadicAlgCl ℓ} (hyK : y ∈ K)
    (hI : ∀ σ ∈ inertia ℓ, σ y = y) (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
    (hσ : ∀ b : Ob ℓ, (∀ g : Gal(PadicAlgCl ℓ/K), g • b = b) →
      σ • b - b ∈ IsLocalRing.maximalIdeal (Ob ℓ)) : σ y = y := by
  obtain ⟨g, hg⟩ := exists_lift K σ hσ
  have hgy : res K g y = y := g.commutes ⟨y, hyK⟩
  have hin' : ∀ b : Ob ℓ, ((res K g)⁻¹ * σ) • b - b ∈ IsLocalRing.maximalIdeal (Ob ℓ) := by
    intro b
    have h := smul_mem_maximalIdeal (res K g)⁻¹ (neg_mem (hg b))
    rwa [neg_sub, smul_sub, inv_smul_smul, ← mul_smul] at h
  have hin : (res K g)⁻¹ * σ ∈ inertia ℓ := fun b => hin' b
  have h := hI _ hin
  rw [AlgEquiv.mul_apply] at h
  calc σ y = res K g ((res K g)⁻¹ (σ y)) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    _ = y := by rw [h, hgy]

theorem apply_eq_apply_of_residue {y : PadicAlgCl ℓ} (hyK : y ∈ K)
    (hI : ∀ σ ∈ inertia ℓ, σ y = y) (σ₁ σ₂ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
    (hσ : ∀ b : Ob ℓ, (∀ g : Gal(PadicAlgCl ℓ/K), g • b = b) →
      σ₁ • b - σ₂ • b ∈ IsLocalRing.maximalIdeal (Ob ℓ)) : σ₁ y = σ₂ y := by
  have h := apply_eq_of_residue K hyK hI (σ₂⁻¹ * σ₁) fun b hb => by
    have := smul_mem_maximalIdeal σ₂⁻¹ (hσ b hb)
    rwa [smul_sub, inv_smul_smul, ← mul_smul] at this
  rw [AlgEquiv.mul_apply] at h
  calc σ₁ y = σ₂ (σ₂⁻¹ (σ₁ y)) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    _ = σ₂ y := by rw [h]

/-- `𝒪_{ℚ̄_ℓ} → ℚ̄_ℓ`. -/
def valHom : (Ob ℓ) →+* PadicAlgCl ℓ := Subring.subtype _

theorem valHom_apply (b : Ob ℓ) : valHom b = b.val := rfl

theorem norm_val_le_one (b : Ob ℓ) : ‖b.val‖ ≤ 1 := by
  have h : ‖b.val‖₊ ≤ 1 := b.2
  exact_mod_cast h

/-- An element of `ℚ̄_ℓ` of norm `≤ 1`, in `(Ob ℓ)`. -/
def Ob.mk (x : PadicAlgCl ℓ) (hx : ‖x‖ ≤ 1) : (Ob ℓ) :=
  ⟨x, show ‖x‖₊ ≤ 1 from by exact_mod_cast hx⟩

theorem mem_maximalIdeal_of_norm_lt {b : (Ob ℓ)} (hb : ‖b.val‖ < 1) :
    b ∈ IsLocalRing.maximalIdeal (Ob ℓ) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h := congrArg (fun b : (Ob ℓ) => ‖b.val‖) u.mul_inv
  simp only [← valHom_apply, map_mul, map_one, norm_mul, norm_one] at h
  have := norm_val_le_one ((u⁻¹ : (Ob ℓ)ˣ) : (Ob ℓ))
  rw [← valHom_apply] at hb this
  nlinarith [norm_nonneg (valHom (u : (Ob ℓ))), norm_nonneg (valHom ((u⁻¹ : (Ob ℓ)ˣ) : (Ob ℓ)))]

theorem norm_eq_one_of_notMem {b : Ob ℓ} (hb : b ∉ IsLocalRing.maximalIdeal (Ob ℓ)) :
    ‖b.val‖ = 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hb
  obtain ⟨u, rfl⟩ := hb
  have h := congrArg (fun b : (Ob ℓ) => ‖b.val‖) u.mul_inv
  simp only [← valHom_apply, map_mul, map_one, norm_mul, norm_one] at h
  have h1 := norm_val_le_one (u : (Ob ℓ))
  have h2 := norm_val_le_one ((u⁻¹ : (Ob ℓ)ˣ) : (Ob ℓ))
  rw [← valHom_apply] at h1 h2 ⊢
  nlinarith [norm_nonneg (valHom (u : (Ob ℓ))), norm_nonneg (valHom ((u⁻¹ : (Ob ℓ)ˣ) : (Ob ℓ)))]

theorem norm_ell : ‖(ℓ : PadicAlgCl ℓ)‖ = (ℓ : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem ell_mem : (ℓ : Ob ℓ) ∈ IsLocalRing.maximalIdeal (Ob ℓ) := by
  apply mem_maximalIdeal_of_norm_lt
  rw [← valHom_apply, map_natCast, norm_ell]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)

instance : CharP (Ob ℓ ⧸ IsLocalRing.maximalIdeal (Ob ℓ)) ℓ :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact ell_mem)

instance : Algebra (ZMod ℓ) (Ob ℓ ⧸ IsLocalRing.maximalIdeal (Ob ℓ)) := ZMod.algebra _ ℓ

/-- `𝒪_{ℚ̄_ℓ}^{Gal(ℚ̄_ℓ/K)}`. -/
abbrev Af := FixedPoints.subring (Ob ℓ) Gal(PadicAlgCl ℓ/K)

/-- The maximal ideal of `Af K`. -/
abbrev Pm : Ideal (Af K) := (IsLocalRing.maximalIdeal (Ob ℓ)).under (Af K)

theorem mem_Pm {a : Af K} : a ∈ Pm K ↔ (a : (Ob ℓ)) ∈ IsLocalRing.maximalIdeal (Ob ℓ) := Iff.rfl

instance : Nontrivial (Af K ⧸ Pm K) :=
  Ideal.Quotient.nontrivial_iff.2 fun h => by
    have h1 : (1 : Af K) ∈ Pm K := h ▸ Submodule.mem_top
    exact (IsLocalRing.maximalIdeal (Ob ℓ)).ne_top_iff_one.1
      (Ideal.IsMaximal.ne_top inferInstance) ((mem_Pm K).1 h1)

instance : CharP (Af K ⧸ Pm K) ℓ :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, mem_Pm]
    rw [show ((ℓ : Af K) : Ob ℓ) = ℓ from map_natCast (Af K).subtype ℓ]
    exact ell_mem)

instance : Algebra (ZMod ℓ) (Af K ⧸ Pm K) := ZMod.algebra _ ℓ

theorem fixed_algebraMap (g : Gal(PadicAlgCl ℓ/K)) (c : ℚ_[ℓ]) :
    g (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c :=
  (res K g).commutes c

/-- `c ∈ ℤ_ℓ` as an element of `Af K`. -/
def ιA (c : ℤ_[ℓ]) : Af K :=
  ⟨Ob.mk (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) (by
    have h := PadicAlgCl.norm_extends ℓ (c : ℚ_[ℓ])
    rw [h]; exact c.2), fun g =>
    Ob.ext (fixed_algebraMap K g c)⟩

theorem ιA_val (c : ℤ_[ℓ]) :
    ((ιA K c : Af K) : (Ob ℓ)).val = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c :=
  rfl

theorem mk_ιA (c : ℤ_[ℓ]) : Ideal.Quotient.mk (Pm K) (ιA K c) =
    algebraMap (ZMod ℓ) (Af K ⧸ Pm K) (PadicInt.toZMod c) := by
  rw [← ZMod.natCast_zmod_val (PadicInt.toZMod c), map_natCast, ← map_natCast
    (Ideal.Quotient.mk (Pm K)), Ideal.Quotient.eq, mem_Pm]
  apply mem_maximalIdeal_of_norm_lt
  have h := PadicInt.toZMod_spec c
  rw [ZMod.cast_eq_val, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h
  have e : (((ιA K c - ((PadicInt.toZMod c).val : Af K) : Af K) : (Ob ℓ))).val =
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ((c - ((PadicInt.toZMod c).val : ℤ_[ℓ]) : ℤ_[ℓ]) :
        ℚ_[ℓ]) := by
    have h1 : (((PadicInt.toZMod c).val : Af K) : (Ob ℓ)).val = ((PadicInt.toZMod c).val :
        PadicAlgCl ℓ) := map_natCast (valHom.comp (Af K).subtype) _
    rw [← valHom_apply, AddSubgroupClass.coe_sub, map_sub, valHom_apply, valHom_apply, ιA_val, h1,
      PadicInt.coe_sub, map_sub, PadicInt.coe_natCast, map_natCast]
  have h' := PadicAlgCl.norm_extends ℓ ((c - ((PadicInt.toZMod c).val : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ])
  rw [e, h']
  exact h

/-- A combination of elements of `Af K` with `𝔽_ℓ`-independent residues has the norm of its
largest coefficient. -/
theorem norm_sum_eq {ι : Type} [Fintype ι] (b : ι → Af K)
    (hb : LinearIndependent (ZMod ℓ) fun i => Ideal.Quotient.mk (Pm K) (b i))
    (c : ι → ℚ_[ℓ]) (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧
      ‖∑ i, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c i) * ((b i : (Ob ℓ))).val‖ = ‖c j‖ := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hc
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖c i‖
  have hcj : c j ≠ 0 := fun h => hi0 (norm_eq_zero.1
    (le_antisymm (by simpa [h] using hj i0) (norm_nonneg _)))
  let d : ι → ℤ_[ℓ] := fun i => ⟨c i / c j, by
    rw [norm_div]; exact div_le_one_of_le₀ (hj i) (norm_nonneg _)⟩
  let z : Af K := ∑ i, ιA K (d i) * b i
  have hz : z ∉ Pm K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    intro h
    have h' : ∑ i, PadicInt.toZMod (d i) • Ideal.Quotient.mk (Pm K) (b i) = 0 := by
      rw [← h]; simp only [z, map_sum, map_mul, mk_ιA, Algebra.smul_def]
    have := Fintype.linearIndependent_iff.1 hb _ h' j
    have hdj : d j = 1 := Subtype.ext (div_self hcj)
    rw [hdj, map_one] at this
    exact one_ne_zero this
  have hn := norm_eq_one_of_notMem ((mem_Pm K).not.1 hz)
  refine ⟨j, hcj, ?_⟩
  have e : ∑ i, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c i) * ((b i : (Ob ℓ))).val =
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c j) * ((z : (Ob ℓ))).val := by
    have hz' : ((z : (Ob ℓ))).val = ∑ i, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c i / c j) *
        ((b i : (Ob ℓ))).val := by
      change (valHom.comp (Af K).subtype) z = _
      simp only [z, map_sum, map_mul]
      rfl
    rw [hz', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcj]
  rw [e, norm_mul, hn, mul_one]
  exact PadicAlgCl.norm_extends ℓ (c j)

theorem val_mem (a : Af K) : ((a : (Ob ℓ))).val ∈ K := by
  have := (InfiniteGalois.mem_bot_iff_fixed (k := K) ((a : (Ob ℓ))).val).2
    fun σ => congrArg Ob.val (a.2 σ)
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 this
  rw [← hx]
  exact x.2

theorem norm_padic_pow (c : ℚ_[ℓ]) (hc : c ≠ 0) :
    ‖c‖ ^ ℓ = (ℓ : ℝ) ^ (-c.valuation * ℓ) := by
  rw [Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

/-- `ℓ · dim_{𝔽_ℓ}` of an independent family of residues is at most `[K : ℚ_ℓ]`, when `K` contains
an element `y` with `v_ℓ(y^ℓ) ∉ ℓℤ`: the `b_t y^k`, `k < ℓ`, are independent. -/
theorem ell_mul_card_le {y : PadicAlgCl ℓ} (hyK : y ∈ K) {m : ℤ} (hm : ¬ (ℓ : ℤ) ∣ m)
    (hy : ‖y‖ ^ ℓ = (ℓ : ℝ) ^ (-m)) [FiniteDimensional ℚ_[ℓ] K] (s : Finset (Af K ⧸ Pm K))
    (hs : LinearIndependent (ZMod ℓ) fun i : s => (i : Af K ⧸ Pm K)) :
    ℓ * s.card ≤ Module.finrank ℚ_[ℓ] K := by
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  let b : s → Af K := fun t => (Ideal.Quotient.mk_surjective (t : Af K ⧸ Pm K)).choose
  have hb' : (fun t => Ideal.Quotient.mk (Pm K) (b t)) = fun i : s => (i : Af K ⧸ Pm K) :=
    funext fun t => (Ideal.Quotient.mk_surjective (t : Af K ⧸ Pm K)).choose_spec
  have hb : LinearIndependent (ZMod ℓ) fun t => Ideal.Quotient.mk (Pm K) (b t) := hb' ▸ hs
  let v : s × Fin ℓ → K := fun p => ⟨((b p.1 : Ob ℓ)).val * y ^ (p.2 : ℕ),
    K.mul_mem (val_mem K _) (pow_mem hyK _)⟩
  have hv : LinearIndependent ℚ_[ℓ] v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    let T : Fin ℓ → PadicAlgCl ℓ := fun k =>
      (∑ t, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (g (t, k)) * ((b t : Ob ℓ)).val) * y ^ (k : ℕ)
    have hT : ∑ k, T k = 0 := by
      have hg' := congrArg (fun x : K => (x : PadicAlgCl ℓ)) hg
      simp only [IntermediateField.coe_sum, IntermediateField.coe_zero, Algebra.smul_def,
        IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply, v] at hg'
      rw [Fintype.sum_prod_type_right] at hg'
      simpa only [T, Finset.sum_mul, mul_assoc] using hg'
    have hnorm : ∀ k : Fin ℓ, (fun t => g (t, k)) ≠ 0 →
        ∃ z : ℤ, ‖T k‖ ^ ℓ = (ℓ : ℝ) ^ (z * ℓ - m * (k : ℕ)) := by
      intro k hk
      obtain ⟨j, hj, hSn⟩ := norm_sum_eq K b hb _ hk
      refine ⟨-(g (j, k)).valuation, ?_⟩
      rw [norm_mul, mul_pow, hSn, norm_padic_pow _ hj, norm_pow, ← pow_mul, mul_comm (k : ℕ) ℓ,
        pow_mul, hy, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity)]
      congr 1
      ring
    have hall : ∀ k : Fin ℓ, (fun t => g (t, k)) = 0 := by
      classical
      by_contra hne
      obtain ⟨k0, hk0⟩ := not_forall.1 hne
      let s' := Finset.univ.filter fun k : Fin ℓ => (fun t => g (t, k)) ≠ 0
      have hk0' : k0 ∈ s' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩
      have hsum : ∑ k ∈ s', T k = 0 := by
        rw [Finset.sum_filter_of_ne]
        · exact hT
        · intro k _ hk h0
          have h0' : ∀ t, g (t, k) = 0 := fun t => congrFun h0 t
          apply hk
          simp only [T, h0', map_zero, zero_mul, Finset.sum_const_zero]
      have hpw : Set.Pairwise (s' : Set (Fin ℓ)) fun i j => ‖T i‖ ≠ ‖T j‖ := by
        intro i hi j hj hij heq
        obtain ⟨zi, hzi⟩ := hnorm i (Finset.mem_filter.1 hi).2
        obtain ⟨zj, hzj⟩ := hnorm j (Finset.mem_filter.1 hj).2
        rw [heq, hzj] at hzi
        have he := zpow_right_injective₀ (by linarith : (0 : ℝ) < ℓ) hℓ.ne' hzi
        have hd : (ℓ : ℤ) ∣ m * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) :=
          ⟨zi - zj, by linear_combination he⟩
        rcases (Nat.prime_iff_prime_int.1 Fact.out).dvd_or_dvd hd with h | h
        · exact hm h
        · have hi' := i.isLt
          have hj' := j.isLt
          have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
          exact hij (Fin.ext (by omega))
      have hne0 : T k0 ≠ 0 := by
        obtain ⟨z, hz⟩ := hnorm k0 hk0
        intro h
        rw [h, norm_zero, zero_pow hℓ0] at hz
        exact (zpow_pos (by linarith) _).ne hz
      have := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨k0, hk0'⟩ hpw
      rw [hsum, norm_zero] at this
      have hle := Finset.le_sup' (fun i => ‖T i‖) hk0'
      rw [← this] at hle
      exact hne0 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
    intro p
    exact congrFun (hall p.2) p.1
  have := hv.fintype_card_le_finrank
  simpa [Fintype.card_prod, mul_comm] using this

/-- The residue map of `σ` on `𝒪_{ℚ̄_ℓ}^{Gal(ℚ̄_ℓ/K)}`. -/
def ψ (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :
    (Af K ⧸ Pm K) →ₐ[ZMod ℓ] (Ob ℓ ⧸ IsLocalRing.maximalIdeal (Ob ℓ)) :=
  let f : (Af K ⧸ Pm K) →+* (Ob ℓ ⧸ IsLocalRing.maximalIdeal (Ob ℓ)) := Ideal.Quotient.lift
    (Pm K) ((Ideal.Quotient.mk _).comp ((MulSemiringAction.toRingHom _ (Ob ℓ) σ).comp
      (Af K).subtype)) fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (smul_mem_maximalIdeal σ ha)
  { f with
    commutes' := fun r => RingHom.congr_fun (Subsingleton.elim
      (f.comp (algebraMap (ZMod ℓ) _)) (algebraMap (ZMod ℓ) _)) r }

/-- **No `I_ℓ`-fixed element `y` of `ℚ̄_ℓ` has `v_ℓ(y^ℓ) ∉ ℓℤ`**: the fixed field of `I_ℓ`
carries only integral valuations (the ramification input of `v`). -/
theorem false_of_inertia_fixed {y : PadicAlgCl ℓ} {m : ℤ} (hm : ¬ (ℓ : ℤ) ∣ m)
    (hy : ‖y‖ ^ ℓ = (ℓ : ℝ) ^ (-m)) (hI : ∀ σ ∈ inertia ℓ, σ y = y) : False := by
  have hℓ : ℓ.Prime := Fact.out
  let K := IntermediateField.adjoin ℚ_[ℓ] {y}
  have hyK : y ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hint : IsIntegral ℚ_[ℓ] y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional ℚ_[ℓ] K := IntermediateField.adjoin.finiteDimensional hint
  have hr : Module.rank (ZMod ℓ) (Af K ⧸ Pm K) ≤ (Module.finrank ℚ_[ℓ] K / ℓ : ℕ) :=
    rank_le fun s hs => (Nat.le_div_iff_mul_le hℓ.pos).2
      ((mul_comm _ _).trans_le (ell_mul_card_le K hyK hm hy s hs))
  have : Module.Finite (ZMod ℓ) (Af K ⧸ Pm K) :=
    Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  have hf := Module.finrank_le_of_rank_le hr
  have hcard : Fintype.card ((minpoly ℚ_[ℓ] y).rootSet (PadicAlgCl ℓ)) =
      Module.finrank ℚ_[ℓ] K := by
    rw [Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable ℚ_[ℓ] y)
      (IsAlgClosed.splits _), IntermediateField.adjoin.finrank hint]
  have hex : ∀ r : (minpoly ℚ_[ℓ] y).rootSet (PadicAlgCl ℓ),
      ∃ σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]), σ y = r := fun r =>
    minpoly.exists_algEquiv_of_root' hint.isAlgebraic
      ((Polynomial.mem_rootSet.1 r.2).2)
  choose σ hσ using hex
  have hinj : Function.Injective fun r => ψ K (σ r) := by
    intro r₁ r₂ h
    apply Subtype.ext
    rw [← hσ, ← hσ]
    refine apply_eq_apply_of_residue K hyK hI _ _ fun b hb => ?_
    rw [← Ideal.Quotient.eq]
    exact congrArg (fun φ : (Af K ⧸ Pm K) →ₐ[ZMod ℓ] _ =>
      φ (Ideal.Quotient.mk (Pm K) (⟨b, hb⟩ : Af K))) h
  have h1 := Nat.card_le_card_of_injective _ hinj
  have h2 := card_algHom_le_finrank (ZMod ℓ) (Af K ⧸ Pm K)
    (Ob ℓ ⧸ IsLocalRing.maximalIdeal (Ob ℓ))
  rw [Nat.card_eq_fintype_card, hcard] at h1
  have h3 : 0 < Module.finrank ℚ_[ℓ] K := Module.finrank_pos
  have h4 := Nat.div_lt_self h3 hℓ.one_lt
  omega

/-- `ℤ_ℓ → 𝔽_ℓ`, reduction mod `ℓ`. -/
instance algebraPadicIntZMod : Algebra ℤ_[ℓ] (ZMod ℓ) := PadicInt.toZMod.toAlgebra

theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[ℓ] → ZMod ℓ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, nhds_discrete (ZMod ℓ), Filter.tendsto_pure]
  filter_upwards [Metric.ball_mem_nhds x one_pos] with w hw
  have hk : w - x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    simpa [dist_eq_norm] using hw
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hk
  exact hk

/-- The cyclotomic character `χ : G_ℓ → ℤ_ℓ^×`, as a function to `ℤ_ℓ`. -/
def chi (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : ℤ_[ℓ] :=
  (cyclotomicCharacter (PadicAlgCl ℓ) ℓ (AlgEquiv.toRingEquiv σ) : ℤ_[ℓ])

/-- `σ(ζ) = ζ^{χ(σ)}` for an `ℓ`-th root of unity `ζ`. -/
theorem apply_eq_pow_chi (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) {ω : PadicAlgCl ℓ} (hω : ω ^ ℓ ^ 1 = 1) :
    σ ω = ω ^ (PadicInt.toZModPow 1 (chi σ)).val :=
  cyclotomicCharacter.spec ℓ (AlgEquiv.toRingEquiv σ) ω hω

theorem norm_of_addValuation {x : PadicAlgCl ℓ} {m : ℤ}
    (h : addValuation ℓ x = ((m : ℝ) : WithTop ℝ)) : ‖x‖ = (ℓ : ℝ) ^ (-m) := by
  have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hx : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  have h' : -Real.logb ℓ ‖x‖ = m := by
    simp only [addValuation, AddValuation.of_apply, hx, if_false] at h
    exact_mod_cast h
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← Real.rpow_logb (by linarith) hℓ.ne' hpos,
    show Real.logb ℓ ‖x‖ = ((-m : ℤ) : ℝ) by push_cast; linarith, Real.rpow_intCast]

theorem toZModPow_one_eq {u v : ℤ_[ℓ]} (h : PadicInt.toZMod u = PadicInt.toZMod v) :
    PadicInt.toZModPow 1 u = PadicInt.toZModPow 1 v := by
  have hk : u - v ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, h, sub_self]
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at hk

variable {ζ : ℕ → PadicAlgCl ℓ} (hζ : ∀ n, IsPrimitiveRoot (ζ n) (ℓ ^ n))

include hζ in
theorem zeta_pow_mod (n k : ℕ) : ζ n ^ (k % ℓ ^ n) = ζ n ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (ℓ ^ n)]
  rw [pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, mul_one]

include hζ in
theorem zeta_pow_val_add (n : ℕ) (u v : ZMod (ℓ ^ n)) :
    ζ n ^ (u + v).val = ζ n ^ u.val * ζ n ^ v.val := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  rw [ZMod.val_add, zeta_pow_mod hζ, pow_add]

variable (ℓ) in
/-- A compatible system of primitive `ℓⁿ`-th roots of unity in `ℚ̄_ℓ`: `ζ₀ = 1`, `ζ₁` a
primitive `ℓ`-th root of unity and `ζₙ₊₂` an `ℓ`-th root of `ζₙ₊₁`. -/
def roots : ℕ → PadicAlgCl ℓ
  | 0 => 1
  | 1 => (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl ℓ) ℓ).choose
  | n + 2 => (IsAlgClosed.exists_pow_nat_eq (roots (n + 1)) (Fact.out : ℓ.Prime).pos).choose

variable (ℓ) in
/-- `ζₙ₊₁^ℓ = ζₙ`. -/
theorem roots_pow_succ (n : ℕ) : roots ℓ (n + 1) ^ ℓ = roots ℓ n := by
  cases n with
  | zero =>
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl ℓ) ℓ).choose_spec.pow_eq_one
  | succ n => exact (IsAlgClosed.exists_pow_nat_eq (roots ℓ (n + 1))
      (Fact.out : ℓ.Prime).pos).choose_spec

variable (ℓ) in
/-- `ζₙ` is a primitive `ℓⁿ`-th root of unity. -/
theorem roots_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (roots ℓ n) (ℓ ^ n) := by
  have hℓ : ℓ.Prime := Fact.out
  induction n with
  | zero => simp [roots]
  | succ n ih =>
    cases n with
    | zero => simpa [roots] using
        (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl ℓ) ℓ).choose_spec
    | succ n =>
      have hpow : ∀ k, roots ℓ (n + 2) ^ (ℓ ^ (k + 1)) = roots ℓ (n + 1) ^ (ℓ ^ k) := fun k => by
        rw [pow_succ', pow_mul, roots_pow_succ]
      rw [IsPrimitiveRoot.iff_orderOf]
      refine Nat.eq_prime_pow_of_dvd_least_prime_pow hℓ (fun h => ?_) ?_
      · have h1 := orderOf_dvd_iff_pow_eq_one.1 h
        rw [hpow] at h1
        have h2 := ih.dvd_of_pow_eq_one _ h1
        exact absurd (Nat.le_of_dvd (pow_pos hℓ.pos _) h2)
          (not_le.2 (Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self n)))
      · rw [orderOf_dvd_iff_pow_eq_one, hpow]
        exact ih.pow_eq_one

open CategoryTheory CategoryTheory.Limits

/-- `χ mod ℓ` on `I_ℓ`. -/
def chiBar (σ : inertia ℓ) : ZMod ℓ := (inertiaTwist ℓ (ZMod ℓ)).ρ σ 1

theorem chiBar_eq (σ : inertia ℓ) :
    chiBar σ = PadicInt.toZMod (chi (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]))) := by
  rw [chiBar, inertiaTwist_ρ_apply, mul_one]
  rfl

theorem inertiaTwist_ρ_eq (σ : inertia ℓ) (r : ZMod ℓ) :
    (inertiaTwist ℓ (ZMod ℓ)).ρ σ r = chiBar σ * r := by
  rw [chiBar, inertiaTwist_ρ_apply, inertiaTwist_ρ_apply, mul_one]

theorem continuous_chiBar : Continuous (chiBar : inertia ℓ → ZMod ℓ) := by
  have h := cyclotomicCharacter.continuous ℓ ℚ_[ℓ] (PadicAlgCl ℓ)
  refine (continuous_toZMod.comp (Units.continuous_val.comp (h.comp
    continuous_subtype_val))).congr fun σ => ?_
  rw [chiBar_eq]
  rfl

/-- The action of `I_ℓ` on `𝔽_ℓ(1)` is continuous (`χ mod ℓ` is locally constant). -/
theorem continuous_inertiaTwist :
    Continuous fun p : inertia ℓ × inertiaTwist ℓ (ZMod ℓ) =>
      (inertiaTwist ℓ (ZMod ℓ)).ρ p.1 p.2 :=
  ((continuous_chiBar.comp continuous_fst).mul continuous_snd).congr fun p =>
    (inertiaTwist_ρ_eq p.1 p.2).symm

variable (ℓ) in
/-- The continuous cochain complex `C^•(I_ℓ, 𝔽_ℓ(1))`. -/
abbrev Cx := ContinuousCohomology.inhomogeneousCochains (inertiaTwist ℓ (ZMod ℓ))
  continuous_inertiaTwist

/-- `(d⁰ b)(σ) = χ(σ) b - b`. -/
theorem d_zero_one_apply (f : (Cx ℓ).X 0) (σ : inertia ℓ) :
    (show C(Fin 1 → inertia ℓ, ZMod ℓ) from ((Cx ℓ).d 0 1).hom f) (fun _ => σ) =
      chiBar σ * (show C(Fin 0 → inertia ℓ, ZMod ℓ) from f) finZeroElim -
        (show C(Fin 0 → inertia ℓ, ZMod ℓ) from f) finZeroElim := by
  have e : (show C(Fin 1 → inertia ℓ, ZMod ℓ) from ((Cx ℓ).d 0 1).hom f) (fun _ => σ) =
      (_root_.inhomogeneousCochains.d (inertiaTwist ℓ (ZMod ℓ)) 0).hom
        (show C(Fin 0 → inertia ℓ, ZMod ℓ) from f) (fun _ => σ) := rfl
  rw [e, _root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one, inertiaTwist_ρ_eq]
  have e1 : (fun i : Fin 0 => (fun _ : Fin 1 => σ) i.succ) = finZeroElim := Subsingleton.elim _ _
  have e2 : Fin.contractNth 0 (· * ·) (fun _ : Fin 1 => σ) = finZeroElim := Subsingleton.elim _ _
  simp only [e1, e2, Fin.isValue, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
  ring

/-- `(c, r)`: `c` is the cochain of the Kummer class of some `x ∈ ℚ̄_ℓ^{I_ℓ}` of valuation `m`,
`r = m mod ℓ`. -/
def IsKummer (ζ : ℕ → PadicAlgCl ℓ) (c : (Cx ℓ).X 1) (r : ZMod ℓ) : Prop :=
  ∃ (x : PadicAlgCl ℓ) (m : ℤ) (y : ℕ → PadicAlgCl ℓ) (a : inertia ℓ → ℤ_[ℓ])
    (z : (Cx ℓ).cycles 1),
    (∀ σ ∈ inertia ℓ, σ x = x) ∧ addValuation ℓ x = ((m : ℝ) : WithTop ℝ) ∧ y 0 = x ∧
    (∀ n, y (n + 1) ^ ℓ = y n) ∧
    (∀ (σ : inertia ℓ) (n : ℕ), (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (y n) =
      ζ n ^ (PadicInt.toZModPow n (a σ)).val * y n) ∧
    (∀ σ, (show C(Fin 1 → inertia ℓ, ZMod ℓ) from ((Cx ℓ).iCycles 1).hom z) (fun _ => σ) =
      algebraMap ℤ_[ℓ] (ZMod ℓ) (a σ)) ∧
    c = ((Cx ℓ).iCycles 1).hom z ∧ r = m

theorem isKummer_zero : IsKummer ζ 0 0 :=
  ⟨1, 0, fun _ => 1, 0, 0, fun σ _ => map_one σ, by simp, rfl, fun _ => one_pow _,
    fun σ n => by simp, fun σ => by rw [map_zero, Pi.zero_apply, map_zero]; rfl, by simp,
    by simp⟩

/-- The pairs `(Kummer cochain, valuation mod ℓ)`, an additive submonoid. -/
def kummerAddSubmonoid : AddSubmonoid ((Cx ℓ).X 1 × ZMod ℓ) where
  carrier := {p | IsKummer ζ p.1 p.2}
  zero_mem' := isKummer_zero
  add_mem' := by
    rintro ⟨c, r⟩ ⟨c', r'⟩ ⟨x, m, y, a, z, h1, h2, h3, h4, h5, h6, h7, h8⟩
      ⟨x', m', y', a', z', h1', h2', h3', h4', h5', h6', h7', h8'⟩
    refine ⟨x * x', m + m', y * y', a + a', z + z', fun σ hσ => by rw [map_mul, h1 σ hσ,
      h1' σ hσ], ?_, by simp [h3, h3'], fun n => by simp [mul_pow, h4, h4'], fun σ n => ?_,
      fun σ => ?_, ?_, ?_⟩
    · rw [AddValuation.map_mul, h2, h2']
      push_cast
      rfl
    · simp only [Pi.mul_apply, Pi.add_apply, map_mul, h5, h5', map_add,
        zeta_pow_val_add hζ]
      ring
    · simp only [map_add, Pi.add_apply]
      exact congrArg₂ (· + ·) (h6 σ) (h6' σ)
    · exact (congrArg₂ (· + ·) h7 h7').trans (map_add _ _ _).symm
    · exact (congrArg₂ (· + ·) h8 h8').trans (by push_cast; rfl)

/-- The pairs `(Kummer cochain, valuation mod ℓ)`, a subspace. -/
def kummerSubmodule : Submodule (ZMod ℓ) ((Cx ℓ).X 1 × ZMod ℓ) :=
  { kummerAddSubmonoid hζ with
    smul_mem' := fun t p hp => by
      rw [← ZMod.natCast_zmod_val t, Nat.cast_smul_eq_nsmul]
      exact AddSubmonoid.nsmul_mem (kummerAddSubmonoid hζ) hp _ }

include hζ in
/-- A Kummer class that is a coboundary has valuation `≡ 0 mod ℓ`: if `a ≡ (χ - 1) b`, then
`y₁ ζ₁^{-b}` is `I_ℓ`-fixed with `ℓ`-th power `x`. -/
theorem isKummer_coboundary {c : (Cx ℓ).X 1} {r : ZMod ℓ} (h : IsKummer ζ c r)
    (f : (Cx ℓ).X 0) (hc : c = ((Cx ℓ).d 0 1).hom f) : r = 0 := by
  obtain ⟨x, m, y, a, z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hℓ : ℓ.Prime := Fact.out
  set b : ZMod ℓ := (show C(Fin 0 → inertia ℓ, ZMod ℓ) from f) finZeroElim
  have hval : ∀ σ : inertia ℓ, PadicInt.toZMod (a σ) = chiBar σ * b - b := fun σ =>
    (h6 σ).symm.trans (by rw [← d_zero_one_apply, ← hc, h7])
  let B : ℤ_[ℓ] := (b.val : ℤ_[ℓ])
  have hB : PadicInt.toZMod B = b := by rw [map_natCast, ZMod.natCast_zmod_val]
  let E : ℤ_[ℓ] → PadicAlgCl ℓ := fun u => ζ 1 ^ (PadicInt.toZModPow 1 u).val
  have hE1 : ζ 1 ^ ℓ ^ 1 = 1 := (hζ 1).pow_eq_one
  have hEadd : ∀ u v, E (u + v) = E u * E v := fun u v => by
    simp only [E, map_add, zeta_pow_val_add hζ]
  have hEne : ∀ u, E u ≠ 0 := fun u =>
    pow_ne_zero _ ((hζ 1).ne_zero (pow_ne_zero _ hℓ.ne_zero))
  have hσE : ∀ σ : inertia ℓ, (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (E B) = E (a σ) * E B := by
    intro σ
    have : NeZero (ℓ ^ 1) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    have hc' : PadicInt.toZMod (chi (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) * B) =
        PadicInt.toZMod (a σ + B) := by
      rw [map_mul, map_add, hB, hval, ← chiBar_eq]
      ring
    rw [← hEadd, map_pow, apply_eq_pow_chi _ hE1, ← pow_mul, ← zeta_pow_mod hζ,
      ← ZMod.val_mul, ← map_mul, toZModPow_one_eq hc']
  have hfix : ∀ σ ∈ inertia ℓ, σ (y 1 / E B) = y 1 / E B := by
    intro σ hσ
    rw [map_div₀, h5 ⟨σ, hσ⟩ 1, hσE ⟨σ, hσ⟩, mul_div_mul_left _ _ (hEne _)]
  have hpow : (y 1 / E B) ^ ℓ = x := by
    have hE1' : ζ 1 ^ ℓ = 1 := by simpa using hE1
    have hEB : E B ^ ℓ = 1 := by
      simp only [E]
      rw [← pow_mul, mul_comm, pow_mul, hE1', one_pow]
    rw [div_pow, h4 0, h3, hEB, div_one]
  have hnorm : ‖y 1 / E B‖ ^ ℓ = (ℓ : ℝ) ^ (-m) := by
    rw [← norm_pow, hpow]
    exact norm_of_addValuation h2
  have hdvd : (ℓ : ℤ) ∣ m := by
    by_contra hm
    exact false_of_inertia_fixed hm hnorm hfix
  rw [h8]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).2 hdvd

/-- Kummer pairs and the coboundaries `(d⁰ f, 0)`. -/
def relSubmodule : Submodule (ZMod ℓ) ((Cx ℓ).X 1 × ZMod ℓ) :=
  kummerSubmodule hζ ⊔ (LinearMap.range ((Cx ℓ).d 0 1).hom).map (LinearMap.inl (ZMod ℓ) _ _)

theorem not_mem_relSubmodule : ((0 : (Cx ℓ).X 1), (1 : ZMod ℓ)) ∉ relSubmodule hζ := by
  intro h
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_map.1 hq
  have h1 : p.1 = ((Cx ℓ).d 0 1).hom (-f) := by
    have := congrArg Prod.fst hpq
    simp only [Prod.fst_add, LinearMap.inl_apply] at this
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left this
  have h2 : p.2 = 1 := by
    have := congrArg Prod.snd hpq
    simpa using this
  have := isKummer_coboundary hζ hp (-f) h1
  rw [h2] at this
  exact one_ne_zero this

include hζ in
theorem exists_form : ∃ ψ : (Cx ℓ).X 1 →ₗ[ZMod ℓ] ZMod ℓ,
    (∀ c r, IsKummer ζ c r → ψ c = r) ∧ ∀ f, ψ (((Cx ℓ).d 0 1).hom f) = 0 := by
  obtain ⟨F, hF1, hF2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (not_mem_relSubmodule hζ) inferInstance
  have hF : ∀ q ∈ relSubmodule hζ, F q = 0 := fun q hq =>
    (Submodule.eq_bot_iff _).1 hF2 (F q) ⟨q, hq, rfl⟩
  refine ⟨-(F (0, 1))⁻¹ • (F ∘ₗ LinearMap.inl (ZMod ℓ) _ _), fun c r h => ?_, fun f => ?_⟩
  · have h0 := hF (c, r) (Submodule.mem_sup_left h)
    have e : (c, r) = (c, 0) + r • ((0 : (Cx ℓ).X 1), (1 : ZMod ℓ)) := by simp
    rw [e, map_add, map_smul, smul_eq_mul] at h0
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
    rw [eq_neg_of_add_eq_zero_left h0]
    field_simp
  · have h0 := hF (((Cx ℓ).d 0 1).hom f, 0)
      (Submodule.mem_sup_right (Submodule.mem_map.2 ⟨_, ⟨f, rfl⟩, rfl⟩))
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul, h0,
      mul_zero]

/-- The linear form `ψ` on cochains, as a morphism. -/
def vForm : (Cx ℓ).X 1 ⟶ ModuleCat.of (ZMod ℓ) (ZMod ℓ) :=
  ModuleCat.ofHom (exists_form hζ).choose

theorem toCycles_vForm : (Cx ℓ).toCycles 0 1 ≫ (Cx ℓ).iCycles 1 ≫ vForm hζ = 0 := by
  rw [← Category.assoc, HomologicalComplex.toCycles_i]
  ext f
  exact (exists_form hζ).choose_spec.2 f

/-- The linear form on `H¹(I_ℓ, 𝔽_ℓ(1))` induced by `exists_form`. -/
def valuationForm : inhomogeneousCohomology (inertiaTwist ℓ (ZMod ℓ))
    continuous_inertiaTwist 1 ⟶ ModuleCat.of (ZMod ℓ) (ZMod ℓ) :=
  ((Cx ℓ).homologyIsCokernel 0 1 (by simp)).desc (CokernelCofork.ofπ _ (toCycles_vForm hζ))

theorem valuationForm_π (z : (Cx ℓ).cycles 1) :
    (valuationForm hζ).hom (((Cx ℓ).homologyπ 1).hom z) =
      (exists_form hζ).choose (((Cx ℓ).iCycles 1).hom z) := by
  have h := ((Cx ℓ).homologyIsCokernel 0 1 (by simp)).fac
    (CokernelCofork.ofπ _ (toCycles_vForm hζ)) WalkingParallelPair.one
  exact congrArg (fun g => g.hom z) h

/-- The valuation map `v : H¹(I_ℓ, 𝔽_ℓ(1)) → 𝔽_ℓ` for a compatible system `ζ`: the Kummer class
of `x ∈ ℚ̄_ℓ^{I_ℓ}` with `v_ℓ(x) = m` goes to `m mod ℓ`. -/
def valuationMapOf (hζ' : ∀ n, ζ (n + 1) ^ ℓ = ζ n) :
    ValuationMap continuous_inertiaTwist ζ hζ hζ' where
  toLinearMap := (valuationForm hζ).hom
  map_kummer x m y a z hx hm hy0 hy ha hz := by
    rw [valuationForm_π]
    exact (exists_form hζ).choose_spec.1 _ _ ⟨x, m, y, a, z, hx, hm, hy0, hy, ha, hz, rfl, rfl⟩

/-- **A genuine valuation map at an odd prime** (DDT §2.4, p. 65, with `ℓ = 3`, `R = 𝔽_3 = O/λ`
discrete, `I_3` acting on `𝔽_3(1)` by the non-trivial `χ mod 3`, `ζ` a compatible system of
primitive `3ⁿ`-th roots of unity): `v : H¹(I_3, 𝔽_3(1)) → 𝔽_3` sends the Kummer class of every
`x ∈ ℚ̄_3^{I_3}` with `v_3(x) = m ∈ ℤ` to `m mod 3` (so the class of `3` to `1 ≠ 0`). Well
defined by `isKummer_coboundary` and `false_of_inertia_fixed`.
Catalogue: nt-def-valuation-map-v-on-h-1-i-r-1. -/
def valuationMapThree_prepWitness : ValuationMap continuous_inertiaTwist (roots 3)
    (roots_isPrimitiveRoot 3) (roots_pow_succ 3) :=
  valuationMapOf (roots_isPrimitiveRoot 3) (roots_pow_succ 3)

end PadicAlgCl.LCWitness

