/-
Dual Weyl modules of the restricted quantum group: the counit and weights that are not dominant.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDualWeyl
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.Ribbon.WeylSpan
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# The counit, and dual Weyl modules of weights that are not dominant

Let `U` be the restricted quantum group at a unit `ζ` of a commutative ring `B`, `I(x)` the
module coinduced from the character `x` of the negative quantum Borel subalgebra and `∇(x)` the
dual Weyl module inside it.

* `CoinducedModule.counit`: the counit of `U` is an element of `I(0)` on which `U` acts through
  the counit (`CoinducedModule.smul_counit`); it lies in `∇(0)`
  (`CoinducedModule.counit_mem_dualWeylModule`).
* `isDominant_of_ne_bot`: in finite type over a field of characteristic zero, if `I(x)` has a
  nonzero submodule that is finite-dimensional and of type 1, then `x` is dominant.  Such a
  submodule has a vector `f` of a maximal weight, which generates a quotient of a Weyl module;
  the evaluation kills the images of the divided powers `F_i^(r)`, `r ≠ 0`, so it does not kill
  `f`, and then the weight of `f` is `x`.
* `dualWeylModule_eq_bot_of_not_isDominant`: so `∇(x) = 0` when `x` is not dominant.
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

namespace DualWeylModule.CoinducedModule

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The counit of the restricted quantum group, the algebra map `U → B` that kills the divided
powers `E_i^(r)`, `F_i^(r)`, `r ≠ 0`, sends `K_μ` to `1` and `[K_i; c choose t]` to
`[c choose t]`, as an element of the module coinduced from the weight `0`. -/
noncomputable def counit : CoinducedModule C B ζ 0 :=
  ⟨(weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl)).toLinearMap,
    fun i r hr y => by
      change weightHom (RootDatum.rootLattice C) B ζ 0 _ (F _ B ζ i r * y) = 0
      rw [map_mul, weightHom_F _ B ζ 0 _ i hr, zero_mul],
    fun μ y => by
      change weightHom (RootDatum.rootLattice C) B ζ 0 _ (K _ B ζ μ * y) =
        _ * weightHom (RootDatum.rootLattice C) B ζ 0 _ y
      have h : C.weight 0 = 0 := by
        ext i
        simp [CartanDatum.weight]
      rw [map_mul, weightHom_K, h],
    fun i c t y => by
      change weightHom (RootDatum.rootLattice C) B ζ 0 _ (kBinomial _ B ζ i c t * y) =
        _ * weightHom (RootDatum.rootLattice C) B ζ 0 _ y
      rw [map_mul, weightHom_kBinomial, Pi.zero_apply, zero_add]⟩

/-- The element `counit C B ζ` of the coinduced module of the character `0` sends `u` to its image
under the homomorphism `weightHom` of the weight `0`. -/
theorem counit_apply (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    (counit C B ζ).1 u = weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl) u :=
  rfl

/-- The evaluation of the element `counit C B ζ` of the coinduced module is `1`. -/
theorem eval_counit : eval C B ζ 0 (counit C B ζ) = 1 :=
  map_one (weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl))

/-- The restricted quantum group acts on the counit through the counit. -/
theorem smul_counit (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    u • counit C B ζ =
      weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl) u • counit C B ζ :=
  Subtype.ext (LinearMap.ext fun y => by
    rw [smul_apply, base_smul_apply, counit_apply, counit_apply, map_mul, mul_comm])

/-- The restricted quantum group acts through the counit on the submodule that the counit
generates. -/
theorem smul_eq_of_mem_span_counit {f : CoinducedModule C B ζ 0}
    (hf : f ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ) {counit C B ζ})
    (u : RestrictedUq (RootDatum.rootLattice C) B ζ) :
    u • f = weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl) u • f := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rw [smul_smul, smul_counit, smul_counit, map_mul, mul_smul, smul_comm]

/-- The counit lies in the dual Weyl module of highest weight `0`. -/
theorem counit_mem_dualWeylModule : counit C B ζ ∈ DualWeylModule C B ζ 0 := by
  refine le_dualWeylModule
    (N := Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ) {counit C B ζ}) ?_ ?_
    (Submodule.subset_span rfl)
  · refine Module.Finite.of_surjective (LinearMap.toSpanSingleton B _
      (⟨counit C B ζ, Submodule.subset_span rfl⟩ : Submodule.span
        (RestrictedUq (RootDatum.rootLattice C) B ζ) {counit C B ζ})) ?_
    rintro ⟨f, hf⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨weightHom (RootDatum.rootLattice C) B ζ 0 (fun _ => rfl) a, Subtype.ext ?_⟩
    exact (smul_counit C B ζ a).symm
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 0))
    rintro ⟨f, hf⟩ - i
    refine ⟨Subtype.ext ?_, fun t => Subtype.ext ?_⟩
    · refine (smul_eq_of_mem_span_counit C B ζ hf _).trans ?_
      rw [weightHom_K]
      simp only [AddMonoidHom.zero_apply, Pi.zero_apply, zpow_zero]
      rfl
    · refine (smul_eq_of_mem_span_counit C B ζ hf _).trans ?_
      rw [weightHom_kBinomial]
      rfl

end DualWeylModule.CoinducedModule

section FiniteType

open Tilting

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ} {x : I → ℤ}

/-- In finite type over a field of characteristic zero: if the module coinduced from the
character `x` has a nonzero submodule that is finite-dimensional and of type 1, then `x` is
dominant. -/
theorem isDominant_of_ne_bot (hC : C.IsFiniteType)
    {N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (CoinducedModule C k ζ x)}
    (hfin : Module.Finite k N)
    (h1 : IsTypeOne (Algebra.lsmul k k N :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k N))
    (hN : N ≠ ⊥) : C.IsDominant x := by
  have hnt : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN
  obtain ⟨y, hy, hmax⟩ := exists_maximal_weight_of_isFiniteType C ζ hC h1
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hy
  obtain ⟨hdom, φ, hφ, hφv⟩ :=
    isDominant_and_exists_isRepHom_weylModule_of_maximal C ζ hC hf hmax hf0
  -- the evaluation does not kill `f`
  have hev : CoinducedModule.eval C k ζ x (f : CoinducedModule C k ζ x) ≠ 0 := by
    intro h0
    let l : WeylModule C k ζ y →ₗ[k] k :=
      (CoinducedModule.eval C k ζ x ∘ₗ (N.subtype.restrictScalars k)) ∘ₗ φ
    have hP : LinearMap.ker l = ⊤ := by
      refine WeylModule.eq_top_of_forall_F_apply_mem C ζ y ?_ fun i r w hw => ?_
      · rw [LinearMap.mem_ker]
        change CoinducedModule.eval C k ζ x ((φ (WeylModule.highestWeightVector C k ζ y) : N) :
          CoinducedModule C k ζ x) = 0
        rw [hφv, h0]
      · rw [LinearMap.mem_ker] at hw ⊢
        have h2 : φ (WeylModule.action C k ζ y (F (RootDatum.rootLattice C) k ζ i r) w) =
            F (RootDatum.rootLattice C) k ζ i r • φ w := LinearMap.congr_fun (hφ _) w
        change CoinducedModule.eval C k ζ x ((φ (WeylModule.action C k ζ y
          (F (RootDatum.rootLattice C) k ζ i r) w) : N) : CoinducedModule C k ζ x) = 0
        rw [h2]
        by_cases hr : r = 0
        · subst hr
          rw [F_zero, one_smul]
          exact hw
        · exact CoinducedModule.eval_F_smul i hr _
    refine hf0 (Subtype.ext (CoinducedModule.eq_zero_of_forall_eval_smul fun u => ?_))
    have h2 : φ (WeylModule.action C k ζ y u (WeylModule.highestWeightVector C k ζ y)) =
        u • φ (WeylModule.highestWeightVector C k ζ y) := LinearMap.congr_fun (hφ _) _
    rw [hφv] at h2
    have h3 : WeylModule.action C k ζ y u (WeylModule.highestWeightVector C k ζ y) ∈
        LinearMap.ker l := by
      rw [hP]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at h3
    change CoinducedModule.eval C k ζ x ((φ (WeylModule.action C k ζ y u
      (WeylModule.highestWeightVector C k ζ y)) : N) : CoinducedModule C k ζ x) = 0 at h3
    rw [h2] at h3
    exact h3
  -- hence the weight of `f` is `x`
  have hyx : y = x := by
    by_contra hne
    obtain ⟨j, hj⟩ := cartanCharacter_separated C ζ hne
    refine hj ?_
    rcases j with i | ⟨i, t⟩
    · have h2 := congrArg (fun g : N => CoinducedModule.eval C k ζ x (g : CoinducedModule C k ζ x))
        (hf i).1
      change CoinducedModule.eval C k ζ x (K (RootDatum.rootLattice C) k ζ
        ((RootDatum.rootLattice C).root i) • (f : CoinducedModule C k ζ x)) =
          CoinducedModule.eval C k ζ x ((((ζ ^ C.d i) ^ y i : kˣ) : k) •
            (f : CoinducedModule C k ζ x)) at h2
      rw [CoinducedModule.eval_K_smul, map_smul, smul_eq_mul, WeylModule.weight_root,
        zpow_mul, zpow_natCast] at h2
      exact (mul_right_cancel₀ hev h2).symm
    · have h2 := congrArg (fun g : N => CoinducedModule.eval C k ζ x (g : CoinducedModule C k ζ x))
        ((hf i).2 t)
      change CoinducedModule.eval C k ζ x (kBinomial (RootDatum.rootLattice C) k ζ i 0 t •
        (f : CoinducedModule C k ζ x)) =
          CoinducedModule.eval C k ζ x (qBinomialInt (ζ ^ C.d i) (y i) t •
            (f : CoinducedModule C k ζ x)) at h2
      rw [CoinducedModule.eval_kBinomial_smul, map_smul, smul_eq_mul, add_zero] at h2
      exact (mul_right_cancel₀ hev h2).symm
  rw [← hyx]
  exact hdom

/-- In finite type over a field of characteristic zero, the dual Weyl module of a weight that
is not dominant is zero. -/
theorem dualWeylModule_eq_bot_of_not_isDominant (hC : C.IsFiniteType)
    (hx : ¬ C.IsDominant x) : DualWeylModule C k ζ x = ⊥ :=
  eq_bot_iff.2 (dualWeylModule_le fun N hfin h1 => by
    by_contra hne
    exact hx (isDominant_of_ne_bot hC hfin h1 fun h0 => hne (h0 ▸ le_rfl)))

end FiniteType

end RestrictedUq

end QuantumGroup
