import Canon.Lemmas.StandardForms.QuasiHopfIntegrals.FreeGenerator
import Canon.Lemmas.StandardForms.QuasiHopfIntegrals.Invariants
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The dimension of the spaces of integrals of a quasi-Hopf algebra

Let `Q` be a quasi-bialgebra on an algebra `H` of finite dimension `n` over a field, with an
antipode. The space of endomorphisms of `H` is, as a representation, free on `n` generators, so
its invariants have dimension `n` times that of the left integrals; they also correspond to the
elements of `H`. So the left integrals form a line
(`StandardForms.QuasiHopfIntegrals.finrank_leftIntegrals`), which a bijective antipode carries
onto the right integrals (`StandardForms.QuasiHopfIntegrals.finrank_rightIntegrals`).
-/

open TensorProduct

namespace StandardForms.QuasiHopfIntegrals

open Hopf

universe u v

set_option maxSynthPendingDepth 2

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
  (Q : QuasiBialgebra k H) {S : H →ₗ[k] H} {α β : H}

/-- The equivariant map from the free module of rank `n = dim H` to the endomorphisms of `H`,
for the generators `p • (y ↦ b.coord i y • 1)`. -/
noncomputable def freeToEnd (S : H →ₗ[k] H) (β : H) :
    (Fin (Module.finrank k H) → H) →ₗ[k] Module.End k H :=
  ∑ i, LinearMap.applyₗ ((((Module.finBasis k H).coord i).smulRight (1 : H) : Module.End k H))
    ∘ₗ conjTwo S ∘ₗ LinearMap.mulRight k (contractLast S β Q.associator⁻¹.val) ∘ₗ
      Q.comul.toLinearMap ∘ₗ LinearMap.proj i

/-- The value of `freeToEnd`. -/
theorem freeToEnd_apply (v : Fin (Module.finrank k H) → H) :
    freeToEnd Q S β v = ∑ i, conjTwo S (Q.comul (v i) * contractLast S β Q.associator⁻¹.val)
      (((Module.finBasis k H).coord i).smulRight (1 : H)) := by
  simp [freeToEnd, LinearMap.sum_apply]

/-- The map `freeToEnd` is equivariant. -/
theorem freeToEnd_smul (hS : ∀ a b : H, S (a * b) = S b * S a) (h : H)
    (v : Fin (Module.finrank k H) → H) :
    freeToEnd Q S β (fun i => h * v i) = conjTwo S (Q.comul h) (freeToEnd Q S β v) := by
  simp only [freeToEnd_apply, map_sum, map_mul, mul_assoc, conjTwo_mul hS]

/-- The map `freeToEnd` is bijective. -/
theorem freeToEnd_bijective (hQ : Q.IsAntipode S α β) :
    Function.Bijective (freeToEnd Q S β) := by
  set b := Module.finBasis k H with hb
  set p := contractLast S β Q.associator⁻¹.val with hp
  have hgen : ∀ (a : H) (ψ : Module.Dual k H),
      conjTwo S (Q.comul a * p) (ψ.smulRight (1 : H)) ∈ (freeToEnd Q S β).range := by
    intro a ψ
    have hψ : ψ.smulRight (1 : H) = ∑ j, ψ (b j) • (b.coord j).smulRight (1 : H) := by
      refine b.ext fun i => ?_
      simp [LinearMap.sum_apply, Finsupp.single_apply]
    rw [hψ, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ⟨Pi.single j a, ?_⟩
    rw [freeToEnd_apply, Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp [hb, hp]
  have hbase : ∀ (z : H ⊗[k] H) (ψ : Module.Dual k H),
      conjTwo S z (ψ.smulRight (1 : H)) ∈ (freeToEnd Q S β).range := by
    intro z ψ
    obtain ⟨t, rfl⟩ := comulMulTmul_surjective Q hQ z
    induction t with
    | zero => simp
    | tmul a c =>
      have hc : conjTwo S ((1 : H) ⊗ₜ[k] c) (ψ.smulRight (1 : H)) =
          (ψ ∘ₗ LinearMap.mulLeft k (S c)).smulRight (1 : H) := by
        ext y
        simp [conjTwo_tmul]
      rw [comulMulTmul_tmul, conjTwo_mul hQ.2.1, hc]
      exact hgen a _
    | add t t' ht ht' =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ht ht'
  have hsurj : Function.Surjective (freeToEnd Q S β) := fun f => by
    have hf : f = ∑ i, (b.coord i).smulRight (f (b i)) := by
      refine b.ext fun i => ?_
      simp [LinearMap.sum_apply, Finsupp.single_apply]
    rw [← LinearMap.mem_range, hf]
    refine Submodule.sum_mem _ fun i _ => ?_
    convert hbase (f (b i) ⊗ₜ[k] (1 : H)) (b.coord i) using 1
    ext y
    simp [conjTwo_tmul, hQ.1]
  refine ⟨?_, hsurj⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
  rw [Module.finrank_pi_fintype, Module.finrank_linearMap]
  simp

/-- The left integrals of a finite-dimensional quasi-bialgebra with an antipode form a
line. -/
theorem finrank_leftIntegrals (hQ : Q.IsAntipode S α β) :
    Module.finrank k Q.counit.leftIntegrals = 1 := by
  have : Nontrivial H := Q.counit.toRingHom.domain_nontrivial
  obtain ⟨-, hS, -, hβ, hmid, -⟩ := id hQ
  have hbij := freeToEnd_bijective Q hQ
  let B : (Fin (Module.finrank k H) → Q.counit.leftIntegrals) →ₗ[k] Module.End k H :=
    freeToEnd Q S β ∘ₗ Q.counit.leftIntegrals.subtype.compLeft _
  have hB : Function.Injective B :=
    hbij.1.comp fun v w h => funext fun i => Subtype.ext (congrFun h i)
  have hrange : B.range = (mulBetween (k := k) β).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine exists_mulBetween_eq Q hQ fun h => ?_
      calc conjTwo S (Q.comul h) (B v)
          = freeToEnd Q S β (fun i => h * (v i : H)) := (freeToEnd_smul Q hS h _).symm
        _ = freeToEnd Q S β (Q.counit h • fun i => (v i : H)) := by
            congr 1
            exact funext fun i => (v i).2 h
        _ = Q.counit h • B v := map_smul _ _ _
    · rintro _ ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := hbij.2 (mulBetween β a)
      have hmem : ∀ i, v i ∈ Q.counit.leftIntegrals := fun i h => by
        have : (fun j => h * v j) = Q.counit h • v :=
          hbij.1 (by rw [freeToEnd_smul Q hS, map_smul, hv, conjTwo_comul_mulBetween Q hβ])
        exact congrFun this i
      exact ⟨fun i => ⟨v i, hmem i⟩, hv⟩
  have h1 := LinearMap.finrank_range_of_inj hB
  rw [hrange, LinearMap.finrank_range_of_inj (mulBetween_injective Q hmid),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  exact (Nat.mul_eq_left Module.finrank_pos.ne').1 h1.symm

omit [FiniteDimensional k H] in
/-- The counit is unchanged by an antipode. -/
theorem counit_antipode (hQ : Q.IsAntipode S α β) (a : H) : Q.counit (S a) = Q.counit a := by
  obtain ⟨-, -, hα, -, hmid, -⟩ := hQ
  have hne : Q.counit α ≠ 0 := fun h0 => by
    have key : ∀ z : (H ⊗[k] H) ⊗[k] H,
        Q.counit (mulInsertThree LinearMap.id β S α LinearMap.id z) = 0 := by
      intro z
      induction z with
      | zero => simp
      | tmul w c => simp [mulInsertThree_tmul_right, h0]
      | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
    have := key Q.associator.val
    rw [hmid, map_one] at this
    exact one_ne_zero this
  have key : ∀ z : H ⊗[k] H, Q.counit (mulInsertTwo S α LinearMap.id z) =
      Q.counit (S (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit z))) * Q.counit α := by
    intro z
    induction z with
    | zero => simp
    | tmul s t => simp [mul_comm, mul_left_comm]
    | add z z' hz hz' => simp only [map_add, add_mul, hz, hz']
  have h := key (Q.comul a)
  rw [hα, Q.comul_counit, map_smul, smul_eq_mul] at h
  exact (mul_right_cancel₀ hne h).symm

/-- A bijective antipode carries the left integrals onto the right integrals, so these form a
line too. -/
theorem finrank_rightIntegrals (hQ : Q.IsAntipode S α β) (hbij : Function.Bijective S) :
    Module.finrank k Q.counit.rightIntegrals = 1 := by
  have hmap : Q.counit.leftIntegrals.map S = Q.counit.rightIntegrals := by
    refine le_antisymm ?_ fun Γ hΓ => ?_
    · rintro _ ⟨Λ, hΛ, rfl⟩ x
      obtain ⟨y, rfl⟩ := hbij.2 x
      rw [← hQ.2.1, hΛ y, map_smul, counit_antipode Q hQ]
    · obtain ⟨Λ, rfl⟩ := hbij.2 Γ
      refine ⟨Λ, fun y => hbij.1 ?_, rfl⟩
      rw [hQ.2.1, hΓ (S y), map_smul, counit_antipode Q hQ]
  rw [← hmap, ← finrank_leftIntegrals Q hQ]
  exact (Submodule.equivMapOfInjective S hbij.1 _).finrank_eq.symm

end StandardForms.QuasiHopfIntegrals
