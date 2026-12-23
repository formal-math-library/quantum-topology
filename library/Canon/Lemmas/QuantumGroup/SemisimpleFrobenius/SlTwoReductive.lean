/-
The two presentations of the enveloping algebra of sl(2).
-/
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples

/-!
# `U(𝔰𝔩₂)` of the Cartan datum and of the root datum of `SL₂`

* `QuantumGroup.CartanDatum.exists_algEquiv_sl2`: the enveloping algebra of Serre's presentation
  of type `A₁` and that of the Lie algebra of the root datum of `SL₂` are isomorphic, Chevalley
  generator to Chevalley generator.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

open ReductiveDatum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The enveloping algebras of type `A₁` and of the root datum of `SL₂` are isomorphic, generator
to generator. -/
theorem exists_algEquiv_sl2 :
    ∃ Φ : (typeA 1).Enveloping ≃ₐ[ℂ] sl2.envelopingAlgebra ℂ,
      (∀ i, Φ (Enveloping.e (typeA 1) i) = envelopingAlgebra.ι sl2 ℂ (lieAlgebra.e sl2 ℂ i)) ∧
        ∀ i, Φ (Enveloping.f (typeA 1) i) = envelopingAlgebra.ι sl2 ℂ (lieAlgebra.f sl2 ℂ i) := by
  have h2 : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => Gauge.cartanA_one_apply i j
  have hbr : ∀ x y : sl2.lieAlgebra ℂ, envelopingAlgebra.ι sl2 ℂ x * envelopingAlgebra.ι sl2 ℂ y -
      envelopingAlgebra.ι sl2 ℂ y * envelopingAlgebra.ι sl2 ℂ x =
        envelopingAlgebra.ι sl2 ℂ ⁅x, y⁆ := fun x y =>
    ((UniversalEnvelopingAlgebra.ι ℂ).map_lie x y).symm
  have hs : ∀ (c : ℂ) (x : sl2.lieAlgebra ℂ),
      envelopingAlgebra.ι sl2 ℂ (c • x) = c • envelopingAlgebra.ι sl2 ℂ x := fun c x =>
    (UniversalEnvelopingAlgebra.ι ℂ).map_smul c x
  have hr : ∀ i, ((sl2.coroot 0) (sl2.root i) : ℤ) = 2 := fun _ => rfl
  obtain ⟨φ, hH, hE, hF⟩ := Enveloping.exists_lift (typeA 1)
    (fun _ => envelopingAlgebra.ι sl2 ℂ (lieAlgebra.h sl2 ℂ (sl2.coroot 0)))
    (fun i => envelopingAlgebra.ι sl2 ℂ (lieAlgebra.e sl2 ℂ i))
    (fun i => envelopingAlgebra.ι sl2 ℂ (lieAlgebra.f sl2 ℂ i))
    (fun i j => sub_self _)
    (fun i j => by
      rw [if_pos (Subsingleton.elim i j), Subsingleton.elim i 0, Subsingleton.elim j 0, hbr,
        lieAlgebra.lie_e_f])
    (fun i j => by
      rw [h2, hbr, lieAlgebra.lie_h_e, hr, hs, Int.cast_smul_eq_zsmul])
    (fun i j => by
      rw [h2, hbr, lieAlgebra.lie_h_f, hr, ← Int.cast_smul_eq_zsmul ℂ, ← hs]
      exact (UniversalEnvelopingAlgebra.ι ℂ).map_neg _)
    (fun i j => by rw [h2, Subsingleton.elim j i]; simp)
    (fun i j => by rw [h2, Subsingleton.elim j i]; simp)
  let H := Enveloping.h (typeA 1) 0
  let h' : (ℤ →+ ℤ) →+ (typeA 1).Enveloping :=
    { toFun := fun μ => (μ 1 : ℂ) • H
      map_zero' := by simp
      map_add' := fun μ ν => by simp [add_smul] }
  have hcomm : ∀ (μ : ℤ →+ ℤ) (i : Fin 1), (μ (sl2.root i) : ℂ) = (μ 1 : ℂ) * 2 := fun μ i => by
    have : μ 2 = μ 1 * 2 := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, map_add]; ring
    exact_mod_cast this
  let ψ : sl2.envelopingAlgebra ℂ →ₐ[ℂ] (typeA 1).Enveloping :=
    envelopingAlgebra.lift sl2 ℂ (lieAlgebra.lift sl2 h' (Enveloping.e (typeA 1))
      (Enveloping.f (typeA 1))
      (fun μ ν => by simp [h', Ring.lie_def, smul_smul, mul_comm])
      (fun μ i => by
        rw [Subsingleton.elim i 0, hcomm]
        show ((μ 1 : ℂ) • H) * _ - _ * ((μ 1 : ℂ) • H) = _
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Enveloping.lie_h_e, h2, smul_smul]
        norm_num)
      (fun μ i => by
        rw [Subsingleton.elim i 0, hcomm]
        show ((μ 1 : ℂ) • H) * _ - _ * ((μ 1 : ℂ) • H) = _
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Enveloping.lie_h_f, h2, smul_smul,
          ← neg_smul]
        norm_num)
      (fun i => by
        rw [Subsingleton.elim i 0, Ring.lie_def, Enveloping.lie_e_f, if_pos rfl]
        simp [h', H, sl2])
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij))
  have hψh : ∀ μ, ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.h sl2 ℂ μ)) = (μ 1 : ℂ) • H :=
    fun μ => (envelopingAlgebra.lift_ι sl2 ℂ _ _).trans (lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ)
  have hψe : ∀ i, ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.e sl2 ℂ i)) =
      Enveloping.e (typeA 1) i :=
    fun i => (envelopingAlgebra.lift_ι sl2 ℂ _ _).trans (lieAlgebra.lift_e _ _ _ _ _ _ _ _ _ _ i)
  have hψf : ∀ i, ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.f sl2 ℂ i)) =
      Enveloping.f (typeA 1) i :=
    fun i => (envelopingAlgebra.lift_ι sl2 ℂ _ _).trans (lieAlgebra.lift_f _ _ _ _ _ _ _ _ _ _ i)
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_, hE, hF⟩
  · refine UniversalEnvelopingAlgebra.hom_ext ℂ (lieAlgebra.hom_ext sl2 ℂ (fun μ => ?_)
      (fun i => ?_) fun i => ?_)
    · show φ (ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.h sl2 ℂ μ))) =
        envelopingAlgebra.ι sl2 ℂ (lieAlgebra.h sl2 ℂ μ)
      rw [hψh, map_smul, hH, ← hs, lieAlgebra.sl2_h ℂ μ]
      rfl
    · show φ (ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.e sl2 ℂ i))) =
        envelopingAlgebra.ι sl2 ℂ (lieAlgebra.e sl2 ℂ i)
      rw [hψe, hE]
    · show φ (ψ (envelopingAlgebra.ι sl2 ℂ (lieAlgebra.f sl2 ℂ i))) =
        envelopingAlgebra.ι sl2 ℂ (lieAlgebra.f sl2 ℂ i)
      rw [hψf, hF]
  · refine AlgHom.ext_of_adjoin_eq_top (Enveloping.adjoin_generators (typeA 1)) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [AlgHom.comp_apply, hE, hψe]; rfl
    · rw [AlgHom.comp_apply, hF, hψf]; rfl
    · rw [AlgHom.comp_apply, hH, hψh, Subsingleton.elim i 0]
      simp [H, sl2]

end QuantumGroup.CartanDatum

end
