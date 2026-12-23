/-
Maps to a quotient lift to an étale neighbourhood.
-/
import Mathlib.RingTheory.Etale.Basic

/-!
# Lifts of maps to étale neighbourhoods

Let `B` be a quotient of `A`, and `C` étale over `Y`. If a map `C → B` and a map `Y → A` agree on
`Y`, then the map lifts to an algebra that is étale over `A` and has the same fibre `B`.

## Main results

* `Algebra.Etale.exists_section`: **this lift.**
-/

open scoped TensorProduct

universe u

namespace Algebra.Etale

/-- **A map from an étale algebra to a quotient lifts to an étale neighbourhood.** -/
theorem exists_section {Y A B C : Type u} [CommRing Y] [CommRing A] [CommRing B] [CommRing C]
    [Algebra Y A] [Algebra Y C] [Etale Y C] (g : A →+* B) (hg : Function.Surjective g)
    (φ : C →+* B) (h : g.comp (algebraMap Y A) = φ.comp (algebraMap Y C)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (ψ : C →+* A') (g' : A' →+* B),
      Etale A A' ∧ Function.Surjective g' ∧ RingHom.ker g' = (RingHom.ker g).map (algebraMap A A') ∧
        g'.comp (algebraMap A A') = g ∧ g'.comp ψ = φ ∧
          ψ.comp (algebraMap Y C) = (algebraMap A A').comp (algebraMap Y A) := by
  let _ : Algebra Y B := (g.comp (algebraMap Y A)).toAlgebra
  let gY : A →ₐ[Y] B := { g with commutes' := fun _ => rfl }
  let φY : C →ₐ[Y] B := { φ with commutes' := fun y => (DFunLike.congr_fun h y).symm }
  let p : A ⊗[Y] C →ₐ[Y] B ⊗[Y] C := Algebra.TensorProduct.map gY (AlgHom.id Y C)
  let μ : B ⊗[Y] C →ₐ[B] B := Algebra.TensorProduct.lift (AlgHom.id B B) φY fun _ _ => .all _ _
  have hp : Function.Surjective p := _root_.TensorProduct.map_surjective hg Function.surjective_id
  have hpk : RingHom.ker p = (RingHom.ker g).map (algebraMap A (A ⊗[Y] C)) :=
    Algebra.TensorProduct.rTensor_ker _ hg
  have hμ : Function.Surjective μ := fun b => ⟨b ⊗ₜ 1, by simp [μ]⟩
  obtain ⟨e, he, hek⟩ : ∃ e : B ⊗[Y] C, IsIdempotentElem e ∧ RingHom.ker μ = Ideal.span {e} := by
    let := μ.toAlgebra
    have : IsScalarTower B (B ⊗[Y] C) B := .of_algebraMap_eq' μ.comp_algebraMap.symm
    exact (Ideal.isIdempotentElem_iff_of_fg _
      (Algebra.FinitePresentation.ker_fG_of_surjective μ hμ)).1
        ((FormallyEtale.iff_of_surjective hμ).1 (.of_restrictScalars (R := B)))
  obtain ⟨r, hr⟩ := hp (1 - e)
  have hμe : μ e = 0 := RingHom.mem_ker.1 (hek.ge (Ideal.mem_span_singleton_self e))
  have hμr : μ (p r) = 1 := by rw [hr, map_sub, map_one, hμe, sub_zero]
  have hker (x : A ⊗[Y] C) (hx : μ (p x) = 0) :
      x * r ∈ (RingHom.ker g).map (algebraMap A (A ⊗[Y] C)) := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hek.le (RingHom.mem_ker.2 hx))
    rw [← hpk, RingHom.mem_ker, map_mul, hr, ← hb, mul_assoc, mul_sub, mul_one, he.eq, sub_self,
      mul_zero]
  let ν : A ⊗[Y] C →+* B := μ.toRingHom.comp p.toRingHom
  have hνr : IsUnit (ν r) := hμr ▸ isUnit_one
  let g' : Localization.Away r →+* B := IsLocalization.Away.lift r hνr
  have hg' (x : A ⊗[Y] C) : g' (algebraMap _ _ x) = ν x := IsLocalization.Away.lift_eq r hνr x
  have hνg (a : A) : ν (a ⊗ₜ 1) = g a := by simp [ν, μ, p, gY]
  have hνφ (c : C) : ν (1 ⊗ₜ c) = φ c := by simp [ν, μ, p, φY]
  refine ⟨Localization.Away r, inferInstance, inferInstance,
    (algebraMap (A ⊗[Y] C) _).comp Algebra.TensorProduct.includeRight.toRingHom, g', ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have : Etale (A ⊗[Y] C) (Localization.Away r) := .of_isLocalizationAway r
    exact .comp A (A ⊗[Y] C) _
  · intro b
    obtain ⟨a, rfl⟩ := hg b
    exact ⟨algebraMap _ _ (a ⊗ₜ 1), (hg' _).trans (hνg a)⟩
  · rw [IsScalarTower.algebraMap_eq A (A ⊗[Y] C) (Localization.Away r), ← Ideal.map_map]
    refine le_antisymm (fun z hz => ?_) (Ideal.map_le_iff_le_comap.2
      (Ideal.map_le_iff_le_comap.2 fun a ha => (hg' _).trans ((hνg a).trans ha)))
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj r z
    have hνx : ν x = 0 := by rw [← hg', ← hx, map_mul, RingHom.mem_ker.1 hz, zero_mul]
    have := Ideal.mem_map_of_mem (algebraMap _ (Localization.Away r)) (hker x hνx)
    rw [map_mul, ← hx, mul_assoc, ← pow_succ] at this
    exact (Ideal.mul_unit_mem_iff_mem _
      ((IsLocalization.Away.algebraMap_isUnit r).pow _)).1 this
  · exact RingHom.ext fun a => (hg' _).trans (hνg a)
  · exact RingHom.ext fun c => (hg' _).trans (hνφ c)
  · exact RingHom.ext fun y => congrArg (algebraMap (A ⊗[Y] C) (Localization.Away r))
      ((Algebra.TensorProduct.includeRight : C →ₐ[Y] A ⊗[Y] C).commutes y)

end Algebra.Etale
