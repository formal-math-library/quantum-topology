import Canon.Lemmas.MainEquivalence.Deformations.LieValues
import Mathlib.Algebra.Lie.Killing

/-!
# Natural derivations and the simple parts of the adjoint representation

A linear form on the coefficients turns a natural derivation of representations into a vector of
the Lie algebra, and these vectors form an ideal.  If the Killing form is nondegenerate and the
derivation is not zero on the simple parts of the adjoint representation, then the ideal is
everything.

## Main definitions and results

* `FDComod.exists_simple_mono`: a representation that is not zero has a simple part.
* `SatakeTheory.MainEquivalence.NaturalDerivation.valueIdeal`: the vectors that come from linear forms
  on the coefficients.
* `SatakeTheory.MainEquivalence.NaturalDerivation.reachesLieAlgebra_of_forall_simple`: a natural
  derivation that is not zero on the simple parts of the adjoint representation reaches the Lie
  algebra.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory FDComod HopfAlgebra MonoidalCategory

universe u v

/-- A representation that is not zero has a simple part. -/
theorem FDComod.exists_simple_mono {k : Type u} {A : Type v} [Field k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] (M : FDComod k A) [Nontrivial M] :
    ∃ (S : FDComod k A) (i : S ⟶ M), Simple S ∧ Mono i := by
  classical
  have hex : ∃ d : ℕ, ∃ (S : FDComod k A) (i : S ⟶ M), Mono i ∧ Nontrivial S ∧
      Module.finrank k S = d := ⟨_, M, 𝟙 M, inferInstance, inferInstance, rfl⟩
  obtain ⟨S, i, hi, hS, hd⟩ := Nat.find_spec hex
  refine ⟨S, i, ⟨fun {Y} f _ => ⟨fun hf hf0 => ?_, fun hf0 => ?_⟩⟩, hi⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : S)
    obtain ⟨y, rfl⟩ := ((isIso_iff_bijective_toLinearMap f).1 hf).2 v
    exact hv (LinearMap.congr_fun (congrArg Hom.toLinearMap hf0) y)
  · have hinj := injective_of_mono f
    have hY : Nontrivial Y := by
      by_contra h
      have := not_nontrivial_iff_subsingleton.1 h
      exact hf0 (hom_ext (LinearMap.ext fun y => by rw [Subsingleton.elim y 0, map_zero, map_zero]))
    have h₁ := Nat.find_min' hex ⟨Y, f ≫ i, inferInstance, hY, rfl⟩
    have h₂ := LinearMap.finrank_le_finrank_of_injective hinj
    exact (isIso_iff_bijective_toLinearMap f).2 ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h₂.antisymm (hd ▸ h₁))).1 hinj⟩

namespace SatakeTheory.MainEquivalence.NaturalDerivation

section

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {Q : FDComod k A}
  (w : NaturalDerivation (𝟭 (FDComod k A)) Q)

/-- A linear form on the coefficients and a vector that acts on it. -/
theorem rid_lTensor_lieAction (φ : Module.Dual k Q) (η : PointDerivation k A) (V : FDComod k A)
    (v : V) :
    TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap (w.app V) (V.lieAction η v))) =
      V.lieAction η (TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap (w.app V) v))) +
        TensorProduct.rid k V ((φ ∘ₗ Q.lieAction η).lTensor V (Hom.toLinearMap (w.app V) v)) := by
  have h : Hom.toLinearMap (w.app V) (V.lieAction η v) =
      (V ⊗ Q).lieAction η (Hom.toLinearMap (w.app V) v) :=
    LinearMap.congr_fun (act_comm (PointDerivation.toForm k A η) (w.app V)) v
  have h' : (V ⊗ Q).lieAction η = (V.lieAction η).rTensor Q + (Q.lieAction η).lTensor V :=
    lieAction_tensorObj V Q η
  have key (z : V ⊗[k] Q) : TensorProduct.rid k V (φ.lTensor V
      (((V.lieAction η).rTensor Q + (Q.lieAction η).lTensor V) z)) =
        V.lieAction η (TensorProduct.rid k V (φ.lTensor V z)) +
          TensorProduct.rid k V ((φ ∘ₗ Q.lieAction η).lTensor V z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero]
    | tmul v s => simp
    | add z w hz hw => simp only [map_add, hz, hw]; abel
  rw [h, h']
  exact key _

/-- The vectors of the Lie algebra that act as the derivation, followed by a linear form. -/
def valueIdeal : LieIdeal k (PointDerivation k A) where
  carrier := {ξ | ∃ φ : Module.Dual k Q, ∀ (V : FDComod k A) (v : V),
    TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap (w.app V) v)) = V.lieAction ξ v}
  add_mem' := by
    rintro ξ η ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    refine ⟨φ + ψ, fun V v => ?_⟩
    rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add, hφ, hψ, map_add, LinearMap.add_apply]
  zero_mem' := ⟨0, fun V v => by simp⟩
  smul_mem' := by
    rintro c ξ ⟨φ, hφ⟩
    refine ⟨c • φ, fun V v => ?_⟩
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, hφ, map_smul, LinearMap.smul_apply]
  lie_mem := by
    rintro η ξ ⟨φ, hφ⟩
    refine ⟨-(φ ∘ₗ Q.lieAction η), fun V v => ?_⟩
    have h := w.rid_lTensor_lieAction φ η V v
    rw [hφ, hφ] at h
    rw [lieAction_lie_apply, LinearMap.lTensor_neg, LinearMap.neg_apply, map_neg, h]
    abel

end

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [LieAlgebra.IsKilling k (PointDerivation k A)] {Q : FDComod.{u, u} k A}

/-- A natural derivation of representations that is not zero on the simple parts of the adjoint
representation **reaches the Lie algebra**. -/
theorem reachesLieAlgebra_of_forall_simple {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q}
    (h : ∀ (M : FDComod.{u, u} k A) [Simple M] (i : M ⟶ adjointComodule k A) [Mono i],
      IsEmpty (M ≅ 𝟙_ _) → w.app M ≠ 0) :
    w.ReachesLieAlgebra := by
  suffices hw : w.valueIdeal = ⊤ from fun ξ =>
    (hw ▸ LieSubmodule.mem_top ξ : ξ ∈ w.valueIdeal)
  by_contra hw
  obtain ⟨J, hJ⟩ := exists_isCompl w.valueIdeal
  have hJ₀ : J ≠ ⊥ := fun h₀ => hw (by simpa [h₀] using hJ.sup_eq_top)
  obtain ⟨η, hη, hη₀⟩ := J.toSubmodule.exists_mem_ne_zero_of_ne_bot (by simpa using hJ₀)
  let f : adjointComodule k A ⟶ adjointComodule k A ⊗ Q := w.app _
  have hf : Hom.toLinearMap f η = 0 := by
    refine (TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k Q)).injective
      (Finsupp.ext fun j => ?_)
    obtain ⟨ξ, hξ⟩ := w.exists_lieAction_eq ((Module.Free.chooseBasis k Q).coord j)
    have h₁ : ⁅ξ, η⁆ ∈ w.valueIdeal ⊓ J :=
      ⟨lie_mem_left k _ _ ξ η ⟨_, hξ⟩, lie_mem_right k _ _ ξ η hη⟩
    rw [hJ.inf_eq_bot, LieSubmodule.mem_bot] at h₁
    have h₂ := (hξ (adjointComodule k A) η).trans ((lieAction_adjointComodule ξ η).trans h₁)
    rw [map_zero, TensorProduct.equivFinsuppOfBasisRight_apply]
    exact h₂
  have hK : Nontrivial (kernel f) := ⟨⟨η, hf⟩, 0, fun h₀ => hη₀ (congrArg Subtype.val h₀)⟩
  obtain ⟨M, i, hM, hi⟩ := (kernel f).exists_simple_mono
  have hι : Mono (kernelι f) := mono_of_injective (kernelι_injective f)
  refine h M (i ≫ kernelι f) ⟨fun e => ?_⟩ ?_
  · have hz (ζ : PointDerivation k A) (hζ : ∀ ξ : PointDerivation k A, ⁅ξ, ζ⁆ = 0) : ζ = 0 := by
      have h₀ := LieAlgebra.center_eq_bot k (PointDerivation k A)
      exact (LieSubmodule.eq_bot_iff _).1 h₀ ζ hζ
    let j : 𝟙_ (FDComod k A) ⟶ adjointComodule k A := e.inv ≫ i ≫ kernelι f
    refine one_ne_zero (α := k) (injective_of_mono j ((hz _ fun ξ => ?_).trans (map_zero _).symm))
    refine (lieAction_adjointComodule ξ _).symm.trans ((LinearMap.congr_fun (act_comm
      (PointDerivation.toForm k A ξ) j) (1 : k)).symm.trans ?_)
    exact (congrArg (Hom.toLinearMap j) ((congrArg (fun c : k => c • (1 : k))
      (PointDerivation.toForm_one ξ)).trans (zero_smul k _))).trans (map_zero _)
  · have h₁ : (i ≫ kernelι f) ≫ f = w.app M ≫ (i ≫ kernelι f) ▷ Q := w.naturality _
    have h₂ : Mono ((i ≫ kernelι f) ▷ Q) := mono_of_injective
      (Module.Flat.rTensor_preserves_injective_linearMap _ (injective_of_mono (i ≫ kernelι f)))
    rw [Category.assoc, kernelι_comp, Limits.comp_zero] at h₁
    exact Limits.zero_of_comp_mono _ h₁.symm

end SatakeTheory.MainEquivalence.NaturalDerivation
