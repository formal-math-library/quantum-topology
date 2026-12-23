/-
Automorphisms of the identity functor of an idempotent completion.
-/
import Canon.TensorCat.IdempotentCompletion

/-!
# Automorphisms of the identity of the idempotent completion

An automorphism of the identity functor of a linear monoidal category has exactly one extension to
the idempotent completion, and each automorphism of the identity functor there is such an extension.

## Main results

* `TensorCat.karoubiTwist_eq_iff`: `TensorCat.karoubiTwist θ` is the only extension of `θ`.
* `TensorCat.bijective_karoubiTwist`: all automorphisms are extensions.
-/

universe w v u

open CategoryTheory Idempotents

namespace TensorCat

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k}

/-- The automorphism `karoubiTwist θ` is the only one that is `θ` on the objects of `C`. -/
theorem karoubiTwist_eq_iff {θ : 𝟭 C ≅ 𝟭 C}
    {φ : 𝟭 (idempotentCompletion C) ≅ 𝟭 (idempotentCompletion C)} :
    karoubiTwist θ = φ ↔
      ∀ X : C, φ.hom.app ((toKaroubi C).obj X) = (toKaroubi C).map (θ.hom.app X) := by
  have h₀ (X : C) : (karoubiTwist θ).hom.app ((toKaroubi C).obj X) =
      (toKaroubi C).map (θ.hom.app X) := Karoubi.Hom.ext (Category.id_comp _)
  refine ⟨fun h X => h ▸ h₀ X, fun h => Iso.ext (NatTrans.ext (funext fun (P : Karoubi C) => ?_))⟩
  have key (ψ : 𝟭 (Karoubi C) ≅ 𝟭 (Karoubi C)) :
      ψ.hom.app P = P.decompId_i ≫ ψ.hom.app ((toKaroubi C).obj P.X) ≫ P.decompId_p := by
    have h := ψ.hom.naturality P.decompId_p
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ ψ.hom.app P) P.decompId)).trans
      ((Category.assoc _ _ _).trans (congrArg (P.decompId_i ≫ ·) h))
  exact (key (karoubiTwist θ)).trans ((congrArg (fun f => P.decompId_i ≫ f ≫ P.decompId_p)
    ((h₀ P.X).trans (h P.X).symm)).trans (key φ).symm)

/-- Every automorphism of the identity functor of the idempotent completion is induced by exactly
one automorphism of the identity functor of `C`. -/
theorem bijective_karoubiTwist : Function.Bijective fun θ : 𝟭 C ≅ 𝟭 C => karoubiTwist θ := by
  have hf : (toKaroubi C).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
  refine ⟨fun θ θ' h => Iso.ext (NatTrans.ext (funext fun X => hf.map_injective ?_)), fun φ => ?_⟩
  · exact (karoubiTwist_eq_iff.1 rfl X).symm.trans (karoubiTwist_eq_iff.1 h.symm X)
  · let θ : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents
      (fun X => hf.preimageIso (φ.app ((toKaroubi C).obj X))) fun f => hf.map_injective ?_
    · exact ⟨θ, karoubiTwist_eq_iff.2 fun X => (hf.map_preimage _).symm⟩
    · rw [Functor.map_comp, Functor.map_comp]
      exact (congrArg (_ ≫ ·) (hf.map_preimage _)).trans
        ((φ.hom.naturality ((toKaroubi C).map f)).trans
          (congrArg (· ≫ _) (hf.map_preimage _).symm))

end TensorCat
