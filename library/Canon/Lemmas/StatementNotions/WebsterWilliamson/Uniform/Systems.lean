import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constant

/-!
# Uniform projective systems of sheaves

A projective system of sheaves is uniform, if every irreducible closed subset of a scheme has a
nonempty open subset over which all members of the system are locally constant.

## Main definitions

* `WebsterWilliamson.IsUniform H`: the projective system `H` of sheaves is uniform.

## Main results

* The middle object of an exact sequence of five Weil systems is uniform, if the others are.
-/

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

/-- A projective system of sheaves is uniform, if every irreducible closed subset of a scheme has a
nonempty open subset over which all members are locally constant. -/
def IsUniform (H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) : Prop :=
  ∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)), IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ m, IsConstantOver (Z ∩ U) (H.obj m)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

variable (S F R) in
/-- The Weil systems whose projective systems are uniform. -/
def uniformSystem : ObjectProperty (WeilSystem S F R) := fun V ↦ IsUniform V.obj.a

/-- The members of a Weil system. -/
abbrev member (m : ℕᵒᵖ) : WeilSystem S F R ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  forgetSystem S F R ⋙ (evaluation _ _).obj m

instance : (uniformSystem S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun _ Z _ hZ ↦ ⟨Set.univ, isOpen_univ, by simpa using hZ.1,
    fun m ↦ isConstantOver_of_isZero fun P _ _ ↦
      (memberStalk P.toPoint m).map_isZero (isZero_zero _)⟩⟩

instance [IsNoetherianRing R] : IsClosedUnderExact (uniformSystem S F R) where
  prop_of_exact {V₁ V₂ V₃ V₄ V₅ _ _ _ _} _ _ _ e₁ e₂ e₃ h₁ h₂ h₄ h₅ p Z hZ hZ' := by
    obtain ⟨U₁, hU₁, hZ₁, h₁⟩ := h₁ p Z hZ hZ'
    obtain ⟨U₂, hU₂, hZ₂, h₂⟩ := h₂ p Z hZ hZ'
    obtain ⟨U₄, hU₄, hZ₄, h₄⟩ := h₄ p Z hZ hZ'
    obtain ⟨U₅, hU₅, hZ₅, h₅⟩ := h₅ p Z hZ hZ'
    have hU := hU₂.inter (hU₄.inter hU₅)
    refine ⟨_, hU₁.inter hU, hZ'.2 _ _ hU₁ hU hZ₁ (hZ'.2 _ _ hU₂ (hU₄.inter hU₅) hZ₂
      (hZ'.2 _ _ hU₄ hU₅ hZ₄ hZ₅)), fun m ↦ ?_⟩
    exact IsClosedUnderExact.prop_of_exact (e₁.map (member m)) (e₂.map (member m))
      (e₃.map (member m)) ((h₁ m).mono (by grind)) ((h₂ m).mono (by grind)) ((h₄ m).mono (by grind))
        ((h₅ m).mono (by grind))

end WebsterWilliamson
