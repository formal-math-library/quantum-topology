import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocallyConstant

/-!
# Weil systems of constructible sheaves

## Main definitions

* `Supplements.WebsterWilliamson.constructibleSheaf S F R`: the constructible sheaves.
* `Supplements.WebsterWilliamson.constructibleMembers S F R`: the Weil systems of constructible
  sheaves.

## Main results

* `Supplements.WebsterWilliamson.isConstructible_iff`: the constructible `ℓ`-adic sheaves.
* The middle object of an exact sequence of five objects is constructible, if the others are.
-/

open CategoryTheory Limits Opposite ZeroObject WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

variable (S F R) in
/-- The constructible sheaves on a quotient stack: they are compatible with inverse images, and
every irreducible closed subset of a scheme has a nonempty open subset on which they are locally
constant with finite stalks. -/
def constructibleSheaf : ObjectProperty (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :=
  fun K ↦ IsCartesian S F R K ∧ ∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)),
    IsClosed Z → IsIrreducible Z → ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsConstantOver (Z ∩ U) K

theorem constructibleSheaf_iff {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} :
    constructibleSheaf S F R K ↔ (∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)),
      IsClosed Z → IsIrreducible Z → ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        IsLocallyConstantOn K (Z ∩ U)) ∧ ∀ {p q : LisseEtale S F} (f : p ⟶ q), IsInverseImage K f :=
  ⟨fun h ↦ ⟨fun p Z hZ hZ' ↦ (h.2 p Z hZ hZ').imp fun _ h ↦
    ⟨h.1, h.2.1, h.2.2.isLocallyConstantOn hZ h.1⟩, fun f ↦ h.1 f⟩, fun h ↦ ⟨fun _ _ f ↦ h.2 f,
      fun p Z hZ hZ' ↦ (h.1 p Z hZ hZ').imp fun _ h' ↦ ⟨h'.1, h'.2.1, h'.2.2.isConstantOver h.2⟩⟩⟩

/-- A projective system of sheaves is a constructible `ℓ`-adic sheaf, if and only if its members are
constructible sheaves and the `m`-th one is the quotient by `ℓ ^ m` of the next one. -/
theorem isConstructible_iff {ℓ : ℕ}
    {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} :
    Weil.IsConstructible ℓ H ↔ (∀ m, constructibleSheaf S F R (H.obj m)) ∧ IsAdicSystem ℓ H :=
  ⟨fun h ↦ ⟨fun m ↦ constructibleSheaf_iff.2 ⟨(h m.unop).1, (h m.unop).2.1⟩, fun m ↦ (h m).2.2⟩,
    fun h m ↦ ⟨(constructibleSheaf_iff.1 (h.1 (op m))).1, (constructibleSheaf_iff.1 (h.1 (op m))).2,
      h.2 m⟩⟩

theorem constructibleSheaf_of_isZero {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hK : IsZero K) : constructibleSheaf S F R K :=
  ⟨(IsCartesian S F R).prop_of_isZero hK, fun _ Z _ hZ ↦ ⟨Set.univ, isOpen_univ,
    by simpa using hZ.1, isConstantOver_of_isZero fun P _ _ ↦ P.toPoint.sheafFiber.map_isZero hK⟩⟩

instance : (constructibleSheaf S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, constructibleSheaf_of_isZero (isZero_zero _)⟩

instance [IsNoetherianRing R] : IsClosedUnderExact (constructibleSheaf S F R) where
  prop_of_exact e₁ e₂ e₃ h₁ h₂ h₄ h₅ := by
    refine ⟨IsClosedUnderExact.prop_of_exact e₁ e₂ e₃ h₁.1 h₂.1 h₄.1 h₅.1, fun p Z hZ hZ' ↦ ?_⟩
    obtain ⟨U₁, hU₁, hZ₁, h₁⟩ := h₁.2 p Z hZ hZ'
    obtain ⟨U₂, hU₂, hZ₂, h₂⟩ := h₂.2 p Z hZ hZ'
    obtain ⟨U₄, hU₄, hZ₄, h₄⟩ := h₄.2 p Z hZ hZ'
    obtain ⟨U₅, hU₅, hZ₅, h₅⟩ := h₅.2 p Z hZ hZ'
    have hU := hU₂.inter (hU₄.inter hU₅)
    exact ⟨_, hU₁.inter hU, hZ'.2 _ _ hU₁ hU hZ₁ (hZ'.2 _ _ hU₂ (hU₄.inter hU₅) hZ₂
      (hZ'.2 _ _ hU₄ hU₅ hZ₄ hZ₅)), IsClosedUnderExact.prop_of_exact e₁ e₂ e₃ (h₁.mono (by grind))
        (h₂.mono (by grind)) (h₄.mono (by grind)) (h₅.mono (by grind))⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- A shortcut: the other path to this instance takes seconds to check. -/
instance (m : ℕᵒᵖ) : (member (S := S) (F := F) (R := R) m).PreservesEpimorphisms :=
  preservesEpimorphisms_of_preservesColimitsOfShape _

/-- A shortcut: the other path to this instance takes seconds to check. -/
instance (m : ℕᵒᵖ) : (member (S := S) (F := F) (R := R) m).PreservesMonomorphisms :=
  preservesMonomorphisms_of_preservesLimitsOfShape _

variable (S F R) in
/-- The Weil systems whose members are constructible sheaves. -/
def constructibleMembers : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∀ m, constructibleSheaf S F R ((member m).obj V)

instance : (constructibleMembers S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun m ↦
    constructibleSheaf_of_isZero ((member m).map_isZero (isZero_zero _))⟩

instance [IsNoetherianRing R] : IsClosedUnderExact (constructibleMembers S F R) where
  prop_of_exact e₁ e₂ e₃ h₁ h₂ h₄ h₅ m :=
    IsClosedUnderExact.prop_of_exact (e₁.map (member m)) (e₂.map (member m)) (e₃.map (member m))
      (h₁ m) (h₂ m) (h₄ m) (h₅ m)

end Supplements.WebsterWilliamson
