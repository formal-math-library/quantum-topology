import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.MainEquivalence.Isogeny.InducedLoops

/-!
# Maps of groups that keep positions

An isogeny of pinned reductive groups, or the inclusion of a factor of a product, takes the dominant
cocharacters of the first group to dominant cocharacters of the second one, with the dominance
order, and its loops to loops of the corresponding position.  With a position all smaller ones come
from the first group.

## Main definitions and results

* `MainEquivalence.KeepsPositions`: maps that keep positions.
* `MainEquivalence.KeepsPositions.exists_comp_eq_of_imagePoint`: the position of a loop that lifts
  does.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement LanglandsTheory
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]

/-- A map of pinned groups, with the restriction `f` of characters, keeps positions: cocharacters
are dominant, and ordered, when their images are, the dominant cocharacters below an image are
images, and over algebraically closed fields the loops in the double coset of an image lift up to an
arc. -/
structure KeepsPositions (P₁ : Pinning k H₁ Λ₁) (P₂ : Pinning k H₂ Λ₂) (φ : H₂ →ₐc[k] H₁)
    (f : Λ₂ →+ Λ₁) : Prop where
  torus_apply (a : H₂) : P₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P₂.torus a)
  injective_comp : Function.Injective fun l : Λ₁ →+ ℤ => l.comp f
  isDominant_comp_iff {l : Λ₁ →+ ℤ} : P₂.IsDominant (l.comp f) ↔ P₁.IsDominant l
  dominanceLE_comp_iff {l m : Λ₁ →+ ℤ} :
    P₂.DominanceLE (l.comp f) (m.comp f) ↔ P₁.DominanceLE l m
  exists_comp_eq_of_dominanceLE {l : Λ₂ →+ ℤ} {m : Λ₁ →+ ℤ} (hl : P₂.IsDominant l)
    (h : P₂.DominanceLE l (m.comp f)) : ∃ n : Λ₁ →+ ℤ, n.comp f = l
  exists_imagePoint_eq (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (l : Λ₁ →+ ℤ)
    (a : ArcGroup k H₂ K) : ∃ (g : LoopGroup k H₁ K) (b : ArcGroup k H₂ K),
      imagePoint φ K⸨X⸩ g = ArcGroup.toLoopGroup k H₂ K a *
        loopTranslation P₂.toBorelTorus (l.comp f) K * ArcGroup.toLoopGroup k H₂ K b

variable {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}

omit [CharZero k] in
/-- Cocharacters along a map of groups. -/
theorem imagePoint_cocharacterUnitPoint
    (h : ∀ a, P₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P₂.torus a))
    (l : Λ₁ →+ ℤ) {R : Type u} [CommRing R] [Algebra k R] (v : Rˣ) :
    imagePoint φ R (cocharacterUnitPoint P₁.toBorelTorus l v) =
      cocharacterUnitPoint P₂.toBorelTorus (l.comp f) v := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
  have hl : AddMonoidAlgebra.mapDomainBialgHom k l (P₁.torus (φ a)) =
      AddMonoidAlgebra.mapDomainBialgHom k (l.comp f) (P₂.torus a) := by
    rw [h, AddMonoidAlgebra.mapDomainBialgHom_comp]
    rfl
  exact congrArg (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ v))) hl

variable [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) {K : Type u} [Field K] [Algebra k K]

include h₁ h₂

/-- **The cocharacter of a loop that lifts does.** -/
theorem KeepsPositions.exists_comp_eq_of_imagePoint (h : KeepsPositions P₁ P₂ φ f)
    {g : LoopGroup k H₁ K} {l : Λ₂ →+ ℤ} (hl : P₂.IsDominant l) {a b : ArcGroup k H₂ K}
    (e : imagePoint φ K⸨X⸩ g = ArcGroup.toLoopGroup k H₂ K a *
      loopTranslation P₂.toBorelTorus l K * ArcGroup.toLoopGroup k H₂ K b) :
    ∃ m : Λ₁ →+ ℤ, m.comp f = l := by
  obtain ⟨m, hm, c, d, rfl⟩ := exists_cartan_extension P₁.toBorelTorus K h₁ g
  refine ⟨m, eq_of_doubleCoset_extension P₂.toBorelTorus K h₂ hl (h.isDominant_comp_iff.2 hm)
    (a := (imagePoint φ K⟦X⟧ c)⁻¹ * a) (b := b * (imagePoint φ K⟦X⟧ d)⁻¹) ?_⟩
  rw [map_mul, map_mul, imagePoint_cocharacterUnitPoint h.torus_apply] at e
  rw [map_mul, map_inv, map_mul, map_inv, mul_assoc, mul_assoc]
  refine eq_inv_mul_of_mul_eq ((eq_mul_inv_of_mul_eq e).trans ?_)
  rw [mul_assoc, mul_assoc]
  rfl

end MainEquivalence

end
