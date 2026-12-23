/-
Restriction of sheaves on the quotient stack of a representation variety to trivial torsors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Repack
import Canon.Lemmas.Published5.SheafFiber

/-!
# Restriction to trivial torsors

The quotient stack `Published5.HomQuotientStack k H Γ` has all torsors as points.  The sheaves
`Canon.CharacterStackQCoh` live on the prestack of the trivial torsors, whose points are the
homomorphisms from `Γ` to the points of `G = Spec H` and whose morphisms are conjugations.  This
file defines the restriction of sheaves to this prestack.

## Main definitions

* `Links5.EquivariantSheaf.restriction`: the restriction functor.
-/

open AffineGroup CategoryTheory CharacterStack FactorizationHomology.Bridge Published5

universe u

noncomputable section

namespace Links5.EquivariantSheaf

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- A point of the group that conjugates one homomorphism to another gives a map between their
points. -/
theorem isHom_torsorMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : Points k H S) {σ : Γ →* Points k H R} {τ : Γ →* Points k H S}
    (h : ∀ γ, g * Points.map f (σ γ) * g⁻¹ = τ γ) :
    HomQuotientPoint.IsHom f (trivialPoint σ) (trivialPoint τ) (Stack.torsorMap f g) :=
  ⟨Stack.isHom_torsorMap f g, fun γ => by
    change Points.map (Stack.torsorMap f g) (conjugates σ γ) = conjugates τ γ
    rw [conjugates_apply, conjugates_apply, Stack.map_torsorMap_conj, h]⟩

/-- The point of the quotient stack of a homomorphism. -/
abbrev pointOf (p : Canon.CharacterStackPoint (Canon.affineGroupPoints k H) Γ) :
    HomQuotientPoint k H Γ p.ring :=
  trivialPoint (R := p.ring) p.hom

variable {p q r : Canon.CharacterStackPoint (Canon.affineGroupPoints k H) Γ}

/-- The morphism of the quotient stack of a conjugation. -/
def morphismOf (j : p ⟶ q) : HomQuotientStack.of (pointOf p) ⟶ HomQuotientStack.of (pointOf q) :=
  ⟨(j.ringHom, Stack.torsorMap j.ringHom.hom j.conj),
    isHom_torsorMap j.ringHom.hom j.conj j.conj_hom⟩

/-- The morphism of an identity. -/
theorem morphismOf_id : morphismOf (𝟙 p) = 𝟙 (HomQuotientStack.of (pointOf p)) :=
  Subtype.ext (Prod.ext rfl Stack.torsorMap_id)

/-- The morphism of a composite. -/
theorem morphismOf_comp (j : p ⟶ q) (j' : q ⟶ r) :
    morphismOf (j ≫ j') = morphismOf j ≫ morphismOf j' :=
  Subtype.ext (Prod.ext rfl
    (Stack.torsorMap_comp j.ringHom.hom j.conj j'.ringHom.hom j'.conj).symm)

variable (k H Γ) in
/-- The restriction of quasi-coherent sheaves to the trivial torsors, with semilinear maps. -/
def restrictPoints : (HomQuotientStack k H Γ).QCoh ⥤ (Stack.pointsStack k H Γ).QCoh where
  obj F :=
    { module := fun p => F.module (HomQuotientStack.of (pointOf p))
      map := fun j => F.map (morphismOf j)
      map_id := fun _ m => (congrArg (fun j => F.map j m) morphismOf_id :).trans (F.map_id _ m)
      map_comp := fun j j' m =>
        (congrArg (fun i => F.map i m) (morphismOf_comp j j') :).trans (F.map_comp _ _ m)
      cartesian := fun j => F.cartesian (morphismOf j) }
  map α := ⟨fun p => α.1 (HomQuotientStack.of (pointOf p)), fun j m => α.2 (morphismOf j) m⟩

variable (k H Γ) in
/-- The **restriction** of quasi-coherent sheaves on the quotient stack to the trivial torsors. -/
def restriction : (HomQuotientStack k H Γ).QCoh ⥤
    Canon.CharacterStackQCoh (Canon.affineGroupPoints k H) Γ :=
  restrictPoints k H Γ ⋙ Stack.toCharacterStackQCoh

end Links5.EquivariantSheaf
