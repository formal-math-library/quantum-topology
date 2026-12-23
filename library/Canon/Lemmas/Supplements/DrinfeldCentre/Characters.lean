import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Characters as 1-morphisms of a Drinfeld centre

For a field `k` and a commutative monoid `M` the linearised points of `M` are a monoidal bicategory:
its objects are the elements of `M`, its 1-morphisms are identities and its 2-morphisms are the
scalars. A 1-morphism of the Drinfeld centre from a half-braided point to itself then consists of a
scalar for each element of `M`, and these are the values of a character of `M`.

## Main definitions

* `Supplements.pointBraiding a`: the half-braiding of the point `a` by the symmetry.
* `Supplements.charHom h χ`: the endomorphism of a half-braided point with the values of the
  character `χ` as cells.

## Main results

* `Supplements.nonempty_charHom_iso_iff`: only equal characters give isomorphic endomorphisms.
* `Supplements.exists_iso_charHom`: every endomorphism is isomorphic to that of a character.
-/

universe u v

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements

open HigherFusion HigherFusion.Linearisation

variable {k : Type u} [Field k] {M : Type v} [CommMonoid M]

/-- The half-braiding of a point by the symmetry. -/
def pointBraiding (a : CategoryTheory.Linearisation k (Discrete M)) :
    TwoHalfBraiding (monoidalBicategory k (Discrete M)) a where
  braid := transOfNat (fun x => (β_ a.as x.as).hom) (fun _ => Subsingleton.elim _ _)
    fun η => mul_comm 1 (scalar η)
  isEquivalence x := ⟨equivalenceOfIso (β_ a.as x.as), rfl⟩
  monoidality _ _ := cellOfEq (Subsingleton.elim _ _)
  monoidality_naturality _ _ := hom_ext eq_of_eq_one
  cocycle _ _ _ := hom_ext eq_of_eq_one

omit [CommMonoid M] in
/-- The scalar of an invertible 2-morphism is not zero. -/
theorem scalar_iso_ne_zero {a b : CategoryTheory.Linearisation k (Discrete M)} {f g : a ⟶ b}
    (e : f ≅ g) : scalar e.hom ≠ 0 := fun h => by
  have h' : scalar e.hom * scalar e.inv = 1 := congrArg scalar e.hom_inv_id
  rw [h, zero_mul] at h'
  exact zero_ne_one h'

variable {a : CategoryTheory.Linearisation k (Discrete M)}
  (h : TwoHalfBraiding (monoidalBicategory k (Discrete M)) a)

section Cells

variable {h} {f g : a ⟶ a} (γ : CellOver _ h.app h.app f) (δ : CellOver _ h.app h.app g)

/-- Any family of cells is natural, as all 1-morphisms are identities. -/
theorem cellNatural_point : CellNatural h.squares h.squares γ := by
  intro x x' g
  obtain rfl : x = x' := congrArg Linearisation.mk (Discrete.ext (Discrete.eq_of_hom g.as))
  refine hom_ext ?_
  show scalar (γ x).hom * (1 * (scalar (h.squares g).hom *
      (1 * (1 * (1 * 1 * (1 * 1) * 1) * 1)))) =
    1 * (1 * (1 * 1 * (1 * 1)) * 1 * (1 * (scalar (h.squares g).hom * 1))) * scalar (γ x).hom
  simp only [one_mul, mul_one, mul_comm]

/-- A family of cells is monoidal when its scalars are multiplicative. -/
theorem cellMonoidal_point_iff :
    CellMonoidal h.monoidality h.monoidality γ ↔
      ∀ x y, scalar (γ ((monoidalBicategory k (Discrete M)).tensorObj x y)).hom =
        scalar (γ x).hom * scalar (γ y).hom := by
  refine forall₂_congr fun x y =>
    Iff.trans (⟨congrArg scalar, hom_ext⟩ : _ ↔ scalar _ = scalar _) ?_
  show scalar (h.monoidality x y).hom * (1 * (1 * (scalar (γ x).hom * (1 * 1) * 1) *
      (1 * (1 * (1 * (1 * (1 * (1 * 1 * scalar (γ y).hom * 1) * 1))) * 1)))) =
    1 * (1 * (1 * (1 * (1 * 1 * (scalar (γ _).hom * (1 * 1)) * (1 * (1 * 1))) * 1))) *
      scalar (h.monoidality x y).hom ↔ _
  have hr : scalar (h.monoidality x y).hom ≠ 0 := scalar_iso_ne_zero _
  rw [mul_comm _ (scalar (h.monoidality x y).hom), mul_right_inj' hr, eq_comm]
  simp only [one_mul, mul_one]

/-- A 2-morphism that is not zero is compatible only with equal families of scalars. -/
theorem cellCompatible_point_iff (η : f ⟶ g) (hη : scalar η ≠ 0) :
    CellCompatible γ δ η ↔ ∀ x, scalar (γ x).hom = scalar (δ x).hom := by
  refine forall_congr' fun x => Iff.trans (⟨congrArg scalar, hom_ext⟩ : _ ↔ scalar _ = scalar _) ?_
  show scalar η * 1 * scalar (δ x).hom = scalar (γ x).hom * (1 * scalar η) ↔ _
  rw [mul_one, one_mul, mul_comm, mul_left_inj' hη, eq_comm]

end Cells

variable {h} in
/-- Two endomorphisms of a half-braided point are isomorphic when their cells have equal scalars. -/
theorem nonempty_iso_point_iff (f g : h.Hom h) :
    Nonempty (f ≅ g) ↔ ∀ x, scalar (f.cell x).hom = scalar (g.cell x).hom := by
  constructor
  · rintro ⟨e⟩
    let e' : f.hom ≅ g.hom := ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id,
      congrArg Subtype.val e.inv_hom_id⟩
    exact (cellCompatible_point_iff f.cell g.cell e.hom.1 (scalar_iso_ne_zero e')).1 e.hom.2
  · intro h
    let e : f.hom ≅ g.hom := cellOfEq (Subsingleton.elim _ _)
    exact ⟨⟨e.hom, (cellCompatible_point_iff _ _ _ one_ne_zero).2 h⟩,
      ⟨e.inv, (cellCompatible_point_iff _ _ _ one_ne_zero).2 fun x => (h x).symm⟩,
      Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

/-- The values of a character, as cells over the identity of a half-braided point. -/
def charCell (χ : M →* kˣ) : CellOver _ h.app h.app (𝟙 a) := fun x =>
  { hom := ⟨χ x.as.as, Or.inr (Subsingleton.elim _ _)⟩
    inv := ⟨(χ x.as.as)⁻¹, Or.inr (Subsingleton.elim _ _)⟩
    hom_inv_id := hom_ext (mul_inv_cancel₀ (χ x.as.as).ne_zero)
    inv_hom_id := hom_ext (inv_mul_cancel₀ (χ x.as.as).ne_zero) }

/-- The endomorphism of a half-braided point whose cells are the values of a character. -/
def charHom (χ : M →* kˣ) : h.Hom h where
  hom := 𝟙 a
  cell := charCell h χ
  natural := cellNatural_point _
  monoidal := (cellMonoidal_point_iff _).2 fun x y => congrArg Units.val (χ.map_mul x.as.as y.as.as)

/-- The endomorphisms of two characters are isomorphic only when the characters are equal. -/
theorem nonempty_charHom_iso_iff (χ ψ : M →* kˣ) :
    Nonempty (charHom h χ ≅ charHom h ψ) ↔ χ = ψ := by
  refine (nonempty_iso_point_iff _ _).trans ⟨fun h => ?_, fun h x => by rw [h]⟩
  exact MonoidHom.ext fun x => Units.ext (h ⟨⟨x⟩⟩)

/-- **Every endomorphism of a half-braided point is that of a character**, up to isomorphism. -/
theorem exists_iso_charHom (f : h.Hom h) : ∃ χ : M →* kˣ, Nonempty (f ≅ charHom h χ) := by
  have hm := (cellMonoidal_point_iff f.cell).1 f.monoidal
  let u (x : M) : kˣ := ⟨scalar (f.cell ⟨⟨x⟩⟩).hom, scalar (f.cell ⟨⟨x⟩⟩).inv,
    congrArg scalar (f.cell ⟨⟨x⟩⟩).hom_inv_id, congrArg scalar (f.cell ⟨⟨x⟩⟩).inv_hom_id⟩
  have hu (x y : M) : u (x * y) = u x * u y := Units.ext (hm ⟨⟨x⟩⟩ ⟨⟨y⟩⟩)
  refine ⟨⟨⟨u, ?_⟩, hu⟩, (nonempty_iso_point_iff _ _).2 fun x => rfl⟩
  exact mul_eq_left.1 ((hu 1 1).symm.trans (congrArg u (one_mul 1)))

end Supplements
