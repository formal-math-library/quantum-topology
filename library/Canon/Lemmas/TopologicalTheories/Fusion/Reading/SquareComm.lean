/-
Naturality squares of read 2-cells.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic

/-!
# Squares of read cells

A 2-cell that reads along isomorphisms of its ends as another one satisfies a square law as soon as
the other one does.

* `FarTopology.Fusion.squareComm_of_reads`: readings are square laws.
* `FarTopology.Fusion.squareComm_conj`: cells read between read squares commute with the squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FarTopology.Fusion

variable {D : Type u} [Bicategory.{w, v} D] {a b c a' b' c' : D} {u : a ⟶ a'} {v : b ⟶ b'}

/-- A reading along isomorphisms of the ends alone is a square law. -/
theorem squareComm_of_reads {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {N : u ≫ y' ≅ y ≫ v} {e : x ≅ y} {e' : x' ≅ y'}
    (h : Reads n.hom (readComp (Iso.refl u) e') (readComp e (Iso.refl v)) N.hom) :
    SquareComm n N e.hom e'.hom := by
  simpa [Reads, readComp, SquareComm] using h.symm

/-- Squares with equal ends and heterogeneously equal cells. -/
theorem squareComm_eqToIso_of_heq {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {N : u ≫ y' ≅ y ≫ v} (e : x = y) (e' : x' = y') (h : n.hom ≍ N.hom) :
    SquareComm n N (eqToIso e).hom (eqToIso e').hom := by
  subst e e'
  simp [SquareComm, eq_of_heq h]

/-- Pastings of read squares. -/
theorem squareComm_readPaste {z : c ⟶ c'} {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : b ⟶ c}
    {y' y₂' : b' ⟶ c'} {n : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ x₂' ≅ x₂ ≫ v} {m : v ≫ y' ≅ y ≫ z}
    {m₂ : v ≫ y₂' ≅ y₂ ≫ z} {e : x ≅ x₂} {e' : x' ≅ x₂'} {i : y ≅ y₂} {i' : y' ≅ y₂'}
    (h : SquareComm n n₂ e.hom e'.hom) (h' : SquareComm m m₂ i.hom i'.hom) :
    SquareComm (pasteNat n m) (pasteNat n₂ m₂) (readComp e i).hom (readComp e' i').hom :=
  (h.whiskerRight m).comp (h'.whiskerLeft n₂)

/-- A square of identities in front only changes the leg. -/
theorem squareComm_dropFirst {u₂ : a ⟶ a'} {x : a ⟶ b} {x' : a' ⟶ b'} (φ : u ≅ u₂)
    (n : u₂ ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (ρ_ u ≪≫ φ ≪≫ (λ_ u₂).symm) n) (whiskerRightIso φ x' ≪≫ n)
      (λ_ x).hom (λ_ x').hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- Cells read between read squares commute with the squares. -/
theorem squareComm_conj {x y x₂ y₂ : a ⟶ b} {x' y' x₂' y₂' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {m : u ≫ y' ≅ y ≫ v} {N : u ≫ x₂' ≅ x₂ ≫ v} {N' : u ≫ y₂' ≅ y₂ ≫ v} {e : x ≅ x₂}
    {e' : x' ≅ x₂'} {i : y ≅ y₂} {i' : y' ≅ y₂'} {σ : x ⟶ y} {σ' : x' ⟶ y'} {τ : x₂ ⟶ y₂}
    {τ' : x₂' ⟶ y₂'} (hn : SquareComm n N e.hom e'.hom) (hm : SquareComm m N' i.hom i'.hom)
    (hσ : Reads σ e i τ) (hσ' : Reads σ' e' i' τ') (h : SquareComm N N' τ τ') :
    SquareComm n m σ σ' := by
  have e₁ : σ = e.hom ≫ τ ≫ i.inv := by rw [← Category.assoc, Iso.eq_comp_inv, hσ]
  have e₂ : σ' = e'.hom ≫ τ' ≫ i'.inv := by rw [← Category.assoc, Iso.eq_comp_inv, hσ']
  rw [e₁, e₂]
  exact hn.comp (h.comp (SquareComm.inv i i' hm))

/-- Equal transformations have the same squares. -/
theorem squareComm_eqToIso {E : Type*} [Bicategory E] {F G : D ⥤ᵖ E} {θ θ' : F ⟶ G}
    (h : θ = θ') (t : a ⟶ b) :
    SquareComm (θ.naturality t) (θ'.naturality t) (eqToIso (congrArg (fun s => s.app a) h)).hom
      (eqToIso (congrArg (fun s => s.app b) h)).hom := by
  subst h
  exact SquareComm.refl _

end FarTopology.Fusion
