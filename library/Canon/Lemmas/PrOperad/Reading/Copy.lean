/-
Readings with given morphisms, and the 2-simplices of the isomorphisms of paths.
-/
import Canon.Lemmas.PrOperad.Reading.Frames

/-!
# Readings with given morphisms

* `Frame.Reading.copy`: a reading with its morphisms replaced by equal ones.
* `Frame.triangle_cell_congr`, `Frame.triangle_cell_id`: the 2-simplices of the isomorphisms of
  paths for equal readings and for an identity.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] {D : CellMap k (P.sub : SSet.{w + 2})}
  {F G H : Frame D}

/-- A reading with given morphisms. -/
def Frame.Reading.copy (r : F ⟶ G) {f : F.pt.1 ⟶ G.pt.1} {g : F.fam ⟶ G.fam} (hf : r.hom = f)
    (hg : r.read = g) : F ⟶ G :=
  ⟨f, g, by subst hf hg; exact r.iso⟩

theorem Frame.Reading.copy_eq (r : F ⟶ G) {f : F.pt.1 ⟶ G.pt.1} {g : F.fam ⟶ G.fam}
    (hf : r.hom = f) (hg : r.read = g) : r.copy hf hg = r := by
  subst hf hg
  rfl

/-- The 2-simplex of the isomorphism of a path depends on the readings alone. -/
theorem Frame.triangle_cell_congr {r r' : F ⟶ G} {s s' : G ⟶ H} {t t' : F ⟶ H} (hr : r = r')
    (hs : s = s') (ht : t = t') (γ : Path t.hom (r ≫ s).hom) (γ' : Path t'.hom (r' ≫ s').hom)
    (hγ : ∀ u, γ u = γ' u) : PrOp.triangle r.read s.read (Frame.cell t (r ≫ s) γ) =
      PrOp.triangle r'.read s'.read (Frame.cell t' (r' ≫ s') γ') := by
  subst hr hs ht
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rfl

theorem Frame.heq_cell {r r' t : F ⟶ G} (h : r' = r) (γ : Path t.hom r'.hom)
    (γ' : Path t.hom r.hom) (hγ : ∀ u, γ u = γ' u) :
    HEq (Frame.cell t r' γ) (Frame.cell t r γ') := by
  subst h
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rfl

theorem Frame.triangle_cell_id {r t : F ⟶ G} {s : G ⟶ G} (hs : s = 𝟙 G)
    (γ : Path t.hom (r ≫ s).hom) (γ' : Path t.hom r.hom) (hγ : ∀ u, γ u = γ' u) :
    PrOp.triangle r.read s.read (Frame.cell t (r ≫ s) γ) = PrOp.homotopy (Frame.cell t r γ') := by
  subst hs
  exact congrArg (PrOp.triangle r.read (𝟙 G.fam))
    (eq_of_heq (Frame.heq_cell (Category.comp_id r) γ γ' hγ))

end FactorizationHomology.Bridge

end
