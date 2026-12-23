/-
The comparisons of double loops are determined by those of endomorphisms.
-/
import Canon.Lemmas.Supplements.DoubleLoops.GridLaws
import Canon.Lemmas.FurtherNotions.LoopBraiding.Exchange

/-!
# Composition along the object is no choice

Let a braided category be compared with the endomorphisms of the identity of an object of a fold
Segal space, under composition. If the space is complete after the third direction, these
comparisons extend to composition along the object in at most one way, and any four objects of the
category are the cells of a grid.

* `Supplements.toEndComparisons_injective`: the extension is unique.
* `Supplements.exists_grid_of_cells`: the cells of a grid.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace FurtherNotions.LoopBraiding
open SimplexCategory (δ σ mkOfSucc)

noncomputable section

namespace Supplements

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- **Composition along the object is no choice.** The comparisons of a braided category with double
loops are determined by those with composition. -/
theorem toEndComparisons_injective (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ) :
    Function.Injective (LoopComparisons.toEndComparisons (X := X) (x := x) (B := B)) := by
  rintro ⟨e, s, a, u, ha, hl, hr, hi⟩ ⟨e', s', a', u', ha', hl', hr', hi'⟩ h
  obtain rfl : e = e' := h
  let c : LoopComparisons X x B := ⟨e, s, a, u, ha, hl, hr, hi⟩
  let c' : LoopComparisons X x B := ⟨e, s', a', u', ha', hl', hr', hi'⟩
  have := e.isEquivalence
  have h := hasCells (x := x) s hX e.realize
  -- A cell over a vertex is isomorphic to an identity cell, where the units agree.
  obtain rfl : u = u' := by
    ext Z
    let T : hoCat (gridSpace X x ⦋0⦌ ⦋0⦌) := hoCat.mk (idChain _ _ _)
    have := h 0 1
    let f : (hoCat.map (gridMap X x (𝟙 ⦋0⦌) (σ (0 : Fin 1)))).obj T ≅ Z :=
      (Functor.pi' fun p : Fin 0 × Fin 1 =>
        cellFunctor X x e.realize (mkOfSucc p.1) (mkOfSucc p.2)).preimageIso
          (Pi.isoMk fun p => p.1.elim0)
    have h := (cancel_mono _).1
      (((toGridComparisons c).unit_eq T).symm.trans ((toGridComparisons c').unit_eq T))
    exact (Category.id_comp _).symm.trans ((u.hom.naturality f.hom).trans
      ((congrArg (· ≫ _) h).trans ((u'.hom.naturality f.hom).symm.trans (Category.id_comp _))))
  -- The comparisons agree at a row of a cell and an identity, and every row is a composite of two
  -- such rows.
  have t {R S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)} (i : R ≅ S) (hR : a.hom.app R = a'.hom.app R) :
      a.hom.app S = a'.hom.app S := by
    rw [← cancel_epi (((e.rowValue (δ 0)).prod' (e.rowValue (δ 2)) ⋙ tensor B).map i.hom),
      a.hom.naturality, a'.hom.naturality, hR]
  have l (G : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
      a.hom.app ((hoCat.map (gridMap X x (σ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj G) = a'.hom.app _ :=
    (cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1 ((hl G).symm.trans (hl' G))))
  have r (G : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
      a.hom.app ((hoCat.map (gridMap X x (σ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj G) = a'.hom.app _ :=
    (cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1 ((hr G).symm.trans (hr' G))))
  obtain rfl : a = a' := by
    ext R
    let F := (hoCat.map (gridMap X x (δ (2 : Fin 3)) (𝟙 ⦋1⦌))).obj R
    let G := (hoCat.map (gridMap X x (δ (0 : Fin 3)) (𝟙 ⦋1⦌))).obj R
    obtain ⟨T, ⟨i⟩, ⟨j⟩⟩ := h.exists_rows ((hoCat.map (gridMap X x (σ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj G)
      ((hoCat.map (gridMap X x (σ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj F)
    have hT : a.hom.app ((gridRow 1).obj T) = a'.hom.app _ :=
      (cancel_epi ((e.rowIso (δ 0) T).hom ⊗ₘ (e.rowIso (δ 2) T).hom)).1 ((hi T).symm.trans
        ((congrArg₂ (fun p q => tensorμ _ _ _ _ ≫ (p ⊗ₘ q) ≫ (e.rowIso (δ 1) T).hom)
          (t i.symm (r G)) (t j.symm (l F))).trans (hi' T)))
    have := h.isEquivalence_rowValues
    let k {p : ⦋1⦌ ⟶ ⦋2⦌} {q : ⦋2⦌ ⟶ ⦋1⦌} {q' : ⦋1⦌ ⟶ ⦋1⦌} (hq : p ≫ q = q') (f) :=
      (cellCompIso X x e.realize q (𝟙 ⦋1⦌) hq (Category.id_comp _) f).symm
    let v (d : ⦋0⦌ ⟶ ⦋1⦌) (f) :=
      cellCompIso X x e.realize d (𝟙 ⦋1⦌) rfl (Category.id_comp _) f ≪≫ (u.app _).symm
    let w (q : ⦋1⦌ ⟶ ⦋2⦌) :=
      (cellCompIso X x e.realize q (𝟙 ⦋1⦌) (Category.id_comp q) (Category.id_comp _) R).symm
    exact t (((e.rowValue (δ 2)).prod' (e.rowValue (δ 0))).preimageIso (Iso.prod
      ((e.rowIso (δ 2) T).symm ≪≫ (((e.rowValue (δ 2)).mapIso i ≪≫
        k (by ext i; fin_cases i <;> rfl) G ≪≫ v (δ 1) G) ⊗ᵢ ((e.rowValue (δ 2)).mapIso j ≪≫
          k (by ext i; fin_cases i <;> rfl) F ≪≫ w (δ 2))) ≪≫ λ_ _)
      ((e.rowIso (δ 0) T).symm ≪≫ (((e.rowValue (δ 0)).mapIso i ≪≫
        k (by ext i; fin_cases i <;> rfl) G ≪≫ w (δ 0)) ⊗ᵢ ((e.rowValue (δ 0)).mapIso j ≪≫
          k (by ext i; fin_cases i <;> rfl) F ≪≫ v (δ 0) F)) ≪≫ ρ_ _))) hT
  rfl

/-- Any four double loops are the cells of a grid. -/
theorem exists_grid_of_cells (hX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ)
    (c : LoopComparisons X x B) (a b a' b' : B) :
    ∃ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      Nonempty ((c.rowValue (δ 0)).obj ((gridRow 0).obj T) ≅ a) ∧
      Nonempty ((c.rowValue (δ 0)).obj ((gridRow 2).obj T) ≅ b) ∧
      Nonempty ((c.rowValue (δ 2)).obj ((gridRow 0).obj T) ≅ a') ∧
      Nonempty ((c.rowValue (δ 2)).obj ((gridRow 2).obj T) ≅ b') := by
  have := c.isEquivalence
  have h := hasCells (x := x) c.isNFoldSegal hX c.realize
  have := h.isEquivalence_rowValues
  let P := (c.rowValue (δ 2)).prod' (c.rowValue (δ 0))
  obtain ⟨T, ⟨r⟩, ⟨s⟩⟩ := h.exists_rows (P.objPreimage (a', a)) (P.objPreimage (b', b))
  let f := P.mapIso r ≪≫ P.objObjPreimageIso (a', a)
  let g := P.mapIso s ≪≫ P.objObjPreimageIso (b', b)
  exact ⟨T, ⟨(CategoryTheory.Prod.snd B B).mapIso f⟩, ⟨(CategoryTheory.Prod.snd B B).mapIso g⟩,
    ⟨(CategoryTheory.Prod.fst B B).mapIso f⟩, ⟨(CategoryTheory.Prod.fst B B).mapIso g⟩⟩

end Supplements
