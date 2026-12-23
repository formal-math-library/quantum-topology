import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.Links3.Proofs.HigherCat.AdjointsAgree
import Canon.Lemmas.Links3.Proofs.SegalSpace.FibreAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Directions
import Canon.Published3.SegalSpace.Adjoint

/-!
# Adjoints of one cell of an n-fold Segal space

For `0 < k < n` the proofs say that a `k`-morphism of an n-fold Segal space has an adjoint by going
to iterated spaces of morphisms, where it is a 1-morphism with an adjoint, all faces being exact.
The official notion looks at the point it gives in the bisimplicial space of `k`- and
`(k + 1)`-morphisms. For injectively fibrant complete n-fold Segal spaces the two agree. The proofs
ask for nothing when `k = 0` or `n ≤ k`. For 1-morphisms both are the adjoints in the homotopy
2-category.

## Main results

* `Published3.Links.CellAdjoints.hasRightAdjointAt_iff`, `hasLeftAdjointAt_iff`: the adjoints on
  one side agree.
* `Published3.Links.CellAdjoints.hasAdjointsAt_iff`: so do those on both sides.
* `Published3.Links.CellAdjoints.hasAdjointsAt_edge_iff`: the official adjoints of a 1-morphism are
  those in the homotopy 2-category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLurie.RecursiveAdjoints
open Canon.MultiSimplicialSpace (Hom homι HoldsAt isWeakEquivalence_map_toZero)

namespace Published3.Links.CellAdjoints

open FibreAdjoints

section Edges

variable {N k : ℕ}

/-- The cells one dimension up, as cells of the space of edges. -/
def edgeCells (hk : 0 < k) (X : Canon.MultiSimplicialSpace.{0} (N + 1)) :
    NUpleSimplicialSpace.cells (k + 1) X ⟶
      NUpleSimplicialSpace.cells k (NUpleSimplicialSpace.curry X _⦋1⦌) :=
  Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso k N hk).hom) X)) ≫
    cellsMap k ((sliceIso X).hom.app (op ⦋1⦌))

/-- The cells of a space of morphisms among the cells of the space of edges. -/
theorem homCellsMap_comp_edgeCells (hk : 0 < k) (X : Canon.MultiSimplicialSpace.{0} (N + 1))
    (x y : X.Object) : homCellsMap k hk X x y ≫ edgeCells hk X =
      cellsMap k (homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  have e : X.map ((cellIndexSuccIso k N hk).inv.app (a.unop, b.unop)).op ≫
      X.map ((cellIndexSuccIso k N hk).hom.app (a.unop, b.unop)).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id, X.map_id]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _))

/-- A cell of a space of morphisms whose image is a side of an adjunction is that side of an
adjunction in the space of morphisms. -/
theorem isSide_hom_cellPoint {X : Canon.MultiSimplicialSpace.{0} (N + 1)} {x y : X.Object}
    (hX : Canon.IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace) (hkN : k + 1 < N)
    {i j : Fin 5} (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    {d : ((Hom x y).obj (op (Canon.MultiSimplex.cell (k + 1) N))) _⦋0⦌}
    (h : IsSide (NUpleSimplicialSpace.cells (k + 2) X) i j (cellPoint (X := X) (k := k + 2)
      (((homι x y).app (op (Canon.MultiSimplex.cell (k + 1) N))).app (op ⦋0⦌) d))) :
    IsSide (NUpleSimplicialSpace.cells (k + 1) (Hom x y)) i j (cellPoint d) := by
  rw [← homCellsMap_cellPoint] at h
  refine isSide_hom hX (isCompleteNFoldSegal_of_canon hC) k.succ_pos hkN hij ?_
  rw [← homCellsMap_comp_edgeCells k.succ_pos X x y]
  exact h.map (edgeCells k.succ_pos X)

end Edges

variable {P : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
  (Hom x y).Object → Prop}

/-- If every adjunction of 1-morphisms has, up to a path, a strict 1-morphism with the property `P`
as one side, then so have, in higher dimensions, the cells that are this side of an adjunction. -/
theorem holdsAt_of_isSide {i j : Fin 5} (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    (hP : ∀ {m : ℕ} {X : Canon.MultiSimplicialSpace.{0} (m + 2)},
      Canon.IsInjectivelyFibrant X → X.IsCompleteNFoldSegalSpace →
      ∀ {ω : levelPoint (firstTwo X) 4}, AdmitsAdjoints.IsAdjunctionCell (firstTwo X) ω →
        ∃ (x y : X.Object) (f : (Hom x y).Object), P f ∧
          SSet.π₀.mk (cellVertex f.1) = SSet.π₀.mk (edgeOf (firstTwo X) ω i j)) :
    ∀ (k : ℕ) {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}, Canon.IsInjectivelyFibrant X →
      X.IsCompleteNFoldSegalSpace → k + 1 < n →
      ∀ {c : (X.obj (op (Canon.MultiSimplex.cell (k + 1) n))) _⦋0⦌},
        IsSide (NUpleSimplicialSpace.cells (k + 1) X) i j (cellPoint c) →
        HoldsAt P (k + 1) X c := by
  intro k
  induction k with
  | zero =>
    intro n X hX hC hn c h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    obtain ⟨ω, hω, e⟩ := h.map (firstTwoIso X).inv
    obtain ⟨x, y, f, hf, e'⟩ := hP hX hC hω
    let c' : X.Simplices 1 := c
    have e'' : mapPoint (firstTwoIso X).inv (cellPoint (k := 1) c') = cellVertex c' :=
      (congrArg (mapPoint (firstTwoIso X).inv) (firstTwoIso_cellVertex c').symm).trans
        (congrArg (fun t => mapPoint t (cellVertex c')) (firstTwoIso X).hom_inv_id)
    exact Canon.MultiSimplicialSpace.holdsAt_one_iff.2 ⟨x, y, f,
      StrictAdjoints.π₀_mk_eq_of_cellVertex ((e'.trans e).trans (congrArg SSet.π₀.mk e'')), hf⟩
  | succ k ih =>
    intro n X hX hC hn c h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    obtain ⟨x, y, d, hd⟩ := Canon.MultiSimplicialSpace.exists_homι_π₀_eq hX
      (isWeakEquivalence_map_toZero hC.toIsNFoldSegalSpace rfl) c
    refine Canon.MultiSimplicialSpace.holdsAt_succ_iff.2 ⟨x, y, d, hd, ih
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX) (hC.hom hX x y) (by omega)
      (isSide_hom_cellPoint hX hC (by omega) hij ?_)⟩
    obtain ⟨ω, hω, e⟩ := h
    exact ⟨ω, hω, e.trans (π₀_mk_cellPoint_congr hd.symm)⟩

variable {n k : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}

/-- Both sides of an adjoint pair of `k`-morphisms are up to paths the sides of an adjunction, in
a complete n-fold Segal space. -/
theorem isSide_of_isAdjointPair (hC : X.IsCompleteNFoldSegalSpace) (hkn : k < n)
    {f g : levelPoint (NUpleSimplicialSpace.cells k X) 1}
    (h : AdmitsAdjoints.IsAdjointPair (NUpleSimplicialSpace.cells k X) f g) :
    IsSide (NUpleSimplicialSpace.cells k X) 1 2 f ∧
      IsSide (NUpleSimplicialSpace.cells k X) 2 3 g := by
  obtain ⟨ω, hω, ⟨e, he, hs, ht⟩, e', he', hs', ht'⟩ := h
  have hc := isCompleteSegalSpace_cells hkn ((NFoldSegal.isCompleteNFoldSegalSpace_iff X).1 hC)
  exact ⟨⟨ω, hω, by rw [← hs, ← ht, π₀_mk_src_eq_tgt hc he]⟩,
    ⟨ω, hω, by rw [← hs', ← ht', π₀_mk_src_eq_tgt hc he']⟩⟩

variable (hX : Canon.IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace) (hk : 0 < k)
  (hkn : k < n) (c : (X.obj (op (Canon.MultiSimplex.cell k n))) _⦋0⦌)

include hX hC hk hkn

/-- A `k`-morphism has a right adjoint in the proofs exactly when it officially has one. -/
theorem hasRightAdjointAt_iff : Canon.MultiSimplicialSpace.HasRightAdjointAt k X c ↔
    ∃ r, AdmitsAdjoints.IsAdjointPair (NUpleSimplicialSpace.cells k X) (cellPoint c) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have : SSet.KanComplex ((NUpleSimplicialSpace.cells (k + 1) X _⦋1⦌) _⦋0⦌) :=
    ((NFoldSegal.isCompleteNFoldSegalSpace_iff X).1 hC).2.1 _
  refine ⟨fun h => IsSide.exists_right (exists_cell_of_holdsAt (fun hX hS _ _ _ ⟨_, hg⟩ =>
    let ⟨ω, hω, e, _⟩ := exists_isAdjunctionCell hX hS hg
    ⟨ω, hω, e⟩) k hX (fun i _ => hC.isSegal i) (fun _ => hC.toIsNFoldSegalSpace) hkn h), ?_⟩
  rintro ⟨r, hr⟩
  refine holdsAt_of_isSide (.inl ⟨rfl, rfl⟩) (fun hX hC _ hω => ?_) k hX hC hkn
    (isSide_of_isAdjointPair hC hkn hr).1
  obtain ⟨x, y, f, g, h, e, -⟩ := StrictAdjoint.exists_isAdjointPair hX hC hω
  exact ⟨x, y, f, ⟨g, h⟩, e⟩

/-- A `k`-morphism has a left adjoint in the proofs exactly when it officially has one. -/
theorem hasLeftAdjointAt_iff : Canon.MultiSimplicialSpace.HasLeftAdjointAt k X c ↔
    ∃ l, AdmitsAdjoints.IsAdjointPair (NUpleSimplicialSpace.cells k X) l (cellPoint c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have : SSet.KanComplex ((NUpleSimplicialSpace.cells (k + 1) X _⦋1⦌) _⦋0⦌) :=
    ((NFoldSegal.isCompleteNFoldSegalSpace_iff X).1 hC).2.1 _
  refine ⟨fun h => IsSide.exists_left (exists_cell_of_holdsAt (fun hX hS _ _ _ ⟨_, hg⟩ =>
    let ⟨ω, hω, _, e⟩ := exists_isAdjunctionCell hX hS hg
    ⟨ω, hω, e⟩) k hX (fun i _ => hC.isSegal i) (fun _ => hC.toIsNFoldSegalSpace) hkn h), ?_⟩
  rintro ⟨l, hl⟩
  refine holdsAt_of_isSide (.inr ⟨rfl, rfl⟩) (fun hX hC _ hω => ?_) k hX hC hkn
    (isSide_of_isAdjointPair hC hkn hl).2
  obtain ⟨x, y, f, g, h, -, e⟩ := StrictAdjoint.exists_isAdjointPair hX hC hω
  exact ⟨y, x, g, ⟨f, h⟩, e⟩

/-- **The adjoints of a `k`-morphism in the proofs are the official ones**: for `0 < k < n` a
`k`-morphism of an injectively fibrant complete n-fold Segal space has both adjoints in the proofs
exactly when the point it gives in the space of `k`-morphisms has both. -/
theorem hasAdjointsAt_iff : Canon.MultiSimplicialSpace.HasAdjointsAt k X c ↔
    SegalSpace.HasAdjointsAt k X (cellPoint c) :=
  (and_congr (hasRightAdjointAt_iff hX hC hk hkn c) (hasLeftAdjointAt_iff hX hC hk hkn c)).trans
    and_comm

omit hX hC hk hkn in
/-- A 1-morphism of the homotopy 2-category of a complete n-fold Segal space has a left and a right
adjoint there exactly when the 1-morphism under it officially has adjoints. -/
theorem hasAdjointsAt_edge_iff {Y : NUpleSimplicialSpace.{0} (n + 2)} {hY : IsNFoldSegal Y}
    (hc : IsCompleteNFoldSegal Y) {a b : CobordismLurie.HomotopyBicategory Y hY} (f : a ⟶ b) :
    ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ∧
        ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
      SegalSpace.HasAdjointsAt 1 Y (CobordismLurie.HomotopyBicategory.edge f) :=
  and_congr (CobordismLurie.HomotopyBicategory.exists_leftAdjoint_iff_isAdjointPair hY hc f)
    (CobordismLurie.HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair hY hc f)

end Published3.Links.CellAdjoints
