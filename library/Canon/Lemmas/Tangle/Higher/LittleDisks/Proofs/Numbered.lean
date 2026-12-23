import Canon.TangleGeneral.DimensionZero.Proofs.Labelled
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Configurations of numbered points

A numbered configuration puts some of `p` points into the cells of a multi-index: a labelled
configuration whose curves carry different numbers.  It is what is left of a placement of little
disks when its walls and the radii of its disks are forgotten.

## Main definitions

* `TangleGeneral.DimensionZero.Numbered p K q`: the numbered configurations.
* `TangleGeneral.DimensionZero.Numbered.forget`: the configuration without its numbers.
* `TangleGeneral.DimensionZero.numbered p d`: their `d`-uple simplicial space.
* `TangleGeneral.DimensionZero.numberedForget p d`: the map that forgets the numbers.
* `TangleGeneral.DimensionZero.numberedPullback`: their affine pullbacks.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {p d q m a : ℕ}

/-- Some of `p` curves over the standard simplex that never meet, with cells of `K`, the curves of
earlier intervals below those of later ones. -/
@[ext]
structure Numbered (p : ℕ) (K : Fin d → SimplexCategory) (q : ℕ) where
  /-- The curve and the cell of a number; `none` for a missing one. -/
  part : Fin p → Option (Curve d q × DeltaN.Cell K)
  /-- Curves which meet have the same number. -/
  eq_of_toFun_eq : ∀ i j a b, part i = some a → part j = some b →
    ∀ t, a.1.toFun t = b.1.toFun t → i = j
  /-- Cells order the coordinates. -/
  lt_of_cell_lt : ∀ i j a b, part i = some a → part j = some b → ∀ k, a.2 k < b.2 k →
    ∀ t, a.1.toFun t k < b.1.toFun t k

namespace Numbered

variable {K K' K'' : Fin d → SimplexCategory}

/-- The pullback along the affine map with the given images of the vertices. -/
def pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Numbered p K q) : Numbered p K m where
  part i := (σ.part i).map fun a => (a.1.pull x, a.2)
  eq_of_toFun_eq i j a₁ b₁ h₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h₂
    exact σ.eq_of_toFun_eq i j a b ha hb _ h
  lt_of_cell_lt i j a₁ b₁ h₁ h₂ k h t := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h₂
    exact σ.lt_of_cell_lt i j a b ha hb k h _

/-- Pulling back along the vertices changes nothing. -/
theorem pull_vertices (σ : Numbered p K q) : σ.pull stdSimplex.vertex = σ := by
  refine Numbered.ext (funext fun i => ?_)
  change (σ.part i).map _ = σ.part i
  rcases σ.part i with _ | ⟨c, e⟩
  · rfl
  · exact congrArg (fun c => some (c, e)) c.pull_vertices

/-- Pullbacks compose. -/
theorem pull_pull (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex q) (σ : Numbered p K q) :
    (σ.pull x).pull y = σ.pull fun k => affinePoint x (y k) := by
  refine Numbered.ext (funext fun i => ?_)
  change ((σ.part i).map _).map _ = (σ.part i).map _
  rcases σ.part i with _ | ⟨c, e⟩
  · rfl
  · exact congrArg (fun c => some (c, e)) (c.pull_pull y x)

/-- The relabelling along a map of multi-indices: the curves with a covered cell, in the cells
that cover. -/
def reindex (g : K' ⟶ K) (σ : Numbered p K q) : Numbered p K' q where
  part i := (σ.part i).bind fun a =>
    (DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g a.2).map fun e => (a.1, e)
  eq_of_toFun_eq i j a₁ b₁ h₁ h₂ t h := by
    obtain ⟨a, ha, h₁⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨b, hb, h₂⟩ := Option.bind_eq_some_iff.1 h₂
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.1 h₂
    exact σ.eq_of_toFun_eq i j a b ha hb t h
  lt_of_cell_lt i j a₁ b₁ h₁ h₂ k h t := by
    obtain ⟨a, ha, h₁⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨b, hb, h₂⟩ := Option.bind_eq_some_iff.1 h₂
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 h₂
    exact σ.lt_of_cell_lt i j a b ha hb k (Labelled.lt_of_cutCell he he' h) t

/-- Relabelling along the identity changes nothing. -/
theorem reindex_id (σ : Numbered p K q) : σ.reindex (𝟙 K) = σ := by
  refine Numbered.ext (funext fun i => ?_)
  change (σ.part i).bind _ = σ.part i
  rcases σ.part i with _ | ⟨c, e⟩
  · rfl
  · exact congrArg (Option.map fun e => (c, e)) (DeltaN.cutCell_id (DeltaN.of.{0} K) e)

/-- Relabellings compose. -/
theorem reindex_comp (g : K' ⟶ K) (h : K'' ⟶ K') (σ : Numbered p K q) :
    σ.reindex (h ≫ g) = (σ.reindex g).reindex h := by
  refine Numbered.ext (funext fun i => ?_)
  change (σ.part i).bind _ = ((σ.part i).bind _).bind _
  rcases σ.part i with _ | ⟨c, e⟩
  · rfl
  · have he : DeltaN.cutCell (X := DeltaN.of.{0} K'') (Y := DeltaN.of K) (h ≫ g) e =
        (DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g e).bind
          (DeltaN.cutCell (X := DeltaN.of.{0} K'') (Y := DeltaN.of K') h) :=
      DeltaN.cutCell_comp (X := DeltaN.of.{0} K'') (Y := DeltaN.of K') (Z := DeltaN.of K) h g e
    change (DeltaN.cutCell (X := DeltaN.of.{0} K'') (Y := DeltaN.of K) (h ≫ g) e).map _ =
      ((DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g e).map _).bind _
    rw [he]
    rcases DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g e with _ | e' <;> rfl

/-- Relabelling commutes with pullbacks. -/
theorem pull_reindex (x : Fin (m + 1) → TopologicalSimplex q) (g : K' ⟶ K)
    (σ : Numbered p K q) : (σ.reindex g).pull x = (σ.pull x).reindex g := by
  refine Numbered.ext (funext fun i => ?_)
  change ((σ.part i).bind _).map _ = ((σ.part i).map _).bind _
  rcases σ.part i with _ | ⟨c, e⟩
  · rfl
  · change ((DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g e).map _).map _ =
      (DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g e).map _
    rw [Option.map_map]
    rfl

open Classical in
/-- The configuration without its numbers. -/
def forget (σ : Numbered p K q) : Labelled K q where
  points := Finset.univ.biUnion fun i => (σ.part i).toFinset
  eq_of_toFun_eq a ha b hb t h := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def] at ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    obtain rfl := σ.eq_of_toFun_eq i j a b hi hj t h
    exact Option.some.inj (hi.symm.trans hj)
  lt_of_cell_lt a ha b hb k h t := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def] at ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact σ.lt_of_cell_lt i j a b hi hj k h t

/-- The curves of the configuration without numbers. -/
theorem mem_forget {σ : Numbered p K q} {b : Curve d q × DeltaN.Cell K} :
    b ∈ σ.forget.points ↔ ∃ i, σ.part i = some b := by
  classical
  simp [forget]

/-- Forgetting the numbers commutes with pullbacks. -/
theorem forget_pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Numbered p K q) :
    (σ.pull x).forget = σ.forget.pull x := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_forget, Labelled.mem_pull]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨a.1, ⟨i, ha⟩, rfl⟩
  · rintro ⟨c, ⟨i, h⟩, e⟩
    exact ⟨i, Option.map_eq_some_iff.2 ⟨_, h, Prod.ext e rfl⟩⟩

/-- Forgetting the numbers commutes with relabelling. -/
theorem forget_reindex (g : K' ⟶ K) (σ : Numbered p K q) :
    (σ.reindex g).forget = σ.forget.reindex g := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_forget, Labelled.mem_reindex]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨a.2, ⟨i, ha⟩, he⟩
  · rintro ⟨e, ⟨i, h⟩, he⟩
    exact ⟨i, Option.bind_eq_some_iff.2 ⟨_, h, Option.map_eq_some_iff.2 ⟨_, he, rfl⟩⟩⟩

end Numbered

/-- The `d`-uple simplicial space of configurations of some of `p` numbered points. -/
def numbered (p d : ℕ) : Local.Diagram d where
  obj K :=
    { obj := fun L => Numbered p K.unop L.unop.len
      map := fun f => TypeCat.ofHom
        (Numbered.pull fun k => stdSimplex.vertex (f.unop.toOrderHom k))
      map_id := fun L => by
        ext σ : 3
        exact Numbered.pull_vertices σ
      map_comp := fun f g => by
        ext σ : 3
        refine Eq.trans ?_ (Numbered.pull_pull _ _ σ).symm
        simp }
  map g :=
    { app := fun L => TypeCat.ofHom (Numbered.reindex g.unop)
      naturality := fun L L' f => by
        ext σ : 3
        exact (Numbered.pull_reindex _ g.unop σ).symm }
  map_id K := by
    ext L σ : 4
    exact Numbered.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact Numbered.reindex_comp g.unop h.unop σ

/-- The map of spaces of configurations that forgets the numbers. -/
def numberedForget (p d : ℕ) : numbered p d ⟶ labelled d where
  app K :=
    { app := fun _ => TypeCat.ofHom Numbered.forget
      naturality := fun _ _ f => by
        ext σ : 3
        exact Numbered.forget_pull _ σ }
  naturality _ _ g := by
    ext L σ : 4
    exact Numbered.forget_reindex g.unop σ

/-- The affine pullbacks of the numbered configurations of a level. -/
def numberedPullback (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.AffinePullback ((numbered p d).obj K) where
  pull x σ := Numbered.pull x σ
  pull_face _ _ := rfl
  pull_pull y x σ := Numbered.pull_pull y x σ

end TangleGeneral.DimensionZero
