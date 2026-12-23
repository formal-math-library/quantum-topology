import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridFamilies
import Canon.Lemmas.Checks.Proofs.PointedMorita.Sheets
import Canon.Lemmas.PointedMorita.StratifiedGrids

/-!
# The boxes of grids in a stratified Euclidean space

The boxes of a grid over a stratification are open subsets of `ℝⁿ`, and with a map out of a finite
set of copies a grid gives a family of open subsets of these copies.  This is natural for collapse
maps and for maps between sets of copies.

## Main definitions

* `FactorizationHomology.Stratification.gridsFam`: the boxes of a grid.
* `FactorizationHomology.Stratification.copiesFam`: the copies of the boxes of a grid.

## Main results

* `FactorizationHomology.Stratification.mem_gridsMap_gridsFam`,
  `FactorizationHomology.Stratification.map_copiesFam`: naturality.
-/

universe u

open CategoryTheory HigherCat Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

/-- Morphisms between equal families of open subsets are equal if their maps of indices are. -/
theorem OpenFam.hom_heq {A : Type u} [TopologicalSpace A] {U U' V V' : OpenFam A} (hU : U = U')
    (hV : V = V') {f : U ⟶ V} {g : U' ⟶ V'} (h : HEq f.1 g.1) : HEq f g := by
  subst hU hV
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

namespace Stratification

variable {n m : ℕ} {X Y : Stratification n m}

/-- The embedding of `ℝⁿ` in itself as the open cube of the points with coordinates between `-1`
and `1`. -/
def shrinkMap (n : ℕ) : C(ULift.{u} (Fin n → ℝ), ULift.{u} (Fin n → ℝ)) :=
  ⟨fun x => ⟨fun d => shrink (x.down d)⟩, continuous_uliftUp.comp (continuous_pi fun d =>
    continuous_shrink.comp ((continuous_apply d).comp continuous_uliftDown))⟩

/-- The functor that sends a grid to the family of its boxes in `ℝⁿ`. -/
def gridsFam (X : Stratification n m) : Grids.{u} X ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) :=
  Grid.toFam ⋙ OpenFam.preimage (shrinkMap n)

theorem mem_Ioo_shrunk_iff {f : X ⟶ Y} {d : Fin n} {s t x : ℝ} (hs : -1 < s) (hs' : s < 1)
    (ht : -1 < t) (ht' : t < 1) : shrink x ∈ Set.Ioo (shrunk (upperPoint f d) s)
      (shrunk (lowerPoint f d) t) ↔ ∃ y : ℝ, shrink y ∈ Set.Ioo s t ∧ f.collapse d x = y := by
  obtain ⟨a, rfl⟩ := exists_shrink_eq hs hs'
  obtain ⟨b, rfl⟩ := exists_shrink_eq ht ht'
  rw [shrunk_shrink, shrunk_shrink, Set.mem_Ioo, strictMono_shrink.lt_iff_lt,
    strictMono_shrink.lt_iff_lt, upperPoint_lt_iff, lt_lowerPoint_iff]
  constructor
  · intro h
    have e := EReal.coe_toReal (h.2.trans (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans h.1).ne'
    refine ⟨_, ⟨strictMono_shrink (EReal.coe_lt_coe_iff.1 ?_),
      strictMono_shrink (EReal.coe_lt_coe_iff.1 ?_)⟩, e.symm⟩
    · exact e.symm ▸ h.1
    · exact e.symm ▸ h.2
  · rintro ⟨y, ⟨h₁, h₂⟩, h⟩
    rw [h]
    exact ⟨EReal.coe_lt_coe_iff.2 (strictMono_shrink.lt_iff_lt.1 h₁),
      EReal.coe_lt_coe_iff.2 (strictMono_shrink.lt_iff_lt.1 h₂)⟩

/-- The boxes of the preimage of a grid under a collapse map are the preimages of its boxes. -/
theorem mem_gridsMap_gridsFam (f : X ⟶ Y) (g : Grids.{u} Y) (i : Fin (DeltaN.numCells g.shape)) :
    ((gridsFam X).obj ((gridsMap f).obj g)).mem i = comap f (((gridsFam Y).obj g).mem i) := by
  ext x
  have h := fun d => mem_Ioo_shrunk_iff (f := f) (d := d) (x := x.down d)
    ((Y.neg_one_le_leftEnd d _).trans_lt (g.2.1 d ((DeltaN.cellEquiv g.shape).symm i d)).1)
    ((g.2.1 d ((DeltaN.cellEquiv g.shape).symm i d)).2.1.trans_le (Y.rightEnd_le_one d _))
    ((Y.neg_one_le_leftEnd d _).trans_lt (g.2.1 d ((DeltaN.cellEquiv g.shape).symm i d)).2.2.1)
    ((g.2.1 d ((DeltaN.cellEquiv g.shape).symm i d)).2.2.2.1.trans_le (Y.rightEnd_le_one d _))
  constructor
  · intro hx
    choose y hy hy' using fun d => (h d).1 (hx d)
    exact ⟨⟨y⟩, hy, hy'⟩
  · exact fun ⟨y, hy, hy'⟩ d => (h d).2 ⟨y.down d, hy d, hy' d⟩

variable {r r' : SegalGamma}

/-- The functor that sends a map from a set of `r` copies of `ℝⁿ` to a finite set and a grid to the
family of the copies of the boxes of the grid, joined along the map. -/
def copiesFam (r : SegalGamma) (X : Stratification n m) :
    Under (FinPtd.ofGamma.{u}.obj r) × Grids.{u} X ⥤ OpenFam (Copies.{u} n r) :=
  (𝟭 _).prod (gridsFam X) ⋙ sheets _ r

theorem sheetsOpen_comap (φ : r ⟶ r') (f : X ⟶ Y) {k : ℕ}
    (ψ : FinPtd.ofGamma.{u}.obj r' ⟶ FinPtd.of k) (a : Fin k) (U : Opens (ULift.{u} (Fin n → ℝ))) :
    sheetsOpen (FinPtd.ofGamma.{u}.map φ ≫ ψ) a (comap f U) = preimage φ f (sheetsOpen ψ a U) := by
  ext ⟨i, x⟩
  constructor
  · rintro ⟨h, y, hy, hxy⟩
    obtain ⟨i', hi', h'⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨(i', y), ⟨h', hy⟩, hi', hxy⟩
  · rintro ⟨⟨i', y⟩, ⟨h', hy⟩, hi', hxy⟩
    exact ⟨Option.bind_eq_some_iff.2 ⟨i', hi', h'⟩, y, hy, hxy⟩

/-- **The copies of the boxes of grids are natural** for maps between sets of copies and for
collapse maps. -/
theorem map_copiesFam (φ : r ⟶ r') (f : X ⟶ Y) :
    (Under.map (FinPtd.ofGamma.{u}.map φ)).prod (gridsMap.{u} f) ⋙ copiesFam r X =
      copiesFam r' Y ⋙ OpenFam.mapOpens (preimage φ f) (disjoint_preimage φ f) := by
  have e : ∀ g, ((Under.map (FinPtd.ofGamma.{u}.map φ)).prod (gridsMap.{u} f) ⋙
      copiesFam r X).obj g =
        (copiesFam r' Y ⋙ OpenFam.mapOpens (preimage φ f) (disjoint_preimage φ f)).obj g := fun g =>
    congrArg (OpenFam.mk _) (funext fun i => (congrArg (sheetsOpen _ _)
      (mem_gridsMap_gridsFam f g.2 _)).trans (sheetsOpen_comap φ f g.1.hom _ _))
  exact CategoryTheory.Functor.hext e fun x y φ => OpenFam.hom_heq (e x) (e y) HEq.rfl

end Stratification

end FactorizationHomology
