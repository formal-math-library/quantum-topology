import Canon.Lemmas.Supplements.CobordismAction.Proofs.Zigzags

/-!
# The common corner of two zigzags

The corners of the two zigzags with a strand at rest are grids of cuts around a ball.  Such grids
are good for the faces of a corner, and so is the straight way between two of them.  So both zigzags
have the same corner up to components.

## Main definitions

* `Supplements.BallCuts.IsCorner`: the cuts around a ball.

## Main results

* `Supplements.BallCuts.IsCorner.isGoodOn`: the cuts around a ball are good for a corner.
* `Supplements.π₀_mk_cornerShift_zigzag`: the common corner.
-/

open CategoryTheory Opposite CobordismLow
open CobordismGeneral.Generation (cubePairIndex cubeFaces)
open CobordismGeneral.Values CobordismSingularities
open Canon (mapSpace)
open scoped Simplicial

noncomputable section

namespace Supplements

namespace BallCuts

variable {l : ℕ}

/-- A grid whose cuts from the second one on are those around a ball. -/
structure IsCorner (X : BallCuts (fun i => (cubePairIndex 1 i).len) l) : Prop where
  /-- The first parameter is bounded. -/
  abs_fst_le : ∀ s, |X.fst s| ≤ 1
  /-- The second parameter is one. -/
  snd_eq : ∀ s, X.snd s = 1
  /-- The cuts in the first direction. -/
  cut_zero : ∀ j s, X.cut 0 j s = zigzagCut 0 j
  /-- The cuts in the second direction. -/
  cut_one : ∀ (j : Fin 4) s, j ≠ 0 → X.cut 1 j s = 2 * (j : ℕ) - 4 - X.fst s
  /-- The cuts in the last direction. -/
  cut_two : ∀ j s, X.cut 2 j s = zigzagCut 2 j

/-- The way between grids around balls. -/
theorem IsCorner.path {X Y : BallCuts (fun i => (cubePairIndex 1 i).len) 0} (hX : X.IsCorner)
    (hY : Y.IsCorner) : (path X Y).IsCorner where
  abs_fst_le s := abs_le.2 (between_mem_Icc (ramp_mem_Icc s) (abs_le.1 (hX.abs_fst_le 1))
    (abs_le.1 (hY.abs_fst_le 1)))
  snd_eq s := (congrArg₂ (fun x y => between x y _) (hX.snd_eq 1) (hY.snd_eq 1)).trans
    (between_self _ _)
  cut_zero j s := (congrArg₂ (fun x y => between x y _) (hX.cut_zero j 1) (hY.cut_zero j 1)).trans
    (between_self _ _)
  cut_one j s hj := by
    refine (congrArg₂ (fun x y => between x y _) (hX.cut_one j 1 hj) (hY.cut_one j 1 hj)).trans ?_
    change _ = _ - between _ _ _
    rw [between, between]
    ring
  cut_two j s := (congrArg₂ (fun x y => between x y _) (hX.cut_two j 1) (hY.cut_two j 1)).trans
    (between_self _ _)

/-- A grid around balls is good for the corner of a configuration of a cancelling pair. -/
theorem IsCorner.isGoodOn {X : BallCuts (fun i => (cubePairIndex 1 i).len) l} (hX : X.IsCorner) :
    X.IsGoodOn (cubeFaces 1 Local.pairCorner) ∅ := by
  intro d g hg hl s
  have hl' : (0 : Fin 1) ∈ (Local.face g).2 := Local.mem_labels.2 hl
  have hmem : ∀ i j, Local.vertexMap g i j ∈ (Local.face g).1 i := fun i j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hg
  have hlow : ∀ j, Local.vertexMap g 2 j = (0 : Fin 3) ∨ Local.vertexMap g 2 j = (1 : Fin 3) :=
    fun j => (Finset.mem_insert.1 (h₁ (hmem 2 j))).imp_right Finset.mem_singleton.1
  have hcut : ∀ j (n : Fin 3), Local.vertexMap g 2 j = n →
      (X.reindex (Local.vertexMap g)).cut 2 j s = -(7 / 2) + 7 / 2 * (n : ℕ) := fun j n hn =>
    (hX.cut_two _ s).trans (congrArg (fun n : Fin 3 => zigzagCut 2 n) hn)
  refine (hX.snd_eq s).symm ▸ hasGoodCuts_corner (hX.abs_fst_le s) (fun j => ?_) (fun j => ?_)
    fun j => ?_
  · exact (le_abs_zigzagCut _).trans_eq (congrArg abs (hX.cut_zero _ s).symm)
  · have hn : ∀ n : Fin 4, Local.vertexMap g 1 j = n → n ≠ 0 →
        (X.reindex (Local.vertexMap g)).cut 1 j s + X.fst s = 2 * (n : ℕ) - 4 := fun n hn hn₀ => by
      refine (congrArg (· + X.fst s) ((congrArg (fun n => X.cut 1 n s) hn).trans
        (hX.cut_one n s hn₀))).trans ?_
      ring
    rcases (Finset.mem_insert.1 (h₀ (hmem 1 j))).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1 with h | h | h
    · refine .inl ((hn 1 h (by decide)).trans ?_)
      norm_num
    · refine .inr (.inr ⟨(hn 2 h (by decide)).trans ?_, fun y => ?_⟩)
      · norm_num
      · refine (hcut y 1 ((hlow y).resolve_left fun hy => h₂ ⟨hl', ?_, ?_⟩)).trans ?_
        · exact Finset.singleton_subset_iff.2 (h ▸ hmem 1 j)
        · exact Finset.singleton_subset_iff.2 (hy ▸ hmem 2 y)
        · norm_num
    · refine .inr (.inl ((hn 3 h (by decide)).trans ?_))
      norm_num
  · refine (hlow j).imp (fun h => (hcut j 0 h).trans ?_) fun h => (hcut j 1 h).trans ?_ <;> norm_num

end BallCuts

/-- The shift of the cuts in the second direction. -/
def cubeShift : cubePairIndex 1 ⟶ cubePairIndex 1 :=
  Fin.cases (𝟙 (⦋1⦌ : SimplexCategory)) fun i => shiftVertices i

/-- The first zigzag is a grid around a ball. -/
theorem isCorner_zigzag : (zigzag (-1)).IsCorner where
  abs_fst_le _ := by
    change |(-1 : ℝ)| ≤ 1
    norm_num
  snd_eq _ := rfl
  cut_zero _ _ := rfl
  cut_one j _ _ := by
    change zigzagCut 1 (j : ℕ) = _ - -1
    rw [zigzagCut_one]
    ring
  cut_two _ _ := rfl

/-- The second zigzag with shifted cuts is a grid around a ball. -/
theorem isCorner_shifted_zigzag :
    ((zigzag 1).reindex fun i => (cubeShift i).toOrderHom).IsCorner where
  abs_fst_le _ := by
    change |(1 : ℝ)| ≤ 1
    norm_num
  snd_eq _ := rfl
  cut_zero _ _ := rfl
  cut_one j _ hj := by
    change zigzagCut 1 (shiftCuts.toOrderHom j : ℕ) = _ - 1
    have e : (shiftCuts.toOrderHom j : ℕ) + 1 = j :=
      (by decide : ∀ j : Fin 4, j ≠ 0 → (shiftCuts.toOrderHom j : ℕ) + 1 = j) j hj
    rw [zigzagCut_one, ← e]
    push_cast
    ring
  cut_two _ _ := rfl

variable {len : Fin 3 → ℕ} (S : AxisStrand len ∅)

/-- The corner of a mirrored configuration is that of the grid with shifted cuts. -/
theorem map_cornerShift_comp_toHom (hX : (zigzag 1).IsGoodOn (cubeFaces 1 mirrorRegion) ∅)
    (hX' : ((zigzag 1).reindex fun i => (cubeShift i).toOrderHom).IsGoodOn
      (cubeFaces 1 Local.pairCorner) ∅) :
    (cubeTwo 1).map cornerShift ≫ cubeAll mirrorRegion 1 ≫ (BallCuts.restElements S hX).toHom =
      cubeAll Local.pairCorner 1 ≫ (BallCuts.restElements S hX').toHom := by
  ext d L x
  refine congrArg (((withoutBeads len).toDiagram.obj d).map (L.unop.const ⦋0⦌ 0).op)
    (Subtype.ext (BallCuts.toTuple_congr (fun i j s => ?_) (fun _ => rfl) (fun _ => rfl) rfl rfl
      fun _ _ _ => ⟨rfl, rfl⟩))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- A grid of cuts over fewer faces. -/
theorem cubePartMap_comp_toHom {s t : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ t)
    {X : BallCuts (fun i => (cubePairIndex 1 i).len) 0}
    (hX : X.IsGoodOn (cubeFaces 1 t) ∅) (hX' : X.IsGoodOn (cubeFaces 1 s) ∅) :
    cubePartMap 1 h ≫ cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom =
      cubeAll s 1 ≫ (BallCuts.restElements S hX').toHom := by
  ext d L x
  rfl

/-- Reading in two directions is natural. -/
theorem comp_toLastTwo {j : ℕ} {W W' : Local.Diagram 2} {Y : Local.Diagram (j + 2)} (f : W ⟶ W')
    (v : (cubeTwo j).obj W' ⟶ Y) : f ≫ toLastTwo j v = toLastTwo j ((cubeTwo j).map f ≫ v) := by
  rw [toLastTwo, toLastTwo, Functor.whiskerLeft_comp, ← Category.assoc, comp_cubeUnit,
    Category.assoc]

/-- **The two zigzags have the same corner** up to components. -/
theorem π₀_mk_cornerShift_zigzag :
    SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ toLastTwo 1 (cubeAll mirrorRegion 1 ≫
        (BallCuts.restElements S isGoodOn_mirrorRegion).toHom))) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono
        (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le))) ≫
          toLastTwo 1 (cubeAll Local.pairRegion 1 ≫
            (BallCuts.restElements S isGoodOn_pairRegion).toHom))) := by
  rw [comp_toLastTwo, comp_toLastTwo, ← cubeTwoMaps_ofHom, ← cubeTwoMaps_ofHom,
    map_cornerShift_comp_toHom S _ isCorner_shifted_zigzag.isGoodOn]
  refine (congrArg (SSet.mapπ₀ (cubeTwoMaps 1 _ _).hom) (mapSpace.π₀_mk_ofHom_comp_left _
    (BallCuts.π₀_mk_restElements_eq S (isCorner_shifted_zigzag.path isCorner_zigzag).isGoodOn
      isCorner_shifted_zigzag.isGoodOn isCorner_zigzag.isGoodOn))).trans ?_
  rw [← cubePartMap_comp_toHom S (Local.pairCorner_le_old.trans
    (Local.pairOld_le.trans Local.pairCell_le)) isGoodOn_pairRegion]
  rfl

end Supplements
