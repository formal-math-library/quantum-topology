import Canon.Lemmas.Tangle.Higher.LittleDisks.AtWalls
import Canon.Lemmas.Tangle.Higher.LittleDisks.Walls

/-!
# Walled tuples of tangles are tangles over the ball

The tangles of a walled tuple lie in different cells of the walls, so that they have a union, cut
at the walls.  This is a bijection with the families of framed tangles over the open unit ball.  A
placement of little disks filled with tangles becomes such a family, naturally in the multi-index
of the walls and of the tangles.

## Main definitions and results

* `HigherTangle.WalledAt.join`, `HigherTangle.WalledAt.split`: the union and its inverse.
* `HigherTangle.walledIso`: the isomorphism of simplicial sets.
* `HigherTangle.DiskPlacement.glue`: a placement filled with tangles, as tangles over the ball.
* `HigherTangle.DiskPlacement.glue_reindex`: its naturality in the multi-index.
-/

open CategoryTheory Opposite InfinityCat

namespace HigherTangle

open HigherBord

variable {m k l l' : ℕ}

namespace DiskPlacement

variable {p q : ℕ} {P : Fin m → SimplexCategory} {kk : Fin (0 + k) → ℕ}

/-- Filling commutes with pullbacks. -/
theorem fill_spatial (φ : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p P)
    (T : DiskTuple m k kk l p) : (w.fill T).spatial φ = (w.spatial φ).fill (T.spatial φ) :=
  WalledTuple.ext rfl ((DiskTuple.spatial_operate φ _ T).trans
    (congrArg (DiskTuple.operate · _) (w.toOperator_spatial φ).symm))

/-- Filling commutes with operators. -/
theorem fill_operate (f : DiskOperator m l p q) (w : DiskPlacement m l q P)
    (T : DiskTuple m k kk l p) : (w.operate f).fill T = w.fill (T.operate f) :=
  WalledTuple.ext rfl ((congrArg (DiskTuple.operate · T) (w.toOperator_operate f)).trans
    (DiskTuple.operate_comp f _ T))

end DiskPlacement

/-- The walled tuples for a multi-index in all directions. -/
abbrev WalledAt (m k : ℕ) (K : Fin (m + k) → SimplexCategory) (l : ℕ) : Type :=
  WalledTuple m k (fun j => K (Fin.castAdd k j)) (fun i => (K (lastIndex m i)).len) l

namespace WalledAt

variable {K : Fin (m + k) → SimplexCategory}

/-- The tangles of a walled tuple have a union with the walls as intervals of the first
directions. -/
theorem exists_join (w : WalledAt m k K l) : ∃ ρ : TangSimplex 0 m k (fun i => (K i).len) l,
    ρ.I = joinI w.I w.tuple.I ∧ ρ.framedPoints =
      ⋃ a, FramedPoint.recoord (boxIndex m k) ⁻¹' (w.tuple.tangle a).framedPoints := by
  have hgap : ∀ a, ∀ x ∈ (w.tuple.tangle a).M, ∀ j,
      (w.I j).InGap ((DeltaN.cellEquiv _).symm a j) x.2.2 (x.1 j) := fun a x hx =>
    w.inGap _ x (by rwa [Equiv.apply_symm_apply])
  have key := TangSimplex.exists_framedPoints_eq_iUnion
    (joinI (K := fun i => (K i).len) w.I w.tuple.I)
    (fun a => (w.tuple.tangle a).atWalls (K := fun i => (K i).len) w.I
      fun x hx j => ⟨_, hgap a x hx j⟩)
    (fun a => congrArg (joinI (K := fun i => (K i).len) w.I) (w.tuple.I_eq a))
    fun a b hab => Set.disjoint_left.2 fun x hx hx' => hab ((DeltaN.cellEquiv _).symm.injective
      (funext fun j => (hgap a _ hx j).unique (hgap b _ hx' j)))
  simpa only [TangSimplex.framedPoints_atWalls] using key

/-- The union of the tangles of a walled tuple. -/
noncomputable def join (w : WalledAt m k K l) : TangSimplex 0 m k (fun i => (K i).len) l :=
  w.exists_join.choose

/-- The intervals of the union. -/
theorem join_I (w : WalledAt m k K l) : w.join.I = joinI w.I w.tuple.I :=
  w.exists_join.choose_spec.1

/-- The framed points of the union. -/
theorem mem_framedPoints_join (w : WalledAt m k K l) {x : FramedPoint 0 (m + k) l} :
    x ∈ w.join.framedPoints ↔
      ∃ a, FramedPoint.recoord (boxIndex m k) x ∈ (w.tuple.tangle a).framedPoints := by
  rw [join, w.exists_join.choose_spec.2]
  exact Set.mem_iUnion

/-- The tangle of a cell is the part of the union in its gaps. -/
theorem mem_framedPoints_tangle (w : WalledAt m k K l) (c) {y : FramedPoint m (0 + k) l} :
    y ∈ (w.tuple.tangle (DeltaN.cellEquiv _ c)).framedPoints ↔
      FramedPoint.recoord (boxIndex m k).symm y ∈ w.join.framedPoints ∧
        ∀ j, (w.I j).InGap (c j) y.1.2.2 (y.1.1 j) := by
  rw [mem_framedPoints_join, FramedPoint.recoord_recoord_symm]
  refine ⟨fun h => ⟨⟨_, h⟩, w.inGap c _ h.1⟩, fun ⟨⟨a, ha⟩, h⟩ => ?_⟩
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv _).surjective a
  rwa [show c = c' from funext fun j => (h j).unique (w.inGap c' _ ha.1 j)]

/-- The walls and the union determine a walled tuple. -/
theorem join_injective : Function.Injective (join (K := K) (l := l)) := by
  intro w w' h
  have hI : joinI (K := fun i => (K i).len) w.I w.tuple.I = joinI w'.I w'.tuple.I := by
    rw [← join_I, ← join_I, h]
  have h1 : w.I = w'.I := funext fun j => by
    have := congrFun hI (Fin.castAdd k j)
    rwa [joinI_castAdd, joinI_castAdd] at this
  have h2 : w.tuple.I = w'.tuple.I := funext fun i => by
    have := congrFun hI (lastIndex m i)
    rwa [joinI_lastIndex, joinI_lastIndex] at this
  refine WalledTuple.ext h1 (DiskTuple.ext h2 (funext fun a => ?_))
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective a
  refine TangSimplex.ext_framedPoints (((w.tuple.I_eq _).trans h2).trans (w'.tuple.I_eq _).symm)
    (Set.ext fun y => ?_)
  rw [mem_framedPoints_tangle, mem_framedPoints_tangle, h, h1]

/-- The union lies over the open unit ball. -/
theorem inBall_join (w : WalledAt m k K l) : w.join.InBall := by
  intro x hx
  obtain ⟨H, hH⟩ := TangSimplex.exists_mem_framedPoints hx
  obtain ⟨a, ha⟩ := w.mem_framedPoints_join.1 hH
  exact w.tuple.inDisk a (Total.recoord (boxIndex m k) x) (TangSimplex.mem_of_mem_framedPoints ha)

/-- The parts of a family of tangles over the ball in the cells of its walls. -/
noncomputable def split (σ : TangSimplex 0 m k (fun i => (K i).len) l) (h : σ.InBall) :
    WalledAt m k K l where
  I j := σ.I (Fin.castAdd k j)
  tuple := ⟨(fun i => σ.I (lastIndex m i), fun a => (σ.reindex
      (cellHom (K := fun i => (K i).len) ((DeltaN.cellEquiv _).symm a))).offWalls (h.reindex _)),
    fun a => funext fun i => congrArg (fun g => (σ.I (lastIndex m i)).reindex g)
      (cellHom_lastIndex (K := fun i => (K i).len) _ i),
    fun a => TangSimplex.inDisk_offWalls _ (h.reindex _)⟩
  inGap c x hx j := by
    have hj := (σ.mem_cell_iff _ hx.1).1 hx.2 j
    rwa [Equiv.symm_apply_apply, recoord_boxIndex_symm_castAdd] at hj

/-- A family of tangles over the ball is the union of its parts in the cells. -/
theorem join_split (σ : TangSimplex 0 m k (fun i => (K i).len) l) (h : σ.InBall) :
    (split σ h).join = σ := by
  refine TangSimplex.ext_framedPoints ((join_I _).trans (eq_joinI (K := fun i => (K i).len)
    (fun _ => rfl) fun _ => rfl).symm) (Set.ext fun x => ?_)
  · have hx : ∀ a, FramedPoint.recoord (boxIndex m k) x ∈
        ((split σ h).tuple.tangle a).framedPoints ↔ x ∈ (σ.reindex
          (cellHom (K := fun i => (K i).len) ((DeltaN.cellEquiv _).symm a))).framedPoints :=
      fun a => TangSimplex.recoord_mem_framedPoints_offWalls _ (h.reindex _)
    rw [mem_framedPoints_join]
    simp only [hx, TangSimplex.mem_framedPoints_reindex]
    refine ⟨fun ⟨a, ha⟩ => ha.1, fun h' => ?_⟩
    obtain ⟨c, hc, -⟩ := σ.existsUnique_piece (TangSimplex.mem_of_mem_framedPoints h')
    refine ⟨DeltaN.cellEquiv _ c, h', (σ.mem_cell_iff _ hc.1).2 ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hc.2

/-- Unions commute with pullbacks. -/
theorem join_spatial (φ : Fin (l' + 1) → Fin (l + 1)) (w : WalledAt m k K l) :
    join (w.spatial φ) = w.join.spatial φ := by
  refine TangSimplex.ext_framedPoints ((join_I _).trans (eq_joinI (K := fun i => (K i).len)
    (fun j => ?_) fun i => ?_).symm) (Set.ext fun x => ?_)
  · exact congrArg (IntSimplex.spatial φ) ((congrFun w.join_I _).trans (joinI_castAdd _ _ j))
  · exact congrArg (IntSimplex.spatial φ) ((congrFun w.join_I _).trans (joinI_lastIndex _ _ i))
  · exact (mem_framedPoints_join _).trans
      (w.mem_framedPoints_join (x := (Total.map φ x.1, x.2))).symm

/-- The bijection of the walled tuples with the families of tangles over the ball. -/
noncomputable def joinEquiv (K : Fin (m + k) → SimplexCategory) (l : ℕ) :
    WalledAt m k K l ≃ {σ : TangSimplex 0 m k (fun i => (K i).len) l // σ.InBall} where
  toFun w := ⟨w.join, w.inBall_join⟩
  invFun σ := split σ.1 σ.2
  left_inv _ := join_injective (join_split _ _)
  right_inv _ := Subtype.ext (join_split _ _)

end WalledAt

/-- The walled tuples are the tangles over the ball. -/
noncomputable def walledIso (K : Fin (m + k) → SimplexCategory) :
    (walledTuples m k fun j => K (Fin.castAdd k j)).obj (op fun i => K (lastIndex m i)) ≅
      (ballTang m k).obj (op K) :=
  NatIso.ofComponents (fun L => (WalledAt.joinEquiv K L.unop.len).toIso) fun φ => by
    ext w : 3
    exact Subtype.ext (WalledAt.join_spatial φ.unop.toOrderHom w)

/-- Over a cell with given numbers in its gaps, the cells whose selected gaps contain these numbers
are those that cover it. -/
theorem DiskPlacement.cover_eq_some_iff {P P' : Fin m → SimplexCategory} (g : P' ⟶ P)
    {I : ∀ j, IntSimplex (P j).len l} {c : DeltaN.Cell P} {s : ExtSimplex l} {t : Fin m → ℝ}
    (h : ∀ j, (I j).InGap (c j) s (t j)) (d : DeltaN.Cell P') :
    cover g c = some d ↔ ∀ j, ((I j).reindex (g j).toOrderHom).InGap (d j) s (t j) := by
  refine (DeltaN.cutCell_eq_some_iff _ c d).trans (forall_congr' fun j => ?_)
  rw [(I j).inGap_reindex_iff (g j).toOrderHom (h j), HigherCat.cutIndex_eq_succ_iff,
    Fin.le_castSucc_iff]

/-- Numbers in the gaps of a cell lie in the box of selected intervals when a cell covers it. -/
theorem DiskPlacement.exists_cover_iff {P P' : Fin m → SimplexCategory} (g : P' ⟶ P)
    {I : ∀ j, IntSimplex (P j).len l} {c : DeltaN.Cell P} {s : ExtSimplex l} {t : Fin m → ℝ}
    (h : ∀ j, (I j).InGap (c j) s (t j)) :
    (∃ d, cover g c = some d) ↔ (t, s) ∈ boxFamily fun j => (I j).reindex (g j).toOrderHom := by
  simp only [cover_eq_some_iff g h]
  refine ⟨fun ⟨d, hd⟩ j => (hd j).not_mem.1, fun hb => ?_⟩
  choose d hd using fun j => (((I j).reindex (g j).toOrderHom).existsUnique_inGap (hb j).1 (hb j).2
    fun i => (h j).not_mem.2 _).exists
  exact ⟨d, hd⟩

namespace DiskPlacement

variable {p q : ℕ} {K K' : Fin (m + k) → SimplexCategory}

/-- A placement filled with tangles, as a family of tangles over the ball. -/
noncomputable def glue (w : DiskPlacement m l p fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) :
    TangSimplex 0 m k (fun i => (K i).len) l :=
  WalledAt.join (w.fill T)

/-- The intervals of a filled placement. -/
theorem glue_I (w : DiskPlacement m l p fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) :
    (w.glue T).I = joinI (K := fun i => (K i).len) w.I T.I :=
  WalledAt.join_I _

/-- The framed points of a filled placement are those of the moved tangles. -/
theorem mem_framedPoints_glue (w : DiskPlacement m l p fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) {x : FramedPoint 0 (m + k) l} :
    x ∈ (w.glue T).framedPoints ↔ ∃ i y, w.part i = some y ∧
      FramedPoint.recoord (boxIndex m k) x ∈ (y.2.move (T.tangle i)).framedPoints := by
  refine (WalledAt.mem_framedPoints_join _).trans ⟨fun ⟨a, ha⟩ => ?_, fun ⟨i, y, h, hx⟩ => ?_⟩
  · obtain ⟨i, d, h, hx⟩ := (DiskTuple.mem_framedPoints_operateAt _ T a).1 ha
    obtain ⟨y, hy, hyd⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj hyd
    exact ⟨i, y, hy, hx⟩
  · exact ⟨DeltaN.cellEquiv _ y.1, (DiskTuple.mem_framedPoints_operateAt _ T _).2
      ⟨i, y.2, Option.map_eq_some_iff.2 ⟨y, h, rfl⟩, hx⟩⟩

/-- Gluing commutes with pullbacks. -/
theorem glue_spatial (φ : Fin (l' + 1) → Fin (l + 1))
    (w : DiskPlacement m l p fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) :
    (w.glue T).spatial φ = (w.spatial φ).glue (T.spatial φ) :=
  (WalledAt.join_spatial φ _).symm.trans (congrArg WalledAt.join (w.fill_spatial φ T))

/-- Gluing commutes with operators. -/
theorem glue_operate (f : DiskOperator m l p q)
    (w : DiskPlacement m l q fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) :
    (w.operate f).glue T = w.glue (T.operate f) :=
  congrArg WalledAt.join (w.fill_operate f T)

/-- Filling a placement is natural in the multi-index. -/
theorem glue_reindex (g : K' ⟶ K) (w : DiskPlacement m l p fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l p) :
    (w.glue T).reindex (fun i => (g i).toOrderHom) =
      (w.reindex fun j => g (Fin.castAdd k j)).glue
        (T.reindex fun i => (g (lastIndex m i)).toOrderHom) := by
  have hI := w.glue_I T
  have hJ : (fun i => ((w.glue T).I i).reindex (g i).toOrderHom) = joinI (K := fun i => (K' i).len)
      (fun j => (w.I j).reindex (g (Fin.castAdd k j)).toOrderHom)
      fun i => (T.I i).reindex (g (lastIndex m i)).toOrderHom :=
    eq_joinI (K := fun i => (K' i).len)
      (fun j => congrArg (IntSimplex.reindex _) ((congrFun hI _).trans (joinI_castAdd _ _ j)))
      fun i => congrArg (IntSimplex.reindex _) ((congrFun hI _).trans (joinI_lastIndex _ _ i))
  refine TangSimplex.ext_framedPoints (hJ.trans (glue_I (K := K')
    (w.reindex fun j => g (Fin.castAdd k j)) (T.reindex fun i =>
      (g (lastIndex m i)).toOrderHom)).symm) (Set.ext fun x => ?_)
  rw [TangSimplex.mem_framedPoints_reindex, mem_framedPoints_glue, mem_framedPoints_glue, hJ,
    mem_boxFamily_joinI]
  have key : ∀ i y, w.part i = some y →
      FramedPoint.recoord (boxIndex m k) x ∈ (y.2.move (T.tangle i)).framedPoints →
      ((∃ d, cover (fun j => g (Fin.castAdd k j)) y.1 = some d) ↔
        ((Total.recoord (boxIndex m k) x.1).1, x.1.2.2) ∈
          boxFamily fun j => (w.I j).reindex (g (Fin.castAdd k j)).toOrderHom) :=
    fun i y h hx => exists_cover_iff _ fun j => w.inGap_of_mem_ball h
      (y.2.mem_ball_of_mem_move (T.inDisk i) (TangSimplex.mem_of_mem_framedPoints hx)) j
  have hr : ∀ i (d : DiskFamily m l), FramedPoint.recoord (boxIndex m k) x ∈ (d.move ((T.reindex
      fun i => (g (lastIndex m i)).toOrderHom).tangle i)).framedPoints ↔
        FramedPoint.recoord (boxIndex m k) x ∈ (d.move (T.tangle i)).framedPoints ∧
          (Total.recoord (boxIndex m k) x.1).2 ∈
            boxFamily fun i => (T.I i).reindex (g (lastIndex m i)).toOrderHom := fun i d => by
    change _ ∈ (d.move ((T.tangle i).reindex _)).framedPoints ↔ _
    rw [DiskFamily.move_reindex, TangSimplex.mem_framedPoints_reindex, ← T.I_eq i]
    rfl
  constructor
  · rintro ⟨⟨i, y, h, hx⟩, hb1, hb2⟩
    obtain ⟨d, hd⟩ := (key i y h hx).2 hb1
    exact ⟨i, (d, y.2), Option.bind_eq_some_iff.2 ⟨y, h, Option.map_eq_some_iff.2 ⟨d, hd, rfl⟩⟩,
      (hr i y.2).2 ⟨hx, hb2⟩⟩
  · rintro ⟨i, y', h', hx'⟩
    obtain ⟨y, h, hy⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨hx, hb2⟩ := (hr i y.2).1 hx'
    exact ⟨⟨i, y, h, hx⟩, (key i y h hx).1 ⟨d, hd⟩, hb2⟩

end DiskPlacement

end HigherTangle
