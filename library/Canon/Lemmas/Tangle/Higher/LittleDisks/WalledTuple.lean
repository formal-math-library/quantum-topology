import Canon.Lemmas.Bordism.Higher.IntGap
import Canon.Lemmas.Tangle.Higher.LittleDisks.Placement

/-!
# Tangles in the disk between walls

A family of intervals in each of the `m` directions of `ℝ^m` cuts it into cells.  A walled tuple
is a tuple of framed tangles over the open unit disk of `ℝ^m` with common intervals in the other
directions, one for each cell and lying in it.  A placement of little disks puts a tuple of tangles
in the disk between its walls.

## Main definitions

* `HigherTangle.WalledTuple m k P kk l`: the `l`-simplices of walled tuples for the multi-index
  `P`.
* `HigherTangle.DiskPlacement.toOperator`: the operator into the cells that forgets the walls of a
  placement.
* `HigherTangle.DiskPlacement.fill`: a placement filled with tangles.
* `HigherTangle.walledTuples m k P`: the walled tuples as a multi-simplicial space.
-/

open CategoryTheory Opposite InfinityCat

namespace HigherTangle

open HigherBord

/-- An `l`-simplex of walled tuples: a family of intervals in each of the `m` directions of `P`,
and for each cell a family of tangles over the open unit disk in the gaps of this cell. -/
@[ext]
structure WalledTuple (m k : ℕ) (P : Fin m → SimplexCategory) (kk : Fin (0 + k) → ℕ) (l : ℕ) where
  /-- The walls. -/
  I (j : Fin m) : IntSimplex (P j).len l
  /-- The tangles, numbered by the cells. -/
  tuple : DiskTuple m k kk l (DeltaN.numCells P)
  /-- The tangle of a cell lies in its gaps. -/
  inGap : ∀ c, ∀ x ∈ (tuple.tangle (DeltaN.cellEquiv P c)).M, ∀ j, (I j).InGap (c j) x.2.2 (x.1 j)

namespace WalledTuple

variable {m k l l' l'' : ℕ} {P : Fin m → SimplexCategory} {kk kk' kk'' : Fin (0 + k) → ℕ}

/-- The walled tuple pulled back along a map of vertex sets. -/
noncomputable def spatial (φ : Fin (l' + 1) → Fin (l + 1)) (w : WalledTuple m k P kk l) :
    WalledTuple m k P kk l' where
  I j := (w.I j).spatial φ
  tuple := w.tuple.spatial φ
  inGap c x hx := w.inGap c (Total.map φ x) hx

/-- The walled tuple with intervals of the last directions selected by monotone maps. -/
noncomputable def reindex (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (w : WalledTuple m k P kk l) : WalledTuple m k P kk' l where
  I := w.I
  tuple := w.tuple.reindex g
  inGap c x hx := w.inGap c x hx.1

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (w : WalledTuple m k P kk l) : w.spatial id = w :=
  WalledTuple.ext (funext fun j => (w.I j).spatial_id) w.tuple.spatial_id

/-- Pulling back along a composite is pulling back twice. -/
theorem spatial_comp (φ : Fin (l'' + 1) → Fin (l' + 1)) (ψ : Fin (l' + 1) → Fin (l + 1))
    (w : WalledTuple m k P kk l) : w.spatial (ψ ∘ φ) = (w.spatial ψ).spatial φ :=
  WalledTuple.ext (funext fun j => IntSimplex.spatial_comp φ ψ (w.I j))
    (w.tuple.spatial_comp φ ψ)

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (w : WalledTuple m k P kk l) : w.reindex (fun _ => OrderHom.id) = w :=
  WalledTuple.ext rfl w.tuple.reindex_id

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (h : ∀ i, Fin (kk'' i + 1) →o Fin (kk' i + 1)) (w : WalledTuple m k P kk l) :
    (w.reindex g).reindex h = w.reindex fun i => (g i).comp (h i) :=
  WalledTuple.ext rfl (w.tuple.reindex_comp g h)

/-- Selecting intervals commutes with pullbacks. -/
theorem spatial_reindex (φ : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) (w : WalledTuple m k P kk l) :
    (w.reindex g).spatial φ = (w.spatial φ).reindex g :=
  WalledTuple.ext rfl (w.tuple.spatial_reindex φ g)

end WalledTuple

/-- The multi-simplicial space of walled tuples for the multi-index `P`. -/
noncomputable def walledTuples (m k : ℕ) (P : Fin m → SimplexCategory) :
    (Fin (0 + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj Q :=
    { obj := fun L => WalledTuple m k P (fun i => (Q.unop i).len) L.unop.len
      map := fun φ => TypeCat.ofHom fun w => w.spatial φ.unop.toOrderHom
      map_id := fun L => by
        ext w : 3
        exact w.spatial_id
      map_comp := fun φ ψ => by
        ext w : 3
        exact w.spatial_comp ψ.unop.toOrderHom φ.unop.toOrderHom }
  map g :=
    { app := fun L => TypeCat.ofHom fun w => w.reindex fun i => (g.unop i).toOrderHom
      naturality := fun L L' φ => by
        ext w : 3
        exact (w.spatial_reindex φ.unop.toOrderHom fun i => (g.unop i).toOrderHom).symm }
  map_id Q := by
    ext L w : 4
    exact w.reindex_id
  map_comp g h := by
    ext L w : 4
    exact (w.reindex_comp (fun i => (g.unop i).toOrderHom) fun i => (h.unop i).toOrderHom).symm

namespace DiskPlacement

variable {m k l l' p q : ℕ} {P : Fin m → SimplexCategory} {kk kk' : Fin (0 + k) → ℕ}

/-- The operator from the inputs of a placement to its cells: the walls are forgotten. -/
def toOperator (w : DiskPlacement m l p P) : DiskOperator m l p (DeltaN.numCells P) :=
  ⟨fun i => (w.part i).map fun x => (DeltaN.cellEquiv P x.1, x.2), fun i i' c d d' h h' hne s => by
    obtain ⟨x, hx, hxd⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', hxd'⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨-, rfl⟩ := Prod.mk.inj hxd
    obtain ⟨-, rfl⟩ := Prod.mk.inj hxd'
    exact w.apart i i' x x' hx hx' hne s⟩

/-- A disk of a placement lies in the gaps of its cell. -/
theorem inGap_of_mem_ball (w : DiskPlacement m l p P) {i : Fin p}
    {x : DeltaN.Cell P × DiskFamily m l} (h : w.part i = some x) {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ Metric.ball (x.2.disk s).centre (x.2.disk s).radius) (j : Fin m) :
    (w.I j).InGap (x.1 j) s (v j) := by
  have hw := w.between i x h s j
  have h1 := (PiLp.norm_apply_le (v - (x.2.disk s).centre) j).trans_lt (mem_ball_iff_norm.1 hv)
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h1
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- A placement filled with tangles over the unit disk. -/
noncomputable def fill (w : DiskPlacement m l p P) (T : DiskTuple m k kk l p) :
    WalledTuple m k P kk l where
  I := w.I
  tuple := T.operate w.toOperator
  inGap c x hx j := by
    obtain ⟨i, d, h, hxd⟩ := (DiskTuple.mem_operateAt_iff _ T _ x).1 hx
    obtain ⟨y, hy, hyd⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hc, rfl⟩ := Prod.mk.inj hyd
    obtain rfl := (DeltaN.cellEquiv P).injective hc
    exact w.inGap_of_mem_ball hy (y.2.mem_ball_of_mem_move (T.inDisk i) hxd) j

end DiskPlacement

end HigherTangle
