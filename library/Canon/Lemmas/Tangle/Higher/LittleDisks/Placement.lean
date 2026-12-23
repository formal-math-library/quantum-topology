import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Tangle.Higher.LittleDisks

/-!
# Little disks between walls

A family of intervals in each of the `m` directions of `ℝ^m` cuts it into cells, which are
numbered by the cells of a multi-index.  A placement puts some of `p` little disks into cells,
pairwise apart.  Placements are selected by maps of multi-indices, as framed tangles are, and
an operator of the little disks operad puts its disks into those of a placement.

## Main definitions

* `HigherTangle.DiskPlacement m l p K`: the `l`-simplices of placements of `p` disks in the
  cells of `K`.
* `HigherTangle.placements m`: the placements, as a functor of the operators and the
  multi-indices.
-/

open CategoryTheory Opposite Simplicial InfinityCat

namespace HigherTangle

open HigherBord

/-- The disks of a composite lie in those of the outer family. -/
theorem DiskFamily.ball_comp_subset {r l : ℕ} (d' d : DiskFamily r l) (s : ExtSimplex l) :
    Metric.ball ((d'.comp d).disk s).centre ((d'.comp d).disk s).radius ⊆
      Metric.ball (d'.disk s).centre (d'.disk s).radius := by
  refine Metric.ball_subset_ball' ?_
  change (d'.disk s).radius * (d.disk s).radius +
    dist ((d'.disk s).radius • (d.disk s).centre + (d'.disk s).centre) (d'.disk s).centre ≤ _
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (d'.disk s).radius_pos.le,
    ← mul_add]
  exact mul_le_of_le_one_right (d'.disk s).radius_pos.le (d.disk s).radius_add_norm_le

/-- The disks of two composites with the same outer family are apart when the inner ones are. -/
theorem DiskFamily.apart_comp {r l : ℕ} (a : DiskFamily r l) {d d' : DiskFamily r l}
    {s : ExtSimplex l} (h : (d.disk s).Apart (d'.disk s)) :
    ((a.comp d).disk s).Apart ((a.comp d').disk s) := by
  rw [Operad.LittleDisk.apart_iff] at h ⊢
  change (a.disk s).radius * (d.disk s).radius + (a.disk s).radius * (d'.disk s).radius ≤
    ‖(a.disk s).radius • (d.disk s).centre + (a.disk s).centre -
      ((a.disk s).radius • (d'.disk s).centre + (a.disk s).centre)‖
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (a.disk s).radius_pos.le, ← mul_add]
  exact mul_le_mul_of_nonneg_left h (a.disk s).radius_pos.le

/-- A family of disks restricted along the identity. -/
theorem DiskFamily.restrict_id {r l : ℕ} (d : DiskFamily r l) : d.restrict id = d :=
  DiskFamily.ext (funext fun s => congrArg d.disk (ExtSimplex.map_id s))

/-- A family of disks restricted along a composite. -/
theorem DiskFamily.restrict_comp {r l l' l'' : ℕ} (φ : Fin (l'' + 1) → Fin (l' + 1))
    (ψ : Fin (l' + 1) → Fin (l + 1)) (d : DiskFamily r l) :
    d.restrict (ψ ∘ φ) = (d.restrict ψ).restrict φ :=
  DiskFamily.ext (funext fun s => congrArg d.disk (ExtSimplex.map_comp φ ψ s))

/-- Composition with the identity changes nothing. -/
theorem DiskFamily.comp_id {r l : ℕ} (d : DiskFamily r l) : d.comp (DiskFamily.id r l) = d := by
  refine DiskFamily.ext (funext fun s => ?_)
  ext <;> simp [DiskFamily.comp, DiskFamily.id, Operad.LittleDisk.comp]

/-- Composition of families of disks is associative. -/
theorem DiskFamily.comp_comp {r l : ℕ} (a b c : DiskFamily r l) :
    a.comp (b.comp c) = (a.comp b).comp c := by
  refine DiskFamily.ext (funext fun s => ?_)
  ext <;> simp [DiskFamily.comp, Operad.LittleDisk.comp, mul_assoc, smul_smul, add_assoc]

/-- An `l`-simplex of placements of `p` little disks in the cells of the multi-index `K`: a
family of intervals in each direction, and for some of the `p` inputs a cell of `K` with a family
of disks between the intervals at both ends of this cell, the disks of different inputs being
apart. -/
@[ext]
structure DiskPlacement (m l p : ℕ) (K : Fin m → SimplexCategory) where
  /-- The intervals. -/
  I (j : Fin m) : IntSimplex (K j).len l
  /-- The cell and the disks of an input; `none` for an input which is not placed. -/
  part : Fin p → Option (DeltaN.Cell K × DiskFamily m l)
  /-- The disks of different inputs are apart. -/
  apart : ∀ i i' x x', part i = some x → part i' = some x' → i ≠ i' →
    ∀ s, (x.2.disk s).Apart (x'.2.disk s)
  /-- The disks lie between the intervals at the ends of their cell. -/
  between : ∀ i x, part i = some x → ∀ s j,
    (I j).b (x.1 j).castSucc s ≤ (x.2.disk s).centre j - (x.2.disk s).radius ∧
      (x.2.disk s).centre j + (x.2.disk s).radius ≤ (I j).a (x.1 j).succ s

namespace DiskPlacement

variable {m l l' l'' p q r : ℕ} {K K' K'' : Fin m → SimplexCategory}

/-- The placement pulled back along a map of vertex sets. -/
def spatial (φ : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p K) :
    DiskPlacement m l' p K where
  I j := (w.I j).spatial φ
  part i := (w.part i).map fun x => (x.1, x.2.restrict φ)
  apart i i' y y' h h' hne s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    exact w.apart i i' x x' hx hx' hne (ExtSimplex.map φ s)
  between i y h s j := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact w.between i x hx (ExtSimplex.map φ s) j

/-- The cell of the source of a map of multi-indices that covers a cell of its target. -/
abbrev cover (g : K' ⟶ K) (c : DeltaN.Cell K) : Option (DeltaN.Cell K') :=
  DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g c

/-- The placement with intervals selected by a map of multi-indices: the disks in covered cells
are kept. -/
def reindex (g : K' ⟶ K) (w : DiskPlacement m l p K) : DiskPlacement m l p K' where
  I j := (w.I j).reindex (g j).toOrderHom
  part i := (w.part i).bind fun x => (cover g x.1).map fun c => (c, x.2)
  apart i i' y y' h h' hne s := by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x', hx', h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c', -, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact w.apart i i' x x' hx hx' hne s
  between i y h s j := by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hw := w.between i x hx s j
    have hj := (DeltaN.cutCell_eq_some_iff _ x.1 c).1 hc j
    exact ⟨((w.I j).b_mono _ _ hj.1 s).trans hw.1, hw.2.trans ((w.I j).a_mono _ _ hj.2 s)⟩

/-- The placement that puts the disks of an operator into those of a placement of its outputs. -/
noncomputable def operate (f : DiskOperator m l p q) (w : DiskPlacement m l q K) :
    DiskPlacement m l p K where
  I := w.I
  part i := (f.part i).bind fun x => (w.part x.1).map fun y => (y.1, y.2.comp x.2)
  apart i i' z z' h h' hne s := by
    obtain ⟨⟨o, d⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨o', d'⟩, hf', h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h'
    by_cases ho : o = o'
    · subst ho
      obtain rfl := Option.some.inj (hy.symm.trans hy')
      exact y.2.apart_comp (f.apart i i' o d d' hf hf' hne s)
    · exact (w.apart o o' y y' hy hy' ho s).mono (y.2.ball_comp_subset d s)
        (y'.2.ball_comp_subset d' s)
  between i z h s j := by
    obtain ⟨⟨o, d⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have hw := w.between o y hy s j
    have hn := (PiLp.norm_apply_le (d.disk s).centre j).trans
      (le_sub_iff_add_le'.2 (d.disk s).radius_add_norm_le)
    rw [Real.norm_eq_abs, abs_le] at hn
    have hpos := (y.2.disk s).radius_pos
    have h1 := mul_le_mul_of_nonneg_left hn.1 hpos.le
    have h2 := mul_le_mul_of_nonneg_left hn.2 hpos.le
    change _ ≤ (y.2.disk s).radius * (d.disk s).centre j + (y.2.disk s).centre j -
        (y.2.disk s).radius * (d.disk s).radius ∧
      (y.2.disk s).radius * (d.disk s).centre j + (y.2.disk s).centre j +
        (y.2.disk s).radius * (d.disk s).radius ≤ _
    constructor <;> nlinarith

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (w : DiskPlacement m l p K) : w.spatial id = w := by
  refine DiskPlacement.ext (funext fun j => (w.I j).spatial_id) (funext fun i => ?_)
  change (w.part i).map _ = w.part i
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (fun z => some (c, z)) d.restrict_id

/-- Pulling back along a composite is pulling back twice. -/
theorem spatial_comp (φ : Fin (l'' + 1) → Fin (l' + 1)) (ψ : Fin (l' + 1) → Fin (l + 1))
    (w : DiskPlacement m l p K) : w.spatial (ψ ∘ φ) = (w.spatial ψ).spatial φ := by
  refine DiskPlacement.ext (funext fun j => IntSimplex.spatial_comp φ ψ (w.I j))
    (funext fun i => ?_)
  change (w.part i).map _ = ((w.part i).map _).map _
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (fun z => some (c, z)) (d.restrict_comp φ ψ)

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (w : DiskPlacement m l p K) : w.reindex (𝟙 K) = w := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change (w.part i).bind _ = w.part i
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (Option.map fun e => (e, d)) (DeltaN.cutCell_id (DeltaN.of.{0} K) c)

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp (g : K' ⟶ K) (h : K'' ⟶ K') (w : DiskPlacement m l p K) :
    w.reindex (h ≫ g) = (w.reindex g).reindex h := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change (w.part i).bind _ = ((w.part i).bind _).bind _
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · have e : cover (h ≫ g) c = (cover g c).bind (cover h) :=
      DeltaN.cutCell_comp (X := DeltaN.of.{0} K'') (Y := DeltaN.of K') (Z := DeltaN.of K) h g c
    change (cover (h ≫ g) c).map _ = ((cover g c).map _).bind _
    rw [e]
    rcases cover g c with _ | e'
    · rfl
    · rfl

/-- Selecting intervals commutes with pullbacks. -/
theorem spatial_reindex (φ : Fin (l' + 1) → Fin (l + 1)) (g : K' ⟶ K)
    (w : DiskPlacement m l p K) : (w.reindex g).spatial φ = (w.spatial φ).reindex g := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change ((w.part i).bind _).map _ = ((w.part i).map _).bind _
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · change ((cover g c).map _).map _ = (cover g c).map _
    rw [Option.map_map]
    rfl

/-- The identity operator changes nothing. -/
theorem operate_id (w : DiskPlacement m l p K) : w.operate (DiskOperator.id m l p) = w := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change (w.part i).map _ = w.part i
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · exact congrArg (fun z => some (c, z)) d.comp_id

/-- Composite operators act in turn. -/
theorem operate_comp (f : DiskOperator m l p q) (g : DiskOperator m l q r)
    (w : DiskPlacement m l r K) : w.operate (f.comp g) = (w.operate g).operate f := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change ((f.part i).bind fun x => (g.part x.1).map _).bind _ = (f.part i).bind fun x =>
    ((g.part x.1).bind _).map _
  rcases f.part i with _ | ⟨o, d⟩
  · rfl
  · change ((g.part o).map _).bind _ = ((g.part o).bind _).map _
    rcases g.part o with _ | ⟨o', d'⟩
    · rfl
    · change (w.part o').map _ = ((w.part o').map _).map _
      rcases w.part o' with _ | ⟨c, d''⟩
      · rfl
      · exact congrArg (fun z => some (c, z)) (d''.comp_comp d' d)

/-- Operators commute with pullbacks. -/
theorem spatial_operate (φ : Fin (l' + 1) → Fin (l + 1)) (f : DiskOperator m l p q)
    (w : DiskPlacement m l q K) :
    (w.operate f).spatial φ = (w.spatial φ).operate (f.restrict φ) := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change ((f.part i).bind _).map _ = ((f.part i).map _).bind _
  rcases f.part i with _ | ⟨o, d⟩
  · rfl
  · change ((w.part o).map _).map _ = ((w.part o).map _).map _
    rcases w.part o with _ | ⟨c, d'⟩ <;> rfl

/-- Operators commute with the selection of intervals. -/
theorem reindex_operate (g : K' ⟶ K) (f : DiskOperator m l p q) (w : DiskPlacement m l q K) :
    (w.operate f).reindex g = (w.reindex g).operate f := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change ((f.part i).bind _).bind _ = (f.part i).bind _
  rcases f.part i with _ | ⟨o, d⟩
  · rfl
  · change ((w.part o).map _).bind _ = ((w.part o).bind _).map _
    rcases w.part o with _ | ⟨c, d'⟩
    · rfl
    · change (cover g c).map _ = ((cover g c).map _).map _
      rw [Option.map_map]
      rfl

end DiskPlacement

/-- The placements as a functor of the operators of the little `m`-disks operad and of the
multi-indices.  At the object `(l, p)` and the multi-index `K` it is the product of `Δ[l]` with the
space of placements of `p` disks in the cells of `K`.  An operator is evaluated at the point of
`Δ[l]` and puts its disks into those of a placement of its outputs. -/
noncomputable def placements (m : ℕ) :
    (DiskOperators m)ᵒᵖ ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj o :=
    { obj := fun K =>
        { obj := fun L => (L.unop ⟶ o.unop.1) × DiskPlacement m L.unop.len o.unop.2 K.unop
          map := fun φ => TypeCat.ofHom fun x => (φ.unop ≫ x.1, x.2.spatial φ.unop.toOrderHom)
          map_id := fun L => by
            ext x : 3
            exact Prod.ext (Category.id_comp _) x.2.spatial_id
          map_comp := fun φ ψ => by
            ext x : 3
            exact Prod.ext (Category.assoc _ _ _)
              (x.2.spatial_comp ψ.unop.toOrderHom φ.unop.toOrderHom) }
      map := fun g =>
        { app := fun L => TypeCat.ofHom fun x => (x.1, x.2.reindex g.unop)
          naturality := fun L L' φ => by
            ext x : 3
            exact Prod.ext rfl (x.2.spatial_reindex φ.unop.toOrderHom g.unop).symm }
      map_id := fun K => by
        ext L x : 4
        exact Prod.ext rfl x.2.reindex_id
      map_comp := fun g h => by
        ext L x : 4
        exact Prod.ext rfl (x.2.reindex_comp g.unop h.unop) }
  map {o o'} (f : o ⟶ o') :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun x =>
            (x.1 ≫ (show DiskOperators.Hom o'.unop o.unop from f.unop).1,
              x.2.operate ((show DiskOperators.Hom o'.unop o.unop from f.unop).2.restrict
                x.1.toOrderHom))
          naturality := fun L L' φ => by
            ext x : 3
            refine Prod.ext (Category.assoc _ _ _) ?_
            refine (congrArg (x.2.spatial φ.unop.toOrderHom).operate
              (DiskOperator.restrict_comp φ.unop.toOrderHom x.1.toOrderHom _)).trans
                (x.2.spatial_operate φ.unop.toOrderHom _).symm }
      naturality := fun K K' g => by
        ext L x : 4
        exact Prod.ext rfl (x.2.reindex_operate g.unop _).symm }
  map_id o := by
    ext K L x : 6
    refine Prod.ext (Category.comp_id _) x.2.operate_id
  map_comp {o o' o''} f g := by
    ext K L x : 6
    let f' : DiskOperators.Hom o'.unop o.unop := f.unop
    let g' : DiskOperators.Hom o''.unop o'.unop := g.unop
    refine Prod.ext (Category.assoc x.1 f'.1 g'.1).symm ?_
    change x.2.operate (((g'.2.restrict f'.1.toOrderHom).comp f'.2).restrict x.1.toOrderHom) =
      (x.2.operate (f'.2.restrict x.1.toOrderHom)).operate
        (g'.2.restrict (f'.1.toOrderHom ∘ x.1.toOrderHom))
    rw [DiskOperator.restrict_comp_comp, DiskPlacement.operate_comp, DiskOperator.restrict_comp]

end HigherTangle
