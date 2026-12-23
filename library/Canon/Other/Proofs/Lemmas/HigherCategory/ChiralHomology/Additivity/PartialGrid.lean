import Canon.Other.Proofs.HigherCategory.FactorizationHomology.GridDiscs

/-!
# Grids with empty cells

A partial grid is a grid in `(Δ^op)^n` with discs at some of its cells only, the occupied ones;
only these discs are asked to lie in the unit disc. Its maps carry occupied cells into occupied
cells. Partial grids hold every configuration of discs up to shrinking, which full grids do not.
Their occupied cells form finite pointed sets, mapped to all cells by inserting the empty ones.

## Main definitions

* `Canon.PartialGrid`, with `toBase`, `occupied`, `insertEmpty`
* `Canon.PartialGrid.ofGrid`, `Canon.PartialGrid.toLittleDiscs`
-/

open CategoryTheory Opposite Simplicial

namespace Canon

/-- A grid with discs at some of its cells. -/
structure PartialGrid (n : ℕ) where
  /-- The multi-simplex whose tuples of edges index the cells. -/
  index : MultiSimplex n
  /-- The coordinates of the centres along each axis. -/
  coord : ∀ i, Fin (index i).len → ℝ
  /-- The common radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  spaced : ∀ i (e e' : Fin (index i).len), e < e' → coord i e + 2 * radius ≤ coord i e'
  /-- The finite pointed set of occupied cells. -/
  size : SegalGamma
  /-- The occupied cells. -/
  cell : Fin size.card → Fin (∏ i, (index i).len)
  cell_injective : Function.Injective cell
  inside : ∀ s, ‖(WithLp.toLp 2 fun i ↦ coord i (finPiFinEquiv.symm (cell s) i) :
    EuclideanSpace ℝ (Fin n))‖ + radius ≤ 1

namespace PartialGrid

variable {n : ℕ}

/-- The centre of the disc at an occupied cell. -/
noncomputable def centre (X : PartialGrid n) (s : Fin X.size.card) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X.coord i (finPiFinEquiv.symm (X.cell s) i)

theorem two_radius_le_dist (X : PartialGrid n) {s s' : Fin X.size.card} (h : s ≠ s') :
    2 * X.radius ≤ dist (X.centre s) (X.centre s') := by
  obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm (X.cell s) i ≠ finPiFinEquiv.symm (X.cell s') i := by
    by_contra hc
    push Not at hc
    exact h (X.cell_injective (finPiFinEquiv.symm.injective (funext hc)))
  have hd : 2 * X.radius ≤ |X.coord i (finPiFinEquiv.symm (X.cell s) i) -
      X.coord i (finPiFinEquiv.symm (X.cell s') i)| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_sub_comm]
      exact le_trans (by linarith [X.spaced i _ _ hlt]) (le_abs_self _)
    · exact le_trans (by linarith [X.spaced i _ _ hgt]) (le_abs_self _)
  rw [dist_eq_norm]
  exact hd.trans (by simpa [centre, Real.norm_eq_abs] using
    PiLp.norm_apply_le (X.centre s - X.centre s') i)

/-- A map from `X` to `Y` is a map of multi-simplices carrying every occupied cell which has a
target to an occupied one, the disc into the disc. -/
def Nests (X Y : PartialGrid n) (θ : Y.index ⟶ X.index) : Prop :=
  ∀ s γ, (SegalGamma.ofSimplicesHom θ).toFun (X.cell s) = some γ →
    ∃ t, Y.cell t = γ ∧ dist (X.centre s) (Y.centre t) + X.radius ≤ Y.radius

theorem nests_id (X : PartialGrid n) : Nests X X (𝟙 X.index) := fun s γ h ↦ by
  have hid : SegalGamma.ofSimplicesHom (𝟙 X.index) = 𝟙 _ :=
    (SegalGamma.ofSimplices n).map_id (op X.index)
  rw [hid] at h
  exact ⟨s, Option.some.inj h, by simp⟩

theorem Nests.comp {X Y Z : PartialGrid n} {θ : Y.index ⟶ X.index} {φ : Z.index ⟶ Y.index}
    (h : Nests X Y θ) (h' : Nests Y Z φ) : Nests X Z (φ ≫ θ) := fun s δ hs ↦ by
  rw [show SegalGamma.ofSimplicesHom (φ ≫ θ) =
      SegalGamma.ofSimplicesHom θ ≫ SegalGamma.ofSimplicesHom φ from
    (SegalGamma.ofSimplices n).map_comp θ.op φ.op] at hs
  obtain ⟨γ, hγ, hδ⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨t, rfl, ht⟩ := h s γ hγ
  obtain ⟨r, hr, hr'⟩ := h' t δ hδ
  exact ⟨r, hr, by linarith [dist_triangle (X.centre s) (Y.centre t) (Z.centre r)]⟩

instance : Category (PartialGrid n) where
  Hom X Y := {θ : Y.index ⟶ X.index // Nests X Y θ}
  id X := ⟨𝟙 _, nests_id X⟩
  comp f g := ⟨g.1 ≫ f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- The multi-simplex of a partial grid, functorially. -/
def toBase (n : ℕ) : PartialGrid n ⥤ (MultiSimplex n)ᵒᵖ where
  obj X := op X.index
  map f := f.1.op

/-- The inclusion of the occupied cells into all cells. -/
def cellHom (X : PartialGrid n) : X.size ⟶ SegalGamma.mk (∏ i, (X.index i).len) :=
  ⟨fun s ↦ some (X.cell s)⟩

/-- The occupied cell at a cell, if there is one. -/
noncomputable def lookup (X : PartialGrid n) (γ : Fin (∏ i, (X.index i).len)) :
    Option (Fin X.size.card) := by
  classical exact if h : ∃ t, X.cell t = γ then some h.choose else none

theorem lookup_eq_some_iff (X : PartialGrid n) {γ : Fin (∏ i, (X.index i).len)}
    {t : Fin X.size.card} : X.lookup γ = some t ↔ X.cell t = γ := by
  classical
  unfold lookup
  split_ifs with h
  · exact ⟨fun e ↦ Option.some.inj e ▸ h.choose_spec,
      fun e ↦ congrArg some (X.cell_injective (h.choose_spec.trans e.symm))⟩
  · simp only [false_iff]
    exact fun e ↦ h ⟨t, e⟩

/-- The map of occupied cells of a map of partial grids. -/
noncomputable def occupiedMap {X Y : PartialGrid n} (f : X ⟶ Y) : X.size ⟶ Y.size :=
  ⟨fun s ↦ ((SegalGamma.ofSimplicesHom f.1).toFun (X.cell s)).bind Y.lookup⟩

theorem occupiedMap_eq_some_iff {X Y : PartialGrid n} (f : X ⟶ Y) (s : Fin X.size.card)
    (t : Fin Y.size.card) : (occupiedMap f).toFun s = some t ↔
      (SegalGamma.ofSimplicesHom f.1).toFun (X.cell s) = some (Y.cell t) := by
  refine Option.bind_eq_some_iff.trans ⟨fun ⟨γ, h, h'⟩ ↦ ?_, fun h ↦ ⟨_, h, ?_⟩⟩
  · rwa [Y.lookup_eq_some_iff.1 h']
  · exact Y.lookup_eq_some_iff.2 rfl

theorem occupiedMap_comp_cellHom {X Y : PartialGrid n} (f : X ⟶ Y) :
    occupiedMap f ≫ Y.cellHom = X.cellHom ≫ SegalGamma.ofSimplicesHom f.1 := by
  refine SegalGamma.Hom.ext (funext fun s ↦ ?_)
  show ((occupiedMap f).toFun s).bind _ = (SegalGamma.ofSimplicesHom f.1).toFun (X.cell s)
  rcases h : (SegalGamma.ofSimplicesHom f.1).toFun (X.cell s) with - | γ
  · simp [occupiedMap, h]
  · obtain ⟨t, rfl, -⟩ := f.2 s γ h
    rw [(occupiedMap_eq_some_iff f s t).2 h]
    rfl

theorem cellHom_injective {X Y : PartialGrid n} {a b : X.size ⟶ Y.size}
    (h : a ≫ Y.cellHom = b ≫ Y.cellHom) : a = b := by
  refine SegalGamma.Hom.ext (funext fun s ↦ ?_)
  have hs : (a.toFun s).bind Y.cellHom.toFun = (b.toFun s).bind Y.cellHom.toFun :=
    congrArg (fun k ↦ k.toFun s) h
  rcases ha : a.toFun s with - | t <;> rcases hb : b.toFun s with - | t' <;>
    simp only [ha, hb, cellHom, Option.bind_some, Option.bind_none, Option.some.injEq,
      reduceCtorEq] at hs ⊢
  exact Y.cell_injective hs

/-- The occupied cells, functorially. -/
noncomputable def occupied (n : ℕ) : PartialGrid n ⥤ SegalGamma where
  obj X := X.size
  map f := occupiedMap f
  map_id X := cellHom_injective <| (occupiedMap_comp_cellHom _).trans <|
    (congrArg (X.cellHom ≫ ·) ((SegalGamma.ofSimplices n).map_id (op X.index))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp {X Y Z} f g := cellHom_injective <| by
    rw [occupiedMap_comp_cellHom, Category.assoc, occupiedMap_comp_cellHom, ← Category.assoc,
      occupiedMap_comp_cellHom, Category.assoc]
    exact congrArg (X.cellHom ≫ ·) ((SegalGamma.ofSimplices n).map_comp f.1.op g.1.op)

/-- Inserting the empty cells. -/
noncomputable def insertEmpty (n : ℕ) : occupied n ⟶ toBase n ⋙ SegalGamma.ofSimplices n where
  app X := X.cellHom
  naturality _ _ f := occupiedMap_comp_cellHom f

/-- A full grid of discs as a partial grid. -/
noncomputable def ofGrid (n : ℕ) : GridDiscs n ⥤ PartialGrid n where
  obj X :=
    { index := X.index
      coord := X.coord
      radius := X.radius
      radius_pos := X.radius_pos
      spaced := X.spaced
      size := SegalGamma.mk (∏ i, (X.index i).len)
      cell := fun β ↦ β
      cell_injective := fun _ _ h ↦ h
      inside := fun β ↦ X.inside (finPiFinEquiv.symm β) }
  map f := ⟨f.1, fun β γ h ↦ ⟨γ, rfl, f.2 β γ h⟩⟩

theorem ofGrid_full (n : ℕ) {X Y : GridDiscs n} (f : (ofGrid n).obj X ⟶ (ofGrid n).obj Y) :
    ∃ g : X ⟶ Y, (ofGrid n).map g = f :=
  ⟨⟨f.1, fun β γ h ↦ (f.2 β γ h).elim fun t ht ↦ ht.1 ▸ ht.2⟩, rfl⟩

/-- The rectilinear embeddings of a map of partial grids, constant over the simplex. -/
noncomputable def family {X Y : PartialGrid n} (f : X ⟶ Y) (l : ℕ) :
    RectilinearFamily n X.size Y.size l where
  map := occupiedMap f
  centre s := ContinuousMap.const _ (((occupiedMap f).toFun s).elim 0
    fun t ↦ Y.radius⁻¹ • (X.centre s - Y.centre t))
  radius s := ContinuousMap.const _ (((occupiedMap f).toFun s).elim 1
    fun _ ↦ if n = 0 then 1 else X.radius / Y.radius)
  radius_pos s _ := by
    rcases (occupiedMap f).toFun s with - | t
    · simp
    · by_cases hn : n = 0 <;> simp [hn, div_pos X.radius_pos Y.radius_pos]
  inside s _ h := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    by_cases hn : n = 0
    · subst hn
      simp [ht, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0]
    obtain ⟨t', ht', hd⟩ := f.2 s _ ((occupiedMap_eq_some_iff f s t).1 ht)
    rw [Y.cell_injective ht', dist_eq_norm] at hd
    simp only [ht, hn, if_false, Option.elim_some, ContinuousMap.const_apply, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos Y.radius_pos]
    rw [inv_mul_eq_div, ← add_div, div_le_one Y.radius_pos]
    exact hd
  separated s s' _ hne h heq := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hne (X.cell_injective (finPiFinEquiv.symm.injective (Subsingleton.elim _ _)))
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    simp only [ht, heq.symm.trans ht, hn, if_false, Option.elim_some, ContinuousMap.const_apply,
      dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos Y.radius_pos, dist_sub_right]
    rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right Y.radius_pos]
    linarith [X.two_radius_le_dist hne]
  centre_of_none s h := by rw [h]; rfl
  radius_of_none s h := by rw [h]; rfl
  radius_of_dim_zero h s := by
    rcases (occupiedMap f).toFun s with - | t
    · rfl
    · simp [h]

/-- The discs at the occupied cells, inside little discs. -/
noncomputable def toLittleDiscs (n : ℕ) : CoherentInclusion (LittleDiscs n) (PartialGrid n) where
  obj X := LittleDiscs.of X.size
  map f L := family f L.unop.len
  map_restrict _ _ _ _ := rfl
  map_id X L := by
    have hid : occupiedMap (𝟙 X) = 𝟙 _ := (occupied n).map_id X
    refine RectilinearFamily.ext hid (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · show ContinuousMap.const _ _ = ContinuousMap.const _ _
      rw [hid]
      simp [CategoryStruct.id]
    · show ContinuousMap.const _ _ = ContinuousMap.const _ _
      rw [hid]
      simp [CategoryStruct.id, X.radius_pos.ne']
  map_comp {X Y Z} f g L := by
    have hc : occupiedMap (f ≫ g) = occupiedMap f ≫ occupiedMap g := (occupied n).map_comp f g
    have hb : ∀ s, (occupiedMap (f ≫ g)).toFun s =
        ((occupiedMap f).toFun s).bind (occupiedMap g).toFun := fun s ↦ by rw [hc]; rfl
    refine RectilinearFamily.ext hc (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · show ContinuousMap.const _ _ = RectilinearFamily.compCentre (family f _) (family g _) s
      unfold RectilinearFamily.compCentre
      rw [hb]
      rcases hf : (occupiedMap f).toFun s with - | t
      · simp [family, hf]
      rcases hg : (occupiedMap g).toFun t with - | r
      · simp [family, hf, hg]
      ext1 x
      by_cases hn : n = 0
      · subst hn
        exact Subsingleton.elim _ _
      simp [family, hf, hg, hn, smul_sub, smul_smul]
      field_simp [Y.radius_pos.ne', Z.radius_pos.ne']
      abel
    · show ContinuousMap.const _ _ = RectilinearFamily.compRadius (family f _) (family g _) s
      unfold RectilinearFamily.compRadius
      rw [hb]
      rcases hf : (occupiedMap f).toFun s with - | t
      · simp [family, hf]
      rcases hg : (occupiedMap g).toFun t with - | r
      · simp [family, hf, hg]
      ext1 x
      by_cases hn : n = 0
      · simp [family, hf, hg, hn]
      simp [family, hf, hg, hn]
      field_simp [Y.radius_pos.ne', Z.radius_pos.ne']

theorem occupiedMap_ofGrid {n : ℕ} {X Y : GridDiscs n} (f : X ⟶ Y) :
    occupiedMap ((ofGrid n).map f) = SegalGamma.ofSimplicesHom f.1 := by
  refine SegalGamma.Hom.ext (funext fun (β : Fin (∏ i, (X.index i).len)) ↦ ?_)
  rcases h : (SegalGamma.ofSimplicesHom f.1).toFun β with - | γ
  · exact congrArg (·.bind ((ofGrid n).obj Y).lookup) h
  · exact (occupiedMap_eq_some_iff ((ofGrid n).map f) β γ).2 h

theorem family_ofGrid {n : ℕ} {X Y : GridDiscs n} (f : X ⟶ Y) (l : ℕ) :
    family ((ofGrid n).map f) l = GridDiscs.family f l := by
  refine RectilinearFamily.ext (occupiedMap_ofGrid f) ?_ ?_ <;>
    simp only [family, occupiedMap_ofGrid] <;> rfl

end PartialGrid

end Canon
