import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces

/-!
# Boxes over a family of grids

For a grid of interval families over `Δ^a`, a family of boxes is a simplex `Δ^p → Δ^a` together
with a grid of boxes over it whose ends are continuous functions lying strictly inside the cutting
intervals, with gaps between successive boxes. Over the point these are the interior ones among the
families of boxes by which a bordism is cut into pieces.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ}

/-- Boxes in a family of grids over `Δ^a`: a map of simplices into `Δ^a` and, over its source,
boxes whose ends are continuous functions strictly inside the cutting intervals, with gaps
between successive boxes. -/
structure FamilyBoxes (k : MultiSimplex n) {a : SimplexCategory}
    (I : IntervalGrid (fun i ↦ (k i).len) a.len) where
  /-- The simplex over which the boxes live. -/
  base : SimplexCategory
  /-- Its map to the parameters of the grid. -/
  toParam : base ⟶ a
  /-- The multi-simplex indexing the boxes. -/
  index : MultiSimplex n
  /-- Its map to the index of the grid. -/
  over : index ⟶ k
  /-- The left ends. -/
  left : ∀ i, Fin (index i).len → C(TopologicalSimplex base.len, ℝ)
  /-- The right ends. -/
  right : ∀ i, Fin (index i).len → C(TopologicalSimplex base.len, ℝ)
  left_lt_right : ∀ i e s, left i e s < right i e s
  left_mem : ∀ i e s, left i e s ∈
    Ioo ((I i).lo ((over i).toOrderHom e.castSucc) (TopologicalSimplex.map toParam s))
      ((I i).hi ((over i).toOrderHom e.castSucc) (TopologicalSimplex.map toParam s))
  right_mem : ∀ i e s, right i e s ∈
    Ioo ((I i).lo ((over i).toOrderHom e.succ) (TopologicalSimplex.map toParam s))
      ((I i).hi ((over i).toOrderHom e.succ) (TopologicalSimplex.map toParam s))
  ordered : ∀ i e e', e < e' → ∀ s, right i e s < left i e' s

namespace FamilyBoxes

variable {k k' k'' : MultiSimplex n} {a a' a'' : SimplexCategory}
  {I : IntervalGrid (fun i ↦ (k i).len) a.len}
  {I' : IntervalGrid (fun i ↦ (k' i).len) a'.len}
  {I'' : IntervalGrid (fun i ↦ (k'' i).len) a''.len}

/-- A map of boxes is a map of their simplices over `Δ^a` and a map of indices over `k` such
that, at every parameter, each interval with a target lies in that interval. -/
@[ext]
structure Hom (X Y : FamilyBoxes k I) where
  /-- The map of simplices. -/
  base : X.base ⟶ Y.base
  /-- The map of indices. -/
  index : Y.index ⟶ X.index
  base_comp : base ≫ Y.toParam = X.toParam
  index_comp : index ≫ X.over = Y.over
  nests : ∀ i (e : Fin (X.index i).len) (γ : Fin (Y.index i).len),
    SegalGamma.Covers (index i) γ e → ∀ s,
      Y.left i γ (TopologicalSimplex.map base s) ≤ X.left i e s ∧
        X.right i e s ≤ Y.right i γ (TopologicalSimplex.map base s)

/-- The identity map of boxes. -/
def Hom.id (X : FamilyBoxes k I) : Hom X X where
  base := 𝟙 X.base
  index := 𝟙 X.index
  base_comp := Category.id_comp _
  index_comp := Category.id_comp _
  nests i e γ h s := by
    obtain rfl : γ = e := h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
    simp

/-- Composition of maps of boxes. -/
def Hom.comp {X Y Z : FamilyBoxes k I} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  index := g.index ≫ f.index
  base_comp := by rw [Category.assoc, g.base_comp, f.base_comp]
  index_comp := by rw [Category.assoc, f.index_comp, g.index_comp]
  nests i e δ hδ s := by
    obtain ⟨γ, h₁, h₂, hγ⟩ := SegalGamma.exists_covers_of_between (f.index i) e _
      ((g.index i).toOrderHom δ.castSucc) ((g.index i).toOrderHom δ.succ)
      (Nat.add_sub_cancel' ((g.index i).toOrderHom.monotone (Fin.castSucc_le_succ δ))).symm
      hδ.1 hδ.2
    have hδγ : SegalGamma.Covers (g.index i) δ γ :=
      ⟨by simpa [Fin.le_def] using h₁, by simpa [Fin.le_def, Nat.succ_le_iff] using h₂⟩
    rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
    exact ⟨(g.nests i γ δ hδγ _).1.trans (f.nests i e γ hγ s).1,
      (f.nests i e γ hγ s).2.trans (g.nests i γ δ hδγ _).2⟩

instance : Category (FamilyBoxes k I) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.base) (Category.comp_id f.index)
  comp_id f := Hom.ext (Category.comp_id f.base) (Category.id_comp f.index)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)
    (Category.assoc h.index g.index f.index).symm

@[ext]
theorem hom_ext {X Y : FamilyBoxes k I} {f g : X ⟶ Y} (h : f.base = g.base)
    (h' : f.index = g.index) : f = g :=
  Hom.ext h h'

theorem hom_heq {X Y X' Y' : FamilyBoxes k I} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (f' : X' ⟶ Y') (h : HEq f.base f'.base) (h' : HEq f.index f'.index) : HEq f f' := by
  subst hX hY
  exact heq_of_eq (hom_ext (eq_of_heq h) (eq_of_heq h'))

/-- The map over `k` under a family of boxes and the last vertex of its simplex in `Δ^a`. -/
def toOver (k : MultiSimplex n) {a : SimplexCategory}
    (I : IntervalGrid (fun i ↦ (k i).len) a.len) :
    FamilyBoxes k I ⥤ (Over k)ᵒᵖ × Fin (a.len + 1) where
  obj X := (op (Over.mk X.over), X.toParam.toOrderHom (Fin.last _))
  map {X Y} f := ((Over.homMk f.index f.index_comp).op, homOfLE (by
    rw [← f.base_comp]
    exact Y.toParam.toOrderHom.monotone (Fin.le_last _)))

/-- The box at a tuple of edges, over the simplex of the boxes. -/
def box (X : FamilyBoxes k I) (β : Fin (∏ i, (X.index i).len)) :
    Set ((Fin n → ℝ) × TopologicalSimplex X.base.len) :=
  {q | ∀ i, q.1 i ∈
    Ioo (X.left i (finPiFinEquiv.symm β i) q.2) (X.right i (finPiFinEquiv.symm β i) q.2)}

theorem isOpen_box (X : FamilyBoxes k I) (β : Fin (∏ i, (X.index i).len)) :
    IsOpen (X.box β) := by
  simp only [box, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt ((X.left i _).continuous.comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply i).comp continuous_fst)
      ((X.right i _).continuous.comp continuous_snd))

theorem disjoint_box (X : FamilyBoxes k I) {β β' : Fin (∏ i, (X.index i).len)} (h : β ≠ β') :
    Disjoint (X.box β) (X.box β') := by
  obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm β i ≠ finPiFinEquiv.symm β' i := by
    by_contra hc
    push Not at hc
    exact h (finPiFinEquiv.symm.injective (funext hc))
  refine Set.disjoint_left.2 fun q hq hq' ↦ ?_
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact lt_irrefl _ ((hq i).2.trans_le ((X.ordered i _ _ hlt q.2).le.trans (hq' i).1.le))
  · exact lt_irrefl _ ((hq' i).2.trans_le ((X.ordered i _ _ hgt q.2).le.trans (hq i).1.le))

/-- A box lies in the box of the grid. -/
theorem mapsTo_box (X : FamilyBoxes k I) (β : Fin (∏ i, (X.index i).len)) :
    MapsTo (Prod.map id (TopologicalSimplex.map X.toParam)) (X.box β) I.box := by
  intro q hq i
  exact ⟨(((I i).monotone_lo _ (Fin.zero_le _)).trans (X.left_mem i _ q.2).1.le).trans_lt (hq i).1,
    (hq i).2.trans_le ((X.right_mem i _ q.2).2.le.trans ((I i).monotone_hi _ (Fin.le_last _)))⟩

/-- A map of boxes carries each box into the box of its target. -/
theorem mapsTo_box_of_hom {X Y : FamilyBoxes k I} (f : X ⟶ Y)
    {β : Fin (∏ i, (X.index i).len)} {γ : Fin (∏ i, (Y.index i).len)}
    (h : (SegalGamma.ofSimplicesHom f.index).toFun β = some γ) :
    MapsTo (Prod.map id (TopologicalSimplex.map f.base)) (X.box β) (Y.box γ) := by
  intro q hq i
  obtain ⟨h₁, h₂⟩ := f.nests i _ _ ((SegalGamma.ofSimplicesHom_eq_some_iff _ β γ).1 h i) q.2
  exact ⟨h₁.trans_lt (hq i).1, (hq i).2.trans_le h₂⟩

theorem lo_of_eq_reindex {g : k' ⟶ k} {δ : a' ⟶ a}
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) (i : Fin n) (j : Fin ((k' i).len + 1))
    (t : TopologicalSimplex a'.len) :
    (I' i).lo j t = (I i).lo ((g i).toOrderHom j) (TopologicalSimplex.map δ t) := by
  subst h
  rfl

theorem hi_of_eq_reindex {g : k' ⟶ k} {δ : a' ⟶ a}
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) (i : Fin n) (j : Fin ((k' i).len + 1))
    (t : TopologicalSimplex a'.len) :
    (I' i).hi j t = (I i).hi ((g i).toOrderHom j) (TopologicalSimplex.map δ t) := by
  subst h
  rfl

/-- Boxes in a reindexed grid as boxes in the grid. The grid is given up to an equation, so that
reindexing twice is reindexing once. -/
@[simps]
def transport (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) :
    FamilyBoxes k' I' ⥤ FamilyBoxes k I where
  obj X :=
    { base := X.base
      toParam := X.toParam ≫ δ
      index := X.index
      over := X.over ≫ g
      left := X.left
      right := X.right
      left_lt_right := X.left_lt_right
      left_mem := fun i e s ↦ by
        rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
        have := X.left_mem i e s
        rw [lo_of_eq_reindex h, hi_of_eq_reindex h] at this
        exact this
      right_mem := fun i e s ↦ by
        rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
        have := X.right_mem i e s
        rw [lo_of_eq_reindex h, hi_of_eq_reindex h] at this
        exact this
      ordered := X.ordered }
  map {X Y} f :=
    { base := f.base
      index := f.index
      base_comp := by rw [← Category.assoc, f.base_comp]
      index_comp := by rw [← Category.assoc, f.index_comp]
      nests := f.nests }

theorem transport_id (h : I = I.reindex (fun i ↦ (𝟙 k : k ⟶ k) i |>.toOrderHom) (𝟙 a)) :
    transport (𝟙 k) (𝟙 a) h = 𝟭 _ := by
  have hobj : ∀ X, (transport (𝟙 k) (𝟙 a) h).obj X = X := fun X ↦ by
    obtain ⟨p, α, v, o⟩ := X
    simp [transport]
  exact Functor.hext hobj fun X Y f ↦ hom_heq (hobj X) (hobj Y) _ f HEq.rfl HEq.rfl

theorem transport_transport (g : k' ⟶ k) (δ : a' ⟶ a) (g' : k'' ⟶ k') (δ' : a'' ⟶ a')
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ)
    (h' : I'' = I'.reindex (fun i ↦ (g' i).toOrderHom) δ')
    (h'' : I'' = I.reindex (fun i ↦ ((g' ≫ g) i).toOrderHom) (δ' ≫ δ)) :
    transport g' δ' h' ⋙ transport g δ h = transport (g' ≫ g) (δ' ≫ δ) h'' :=
  rfl

theorem transport_toOver (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) :
    transport g δ h ⋙ toOver k I =
      toOver k' I' ⋙ (Over.map g).op.prod δ.toOrderHom.monotone.functor :=
  rfl

end FamilyBoxes

namespace CutBoxes

variable {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}

/-- Cut boxes are interior when their ends lie strictly inside the intervals and there are gaps
between successive boxes. -/
def IsInterior : ObjectProperty (CutBoxes k I) := fun X ↦
  (∀ i e, (I i).lo ((X.over i).toOrderHom e.castSucc) point₀ < X.left i e) ∧
  (∀ i e, X.right i e < (I i).hi ((X.over i).toOrderHom e.succ) point₀) ∧
  ∀ i e e', e < e' → X.right i e < X.left i e'

/-- Interior cut boxes as boxes in a family over the point. -/
@[simps]
def toFamilyBoxes (k : MultiSimplex n) (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    (IsInterior (k := k) (I := I)).FullSubcategory ⥤
      FamilyBoxes k (a := SimplexCategory.mk 0) I where
  obj X :=
    { base := SimplexCategory.mk 0
      toParam := 𝟙 _
      index := X.obj.index
      over := X.obj.over
      left := fun i e ↦ ContinuousMap.const _ (X.obj.left i e)
      right := fun i e ↦ ContinuousMap.const _ (X.obj.right i e)
      left_lt_right := fun i e _ ↦ X.obj.left_lt_right i e
      left_mem := fun i e s ↦ by
        rw [eq_point₀ (TopologicalSimplex.map (𝟙 (SimplexCategory.mk 0)) s)]
        exact ⟨X.property.1 i e, (X.obj.left_mem i e).2⟩
      right_mem := fun i e s ↦ by
        rw [eq_point₀ (TopologicalSimplex.map (𝟙 (SimplexCategory.mk 0)) s)]
        exact ⟨(X.obj.right_mem i e).1, X.property.2.1 i e⟩
      ordered := fun i e e' h _ ↦ X.property.2.2 i e e' h }
  map {X Y} f :=
    { base := 𝟙 _
      index := f.hom.1
      base_comp := Category.id_comp _
      index_comp := f.hom.2.1
      nests := fun i e γ h _ ↦ f.hom.2.2 i e γ h }

end CutBoxes

end Canon.Bordism
