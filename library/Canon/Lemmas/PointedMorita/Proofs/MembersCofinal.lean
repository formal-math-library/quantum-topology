import Canon.Bridge.Proofs.InfinityCat.TheoremA
import Canon.Lemmas.PointedMorita.AlignedIntervals
import Canon.Lemmas.PointedMorita.Hat
import Canon.Lemmas.PointedMorita.Positions

/-!
# Aligned families of boxes are cofinal among families of cells

Let `T` be a family of boxes and let some members of `T` be pairwise disjoint, none of whose sides
meets two hyperplanes.  We show that the functor which sends an aligned family of boxes in `T` to
the families of cells of the boxes in these members is cofinal.

An object of the comma category at given families of cells puts each cell in a box.  The sides of
these boxes are intervals, any two of them equal or disjoint, around possible positions of the rows;
and the distinct boxes with given sides are the smallest such object.  So the comma category is
adjoint to an ordered set of intervals around the points of a convex set.

## Main results

* `FactorizationHomology.BoxTuple.isContractible_nerve`: the comma categories are contractible.
* `FactorizationHomology.BoxTuple.isCofinal_nerveMap_member`: the functor is cofinal.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.BoxTuple

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The distinct members of a finite family of boxes. -/
theorem exists_distinct {C : Type} [Finite C] (b : C → RnBox n) :
    ∃ (S : BoxTuple n) (i : C → Fin S.card),
      Function.Injective S.box ∧ Function.Surjective i ∧ ∀ c, S.box (i c) = b c := by
  have := Fintype.ofFinite C
  classical
  let e := (Finset.univ.image b).equivFin
  refine ⟨⟨_, fun s => (e.symm s).1⟩,
    fun c => e ⟨b c, Finset.mem_image_of_mem b (Finset.mem_univ c)⟩,
    Subtype.val_injective.comp e.symm.injective, fun s => ?_, fun c => by simp [box]⟩
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (e.symm s).2
  exact ⟨c, (e.eq_symm_apply).1 (Subtype.ext hc)⟩

variable {T : BoxTuple n} {s : ∀ d, Fin (K d).len → ℝ} {ι : Type} {j : ι → Fin T.card}
  {p : ∀ i, Over (memberCell.{u} s (j i))}

instance (Y Y' : StructuredArrow p (Functor.pi' fun i => member s (j i))) : Subsingleton (Y ⟶ Y') :=
  ⟨fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

/-- The box of an aligned family in which a cell lies. -/
def boxOf (Y : StructuredArrow p (Functor.pi' fun i => member s (j i)))
    (c : Σ i, Fin (p i).left.obj.card) : Fin Y.right.obj.left.obj.card :=
  memberEmb Y.right (j c.1) (CellFamily.toFun (Y.hom c.1).left.hom (Y.hom c.1).left.property c.2)

section

variable (Y : StructuredArrow p (Functor.pi' fun i => member s (j i)))

theorem hom_boxOf (c : Σ i, Fin (p i).left.obj.card) :
    Y.right.obj.hom.1 (boxOf Y c) = some (j c.1) :=
  mem_range_fibreEmb.1 ⟨_, rfl⟩

theorem boxOf_le (c : Σ i, Fin (p i).left.obj.card) :
    Y.right.obj.left.obj.box (boxOf Y c) ≤ T.box (j c.1) :=
  Y.right.obj.hom.2.1 _ _ (hom_boxOf Y c)

/-- The labels of a cell lie between those of its box. -/
theorem label_boxOf (c : Σ i, Fin (p i).left.obj.card) (d : Fin n) :
    startLabel (s d) ((Y.right.obj.left.obj.box (boxOf Y c)).lo d) ≤ (p c.1).left.obj.lo c.2 d ∧
      (p c.1).left.obj.hi c.2 d ≤ stopLabel (s d) ((Y.right.obj.left.obj.box (boxOf Y c)).hi d) :=
  (Y.hom c.1).left.hom.2.1 _ _ (CellFamily.apply_eq_some _ _ _) d

theorem lo_boxOf_le {i : ι} {a a' : Fin (p i).left.obj.card} {d : Fin n}
    (h : (p i).left.obj.row a d ≤ (p i).left.obj.row a' d) :
    (Y.right.obj.left.obj.box (boxOf Y ⟨i, a⟩)).lo d ≤
      (Y.right.obj.left.obj.box (boxOf Y ⟨i, a'⟩)).lo d :=
  (Y.hom i).left.hom.2.2 _ _ _ _ (CellFamily.apply_eq_some _ _ _)
    (CellFamily.apply_eq_some _ _ _) d h

end

theorem map_boxOf {Y Y' : StructuredArrow p (Functor.pi' fun i => member s (j i))} (g : Y ⟶ Y')
    (c : Σ i, Fin (p i).left.obj.card) :
    g.right.hom.left.hom.1 (boxOf Y c) = some (boxOf Y' c) := by
  obtain ⟨i, a⟩ := c
  obtain ⟨b, hb⟩ := memberEmb_apply g.right (j i)
    (CellFamily.toFun (Y.hom i).left.hom (Y.hom i).left.property a)
  refine hb.trans (congrArg (fun b => some (memberEmb Y'.right (j i) b)) (Eq.symm ?_))
  refine CellFamily.toFun_eq _ _ ?_
  have hw : (Y.hom i).left.hom ≫ ((member s (j i)).map g.right).left.hom = (Y'.hom i).left.hom :=
    congrArg (fun f : p ⟶ (Functor.pi' fun i => member s (j i)).obj Y'.right => (f i).left.hom)
      (StructuredArrow.w g)
  rw [← hw]
  change ((Y.hom i).left.hom.1 a).bind _ = some b
  rw [CellFamily.apply_eq_some _ (Y.hom i).left.property]
  exact CellFamily.restrictMap_apply hb

/-- The sides of the boxes in which the cells lie. -/
def sides (hT : ∀ i, (T.box (j i)).IsBasic s) :
    StructuredArrow p (Functor.pi' fun i => member s (j i)) ⥤
      AlignedIntervals (fun r => r.2) (fun r => (T.box (j r.1.1)).lo r.2)
        (fun r => (T.box (j r.1.1)).hi r.2) (positions s p) where
  obj Y :=
    { lo := fun r => (Y.right.obj.left.obj.box (boxOf Y r.1)).lo r.2
      hi := fun r => (Y.right.obj.left.obj.box (boxOf Y r.1)).hi r.2
      le_lo := fun r => (boxOf_le Y r.1 r.2).1
      hi_le := fun r => (boxOf_le Y r.1 r.2).2
      aligned := fun r r' h => by
        by_contra! h'
        have := Y.right.obj.left.property.2 (boxOf Y r.1) (boxOf Y r'.1) r.2 (h ▸ h'.2.2)
          (h ▸ h'.2.1)
        exact h'.1 (h ▸ this.1) (h ▸ this.2)
      nonempty := exists_mem_positions (fun r => RnBox.lo_lt_hi _ _)
        (fun r => (hT r.1.1).of_le (boxOf_le Y r.1) r.2)
        (fun i a d => ⟨(boxOf_le Y ⟨i, a⟩ d).1, (label_boxOf Y ⟨i, a⟩ d).1⟩)
        (fun i a d => ⟨(boxOf_le Y ⟨i, a⟩ d).2, (label_boxOf Y ⟨i, a⟩ d).2⟩)
        fun i a a' d h => (lo_boxOf_le Y h).eq_or_lt.imp
          (fun h' => ⟨h', Y.right.obj.left.property.hi_eq h'⟩) Y.right.obj.left.property.hi_le_lo }
  map {Y Y'} g := homOfLE fun r => g.right.hom.left.hom.2.1 _ _ (map_boxOf g r.1) r.2

/-- Every aligned family of intervals consists of the sides of boxes, all of which hold cells. -/
theorem exists_boxOf [Finite ι]
    (hJ : Pairwise fun i i' => Disjoint (T.box (j i)).set (T.box (j i')).set)
    (u : AlignedIntervals (fun r => r.2) (fun r => (T.box (j r.1.1)).lo r.2)
      (fun r => (T.box (j r.1.1)).hi r.2) (positions s p)) :
    ∃ Y : StructuredArrow p (Functor.pi' fun i => member s (j i)), Function.Surjective (boxOf Y) ∧
      ∀ c d, (Y.right.obj.left.obj.box (boxOf Y c)).lo d = u.lo (c, d) ∧
        (Y.right.obj.left.obj.box (boxOf Y c)).hi d = u.hi (c, d) := by
  obtain ⟨x, hx, hxu⟩ := u.nonempty
  obtain ⟨S, e, hS, he, hSe⟩ := exists_distinct fun c : Σ i, Fin (p i).left.obj.card =>
    RnBox.ofEnds (fun d => u.lo (c, d)) (fun d => u.hi (c, d))
      fun d => (hxu (c, d)).1.trans (hxu (c, d)).2
  have hlo (c) (d) : (S.box (e c)).lo d = u.lo (c, d) := by rw [hSe, RnBox.lo_ofEnds]
  have hhi (c) (d) : (S.box (e c)).hi d = u.hi (c, d) := by rw [hSe, RnBox.hi_ofEnds]
  have hal : IsAligned S := ⟨hS, fun a b d h h' => by
    obtain ⟨c, rfl⟩ := he a
    obtain ⟨c', rfl⟩ := he b
    rw [hlo, hhi] at h h'
    rw [hlo, hlo, hhi, hhi]
    exact (u.aligned (c, d) (c', d) rfl).resolve_right (not_or.2 ⟨h'.not_ge, h.not_ge⟩)⟩
  have hle (c) : S.box (e c) ≤ T.box (j c.1) := fun d => by
    rw [hlo, hhi]
    exact ⟨u.le_lo (c, d), u.hi_le (c, d)⟩
  choose c hc using he
  have hfst (c') : (c (e c')).1 = c'.1 := by
    by_contra h
    have h₁ := hle (c (e c'))
    rw [hc] at h₁
    exact Set.disjoint_left.1 (hJ h) (RnBox.set_mono h₁ (RnBox.center_mem _))
      (RnBox.set_mono (hle c') (RnBox.center_mem _))
  let X : AlignedOver T := ⟨CostructuredArrow.mk (Y := (⟨S, hal⟩ : IsAligned.FullSubcategory))
    (⟨fun a => some (j (c a).1), fun a b h => by
      obtain rfl := Option.some_injective _ h
      have := hle (c a)
      rwa [hc] at this, fun a a' _ _ _ h => hal.disjoint h⟩ : S ⟶ T), fun _ => rfl⟩
  have hX (i) (a : Fin (p i).left.obj.card) : ∃ b, memberEmb X (j i) b = e ⟨i, a⟩ :=
    mem_range_fibreEmb.2 (congrArg (fun i => some (j i)) (hfst ⟨i, a⟩))
  choose b hb using hX
  let Y : StructuredArrow p (Functor.pi' fun i => member s (j i)) := StructuredArrow.mk (Y := X)
    fun i => Over.homMk ⟨⟨fun a => some (b i a), fun a b' h d => by
      obtain rfl := Option.some_injective _ h
      have hx := (hx i a d).1.2
      have hxu := hxu (⟨i, a⟩, d)
      change startLabel (s d) ((S.box (memberEmb X (j i) (b i a))).lo d) ≤ _ ∧
        _ ≤ stopLabel (s d) ((S.box (memberEmb X (j i) (b i a))).hi d)
      rw [hb, hlo, hhi]
      exact ⟨(startLabel_le_stopLabel _ hxu.1).trans hx.1,
        hx.2.trans (startLabel_le_stopLabel _ hxu.2)⟩, fun a a' b₁ b₂ h h' d hd => by
      obtain rfl := Option.some_injective _ h
      obtain rfl := Option.some_injective _ h'
      change (S.box (memberEmb X (j i) (b i a))).lo d ≤ (S.box (memberEmb X (j i) (b i a'))).lo d
      rw [hb, hb, hlo, hlo]
      have hxx := (hx i a d).2 a' hd
      rcases u.aligned (⟨i, a⟩, d) (⟨i, a'⟩, d) rfl with h | h | h
      · exact h.1.le
      · exact ((hxu _).1.trans (hxu _).2).le.trans h
      · exact absurd (((hxu _).2.trans_le h).trans (hxu _).1) hxx.not_gt⟩, fun _ => rfl⟩
      (Subsingleton.elim _ _)
  have hY (c') : boxOf Y c' = e c' :=
    (congrArg (memberEmb X (j c'.1)) (CellFamily.toFun_eq _ _ rfl)).trans (hb c'.1 c'.2)
  refine ⟨Y, fun a => ⟨c a, (hY _).trans (hc a)⟩, fun c d => ?_⟩
  rw [hY]
  exact ⟨hlo c d, hhi c d⟩

/-- If all boxes hold cells, they map to those of any object in which the cells have larger
boxes. -/
theorem nonempty_hom {Y Y' : StructuredArrow p (Functor.pi' fun i => member s (j i))}
    (hY : Function.Surjective (boxOf Y))
    (h : ∀ c, Y.right.obj.left.obj.box (boxOf Y c) ≤ Y'.right.obj.left.obj.box (boxOf Y' c)) :
    Nonempty (Y ⟶ Y') := by
  choose c hc using hY
  have hcc (c') : boxOf Y' (c (boxOf Y c')) = boxOf Y' c' := by
    have h₁ := h (c (boxOf Y c'))
    rw [hc] at h₁
    exact Y'.right.obj.left.property.eq_of_le h₁ (h c')
  let g : Y.right ⟶ Y'.right := ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk
    (⟨fun a => some (boxOf Y' (c a)), fun a b hb => by
      obtain rfl := Option.some_injective _ hb
      have h₁ := h (c a)
      rwa [hc] at h₁, fun a a' _ _ _ h => Y.right.obj.left.property.disjoint h⟩ :
      Y.right.obj.left.obj ⟶ Y'.right.obj.left.obj)) (BoxTuple.hom_ext (funext fun a => by
        refine (hom_boxOf Y' (c a)).trans ((hom_boxOf Y (c a)).symm.trans ?_)
        rw [hc])))
  refine ⟨StructuredArrow.homMk g ?_⟩
  funext i
  refine Over.OverMorphism.ext (WideSubcategory.hom_ext _ (CellFamily.hom_ext (funext fun a => ?_)))
  change ((Y.hom i).left.hom.1 a).bind _ = _
  rw [CellFamily.apply_eq_some _ (Y.hom i).left.property,
    CellFamily.apply_eq_some (Y'.hom i).left.hom (Y'.hom i).left.property]
  exact CellFamily.restrictMap_apply (congrArg some (hcc ⟨i, a⟩))

/-- The comma categories of aligned families under families of cells are weakly contractible. -/
theorem isContractible_nerve [Finite ι] {C : Type u} [Category.{0} C] (F : C ⥤ AlignedOver T)
    [F.IsEquivalence] (hT : ∀ i, (T.box (j i)).IsBasic s)
    (hJ : Pairwise fun i i' => Disjoint (T.box (j i)).set (T.box (j i')).set) :
    (nerve (StructuredArrow p (F ⋙ Functor.pi' fun i => member s (j i)))).IsContractible := by
  choose L hL hL' using exists_boxOf (p := p) hJ
  let e (u) (Y) : (L u ⟶ Y) ≃ (u ⟶ (sides hT).obj Y) :=
    { toFun := fun g => homOfLE fun r => by
        have := leOfHom ((sides hT).map g) r
        exact ⟨this.1.trans (hL' u r.1 r.2).1.le, (hL' u r.1 r.2).2.ge.trans this.2⟩
      invFun := fun h => (nonempty_hom (hL u) fun c d => ⟨(leOfHom h (c, d)).1.trans
        (hL' u c d).1.ge, (hL' u c d).2.le.trans (leOfHom h (c, d)).2⟩).some
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact isContractible_nerve_of_adjunction
    ((Adjunction.adjunctionOfEquivLeft e fun _ _ _ _ _ => Subsingleton.elim _ _).comp
      (StructuredArrow.pre p F _).asEquivalence.symm.toAdjunction)
    (AlignedIntervals.isWeakEquivalence_toUnit_nerve (convex_positions s p)
      (nonempty_positions hT) fun x hx r => (hx r.1.1 r.1.2 r.2).1.1)

/-- **Aligned families of boxes are cofinal among families of cells.**  For members of a family of
boxes `T` that are basic and pairwise disjoint, the functor that sends an aligned family over `T` to
the families of cells over these members is cofinal. -/
theorem isCofinal_nerveMap_member [Finite ι] {C : Type u} [Category.{0} C] (F : C ⥤ AlignedOver T)
    [F.IsEquivalence] (hT : ∀ i, (T.box (j i)).IsBasic s)
    (hJ : Pairwise fun i i' => Disjoint (T.box (j i)).set (T.box (j i')).set) :
    InfinityCat.IsCofinal (nerveMap (F ⋙ Functor.pi' fun i => member.{u} s (j i))) :=
  isCofinal_nerveMap_of_isContractible.{0, u} _ fun _ => isContractible_nerve F hT hJ

end FactorizationHomology.BoxTuple
