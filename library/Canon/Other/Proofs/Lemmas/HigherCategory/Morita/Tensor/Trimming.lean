import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# Trimming the vertices over the first vertex

A map into a multi-simplex of one direction is trimmed by keeping only the last of the vertices
over the first vertex. Trimming is functorial, keeps cellular maps, receives the map collapsing
these vertices, and on the bar index of the long edge it is final. One more cell is put before a
trimmed map if it has a vertex over the first vertex.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon.MultiSimplex

variable {k : MultiSimplex 1} (β : Over k)

/-- The number of vertices over the first vertex. -/
def zeroCount : ℕ :=
  (Finset.univ.filter fun v ↦ ((β.hom 0).toOrderHom v : ℕ) = 0).card

theorem zeroCount_le : zeroCount β ≤ (β.left 0).len + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The vertices over the first vertex come first. -/
theorem apply_eq_zero_iff (v : Fin ((β.left 0).len + 1)) :
    ((β.hom 0).toOrderHom v : ℕ) = 0 ↔ (v : ℕ) < zeroCount β := by
  constructor
  · intro h
    refine lt_of_lt_of_le (Nat.lt_succ_self (v : ℕ))
      (le_trans (Fin.card_Iic v).ge (Finset.card_le_card fun w hw ↦ ?_))
    have := Fin.le_def.1 ((β.hom 0).toOrderHom.monotone (Finset.mem_Iic.1 hw))
    simpa using Nat.le_zero.1 (this.trans h.le)
  · intro h
    by_contra hv
    refine absurd ((Finset.card_le_card (s := Finset.univ.filter fun w ↦
      ((β.hom 0).toOrderHom w : ℕ) = 0) (t := Finset.Iio v) fun w hw ↦
          ?_).trans_eq (Fin.card_Iio v))
      (not_le.2 h)
    refine Finset.mem_Iio.2 (lt_of_not_ge fun hle ↦ hv ?_)
    have := Fin.le_def.1 ((β.hom 0).toOrderHom.monotone hle)
    have := (Finset.mem_filter.1 hw).2
    omega

variable {β}

/-- A map keeps the vertices over the first vertex, and the others. -/
theorem apply_lt_zeroCount_iff {β' : Over k} (g : β ⟶ β') (v : Fin ((β.left 0).len + 1)) :
    ((g.left 0).toOrderHom v : ℕ) < zeroCount β' ↔ (v : ℕ) < zeroCount β := by
  rw [← apply_eq_zero_iff, ← apply_eq_zero_iff]
  have h : ((β'.hom 0).toOrderHom ((g.left 0).toOrderHom v) : ℕ) = (β.hom 0).toOrderHom v :=
    congrArg (fun f : β.left ⟶ k ↦ ((f 0).toOrderHom v : ℕ)) (Over.w g)
  rw [h]

variable (β)

/-- The last vertex over the first vertex and those after it, as an interval. -/
def trimIncl : (fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1)⦌ : MultiSimplex 1) ⟶ β.left :=
  fun i ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨zeroCount β - 1 + v, by
      obtain rfl := Subsingleton.elim i 0
      have := zeroCount_le β
      have h : (v : ℕ) < (β.left 0).len - (zeroCount β - 1) + 1 := v.2
      show _ < (β.left 0).len + 1
      omega⟩, fun v w h ↦ Fin.mk_le_mk.2 (by have := Fin.le_def.1 h; omega)⟩

/-- Collapsing the vertices over the first vertex. -/
def trimCollapse : β.left ⟶ (fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1)⦌ : MultiSimplex 1) :=
  fun i ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨(v : ℕ) - (zeroCount β - 1), by
      obtain rfl := Subsingleton.elim i 0
      have h : (v : ℕ) < (β.left 0).len + 1 := v.2
      show _ < (β.left 0).len - (zeroCount β - 1) + 1
      omega⟩, fun v w h ↦ Fin.mk_le_mk.2 (by have := Fin.le_def.1 h; omega)⟩

/-- The interval is inert. -/
theorem isInert_trimIncl : IsInert (trimIncl β) := fun i v ↦ by
  show zeroCount β - 1 + (v.succ : ℕ) = zeroCount β - 1 + (v.castSucc : ℕ) + 1
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

/-- The collapse is active. -/
theorem isActive_trimCollapse : IsActive (trimCollapse β) := fun i ↦ by
  obtain rfl := Subsingleton.elim i 0
  exact ⟨Fin.ext (Nat.zero_sub _), Fin.ext rfl⟩

theorem trimIncl_comp_trimCollapse : trimIncl β ≫ trimCollapse β = 𝟙 _ :=
  funext fun _ ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext
    (Nat.add_sub_cancel_left _ _)))

/-- The trimmed map. -/
def trimHom : (fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1)⦌ : MultiSimplex 1) ⟶ k :=
  trimIncl β ≫ β.hom

/-- The trimmed map of a cellular map is cellular. -/
theorem isCellular_trimHom (hc : IsCellular β.hom) : IsCellular (trimHom β) :=
  isCellular_comp (isInert_trimIncl β) hc

theorem trimCollapse_comp_trimHom : trimCollapse β ≫ trimHom β = β.hom := by
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_))
  obtain rfl := Subsingleton.elim i 0
  let w : Fin ((β.left 0).len + 1) :=
    (trimIncl β 0).toOrderHom ((trimCollapse β 0).toOrderHom v)
  have hw : (w : ℕ) = zeroCount β - 1 + ((v : ℕ) - (zeroCount β - 1)) := rfl
  show ((β.hom 0).toOrderHom w : ℕ) = (β.hom 0).toOrderHom v
  by_cases hv : zeroCount β - 1 ≤ (v : ℕ)
  · rw [show w = v from Fin.ext (hw.trans (by omega))]
  · rw [(apply_eq_zero_iff β v).2 (by omega), (apply_eq_zero_iff β w).2 (by omega)]

variable {β}

/-- The map of trimmed maps given by a map. -/
def trimLeft {β' : Over k} (g : β ⟶ β') :
    (fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1)⦌ : MultiSimplex 1) ⟶
      (fun _ ↦ ⦋(β'.left 0).len - (zeroCount β' - 1)⦌ : MultiSimplex 1) :=
  trimIncl β ≫ g.left ≫ trimCollapse β'

theorem trimLeft_apply {β' : Over k} (g : β ⟶ β')
    (v : Fin ((β.left 0).len - (zeroCount β - 1) + 1)) :
    ∃ w : Fin ((β.left 0).len + 1), (w : ℕ) = zeroCount β - 1 + v ∧
      ((trimLeft g 0).toOrderHom v : ℕ) =
        ((g.left 0).toOrderHom w : ℕ) - (zeroCount β' - 1) :=
  ⟨(trimIncl β 0).toOrderHom v, rfl, rfl⟩

/-- The collapse is natural. -/
theorem trimCollapse_comp_trimLeft {β' : Over k} (g : β ⟶ β') :
    trimCollapse β ≫ trimLeft g = g.left ≫ trimCollapse β' := by
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_))
  obtain rfl := Subsingleton.elim i 0
  let w : Fin ((β.left 0).len + 1) :=
    (trimIncl β 0).toOrderHom ((trimCollapse β 0).toOrderHom v)
  have hw : (w : ℕ) = zeroCount β - 1 + ((v : ℕ) - (zeroCount β - 1)) := rfl
  show ((g.left 0).toOrderHom w : ℕ) - (zeroCount β' - 1) =
    ((g.left 0).toOrderHom v : ℕ) - (zeroCount β' - 1)
  by_cases hv : zeroCount β - 1 ≤ (v : ℕ)
  · rw [show w = v from Fin.ext (hw.trans (by omega))]
  · have := (apply_lt_zeroCount_iff g v).2 (by omega)
    have := (apply_lt_zeroCount_iff g w).2 (by omega)
    omega

/-- Trimming, on the maps into `k`. -/
def trim (k : MultiSimplex 1) : Over k ⥤ Over k where
  obj β := Over.mk (trimHom β)
  map {β β'} g := Over.homMk (trimLeft g) (by
    show trimLeft g ≫ trimHom β' = trimHom β
    rw [trimLeft, Category.assoc, Category.assoc, trimCollapse_comp_trimHom, Over.w]
    rfl)
  map_id β := Over.OverMorphism.ext ((congrArg (trimIncl β ≫ ·) (Category.id_comp _)).trans
    (trimIncl_comp_trimCollapse β))
  map_comp {β β' β''} g g' := Over.OverMorphism.ext (by
    show trimLeft (g ≫ g') = trimLeft g ≫ trimLeft g'
    conv_rhs => rw [trimLeft]
    simp only [Category.assoc, trimCollapse_comp_trimLeft]
    exact congrArg (trimIncl β ≫ ·) (Category.assoc _ _ _))

/-- Collapsing the vertices over the first vertex, as a transformation. -/
def trimUnit (k : MultiSimplex 1) : 𝟭 (Over k) ⟶ trim k where
  app β := Over.homMk (trimCollapse β) (trimCollapse_comp_trimHom β)
  naturality _ _ g := Over.OverMorphism.ext (trimCollapse_comp_trimLeft g).symm

/-- Trimming an inert map is inert. -/
theorem isInert_trimLeft {β' : Over k} {g : β ⟶ β'} (hg : IsInert g.left) :
    IsInert (trimLeft g) := fun i v ↦ by
  obtain rfl := Subsingleton.elim i 0
  have hv : (v : ℕ) < (β.left 0).len - (zeroCount β - 1) := v.2
  obtain ⟨w₁, hw₁, e₁⟩ := trimLeft_apply g v.succ
  obtain ⟨w₀, hw₀, e₀⟩ := trimLeft_apply g v.castSucc
  refine e₁.trans (Eq.trans ?_ (congrArg (· + 1) e₀.symm))
  simp only [Fin.val_succ, Fin.val_castSucc] at hw₁ hw₀
  let w : Fin (β.left 0).len := ⟨w₀, by omega⟩
  have hs := hg 0 w
  rw [show w.succ = w₁ from Fin.ext (by simp only [Fin.val_succ, w]; omega),
    show w.castSucc = w₀ from rfl] at hs
  have := mt (apply_lt_zeroCount_iff g w₁).1 (by omega)
  omega

/-- With no vertex over the first vertex, an inert map followed by the collapse is inert. -/
theorem isInert_comp_trimUnit {β' : Over k} {g : β ⟶ β'} (hg : IsInert g.left)
    (hβ : zeroCount β = 0) : IsInert (g.left ≫ ((trimUnit k).app β').left) := fun i v ↦ by
  obtain rfl := Subsingleton.elim i 0
  show ((g.left 0).toOrderHom v.succ : ℕ) - (zeroCount β' - 1) =
    ((g.left 0).toOrderHom v.castSucc : ℕ) - (zeroCount β' - 1) + 1
  have := hg 0 v
  have := mt (apply_lt_zeroCount_iff g v.castSucc).1 (by omega)
  omega

/-- A map of maps into `k` which hits the first vertex has a vertex over it. -/
theorem zeroCount_pos (hβ : IsActive β.hom) : 0 < zeroCount β :=
  (apply_eq_zero_iff β 0).1 (congrArg Fin.val (hβ 0).1)

/-- An active map into a multi-simplex with a cell has a vertex not over the first vertex. -/
theorem zeroCount_le_len (hβ : IsActive β.hom) (hk : 0 < (k 0).len) :
    zeroCount β ≤ (β.left 0).len := by
  refine Nat.lt_succ_iff.1 (lt_of_not_ge fun h ↦ ?_)
  have h₁ := (apply_eq_zero_iff β (Fin.last _)).2 (lt_of_lt_of_le (Nat.lt_succ_self _) h)
  rw [(hβ 0).2] at h₁
  simp at h₁
  omega

variable (β) in
/-- The trimming of an active map is active. -/
theorem isActive_trim_obj (hβ : IsActive β.hom) : IsActive ((trim k).obj β).hom :=
  (isActive_trimCollapse β).of_comp (f := trimHom β)
    (by rw [trimCollapse_comp_trimHom]; exact hβ)

/-- Trimming an active map is active. -/
theorem isActive_trimLeft {β' : Over k} {g : β ⟶ β'} (hg : IsActive g.left) :
    IsActive (trimLeft g) :=
  (isActive_trimCollapse β).of_comp (by
    rw [trimCollapse_comp_trimLeft]
    exact fun i ↦ ⟨(congrArg _ (hg i).1).trans (isActive_trimCollapse β' i).1,
      (congrArg _ (hg i).2).trans (isActive_trimCollapse β' i).2⟩)

/-- A map in the bar index of the long edge is active. -/
theorem isActive_hom_barIndex (β : BarIndex (endsMap k)) : IsActive β.obj.obj.hom :=
  IsActive.of_comp (f := β.obj.obj.hom) (g := endsMap β.obj.obj.left) (fun _ ↦ ⟨rfl, rfl⟩)
    (show IsActive (endsMap β.obj.obj.left ≫ β.obj.obj.hom) from
      β.property.2.symm ▸ fun _ ↦ ⟨rfl, rfl⟩)

/-- Trimming on the bar index of the long edge. -/
def trimBar (k : MultiSimplex 1) : BarIndex (endsMap k) ⥤ BarIndex (endsMap k) where
  obj β := ⟨⟨(trim k).obj β.obj.obj⟩,
    isCellular_trimHom _ β.property.1,
    endsMap_comp (isActive_trim_obj _ (isActive_hom_barIndex β))⟩
  map g := ObjectProperty.homMk ⟨(trim k).map g.hom.1, isActive_trimLeft g.hom.2⟩
  map_id _ := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ((trim k).map_id _))
  map_comp _ _ := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ((trim k).map_comp _ _))

variable (β) in
/-- Putting the first vertex back. -/
def trimSection : (trim k).obj β ⟶ β :=
  Over.homMk (fun i ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ if (v : ℕ) = 0 then 0 else (trimIncl β i).toOrderHom v,
    fun v w h ↦ by
      have := Fin.le_def.1 h
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Fin.zero_le _
      · omega
      · exact (trimIncl β i).toOrderHom.monotone h⟩) (by
    refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ ?_))
    obtain rfl := Subsingleton.elim i 0
    show (β.hom 0).toOrderHom (ite _ _ _) = (β.hom 0).toOrderHom ((trimIncl β 0).toOrderHom v)
    split_ifs with hv
    · let w : Fin ((β.left 0).len + 1) := (trimIncl β 0).toOrderHom v
      have hw : (w : ℕ) = zeroCount β - 1 + v := rfl
      rcases Nat.eq_zero_or_pos (zeroCount β) with hz | hz
      · exact congrArg _ (Fin.ext (show (0 : ℕ) = w by omega))
      · refine Fin.ext ?_
        rw [(apply_eq_zero_iff β 0).2 hz, (apply_eq_zero_iff β w).2 (by omega)]
    · rfl)

variable (β) in
theorem trimSection_apply (v : Fin ((β.left 0).len - (zeroCount β - 1) + 1)) :
    (((trimSection β).left 0).toOrderHom v : ℕ) =
      if (v : ℕ) = 0 then 0 else zeroCount β - 1 + v := by
  refine (apply_ite Fin.val _ _ _).trans ?_
  split_ifs <;> rfl

/-- Putting the first vertex back is active. -/
theorem isActive_trimSection (hβ : IsActive β.hom) (hk : 0 < (k 0).len) :
    IsActive (trimSection β).left := fun i ↦ by
  obtain rfl := Subsingleton.elim i 0
  have := zeroCount_le_len hβ hk
  refine ⟨Fin.ext ((trimSection_apply β 0).trans (if_pos rfl)),
    Fin.ext ((trimSection_apply β (Fin.last _)).trans ?_)⟩
  simp only [Fin.val_last]
  split_ifs <;> omega

/-- Putting the first vertex back is natural in active maps. -/
theorem trimSection_naturality {β' : Over k} {g : β ⟶ β'} (hg : IsActive g.left) :
    (trim k).map g ≫ trimSection β' = trimSection β ≫ g := by
  refine Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_)))
  obtain rfl := Subsingleton.elim i 0
  show (((trimSection β').left 0).toOrderHom ((trimLeft g 0).toOrderHom v) : ℕ) =
    (g.left 0).toOrderHom (((trimSection β).left 0).toOrderHom v)
  obtain ⟨w, hw, e⟩ := trimLeft_apply g v
  have := apply_lt_zeroCount_iff g w
  by_cases hv : (v : ℕ) = 0
  · have e₀ : ((trimSection β).left 0).toOrderHom v = 0 :=
      Fin.ext ((trimSection_apply β v).trans (if_pos hv))
    rw [e₀, (hg 0).1, trimSection_apply, if_pos]
    · rfl
    · rcases Nat.eq_zero_or_pos (zeroCount β) with hz | hz
      · rw [e, show w = 0 from Fin.ext (show (w : ℕ) = 0 by omega), (hg 0).1]
        simp
      · omega
  · have e₁ : ((trimSection β).left 0).toOrderHom v = w :=
      Fin.ext (((trimSection_apply β v).trans (if_neg hv)).trans hw.symm)
    rw [e₁, trimSection_apply, e]
    split_ifs <;> omega

/-- A trimmed map has at most one vertex over the first vertex. -/
theorem zeroCount_trim (β : Over k) : zeroCount ((trim k).obj β) ≤ 1 := by
  by_contra h
  have := zeroCount_le ((trim k).obj β)
  let v : Fin ((β.left 0).len - (zeroCount β - 1) + 1) := ⟨1, by
    change _ ≤ (β.left 0).len - (zeroCount β - 1) + 1 at this
    omega⟩
  have hv := (apply_eq_zero_iff ((trim k).obj β) v).2 (by show 1 < _; omega)
  let w : Fin ((β.left 0).len + 1) := (trimIncl β 0).toOrderHom v
  have hw : (w : ℕ) = zeroCount β - 1 + 1 := rfl
  have := (apply_eq_zero_iff β w).1 hv
  omega

/-- Trimming twice and putting back is the identity. -/
theorem trim_map_trimUnit_comp_trimSection (β : Over k) :
    (trim k).map ((trimUnit k).app β) ≫ trimSection ((trim k).obj β) = 𝟙 _ := by
  refine Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_)))
  obtain rfl := Subsingleton.elim i 0
  show (((trimSection ((trim k).obj β)).left 0).toOrderHom
    ((trimLeft ((trimUnit k).app β) 0).toOrderHom v) : ℕ) = (v : ℕ)
  obtain ⟨w, hw, e⟩ := trimLeft_apply ((trimUnit k).app β) v
  have hu : ((((trimUnit k).app β).left 0).toOrderHom w : ℕ) = (w : ℕ) - (zeroCount β - 1) := rfl
  have := zeroCount_trim β
  rw [trimSection_apply, e]
  simp only [Functor.id_obj, hu] at *
  split_ifs <;> omega

/-- Trimming is final on the bar index of the long edge. -/
theorem isWeakEquivalence_nerve_trimBar (hk : 0 < (k 0).len) (l : (BarIndex (endsMap k))ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (trimBar k).op))) := by
  let σ : (trimBar k).obj l.unop ⟶ l.unop := ObjectProperty.homMk
    ⟨trimSection _, isActive_trimSection (isActive_hom_barIndex l.unop) hk⟩
  let S₀ : StructuredArrow l (trimBar k).op := StructuredArrow.mk (Y := op l.unop) σ.op
  let r (S : StructuredArrow l (trimBar k).op) : S.right.unop ⟶ l.unop :=
    ObjectProperty.homMk (X := S.right.unop) (Y := (trimBar k).obj S.right.unop)
      ⟨(trimUnit k).app S.right.unop.obj.obj, isActive_trimCollapse _⟩ ≫ S.hom.unop
  have hr : ∀ S, (trimBar k).map (r S) ≫ σ = S.hom.unop := fun S ↦ by
    refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
    show (trim k).map ((trimUnit k).app _ ≫ S.hom.unop.hom.1) ≫
      trimSection l.unop.obj.obj = S.hom.unop.hom.1
    refine (congrArg (· ≫ trimSection l.unop.obj.obj)
      ((trim k).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (trimSection_naturality S.hom.unop.hom.2)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ S.hom.unop.hom.1)
      (trim_map_trimUnit_comp_trimSection S.right.unop.obj.obj)).trans (Category.id_comp _)
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S ↦ StructuredArrow.homMk (r S).op (Quiver.Hom.unop_inj (hr S))
      naturality := fun S S' f ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (by
        refine (Category.comp_id _).trans ?_
        refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
        have hw : (trim k).map f.right.unop.hom.1 ≫ S.hom.unop.hom.1 = S'.hom.unop.hom.1 :=
          congrArg (fun t ↦ t.unop.hom.1) (StructuredArrow.w f)
        show (trimUnit k).app _ ≫ S'.hom.unop.hom.1 =
          f.right.unop.hom.1 ≫ (trimUnit k).app _ ≫ S.hom.unop.hom.1
        rw [← hw]
        erw [← Category.assoc, ← (trimUnit k).naturality, Category.assoc])) } (𝟙 _)

/-- The number of cells put before a trimmed map: one if there is a vertex over the first
vertex. -/
def headCount (β : Over k) : ℕ :=
  min (zeroCount β) 1

theorem headCount_le {β' : Over k} (g : β ⟶ β') : headCount β ≤ headCount β' := by
  rcases Nat.eq_zero_or_pos (zeroCount β) with hz | hz
  · simp [headCount, hz]
  · have h := (apply_lt_zeroCount_iff g 0).2 hz
    simp only [headCount]
    omega

/-- The map of trimmed maps with the cells put first. -/
def consLeft {β' : Over k} (g : β ⟶ β') :
    (fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1) + headCount β⦌ : MultiSimplex 1) ⟶
      (fun _ ↦ ⦋(β'.left 0).len - (zeroCount β' - 1) + headCount β'⦌ : MultiSimplex 1) :=
  fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun u ↦ if h : (u : ℕ) < headCount β then 0 else
      ⟨((trimLeft g 0).toOrderHom ⟨(u : ℕ) - headCount β, by
          have : (u : ℕ) < (β.left 0).len - (zeroCount β - 1) + headCount β + 1 := u.2
          show _ < (β.left 0).len - (zeroCount β - 1) + 1
          omega⟩ : ℕ) + headCount β',
        lt_of_lt_of_eq (Nat.add_lt_add_right (Fin.isLt _) _) (Nat.add_right_comm _ _ _)⟩,
    fun u v huv ↦ by
      have := Fin.le_def.1 huv
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Fin.zero_le _
      · omega
      · exact Fin.mk_le_mk.2 (Nat.add_le_add_right (Fin.le_def.1
          ((trimLeft g 0).toOrderHom.monotone (Fin.mk_le_mk.2 (by omega)))) _)⟩

theorem consLeft_apply_lt {β' : Over k} (g : β ⟶ β')
    {u : Fin ((β.left 0).len - (zeroCount β - 1) + headCount β + 1)}
    (hu : (u : ℕ) < headCount β) : ((consLeft g 0).toOrderHom u : ℕ) = 0 :=
  congrArg Fin.val (dif_pos hu)

theorem consLeft_apply {β' : Over k} (g : β ⟶ β')
    {u : Fin ((β.left 0).len - (zeroCount β - 1) + headCount β + 1)}
    {v : Fin ((β.left 0).len - (zeroCount β - 1) + 1)} (hu : (u : ℕ) = v + headCount β) :
    ((consLeft g 0).toOrderHom u : ℕ) = ((trimLeft g 0).toOrderHom v : ℕ) + headCount β' := by
  refine (congrArg Fin.val (dif_neg (show ¬ (u : ℕ) < headCount β by omega))).trans ?_
  exact congrArg (fun x ↦ ((trimLeft g 0).toOrderHom x : ℕ) + headCount β')
    (Fin.ext (show (u : ℕ) - headCount β = v by omega))

/-- The trimmed map with the cells put first. -/
def consTrim (k : MultiSimplex 1) : Over k ⥤ MultiSimplex 1 where
  obj β := fun _ ↦ ⦋(β.left 0).len - (zeroCount β - 1) + headCount β⦌
  map g := consLeft g
  map_id β := funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun u ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      show ((consLeft (𝟙 β) 0).toOrderHom u : ℕ) = (u : ℕ)
      have : (u : ℕ) < (β.left 0).len - (zeroCount β - 1) + headCount β + 1 := u.2
      by_cases hu : (u : ℕ) < headCount β
      · rw [consLeft_apply_lt _ hu]
        simp only [headCount] at hu
        omega
      · refine (consLeft_apply (𝟙 β) (v := ⟨(u : ℕ) - headCount β, by omega⟩)
          (by simp only; omega)).trans ?_
        rw [show trimLeft (𝟙 β) = 𝟙 _ from congrArg Over.Hom.left ((trim k).map_id β)]
        show (u : ℕ) - headCount β + headCount β = u
        omega)))
  map_comp {β β' β''} g g' := funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun u ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      show ((consLeft (g ≫ g') 0).toOrderHom u : ℕ) =
        (consLeft g' 0).toOrderHom ((consLeft g 0).toOrderHom u)
      have : (u : ℕ) < (β.left 0).len - (zeroCount β - 1) + headCount β + 1 := u.2
      by_cases hu : (u : ℕ) < headCount β
      · rw [consLeft_apply_lt _ hu,
          consLeft_apply_lt g' (by rw [consLeft_apply_lt g hu]; have := headCount_le g; omega)]
      · let v : Fin ((β.left 0).len - (zeroCount β - 1) + 1) := ⟨(u : ℕ) - headCount β, by omega⟩
        have hv : (u : ℕ) = (v : ℕ) + headCount β := by simp only [v]; omega
        rw [consLeft_apply (g ≫ g') hv, consLeft_apply g' (v := (trimLeft g 0).toOrderHom v)
          (consLeft_apply g hv)]
        exact congrArg (fun f ↦ ((f.left 0).toOrderHom v : ℕ) + headCount β'')
          ((trim k).map_comp g g'))))

/-- A cell put before a trimmed map. -/
def consCell (q : Fin (headCount β)) : one 1 ⟶ (consTrim k).obj β :=
  fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨v, by
      have := q.2
      have hv : (v : ℕ) < 2 := v.2
      show _ < (β.left 0).len - (zeroCount β - 1) + headCount β + 1
      omega⟩, fun _ _ h ↦ h⟩

/-- The first cells are natural. -/
theorem consCell_comp {β' : Over k} (g : β ⟶ β') (q : Fin (headCount β)) :
    consCell q ≫ (consTrim k).map g = consCell (Fin.castLE (headCount_le g) q) := by
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ Fin.ext ?_))
  obtain rfl := Subsingleton.elim i 0
  show ((consLeft g 0).toOrderHom ((consCell q 0).toOrderHom v) : ℕ) = (v : ℕ)
  have hq := q.2
  have hq' : headCount β' = 1 := by have := headCount_le g; simp only [headCount] at *; omega
  match v with
  | 0 => exact consLeft_apply_lt g (show 0 < headCount β by omega)
  | 1 =>
    refine (consLeft_apply g (v := 0) (show 1 = 0 + headCount β by
      simp only [headCount] at *; omega)).trans ?_
    obtain ⟨w, hw, e⟩ := trimLeft_apply g 0
    have := (apply_lt_zeroCount_iff g w).2 (by simp only [headCount] at hq; simp at hw; omega)
    rw [e, hq']
    show _ = 1
    omega

/-- The trimmed map inside the trimmed map with the cells put first. -/
def consIncl (k : MultiSimplex 1) : trim k ⋙ Over.forget k ⟶ consTrim k where
  app β := fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨(v : ℕ) + headCount β,
      (Nat.add_lt_add_right v.2 _).trans_eq (Nat.add_right_comm _ _ _)⟩,
    fun _ _ h ↦ Fin.mk_le_mk.2 (Nat.add_le_add_right h _)⟩
  naturality β β' g := funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun v ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      exact (consLeft_apply g rfl).symm)))

/-- The trimmed map, skipping the vertices between the cells put first. -/
def consSkip (k : MultiSimplex 1) : trim k ⋙ Over.forget k ⟶ consTrim k where
  app β := fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun v ↦ ⟨if (v : ℕ) = 0 then 0 else (v : ℕ) + headCount β, by
      have : (v : ℕ) < (β.left 0).len - (zeroCount β - 1) + 1 := v.2
      show _ < (β.left 0).len - (zeroCount β - 1) + headCount β + 1
      split_ifs <;> omega⟩,
    fun v w h ↦ Fin.mk_le_mk.2 (by
      have := Fin.le_def.1 h
      split_ifs <;> omega)⟩
  naturality β β' g := funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun v ↦ Fin.ext (by
      obtain rfl := Subsingleton.elim i 0
      let v₀ : Fin ((β.left 0).len - (zeroCount β - 1) + 1) := v
      let f : ℕ := (trimLeft g 0).toOrderHom v₀
      obtain ⟨w, hw, e⟩ := trimLeft_apply g v₀
      change f = _ at e
      have := apply_lt_zeroCount_iff g w
      let u : Fin ((β.left 0).len - (zeroCount β - 1) + headCount β + 1) :=
        ⟨if (v₀ : ℕ) = 0 then 0 else (v₀ : ℕ) + headCount β, by
          have := v₀.2
          split_ifs <;> omega⟩
      show (if f = 0 then 0 else f + headCount β') = ((consLeft g 0).toOrderHom u : ℕ)
      by_cases hu : (u : ℕ) < headCount β
      · rw [consLeft_apply_lt g hu]
        simp only [u, headCount] at hu hw ⊢
        split_ifs at hu ⊢ <;> omega
      · rw [consLeft_apply g (v := v₀) (by
          simp only [u, headCount] at hu ⊢
          split_ifs at hu ⊢ <;> omega)]
        simp only [u, headCount] at hu hw ⊢
        split_ifs at hu ⊢ <;> omega)))

end Canon.MultiSimplex
