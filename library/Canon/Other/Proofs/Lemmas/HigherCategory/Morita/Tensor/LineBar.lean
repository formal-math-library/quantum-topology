import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting

/-!
# Bar constructions along a line

The bar index of `[2]` is final in the bar index of the long edge of `[2]` in one direction, the
other indices being `[1]`. So the bar construction there of a section over the maps into that
multi-simplex is, up to finality, that of its restriction to the line.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} (j : Fin n)

/-- Lines carry active maps to active maps. -/
theorem isActive_lineThrough_map {a b : MultiSimplex 1} {f : a ⟶ b} (hf : IsActive f) :
    IsActive ((lineThrough j).map f) := fun i ↦ by
  constructor <;> refine Fin.ext ?_ <;> rw [lineThrough_map_apply]
  · split_ifs with h
    · exact (congrArg Fin.val (hf 0).1).trans rfl
    · rfl
  · split_ifs with h
    · subst h
      refine Eq.trans (congrArg (fun x ↦ ((f 0).toOrderHom x : ℕ))
        (Fin.ext ?_ : _ = Fin.last _)) ((congrArg Fin.val (hf 0).2).trans ?_) <;>
        simp [lineThrough_obj]
    · simp [lineThrough_obj, h]

/-- Lines carry inert maps to inert maps. -/
theorem isInert_lineThrough_map {a b : MultiSimplex 1} {f : a ⟶ b} (hf : IsInert f) :
    IsInert ((lineThrough j).map f) := fun i t ↦ by
  rw [lineThrough_map_apply, lineThrough_map_apply]
  split_ifs with h
  · subst h
    exact hf 0 ⟨t, t.2.trans_eq (by simp [lineThrough_obj])⟩
  · simp

/-- Lines carry cellular maps to cellular maps. -/
theorem isCellular_lineThrough_map {a b : MultiSimplex 1} {f : a ⟶ b} (hf : IsCellular f) :
    IsCellular ((lineThrough j).map f) := fun i t ↦ by
  rw [lineThrough_map_apply, lineThrough_map_apply]
  split_ifs with h
  · subst h
    exact hf 0 ⟨t, t.2.trans_eq (by simp [lineThrough_obj])⟩
  · simp

/-- A map in the bar index of the long edge is active. -/
theorem isActive_barIndex {k : MultiSimplex n} (X : BarIndex (endsMap k)) :
    IsActive X.obj.obj.hom :=
  IsActive.of_comp (f := X.obj.obj.hom) (g := endsMap X.obj.obj.left) (fun _ ↦ ⟨rfl, rfl⟩)
    (show IsActive (endsMap X.obj.obj.left ≫ X.obj.obj.hom) from
      X.property.2.symm ▸ fun _ ↦ ⟨rfl, rfl⟩)

/-- The bar index of `[2]` as a part of that of `[2]` in the direction `j`. -/
def lineBar : BarIndex longEdge ⥤ BarIndex (endsMap ((lineThrough j).obj two)) where
  obj β := ⟨⟨Over.mk ((lineThrough j).map β.obj.obj.hom)⟩,
    isCellular_lineThrough_map j β.property.1,
    endsMap_comp (isActive_lineThrough_map j (isActive_barIndex β))⟩
  map f := ObjectProperty.homMk ⟨Over.homMk ((lineThrough j).map f.hom.1.left)
    (((lineThrough j).map_comp _ _).symm.trans (congrArg (lineThrough j).map (Over.w f.hom.1))),
    isActive_lineThrough_map j f.hom.2⟩
  map_id _ := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext ((lineThrough j).map_id _)))
  map_comp _ _ := ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
    (Over.OverMorphism.ext ((lineThrough j).map_comp _ _)))

/-- The bar index of `[2]` is final in that of `[2]` in one direction. -/
theorem isWeakEquivalence_nerve_lineBar (l : (BarIndex (endsMap ((lineThrough j).obj two)))ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (lineBar j).op))) := by
  let X := l.unop
  let x := X.obj.obj.hom
  have hx : IsActive x := isActive_barIndex X
  have h2 : ∀ i, ((lineThrough j).obj two i).len = if i = j then 2 else 1 := fun i ↦ by
    by_cases h : i = j
    · subst h; simp [lineThrough_obj]
    · simp [lineThrough_obj, h]
  have hj := h2 j
  rw [if_pos rfl] at hj
  let L : MultiSimplex 1 := fun _ ↦ ⦋(X.obj.obj.left j).len⦌
  let b : L ⟶ two := fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨((x j).toOrderHom t : ℕ),
      ((x j).toOrderHom t).2.trans_eq (congrArg (· + 1) hj)⟩,
      fun _ _ h ↦ Fin.mk_le_mk.2 ((x j).toOrderHom.monotone h)⟩
  have hb : IsActive b := fun i ↦
    ⟨Fin.ext (congrArg Fin.val (hx j).1 : ((x j).toOrderHom 0 : ℕ) = 0),
      Fin.ext ((congrArg Fin.val (hx j).2).trans hj :
        ((x j).toOrderHom (Fin.last _) : ℕ) = 2)⟩
  let β : BarIndex longEdge := ⟨⟨Over.mk b⟩, fun _ t ↦ X.property.1 j t, endsMap_comp hb⟩
  let v : ((lineThrough j).obj L) ⟶ X.obj.obj.left := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦ if h : i = j then ⟨t, t.2.trans_eq (by subst h; simp [lineThrough_obj, L])⟩
      else if (t : ℕ) = 0 then 0 else Fin.last _,
      fun t t' h ↦ by
        have := Fin.le_def.1 h
        dsimp only
        split_ifs with h₁ h₂ h₃ h₃
        · exact Fin.mk_le_mk.2 this
        all_goals first | exact le_rfl | exact Fin.zero_le _ | exact absurd this (by omega)⟩
  have hv₀ : ∀ i (t : Fin (((lineThrough j).obj L i).len + 1)), i ≠ j →
      (((v i).toOrderHom t : ℕ) = if (t : ℕ) = 0 then 0 else (X.obj.obj.left i).len) :=
    fun i t h ↦ by
      refine (congrArg Fin.val (dif_neg h)).trans ?_
      split_ifs <;> rfl
  have hv₁ : ∀ (t : Fin (((lineThrough j).obj L j).len + 1)),
      ((v j).toOrderHom t : ℕ) = t := fun t ↦ congrArg Fin.val (dif_pos rfl)
  have hva : IsActive v := fun i ↦ by
    by_cases h : i = j
    · subst h
      refine ⟨Fin.ext (hv₁ _), Fin.ext ((hv₁ _).trans ?_)⟩
      simp [lineThrough_obj, L]
    · refine ⟨Fin.ext ((hv₀ i _ h).trans (if_pos rfl)),
        Fin.ext ((hv₀ i _ h).trans (if_neg ?_))⟩
      simp [lineThrough_obj, h]
  have hends : ∀ {a : MultiSimplex n} (f : a ⟶ (lineThrough j).obj two), IsActive f →
      ∀ i (t : Fin ((a i).len + 1)), ((t : ℕ) = 0 → ((f i).toOrderHom t : ℕ) = 0) ∧
        ((t : ℕ) = (a i).len → ((f i).toOrderHom t : ℕ) = ((lineThrough j).obj two i).len) :=
    fun f hf i t ↦
    ⟨fun e ↦ (congrArg (fun z ↦ ((f i).toOrderHom z : ℕ)) (Fin.ext e)).trans
      (congrArg Fin.val (hf i).1), fun e ↦
      (congrArg (fun z ↦ ((f i).toOrderHom z : ℕ)) (Fin.ext e : t = Fin.last _)).trans
        (congrArg Fin.val (hf i).2)⟩
  have hvx : v ≫ x = (lineThrough j).map b := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun t ↦ Fin.ext (by
      rw [lineThrough_map_apply]
      show ((x i).toOrderHom ((v i).toOrderHom t) : ℕ) = _
      by_cases h : i = j
      · subst h
        rw [dif_pos rfl]
        exact congrArg (fun z ↦ ((x i).toOrderHom z : ℕ)) (Fin.ext (hv₁ t))
      · rw [dif_neg h]
        have hl : ((lineThrough j).obj L i).len = 1 := by simp [lineThrough_obj, h]
        have := t.2
        rcases Nat.eq_zero_or_pos (t : ℕ) with ht | ht
        · rw [(hends x hx i _).1 ((hv₀ i t h).trans (if_pos ht)), ht]
        · rw [(hends x hx i _).2 ((hv₀ i t h).trans (if_neg (by omega))), h2 i, if_neg h]
          omega)))
  let q : (lineBar j).obj β ⟶ X := ObjectProperty.homMk ⟨Over.homMk v hvx, hva⟩
  let S₀ : StructuredArrow l (lineBar j).op := StructuredArrow.mk (Y := op β) q.op
  have hu : ∀ S : StructuredArrow l (lineBar j).op, ∃! w : S₀ ⟶ S, True := fun S ↦ by
    let γ := S.right.unop
    let f : (lineThrough j).obj γ.obj.obj.left ⟶ X.obj.obj.left := S.hom.unop.hom.1.left
    have hf : IsActive f := S.hom.unop.hom.2
    have hfx : f ≫ x = (lineThrough j).map γ.obj.obj.hom := Over.w S.hom.unop.hom.1
    have hlen : ((lineThrough j).obj γ.obj.obj.left j).len = (γ.obj.obj.left 0).len := by
      simp [lineThrough_obj]
    let w : γ.obj.obj.left ⟶ L := fun i ↦ SimplexCategory.Hom.mk
      ⟨fun t ↦ ⟨((f j).toOrderHom
          ⟨t, t.2.trans_eq (by obtain rfl := Subsingleton.elim i 0; omega)⟩
          : ℕ), ((f j).toOrderHom _).2⟩,
        fun _ _ h ↦ Fin.mk_le_mk.2 ((f j).toOrderHom.monotone h)⟩
    have hwb : w ≫ b = γ.obj.obj.hom := funext fun i ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun t ↦ Fin.ext (by
        obtain rfl := Subsingleton.elim i 0
        refine Eq.trans ?_ ((congrArg (fun g : _ ⟶ (lineThrough j).obj two ↦
          ((g j).toOrderHom ⟨t, t.2.trans_eq (by rw [hlen])⟩ : ℕ)) hfx).trans
            ((lineThrough_map_apply j γ.obj.obj.hom j _).trans (dif_pos rfl)))
        rfl)))
    have hwa : IsActive w := fun i ↦ by
      obtain rfl := Subsingleton.elim i 0
      refine ⟨Fin.ext ((congrArg Fin.val (hf j).1).trans rfl), Fin.ext (Eq.trans ?_
        (congrArg Fin.val (hf j).2))⟩
      exact congrArg (fun z ↦ ((f j).toOrderHom z : ℕ))
        (Fin.ext hlen.symm : _ = Fin.last _)
    have hwv : ∀ i (t : Fin (((lineThrough j).obj γ.obj.obj.left i).len + 1)),
        ((v i).toOrderHom (((lineThrough j).map w i).toOrderHom t) : ℕ) =
          (f i).toOrderHom t := fun i t ↦ by
      by_cases h : i = j
      · subst h
        exact ((hv₁ _).trans (lineThrough_map_apply i w i t)).trans ((dif_pos rfl).trans rfl)
      · rw [hv₀ i _ h, lineThrough_map_apply, dif_neg h]
        have hl : ((lineThrough j).obj γ.obj.obj.left i).len = 1 := by simp [lineThrough_obj, h]
        have := t.2
        split_ifs with ht
        · exact ((congrArg (fun z ↦ ((f i).toOrderHom z : ℕ)) (Fin.ext ht : t = 0)).trans
            (congrArg Fin.val (hf i).1)).symm
        · exact ((congrArg (fun z ↦ ((f i).toOrderHom z : ℕ))
            (Fin.ext (by simp only [Fin.val_last]; omega) : t = Fin.last _)).trans
              (congrArg Fin.val (hf i).2)).symm
    let r : γ ⟶ β := ObjectProperty.homMk ⟨Over.homMk w hwb, hwa⟩
    refine ⟨StructuredArrow.homMk r.op ?_, trivial, fun u _ ↦ ?_⟩
    · refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
        (Over.OverMorphism.ext ?_)))
      exact funext fun i ↦ SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun t ↦ Fin.ext (hwv i t)))
    · refine StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
        (InducedWideCategory.Hom.ext (Over.OverMorphism.ext ?_))))
      refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦
        Fin.ext ?_))
      obtain rfl := Subsingleton.elim i 0
      let u' : γ.obj.obj.left ⟶ L := u.right.unop.hom.1.left
      have hu' : (lineThrough j).map u' ≫ v = f :=
        congrArg (fun g ↦ g.unop.hom.1.left) (StructuredArrow.w u)
      show ((u' 0).toOrderHom t : ℕ) = (f j).toOrderHom _
      refine Eq.trans ?_ (congrArg (fun g : _ ⟶ X.obj.obj.left ↦
        ((g j).toOrderHom ⟨t, t.2.trans_eq (by rw [hlen])⟩ : ℕ)) hu')
      exact ((hv₁ _).trans
        ((lineThrough_map_apply j u' j ⟨t, t.2.trans_eq (by rw [hlen])⟩).trans
        (dif_pos rfl))).symm
  choose w hw hw' using hu
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S ↦ w S
      naturality := fun S S' f ↦
        (Category.id_comp (w S')).trans (hw' S' (w S ≫ f) trivial).symm }
    (𝟙 _)

/-- The cellular maps into `[2]` as maps into `[2]` in the direction `j`. -/
abbrev lineOver : CellularOver two ⥤ Over ((lineThrough j).obj two) :=
  ObjectProperty.ι _ ⋙ Over.post (lineThrough j)

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (j : Fin n)

/-- The restriction to the line of a section over the maps into `[2]` in one direction. -/
def NerveSection.lineSection
    (s : NerveSection (nerveMap (Over.forget ((lineThrough j).obj two)).op) F) :
    NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) ((lineThrough j).op ⋙ F) :=
  NerveSection.toComp (q := nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) (G₀ := (lineThrough j).op)
    (s.pullback (nerveMap (lineOver j).op))

/-- The restriction of an algebra to a line is an algebra. -/
theorem NerveSection.PreservesCocartesian.lineSection
    {s : NerveSection (nerveMap (Over.forget ((lineThrough j).obj two)).op) F}
    (hs : s.PreservesCocartesian (MultiSimplex.inert n)) :
    (s.lineSection j).PreservesCocartesian (MultiSimplex.inert 1) := fun e _ he ↦
  hs (e ⋙ (lineOver j).op) (isStronglyCocartesian_forget_op _ _) (isInert_lineThrough_map j he)

/-- The bar diagram of the restriction to a line is the restricted bar construction. -/
theorem barDiagram_lineSection {C : EnMonoidalQuasicategory.{u} n}
    (s : NerveSection (nerveMap (Over.forget ((lineThrough j).obj two)).op) C.diagram) :
    barDiagram (s.lineSection j) ≫ eqToHom (C.line_one_eq j) =
      SSet.ι₀ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (lineBar j).op) ▷ Δ[1] ≫
        barMap s (endsMap ((lineThrough j).obj two)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨x⟩ := x
  let y₁ : (nerve (Over ((lineThrough j).obj two))ᵒᵖ).obj m :=
    (nerveMap (lineOver j).op).app m ((nerveMap (barInclusion longEdge).op).app m x)
  let y₂ : (nerve (Over ((lineThrough j).obj two))ᵒᵖ).obj m :=
    (nerveMap (barCylinder (endsMap ((lineThrough j).obj two)) ⋙
      (wideSubcategoryInclusion (activeOver _)).op)).app m
        (((nerveCylinder.{u} _).app m
          ((SSet.uliftFunctor.{u, 0}.map (nerveMap (lineBar j).op) ▷ Δ[1]).app m
            (SSet.ι₀.app m (⟨x⟩ : ULift.{u} _)))).down)
  have hy : y₁ = y₂ := CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Category.comp_id _).symm))
  have hone : op ((lineThrough j).obj (one 1)) = op (one n) :=
    congrArg op ((lineThrough_obj j _).trans (by simp))
  have key : ∀ (z₁ z₂ : (nerve (Over ((lineThrough j).obj two))ᵒᵖ).obj m)
      (_ : z₁ = z₂)
      (a₁ : op z₁.right.unop.left ⟶ op ((lineThrough j).obj (one 1)))
      (a₂ : op z₂.right.unop.left ⟶ op (one n)), IsActive (a₁ ≫ eqToHom hone).unop →
      IsActive a₂.unop →
      (eqToHom (congrArg C.diagram.obj hone)).app m ((C.diagram.map a₁).app m (s.app z₁)) =
        (C.diagram.map a₂).app m (s.app z₂) := by
    rintro z₁ _ rfl a₁ a₂ h₁ h₂
    rw [← eqToHom_map C.diagram hone]
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (C.diagram.map_comp a₁ _).symm m) _).trans ?_
    rw [show a₁ ≫ eqToHom hone = a₂ from
      Quiver.Hom.unop_inj ((eq_endsMap h₁).trans (eq_endsMap h₂).symm)]
  have h₀ : ∀ k : MultiSimplex n, IsActive (endsMap k) := fun k i ↦ ⟨rfl, rfl⟩
  refine key y₁ y₂ hy ((lineThrough j).map (endsMap x.right.unop.obj.obj.left)).op _ ?_ (h₀ _)
  show IsActive ((eqToHom hone).unop ≫ (lineThrough j).map _)
  intro i
  have h := isActive_lineThrough_map j (f := endsMap x.right.unop.obj.obj.left)
    (fun _ ↦ ⟨rfl, rfl⟩) i
  rw [eqToHom_unop]
  exact ⟨(congrArg
      (fun z ↦ ((lineThrough j).map (endsMap x.right.unop.obj.obj.left) i).toOrderHom z)
    (Fin.ext (eqToHom_apply_val (congrArg unop hone.symm) i 0))).trans h.1, (congrArg (fun z ↦
      ((lineThrough j).map (endsMap x.right.unop.obj.obj.left) i).toOrderHom z)
    (Fin.ext ((eqToHom_apply_val (congrArg unop hone.symm) i (Fin.last _)).trans
      (by simp [lineThrough_obj])))).trans
      h.2⟩

end Canon
