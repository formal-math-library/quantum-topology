import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.LeftExtendedAlgebra
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.CellularColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtensionExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitPreservation

/-!
# Bar constructions of algebras on cellular maps have tensor stable colimits

For an algebra on the cellular maps into `k` let the good maps be those at whose cells the bar
construction has a tensor stable colimit. The algebra has a left extension to the good maps, an
algebra there. By induction on the lengths of the intervals between the end points the bar
construction at any `φ` is, up to final functors and transitivity of colimits, that of an algebra
along a line; so every map is good.

## Main results

* `Canon.NerveSection.hasStableBar`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ}

namespace EnMonoidalQuasicategory

/-- Bar constructions of algebras along lines have tensor stable colimits. -/
abbrev HasLineBarColimits (C : EnMonoidalQuasicategory.{u} n) : Prop :=
  ∀ (j : Fin n) (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
      CellularOver two ⥤ MultiSimplex 1).op) ((lineThrough j).op ⋙ C.diagram)),
    s.PreservesCocartesian (MultiSimplex.inert 1) →
      ∃ K z, SSet.ι₀ ≫ K = barDiagram s ≫ eqToHom (C.line_one_eq j) ∧ C.IsTensorStable K z

/-- With two directions, lines in which tensoring preserves bar colimits have tensor stable bar
colimits. -/
theorem hasLineBarColimits {C : EnMonoidalQuasicategory.{u} n} (hn : 2 ≤ n)
    (hbar : ∀ j, HasBarColimits ((lineThrough j).op ⋙ C.diagram)) : C.HasLineBarColimits :=
    fun j s hs ↦ by
  obtain ⟨i, hij⟩ : ∃ i, j ≠ i :=
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    (exists_ne j).imp fun _ h ↦ h.symm
  obtain ⟨⟨η, hη⟩, -⟩ := hbar j s hs
  let t : SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex longEdge)ᵒᵖ) ⟶
      SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex longEdge)ᵒᵖ) ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  let H : SSet.Homotopy (barDiagram s) (SSet.const η.apex) :=
    SSet.Homotopy.ofCylinder (t ▷ Δ[1] ≫ η.hom)
      (by rw [SSet.ι₀_comp_assoc, η.hom_zero, CartesianMonoidalCategory.lift_fst_assoc,
        Category.id_comp])
      (by rw [SSet.ι₁_comp_assoc, η.hom_one, CartesianMonoidalCategory.lift_snd_assoc,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  have hH : SSet.coconeSpace_o.ofHomotopy H = η := by
    refine SSet.CoconeSimplex.ext rfl ?_
    show fst _ _ ▷ Δ[1] ≫ t ▷ Δ[1] ≫ η.hom = η.hom
    rw [← comp_whiskerRight_assoc, show fst _ Δ[0] ≫ t = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [t])
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), id_whiskerRight, Category.id_comp]
  rw [← hH] at hη
  refine ⟨_, _, ?_, isTensorStable_bar_of_hasBarColimits hij (hbar j) hs H hη⟩
  rw [← Category.assoc, H.h₀]

/-- Tensor stable bar colimits of all algebras along lines give those of the algebras over all
maps into a line. -/
theorem HasLineBarColimits.hasStableLineColimits {C : EnMonoidalQuasicategory.{u} n}
    (hline : C.HasLineBarColimits) : C.HasStableLineColimits := fun j t ht z hz ↦ by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  obtain ⟨K, w, hK₀, hK⟩ :=
      hline j (t.lineSection j) (NerveSection.PreservesCocartesian.lineSection j ht)
  rw [barDiagram_lineSection] at hK₀
  exact ⟨hz, fun i x y g hg ↦ hK.1.comp_of_ι₀_eq hz hK₀ g (hK.2 i x y g hg)⟩

end EnMonoidalQuasicategory

namespace MultiSimplex

/-- Composites of active maps are active. -/
theorem isActive_comp {a b c : MultiSimplex n} {f : a ⟶ b} {g : b ⟶ c} (hf : IsActive f)
    (hg : IsActive g) : IsActive (f ≫ g) := fun i ↦
  ⟨(congrArg (g i).toOrderHom (hf i).1).trans (hg i).1,
    (congrArg (g i).toOrderHom (hf i).2).trans (hg i).2⟩

variable {k : MultiSimplex n} {P : ObjectProperty (Over k)} {φ : one n ⟶ k}

/-- Maps with given end points from a part of a class, as members of the class. -/
def underToClass {Q : ObjectProperty (Over k)}
    (h : ∀ ξ, underShape Q φ ξ → P ξ.obj) :
    (underShape Q φ).FullSubcategoryᵒᵖ ⥤ P.FullSubcategoryᵒᵖ :=
  (ObjectProperty.lift P ((underShape Q φ).ι ⋙ wideSubcategoryInclusion (activeOver k))
    fun ξ ↦ h ξ.obj ξ.property).op

theorem commaSlice_underToClass {Q : ObjectProperty (Over k)} (hQ : cellularOver k ≤ Q)
    (hP : cellularOver k ≤ P) (h : ∀ ξ, underShape Q φ ξ → P ξ.obj)
    (d : (underShape Q φ).FullSubcategoryᵒᵖ) :
    NerveSection.commaProj (barToUnder hQ) d ⋙ underToClass h =
      (𝟭 (Fin 2)).prod (commaToActiveUnder hQ d ⋙
          activeToComma hP ⟨d.unop.obj.obj, h _ d.unop.property⟩) ⋙
        NerveSection.commaSlice _ _ ⋙ Over.forget _ := by
  rw [NerveSection.commaSlice_comp_forget]
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨u, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom u : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

end MultiSimplex

variable {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
  (t₀ : NerveSection (nerveMap (cellularForget k)) C.diagram)

/-- The maps at whose cells the bar construction has a tensor stable colimit. -/
def NerveSection.goodCells : ObjectProperty (Over k) :=
  fun ξ ↦ ∀ c : Cell ξ.left, t₀.HasStableBar (MultiSimplex.cellMap c ≫ ξ.hom)

variable {t₀}

/-- At a cellular map the bar construction has a tensor stable colimit. -/
theorem NerveSection.hasStableBar_of_isCellular {φ : one n ⟶ k} (hφ : IsCellular φ) :
    t₀.HasStableBar φ := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  let U := SSet.uliftFunctor.{u, 0}
  let pt : Discrete PUnit.{1} ⥤ (BarIndex φ)ᵒᵖ := (Functor.const _).obj (op (selfIndex hφ))
  let D := U.map (nerveMap pt) ≫ t₀.cellularBar φ
  let x : C.underlying _⦋0⦌ := D.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩
  have hD : D = SSet.const x := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    app_eq_map_const D σ ⟨⟨⟩⟩ (fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _
  obtain ⟨K, hK₀, hK₁, hK⟩ := SSet.exists_cylinder_extension_final pt
    (isWeakEquivalence_nerve_selfIndex hφ) (t₀.cellularBar φ)
    (k' := SSet.const x) (z := x) (by rw [SSet.comp_const]; exact hD.symm) (SSet.comp_const _ _)
  have hpt : IsWeakEquivalence (terminal.from (nerve (Discrete PUnit.{1}))) :=
    isWeakEquivalence_terminalFrom_nerve_of_natTrans (D := Discrete PUnit.{1}) (𝟭 _) ⟨⟨⟩⟩ (𝟙 _)
      { app := fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have h : ∀ g : C.underlying ⟶ C.underlying, SSet.IsColimitCylinder (K ≫ g) (g.app _ x) :=
    fun g ↦ hK g (by rw [SSet.const_comp]; exact isColimitCylinder_const hpt _)
  exact ⟨K, x, hK₀, by simpa using h (𝟙 _), fun i y y' g _ ↦ h g⟩

/-- Cellular maps are good. -/
theorem NerveSection.cellularOver_le_goodCells : cellularOver k ≤ t₀.goodCells :=
  fun _ hξ _ ↦ NerveSection.hasStableBar_of_isCellular
    (isCellular_comp (isInert_cellMap _) hξ)

/-- The good maps are closed under cells. -/
theorem NerveSection.goodCells_cellMap (ξ : Over k) (h : t₀.goodCells ξ) (c : Cell ξ.left) :
    t₀.goodCells (Over.mk (MultiSimplex.cellMap c ≫ ξ.hom)) := fun e ↦ by
  have he : MultiSimplex.cellMap e = 𝟙 (one n) := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (by
      have : (e i : ℕ) < 1 := (e i).2
      match x with
      | 0 => show (e i : ℕ) = 0; omega
      | 1 => show (e i : ℕ) + 1 = 1; omega)))
  show t₀.HasStableBar (MultiSimplex.cellMap e ≫ MultiSimplex.cellMap c ≫ ξ.hom)
  rw [he, Category.id_comp]
  exact h c

/-- Values pushed to the unit cell along active maps agree at equal chains. -/
theorem NerveSection.map_app_eq_of_isActive {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {P : ObjectProperty (Over k)} (t : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) F)
    {m : SimplexCategoryᵒᵖ} {y y' : ComposableArrows P.FullSubcategoryᵒᵖ m.unop.len} (e : y = y')
    (a : op y.right.unop.obj.left ⟶ op (one n)) (b : op y'.right.unop.obj.left ⟶ op (one n))
    (ha : IsActive a.unop) (hb : IsActive b.unop) :
    (F.map a).app m (t.app y) = (F.map b).app m (t.app y') := by
  subst e
  rw [show a = b from Quiver.Hom.unop_inj ((eq_endsMap ha).trans (eq_endsMap hb).symm)]

/-- The cylinder of a section on the maps with given ends over the cellular maps actively under one
of them is that of the slice. -/
theorem NerveSection.cylinder_underToClass {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {P Q : ObjectProperty (Over k)} (hP : cellularOver k ≤ P) (hQ : cellularOver k ≤ Q)
    {φ : one n ⟶ k} (h : ∀ ξ, underShape Q φ ξ → P ξ.obj)
    (t : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) F)
    (d : (underShape Q φ).FullSubcategoryᵒᵖ) :
    nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj (barToUnder hQ) d)) ≫
        NerveSection.pushforwardNerve (G := (underShape Q φ).ι.op ⋙ activeProjection k)
          (t.pullback (nerveMap (underToClass h)))
          (Functor.whiskerLeft (underShape Q φ).ι.op (endsTransform k)) =
      t.sliceCylinder (d := op ⟨d.unop.obj.obj, h _ d.unop.property⟩) (c := op (one n))
        (endsMap d.unop.obj.obj.left).op
        (commaToActiveUnder hQ d ⋙ activeToComma hP ⟨d.unop.obj.obj, h _ d.unop.property⟩) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
  let x : ComposableArrows (Fin 2 × CostructuredArrow (barToUnder hQ) d) m.unop.len :=
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
  let Φ := commaToActiveUnder hQ d ⋙ activeToComma hP ⟨d.unop.obj.obj, h _ d.unop.property⟩
  refine t.map_app_eq_of_isActive (y := x ⋙ NerveSection.commaProj _ d ⋙ underToClass h)
    (y' := x ⋙ (𝟭 (Fin 2)).prod Φ ⋙ NerveSection.commaSlice _ _ ⋙ Over.forget _)
    (congrArg (x ⋙ ·) (commaSlice_underToClass hQ hP h d)) _ _ (fun _ ↦ ⟨rfl, rfl⟩) ?_
  show IsActive (endsMap _ ≫
    ((NerveSection.commaSlice _ _).obj (((𝟭 (Fin 2)).prod Φ).obj x.right)).hom.unop.hom.left)
  refine isActive_comp (fun _ ↦ ⟨rfl, rfl⟩) ?_
  generalize x.right = p
  obtain ⟨i, X⟩ := p
  match i with
  | 0 => exact ((commaToActiveUnder hQ d).obj X).property
  | 1 => exact fun _ ↦ ⟨rfl, rfl⟩

/-- An algebra on the cellular maps has a left extension to any class of good maps containing
them. -/
theorem NerveSection.exists_leftExtension_goodCells
    (halg : t₀.PreservesCocartesian (MultiSimplex.inert n))
    {P : ObjectProperty (Over k)} (hP : cellularOver k ≤ P) (hgood : P ≤ t₀.goodCells) :
    ∃ t : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) C.diagram,
      t.IsLeftExtended (ObjectProperty.ιOfLE hP).op ∧
      ∀ {m} (x : (nerve (CellularOver k)ᵒᵖ).obj m),
        HEq (t.app ((nerveMap (ObjectProperty.ιOfLE hP).op).app m x)) (t₀.app x) := by
  have := (ObjectProperty.fullyFaithfulιOfLE hP).op.full
  have := (ObjectProperty.fullyFaithfulιOfLE hP).op.faithful
  refine NerveSection.exists_leftExtension_of_colimits C.isQuasicategory
    (G := (P.ι ⋙ Over.forget k).op) (ObjectProperty.ιOfLE hP).op
    (fun x y h ↦ by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z ↦ z.unop.obj) h
      rfl) t₀ fun d _ ↦ ?_
  obtain ⟨K, z, hK₀, hK₁, -, hK⟩ :=
    t₀.exists_commaCylinder halg (d := op d.unop.obj) (hgood _ d.unop.property)
  let U := SSet.uliftFunctor.{u, 0}
  let Φ := commaToTotal hP d.unop
  refine ⟨z, SSet.Homotopy.ofCylinder (U.map (nerveMap Φ) ▷ Δ[1] ≫ K) ?_ ?_, fun c h ↦ ?_⟩
  · refine (SSet.ι₀_comp_assoc (U.map (nerveMap Φ)) K).trans ?_
    rw [hK₀]
    rfl
  · refine (SSet.ι₁_comp_assoc (U.map (nerveMap Φ)) K).trans ?_
    rw [hK₁]
    exact SSet.comp_const _ _
  · have := C.isQuasicategory c
    show SSet.IsColimitCylinder ((U.map (nerveMap Φ) ▷ Δ[1] ≫ K) ≫ C.diagram.map h) _
    rw [Category.assoc]
    exact (hK h.unop).precomp (U.map (nerveMap Φ)) fun H H' ↦
      SSet.coconeSpace_o.isColimitCocone_reindex_final _
        (fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l) H H'

/-- At a good map the cylinder of a left extension in the unit cell is tensor stable. -/
theorem NerveSection.isTensorStable_sliceCylinder
    (halg : t₀.PreservesCocartesian (MultiSimplex.inert n))
    {P : ObjectProperty (Over k)} {hP : cellularOver k ≤ P} (hgood : P ≤ t₀.goodCells)
    {t : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) C.diagram}
    (ht : t.IsLeftExtended (ObjectProperty.ιOfLE hP).op)
    (he : ∀ {m} (x : (nerve (CellularOver k)ᵒᵖ).obj m),
      HEq (t.app ((nerveMap (ObjectProperty.ιOfLE hP).op).app m x)) (t₀.app x))
    (ξ : P.FullSubcategory) :
    C.IsTensorStable (t.sliceCylinder (d := op ξ) (c := op (one n))
        (endsMap ξ.obj.left).op (activeToComma hP ξ))
      ((C.diagram.map (endsMap ξ.obj.left).op).app _
        (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op ξ)))) := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  let d : (Over k)ᵒᵖ := op ξ.obj
  obtain ⟨K, z, hK₀, hK₁, hcells, -⟩ := t₀.exists_commaCylinder halg (d := d) (hgood _ ξ.property)
  let U := SSet.uliftFunctor.{u, 0}
  let Kd := U.map (nerveMap (activeUnder d).ι) ▷ Δ[1] ≫ K
  have hKd : SSet.ι₁ ≫ Kd = SSet.const z := by
    rw [SSet.ι₁_comp_assoc, hK₁, SSet.comp_const]
  have hst := IsTensorStable.endsMap (isWeakEquivalence_terminalFrom_nerve_activeUnder d)
    (isWeakEquivalence_nerve_diag_activeUnder d) (k := Kd) (z := z)
    ⟨_, SSet.Homotopy.ofCylinder Kd rfl hKd, rfl⟩
    fun c ↦ by rw [Category.assoc]; exact hcells c
  have hcol : SSet.IsColimitCylinder (t.sliceCylinder (d := op ξ) (c := op (one n))
      (endsMap ξ.obj.left).op (activeToComma hP ξ)) _ :=
    ht.isColimitCylinder_slice _ _ (isWeakEquivalence_nerve_activeToComma hP ξ)
  have h₀ : SSet.ι₀ ≫ Kd ≫ C.diagram.map (endsMap d.unop.left).op =
      SSet.ι₀ ≫ t.sliceCylinder (d := op ξ) (c := op (one n))
        (endsMap ξ.obj.left).op (activeToComma hP ξ) := by
    show SSet.ι₀ ≫ (U.map (nerveMap (activeUnder d).ι) ▷ Δ[1] ≫ K) ≫ _ = _
    rw [Category.assoc]
    refine (SSet.ι₀_comp_assoc (U.map (nerveMap (activeUnder d).ι)) _).trans ?_
    rw [reassoc_of% hK₀]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    let x : ComposableArrows (CellularOver k)ᵒᵖ m.unop.len :=
      σ.down ⋙ (activeUnder d).ι ⋙ CostructuredArrow.proj _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (C.diagram.map_comp _ _).symm m)
      _).trans ?_
    refine (congrArg ((C.diagram.map _).app m) (eq_of_heq (he (m := m) x)).symm).trans ?_
    refine t.map_app_eq_of_isActive
      (y := x ⋙ (ObjectProperty.ιOfLE hP).op)
      (y' := ((nerveCylinder.{u} _).app m
          ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app m σ)).down ⋙ (𝟭 (Fin 2)).prod (activeToComma hP ξ) ⋙
        NerveSection.commaSlice _ _ ⋙ Over.forget _)
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i l f ↦
        heq_of_eq (Category.id_comp _).symm) _
      ((P.ι ⋙ Over.forget k).op.map ((activeToComma hP ξ).obj σ.down.right).hom ≫
        (endsMap ξ.obj.left).op)
      (isActive_comp (fun _ ↦ ⟨rfl, rfl⟩) σ.down.right.property)
      (isActive_comp (fun _ ↦ ⟨rfl, rfl⟩) σ.down.right.property) |>.trans ?_
    rfl
  refine ⟨hcol, fun i x y g hg ↦ ?_⟩
  exact hst.1.comp_of_ι₀_eq hcol h₀ g (hst.2 i x y g hg)

/-- For an algebra on the cellular maps every bar construction has a tensor stable colimit. -/
theorem NerveSection.hasStableBar (hline : C.HasLineBarColimits)
    (halg : t₀.PreservesCocartesian (MultiSimplex.inert n)) (φ : one n ⟶ k) :
    t₀.HasStableBar φ := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  obtain ⟨t, ht, he⟩ := NerveSection.exists_leftExtension_goodCells halg
    (NerveSection.cellularOver_le_goodCells (t₀ := t₀)) le_rfl
  let hPg := NerveSection.cellularOver_le_goodCells (t₀ := t₀)
  have htalg : t.PreservesCocartesian (MultiSimplex.inert n) :=
    ht.isAlgebra _ (NerveSection.goodCells_cellMap (t₀ := t₀)) (by
      rwa [show t.pullback (nerveMap (ObjectProperty.ιOfLE _).op) = t₀ from
        NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (he x))])
  induction hN : totalLength φ using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    by_cases hbig : ∃ j, ((φ j).toOrderHom 0 : ℕ) + 2 ≤ (φ j).toOrderHom 1
    · obtain ⟨j, hj⟩ := hbig
      obtain ⟨k₀, c, g, hc, hcol, hg, hφ, hlt₀, hlt⟩ := exists_split φ j hj
      suffices t₀.HasStableBar ((endsMap _ ≫ c) ≫ g) by rwa [hφ] at this
      let φ₁ := (endsMap ((lineThrough j).obj two) ≫ c) ≫ g
      let U := SSet.uliftFunctor.{u, 0}
      let hle := cellularOver_le_noSkipOver g
      have hin : ∀ ξ, underShape (noSkipOver g) φ₁ ξ → t₀.goodCells ξ.obj := fun ξ hξ d ↦
        ih _ (hN ▸ hlt ξ hξ.1 (hξ.2.trans hφ) d) _ rfl
      let G₁ : (underShape (noSkipOver g) φ₁).FullSubcategoryᵒᵖ ⥤ (MultiSimplex n)ᵒᵖ :=
        (underShape (noSkipOver g) φ₁).ι.op ⋙ activeProjection k
      let D : U.obj (nerve (underShape (noSkipOver g) φ₁).FullSubcategoryᵒᵖ) ⟶ C.underlying :=
        NerveSection.pushforwardNerve (G := G₁) (t.pullback (nerveMap (underToClass hin)))
          (Functor.whiskerLeft (underShape (noSkipOver g) φ₁).ι.op (endsTransform k))
      let b : (BarIndex φ₁)ᵒᵖ ⥤ (underShape (noSkipOver g) φ₁).FullSubcategoryᵒᵖ := barToUnder hle
      have hb : U.map (nerveMap b) ≫ D = t₀.cellularBar φ₁ :=
        SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
          congrArg (fun v ↦ (C.diagram.map _).app m v)
            (eq_of_heq (he (m := m) (σ.down ⋙ (barInclusion φ₁).op :
              ComposableArrows (CellularOver k)ᵒᵖ m.unop.len)))
      have hext : ∀ (G : C.underlying ⟶ C.underlying),
          (G = 𝟙 _ ∨ ∃ i x y, C.IsTwoSidedTensoring i x y G) → ∀ d,
          SSet.IsColimitCylinder (nerveCylinder _ ≫
              U.map (nerveMap (NerveSection.commaProj b d)) ≫ D ≫ G)
            ((D ≫ G).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩) := fun G hG d ↦ by
        let ξ : t₀.goodCells.FullSubcategory := ⟨d.unop.obj.obj, hin _ d.unop.property⟩
        have hst := NerveSection.isTensorStable_sliceCylinder halg le_rfl ht he ξ
        have h₁ : SSet.IsColimitCylinder
            (t.sliceCylinder (d := op ξ) (c := op (one n)) (endsMap ξ.obj.left).op
              (activeToComma hPg ξ) ≫ G)
            (G.app _ ((C.diagram.map (endsMap ξ.obj.left).op).app _
              (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op ξ))))) := by
          rcases hG with rfl | ⟨i, x, y, hxy⟩
          · simpa using hst.1
          · exact hst.2 i x y G hxy
        have h₂ := h₁.precomp (U.map (nerveMap (commaToActiveUnder hle d))) fun H H' ↦
          SSet.coconeSpace_o.isColimitCocone_reindex_final _
            (fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l) H H'
        rw [← Category.assoc] at h₂
        change SSet.IsColimitCylinder (t.sliceCylinder (d := op ξ) (c := op (one n))
          (endsMap ξ.obj.left).op (commaToActiveUnder hle d ⋙ activeToComma hPg ξ) ≫ G) _ at h₂
        convert h₂ using 1
        · exact congrArg (· ≫ G) (t.cylinder_underToClass hPg hle hin d)
        · refine congrArg (G.app (op ⦋0⦌)) ?_
          exact t.map_app_eq_of_isActive (m := op ⦋0⦌)
            (y := ComposableArrows.mk₀ d ⋙ underToClass hin) (y' := ComposableArrows.mk₀ (op ξ))
            (ComposableArrows.ext₀ rfl) (endsMap d.unop.obj.obj.left).op (endsMap ξ.obj.left).op
            (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ ⟨rfl, rfl⟩
      let ψ : CellularOver two ⥤ t₀.goodCells.FullSubcategory :=
        ObjectProperty.lift _ (lineOver j ⋙ Over.map c ⋙ Over.map g) fun ξ d ↦ by
          show t₀.HasStableBar (MultiSimplex.cellMap d ≫
            (((lineThrough j).map ξ.obj.hom ≫ c) ≫ g))
          rw [← Category.assoc]
          exact ih _ (hN ▸ hlt₀ _ (isCellular_comp (isInert_cellMap d)
            ((isCellular_lineThrough_map j ξ.property).comp hc))) _ rfl
      let s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
          CellularOver two ⥤ MultiSimplex 1).op) ((lineThrough j).op ⋙ C.diagram) :=
        NerveSection.toComp (q := nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
          CellularOver two ⥤ MultiSimplex 1).op) (G₀ := (lineThrough j).op)
          (t.pullback (nerveMap ψ.op))
      have hs : s.PreservesCocartesian (MultiSimplex.inert 1) := fun e _ he ↦
        htalg (e ⋙ ψ.op) (isStronglyCocartesian_ι_forget_op _ _ _)
          (isInert_lineThrough_map j he)
      obtain ⟨K₀, z, hK₀, hst⟩ := hline j s hs
      let L₂ := barToNoSkip hg (φ' := endsMap ((lineThrough j).obj two) ≫ c)
      let L₁ := (barPostcomp hc (endsMap ((lineThrough j).obj two))).op
      let L₀ := (lineBar j).op
      have hline : SSet.ι₀ ≫ K₀ = U.map (nerveMap L₀) ≫ U.map (nerveMap L₁) ≫
          U.map (nerveMap L₂) ≫ D := by
        rw [hK₀]
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
        let x : ComposableArrows (BarIndex longEdge)ᵒᵖ m.unop.len := σ.down
        have hone : op ((lineThrough j).obj (one 1)) = op (one n) :=
          congrArg op ((lineThrough_obj j _).trans (by simp))
        let a := ((lineThrough j).map (endsMap x.right.unop.obj.obj.left)).op
        show (eqToHom (congrArg C.diagram.obj hone)).app m
          ((C.diagram.map a).app m (t.app (x ⋙ (barInclusion longEdge).op ⋙ ψ.op))) = _
        rw [← eqToHom_map C.diagram hone]
        refine (ConcreteCategory.congr_hom
          (NatTrans.congr_app (C.diagram.map_comp a _).symm m) _).trans ?_
        refine t.map_app_eq_of_isActive
          (y' := x ⋙ (L₀ ⋙ L₁ ⋙ L₂) ⋙ underToClass hin)
          (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq rfl) _ _ ?_
          fun _ ↦ ⟨rfl, rfl⟩
        show IsActive ((eqToHom hone).unop ≫ (lineThrough j).map _)
        rw [eqToHom_unop]
        refine isActive_comp (fun i ↦ ⟨Fin.ext (eqToHom_apply_val _ i 0),
          Fin.ext ((eqToHom_apply_val _ i (Fin.last _)).trans ?_)⟩)
          (isActive_lineThrough_map j fun _ ↦ ⟨rfl, rfl⟩)
        simp [lineThrough_obj]
      have h₁K : SSet.ι₁ ≫ K₀ = SSet.const z := hst.1.ι₁_eq_const
      obtain ⟨K₁, hK₁₀, hK₁₁, hK₁⟩ := SSet.exists_cylinder_extension_final L₀
        (isWeakEquivalence_nerve_lineBar j) _ hline h₁K
      obtain ⟨K₂, hK₂₀, hK₂₁, hK₂⟩ := SSet.exists_cylinder_extension_final L₁
        (isWeakEquivalence_nerve_barPostcomp hc hcol _) _ hK₁₀ hK₁₁
      obtain ⟨K₃, hK₃₀, hK₃₁, hK₃⟩ := SSet.exists_cylinder_extension_final L₂
        (isWeakEquivalence_nerve_barToNoSkip hg) _ hK₂₀ hK₂₁
      have key : ∀ G : C.underlying ⟶ C.underlying,
          (G = 𝟙 _ ∨ ∃ i x y, C.IsTwoSidedTensoring i x y G) →
          SSet.IsColimitCylinder (K₀ ≫ G) (G.app _ z) →
          SSet.IsColimitCylinder ((U.map (nerveMap b) ▷ Δ[1] ≫ K₃) ≫ G) (G.app _ z) :=
        fun G hG hz ↦ by
          let H : SSet.Homotopy (D ≫ G) (SSet.const (G.app _ z)) :=
            SSet.Homotopy.ofCylinder (K₃ ≫ G) (by rw [← Category.assoc, hK₃₀])
              (by rw [← Category.assoc, hK₃₁, SSet.const_comp])
          let H' : SSet.Homotopy (U.map (nerveMap b) ≫ D ≫ G) (SSet.const (G.app _ z)) :=
            SSet.Homotopy.ofCylinder (U.map (nerveMap b) ▷ Δ[1] ≫ K₃ ≫ G)
              (by rw [SSet.ι₀_comp_assoc, reassoc_of% hK₃₀])
              (by rw [SSet.ι₁_comp_assoc, reassoc_of% hK₃₁, SSet.const_comp, SSet.comp_const])
          rw [Category.assoc]
          exact (SSet.isColimitCylinder_iff H').2
            ((isColimitCocone_reindex_of_leftExtended b (injective_barToUnder hle) (D ≫ G)
              (fun d x ↦ isColimitCylinder_const
                (isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (commaToActiveUnder hle d)
                  (isWeakEquivalence_terminalFrom_nerve_activeUnder _)) x)
              (hext G hG) H H' rfl).2
              ((SSet.isColimitCylinder_iff H).1 (hK₃ G (hK₂ G (hK₁ G hz)))))
      refine ⟨U.map (nerveMap b) ▷ Δ[1] ≫ K₃, z, ?_, ?_, fun i x y G hG ↦ ?_⟩
      · rw [SSet.ι₀_comp_assoc, hK₃₀, hb]
      · simpa using key (𝟙 _) (.inl rfl) (by simpa using hst.1)
      · exact key G (.inr ⟨i, x, y, hG⟩) (hst.2 i x y G hG)
    · push Not at hbig
      exact NerveSection.hasStableBar_of_isCellular fun i t ↦ by
        match t with
        | 0 => exact Nat.lt_succ_iff.1 (hbig i)

end Canon
