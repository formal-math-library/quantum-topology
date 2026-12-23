import Canon.Lemmas.PrTensor.Proofs.NormalGrids.PointClass
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CellData

/-!
# Cells of braided tensor categories between given points

A class of points in a diagram of categories of strings of grids gives a subdiagram. Cells of
braided tensor categories in the diagram whose points are in the class are cells in the
subdiagram.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridPointClass.HasCells`: the points of the cells are in the
  class.
* `BraidedDualizability.BrTensModel.GridPointClass.cellData`: the cells in the subdiagram.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.GridPointClass

open PrTensor GridDiagram Universe

section Fixes

variable {G : GridDiagram.{w}} {N : GridPointClass G}

/-- The identity between equal strings of the subdiagram is that in the diagram. -/
theorem eqToHom_eq {X : GridIndex} {x y : N.Str X} (h : x = y) :
    eqToHom h = eqToHom (X := x.1) (Y := y.1) (congrArg Subtype.val h) := by
  subst h
  rfl

/-- A morphism of the subdiagram restricts to an identity when it does so in the diagram. -/
theorem exists_eq_eqToHom_iff {X Y : GridIndex} (f : X ⟶ Y) {x y : N.Str X} (v : x ⟶ y) :
    (∃ h : (N.restrict f).obj x = (N.restrict f).obj y, (N.restrict f).map v = eqToHom h) ↔
      ∃ h : (G.map f).toFunctor.obj x.1 = (G.map f).toFunctor.obj y.1,
        (G.map f).toFunctor.map (X := x.1) (Y := y.1) v = eqToHom h :=
  ⟨fun ⟨h, e⟩ ↦ ⟨congrArg Subtype.val h, e.trans (eqToHom_eq h)⟩,
    fun ⟨h, e⟩ ↦ ⟨Subtype.ext h, e.trans (eqToHom_eq (N := N) (x := (N.restrict f).obj x)
      (y := (N.restrict f).obj y) (Subtype.ext h)).symm⟩⟩

/-- A morphism of the subdiagram fixes the ends of the first direction when it does so in the
diagram. -/
theorem fixesP_iff {m q l : ℕ} {x y : N.diagram.cat m 1 q l} (v : x ⟶ y) :
    FixesP v ↔ FixesP (G := G) (x := x.1) (y := y.1) v :=
  forall_congr' fun _ ↦ exists_eq_eqToHom_iff _ v

/-- A morphism of the subdiagram fixes the ends of the second direction when it does so in the
diagram. -/
theorem fixesQ_iff {m p l : ℕ} {x y : N.diagram.cat m p 1 l} (v : x ⟶ y) :
    FixesQ v ↔ FixesQ (G := G) (x := x.1) (y := y.1) v :=
  forall_congr' fun _ ↦ exists_eq_eqToHom_iff _ v

/-- A morphism of the subdiagram fixes the ends of strings when it does so in the diagram. -/
theorem fixesS_iff {m p q : ℕ} {x y : N.diagram.cat m p q 1} (v : x ⟶ y) :
    FixesS v ↔ FixesS (G := G) (x := x.1) (y := y.1) v :=
  forall_congr' fun _ ↦ exists_eq_eqToHom_iff _ v

/-- A morphism of the subdiagram fixes all ends when it does so in the diagram. -/
theorem fixesEnds_iff {m : ℕ} {x y : N.diagram.cat m 1 1 1} (v : x ⟶ y) :
    FixesEnds v ↔ FixesEnds (G := G) (x := x.1) (y := y.1) v :=
  and_congr (fixesP_iff v) (and_congr (fixesQ_iff v) (fixesS_iff v))

end Fixes

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

/-- The points of the cells of `d` are in the class `N`. -/
structure HasCells (d : CellData4 S G) (N : GridPointClass G) : Prop where
  obj (X : S.Obj) : N.mem (d.labels.obj X)
  one {X Y : S.Obj} (C : S.One X Y) : N.mem (d.labels.one C)
  two {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) : N.mem (d.labels.two M)
  oneComp {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) : N.mem (d.composites.oneComp c)
  twoHComp {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N' : S.Two C₂ D₂} {Q : S.Two CC DD}
    (c : CenteredBimod.HComposite M.1 N'.1 cC cD Q.1) : N.mem (d.composites.twoHComp c)
  twoComp {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N' : S.Two D E} {Q : S.Two C E}
    (c : CenteredBimod.Composite M.1 N'.1 Q.1) : N.mem (d.composites.twoComp c)
  objProd {X X' XX : S.Obj} (T : BrTensCat.Product X.1 X'.1 XX.1) :
    N.mem (d.products.objProd T)
  oneProd {X Y X' Y' XX YY : S.Obj} {C : S.One X Y} {C' : S.One X' Y'} {CC : S.One XX YY}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
    (PC : CentralAlg.Product C.1 C'.1 PX PY CC.1) : N.mem (d.products.oneProd PC)
  exists_flip {X Y XX : S.Obj} {P : BrTensCat.Product X.1 Y.1 XX.1}
    {P' : BrTensCat.Product Y.1 X.1 XX.1}
    (h : BrTensPresentation.IsFlip P.functor P'.functor) :
    ∃ x : G.cat 2 1 0 0, N.mem x ∧
      (G.restrG fstMap 1 0 0).obj x = d.labels.one ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩ ∧
        (G.restrG sndMap 1 0 0).obj x =
          d.labels.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩ ∧
        (G.restrG mulMap 1 0 0).obj x =
          d.labels.one ⟨CentralAlg.regular XX.1, S.one_regular XX.2⟩ ∧
        (G.restrP 2 (SimplexCategory.δ 1) 0 0).obj x =
          (G.restrG swapMap 0 0 0).obj (d.products.objProd P) ∧
        (G.restrP 2 (SimplexCategory.δ 0) 0 0).obj x = d.products.objProd P'
  twoProd {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'}
    {CC DD : S.One XX YY} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
    {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M : S.Two C D} {M' : S.Two C' D'}
    {Q : S.Two CC DD} (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    N.mem (d.products.twoProd E)

variable {d : CellData4 S G} {N : GridPointClass G}

/-- The cells in the subdiagram of the strings between the points of the class. -/
def labels (h : HasCells d N) : CellLabels4 S N.diagram where
  obj X := ⟨d.labels.obj X, between_of_mem (h.obj X)⟩
  one C := ⟨d.labels.one C, between_of_mem (h.one C)⟩
  one_faces C := by
    obtain ⟨h₁, h₀⟩ := d.labels.one_faces C
    exact ⟨Subtype.ext h₁, Subtype.ext h₀⟩
  two M := ⟨d.labels.two M, between_of_mem (h.two M)⟩
  two_faces M := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := d.labels.two_faces M
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩
  three {_ _ _ _ M M'} F := ⟨d.labels.three F, between_of_ends
    (by rw [(d.labels.three_faces F).1]; exact between_of_mem (h.two M))
    (by rw [(d.labels.three_faces F).2.1]; exact between_of_mem (h.two M'))⟩
  three_faces F := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := d.labels.three_faces F
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
      Subtype.ext h₆⟩
  four η := d.labels.four η
  four_id F := d.labels.four_id F
  four_comp η θ := d.labels.four_comp η θ
  four_fixesEnds η := (fixesEnds_iff _).2 (d.labels.four_fixesEnds η)

/-- The cells in the subdiagram reach all its cells. -/
theorem isExhaustive (h : HasCells d N) (hN : N.IsNormalForm) : (labels h).IsExhaustive where
  exists_obj x := by
    obtain ⟨X, f, hf, h₁, h₀⟩ := d.exhaustive.exists_obj x.1
    exact ⟨X, ⟨f, between_of_ends (by rw [h₁]; exact x.2)
      (by rw [h₀]; exact between_of_mem (h.obj X))⟩, (isInvertibleString_iff hN _).2 hf,
      Subtype.ext h₁, Subtype.ext h₀⟩
  exists_one x hl hr := by
    obtain ⟨C, f, hf, h₁, h₀, e₁, e₀⟩ := d.exhaustive.exists_one x.1 (congrArg Subtype.val hl)
      (congrArg Subtype.val hr)
    exact ⟨C, ⟨f, between_of_ends (by rw [h₁]; exact x.2)
      (by rw [h₀]; exact between_of_mem (h.one C))⟩, (isInvertibleString_iff hN _).2 hf,
      Subtype.ext h₁, Subtype.ext h₀, Subtype.ext e₁, Subtype.ext e₀⟩
  exists_two x hs ht hl hr := by
    obtain ⟨M, f, hf, h₁, h₀, e₁, e₂, e₃, e₄⟩ := d.exhaustive.exists_two x.1
      (congrArg Subtype.val hs) (congrArg Subtype.val ht) (congrArg Subtype.val hl)
      (congrArg Subtype.val hr)
    exact ⟨M, ⟨f, between_of_ends (by rw [h₁]; exact x.2)
      (by rw [h₀]; exact between_of_mem (h.two M))⟩, (isInvertibleString_iff hN _).2 hf,
      Subtype.ext h₁, Subtype.ext h₀, Subtype.ext e₁, Subtype.ext e₂, Subtype.ext e₃,
      Subtype.ext e₄⟩
  exists_three x h₁ h₀ hs ht hl hr := by
    obtain ⟨F, e, he⟩ := d.exhaustive.exists_three x.1 (congrArg Subtype.val h₁)
      (congrArg Subtype.val h₀) (congrArg Subtype.val hs) (congrArg Subtype.val ht)
      (congrArg Subtype.val hl) (congrArg Subtype.val hr)
    exact ⟨F, isoMk e, (fixesEnds_iff _).2 he⟩
  four_bijective F F' :=
    (Equiv.subtypeEquivRight fun v ↦ (fixesEnds_iff (N := N) (x := (labels h).three F)
      (y := (labels h).three F') v).symm).bijective.comp (d.exhaustive.four_bijective F F')

/-- The composites of the cells in the subdiagram. -/
def composites (h : HasCells d N) : (labels h).Composites where
  oneComp c := ⟨d.composites.oneComp c, between_of_mem (h.oneComp c)⟩
  oneComp_faces c := by
    obtain ⟨h₁, h₂, h₃⟩ := d.composites.oneComp_faces c
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
  twoHComp c := ⟨d.composites.twoHComp c, between_of_mem (h.twoHComp c)⟩
  twoHComp_faces c := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := d.composites.twoHComp_faces c
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅⟩
  exists_threeHComp {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c c' _ _ _ _ _} h₁ h₂ h₃ hΦ := by
    obtain ⟨x, hx, hv⟩ := d.composites.exists_threeHComp h₁ h₂ h₃ hΦ
    refine ⟨fun j ↦ ⟨x j, between_of_ends
      (by rw [(hx j).2.2.2.1]; exact between_of_mem (h.twoHComp c))
      (by rw [(hx j).2.2.2.2.1]; exact between_of_mem (h.twoHComp c'))⟩, fun j ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := hx j
      exact ⟨Subtype.ext e₁, Subtype.ext e₂, Subtype.ext e₃, Subtype.ext e₄, Subtype.ext e₅,
        Subtype.ext e₆, Subtype.ext e₇⟩
    · obtain ⟨v, hQ, hS, e⟩ := hv s
      exact ⟨v, (fixesQ_iff _).2 hQ, (fixesS_iff _).2 hS, e⟩
  twoComp c := ⟨d.composites.twoComp c, between_of_mem (h.twoComp c)⟩
  twoComp_faces c := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := d.composites.twoComp_faces c
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅⟩
  exists_threeComp {_ _ _ _ _ _ _ _ _ _ _ c c' _ _ _ _ _} h₁ h₂ h₃ hΦ := by
    obtain ⟨x, hx, hv⟩ := d.composites.exists_threeComp h₁ h₂ h₃ hΦ
    refine ⟨fun j ↦ ⟨x j, between_of_ends
      (by rw [(hx j).2.2.2.1]; exact between_of_mem (h.twoComp c))
      (by rw [(hx j).2.2.2.2.1]; exact between_of_mem (h.twoComp c'))⟩, fun j ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := hx j
      exact ⟨Subtype.ext e₁, Subtype.ext e₂, Subtype.ext e₃, Subtype.ext e₄, Subtype.ext e₅,
        Subtype.ext e₆, Subtype.ext e₇⟩
    · obtain ⟨v, hP, hS, e⟩ := hv s
      exact ⟨v, (fixesP_iff _).2 hP, (fixesS_iff _).2 hS, e⟩
  threeCompose F F' := ⟨d.composites.threeCompose F F', between_of_triangle
    (by rw [(d.composites.threeCompose_faces F F').1]; exact ((labels h).three F).2)
    (by rw [(d.composites.threeCompose_faces F F').2.1]; exact ((labels h).three F').2)⟩
  threeCompose_faces F F' := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := d.composites.threeCompose_faces F F'
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
      Subtype.ext h₆, Subtype.ext h₇⟩
  exists_whisker η θ := by
    obtain ⟨v, hP, hQ, e⟩ := d.composites.exists_whisker η θ
    exact ⟨v, (fixesP_iff _).2 hP, (fixesQ_iff _).2 hQ, e⟩

/-- The products of the cells in the subdiagram. -/
def products (h : HasCells d N) (hN : N.IsNormalForm) : (labels h).Products where
  exists_unit x := by
    obtain ⟨f, hf, h₁, h₀⟩ := d.products.exists_unit x.1
    exact ⟨⟨f, between_of_ends (by rw [h₁]; exact x.2.map _)
      (by rw [h₀]; exact between_of_mem (h.obj _))⟩, (isInvertibleString_iff hN _).2 hf,
      Subtype.ext h₁, Subtype.ext h₀⟩
  objProd T := ⟨d.products.objProd T, between_of_mem (h.objProd T)⟩
  objProd_faces T := by
    obtain ⟨h₁, h₂, h₃⟩ := d.products.objProd_faces T
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
  oneProd PC := ⟨d.products.oneProd PC, between_of_mem (h.oneProd PC)⟩
  oneProd_faces PC := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := d.products.oneProd_faces PC
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅⟩
  exists_flip hP := by
    obtain ⟨x, hx, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_flip hP
    exact ⟨⟨x, between_of_mem hx⟩, Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃,
      Subtype.ext h₄, Subtype.ext h₅⟩
  twoProd E := ⟨d.products.twoProd E, between_of_mem (h.twoProd E)⟩
  twoProd_faces E := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := d.products.twoProd_faces E
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
      Subtype.ext h₆, Subtype.ext h₇⟩
  threeProd {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E E' _ _ _} e he :=
    ⟨d.products.threeProd e he, between_of_ends
      (by rw [(d.products.threeProd_faces e he).2.2.2.1]; exact between_of_mem (h.twoProd E))
      (by rw [(d.products.threeProd_faces e he).2.2.2.2.1]; exact between_of_mem (h.twoProd E'))⟩
  threeProd_faces e he := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := d.products.threeProd_faces e he
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
      Subtype.ext h₆, Subtype.ext h₇, Subtype.ext h₈, Subtype.ext h₉⟩
  exists_fourProd e e₁ η η' ζ hζ :=
    (d.products.exists_fourProd e e₁ η η' ζ hζ).imp fun _ hv ↦ ⟨(fixesEnds_iff _).2 hv.1, hv.2⟩

/-- The cells in the subdiagram, with all their properties. -/
def cellData (h : HasCells d N) (hN : N.IsNormalForm) : CellData4 S N.diagram where
  labels := labels h
  exhaustive := isExhaustive h hN
  composites := composites h
  products := products h hN

end BraidedDualizability.BrTensModel.GridPointClass

end
