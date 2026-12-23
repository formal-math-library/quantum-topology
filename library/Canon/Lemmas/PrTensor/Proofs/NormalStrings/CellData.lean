import Canon.Lemmas.PrTensor.Proofs.NormalStrings.Diagram
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCellData

/-!
# Cells of tensor categories in normal strings

Cells of tensor categories whose points are in a class of points are cells in the diagram of the
strings between these points.  The points of the cells of presentable tensor categories are
constant, so these are cells in the diagram of normal strings.

## Main definitions

* `BraidedDualizability.TensModel.CellData.between`: cell data in the subdiagram.
* `BraidedDualizability.TensModel.normalStringCellData`: the cells in normal strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open ComparisonTheorems.TCPresentation (PointClass StringClass)
open ComparisonTheorems.TCPresentation.PointClass

namespace BraidedDualizability.TensModel

open LevelCondition BrTensModel.Universe BrTensModel.Universe.TensorMoritaDiagram PrTensor

variable {k : Type u} [Field k] {P : TensorMoritaDiagram.{u + 1}} {N : PointClass P}

/-- The points of the cells of tensor categories are in a class of points. -/
structure CellData.HasPoints (d : CellData k P) (N : PointClass P) : Prop where
  /-- The objects of tensor categories are in the class. -/
  obj (C) : N.mem (d.obj C)
  /-- The edges of bimodule categories are in the class. -/
  bimodule {C D} (M : BimodCatB C D) : N.mem (d.bimodule M)
  /-- The triangles of composites are in the class. -/
  bimoduleComp {C D E} {M : BimodCatB C D} {M' : BimodCatB D E} {R : BimodCatB C E}
    (c : BimodCatB.Composite M M' R) : N.mem (d.bimoduleComp c)
  /-- The pairs of products of tensor categories are in the class. -/
  objProd {C C' Q} (T : TensCat.Product C C' Q) : N.mem (d.objProd T)
  /-- The pairs of products of bimodule categories are in the class. -/
  bimoduleProd {C C' Q D D' Q'} {TC : TensCat.Product C C' Q} {TD : TensCat.Product D D' Q'}
    {M : BimodCatB C D} {M' : BimodCatB C' D'} {R : BimodCatB Q Q'}
    (X : BimodCatB.ExternalProduct M M' TC TD R) : N.mem (d.bimoduleProd X)

variable {d : CellData k P}

/-- Cells of tensor categories whose points are in a class of points are cells in the diagram of the
strings between them. -/
def CellData.between (h : d.HasPoints N) (hN : N.strings.IsNormalForm) :
    CellData k N.strings.diagram :=
  have hF {C D : TensCat k} {M M' : BimodCatB C D} (F : M ⟶ M') :
      N.strings.mem ((d.functor M M').obj F) :=
    mem_strings_of_ends (by rw [d.functor_source]; exact mem_strings_of_mem (h.bimodule M))
      (by rw [d.functor_target]; exact mem_strings_of_mem (h.bimodule M'))
  { obj C := ⟨d.obj C, mem_strings_of_mem (h.obj C)⟩
    bimodule M := ⟨d.bimodule M, mem_strings_of_mem (h.bimodule M)⟩
    bimodule_source M := Subtype.ext (d.bimodule_source M)
    bimodule_target M := Subtype.ext (d.bimodule_target M)
    functor M M' :=
      { obj F := ⟨(d.functor M M').obj F, hF F⟩
        map η := (d.functor M M').map η
        map_id F := (d.functor M M').map_id F
        map_comp η θ := (d.functor M M').map_comp η θ }
    functor_source F := Subtype.ext (d.functor_source F)
    functor_target F := Subtype.ext (d.functor_target F)
    functor_left F := Subtype.ext (d.functor_left F)
    functor_right F := Subtype.ext (d.functor_right F)
    functor_fixesEnds η := d.functor_fixesEnds η
    exists_obj x := by
      obtain ⟨C, f, h₁, h₀⟩ := d.exists_obj x.1
      exact ⟨C, ⟨f, mem_strings_of_ends (by rw [h₁]; exact x.2)
        (by rw [h₀]; exact mem_strings_of_mem (h.obj C))⟩, Subtype.ext h₁, Subtype.ext h₀⟩
    exists_bimodule x hx₁ hx₀ := by
      obtain ⟨M, f, hf, h₁, h₀, hl, hr⟩ :=
        d.exists_bimodule x.1 (congrArg Subtype.val hx₁) (congrArg Subtype.val hx₀)
      exact ⟨M, ⟨f, mem_strings_of_ends (by rw [h₁]; exact x.2)
        (by rw [h₀]; exact mem_strings_of_mem (h.bimodule M))⟩,
        (StringClass.isInvertibleString_iff hN _).2 hf, Subtype.ext h₁, Subtype.ext h₀,
        Subtype.ext hl, Subtype.ext hr⟩
    exists_functor x h₁ h₀ hl hr := by
      obtain ⟨F, e, he⟩ := d.exists_functor x.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₀)
        (congrArg Subtype.val hl) (congrArg Subtype.val hr)
      exact ⟨F, StringClass.isoMk e, he⟩
    map_bijective F G := d.map_bijective F G
    comp F G := ⟨d.comp F G, mem_strings_of_triangle (by rw [(d.comp_faces F G).1]; exact hF F)
      (by rw [(d.comp_faces F G).2.1]; exact hF G)⟩
    comp_faces F G := by
      obtain ⟨h₂, h₀, h₁, hl, hr⟩ := d.comp_faces F G
      exact ⟨Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁, Subtype.ext hl, Subtype.ext hr⟩
    exists_whisker η θ := d.exists_whisker η θ
    bimoduleComp c := ⟨d.bimoduleComp c, mem_strings_of_mem (h.bimoduleComp c)⟩
    bimoduleComp_faces c := by
      obtain ⟨h₂, h₀, h₁⟩ := d.bimoduleComp_faces c
      exact ⟨Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩
    horizontal e he := ⟨d.horizontal e he, mem_strings_of_ends
      (by rw [(d.horizontal_faces e he).1]; exact mem_strings_of_mem (h.bimoduleComp _))
      (by rw [(d.horizontal_faces e he).2.1]; exact mem_strings_of_mem (h.bimoduleComp _))⟩
    horizontal_faces e he := by
      obtain ⟨h₁, h₀, e₂, e₀, e₁⟩ := d.horizontal_faces e he
      exact ⟨Subtype.ext h₁, Subtype.ext h₀, Subtype.ext e₂, Subtype.ext e₀, Subtype.ext e₁⟩
    exists_horizontal_hom e he e₁ he₁ η θ ζ h := d.exists_horizontal_hom e he e₁ he₁ η θ ζ h
    exists_unit x := by
      obtain ⟨f, h₁, h₀⟩ := d.exists_unit x.1
      exact ⟨⟨f, mem_strings_of_ends (by rw [h₁]; exact N.strings.map_mem _ x.2)
        (by rw [h₀]; exact mem_strings_of_mem (h.obj _))⟩, Subtype.ext h₁, Subtype.ext h₀⟩
    objProd T := ⟨d.objProd T, mem_strings_of_mem (h.objProd T)⟩
    objProd_faces T := by
      obtain ⟨h₁, h₂, h₃⟩ := d.objProd_faces T
      exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
    objProd_swap T := Subtype.ext (d.objProd_swap T)
    bimoduleProd X := ⟨d.bimoduleProd X, mem_strings_of_mem (h.bimoduleProd X)⟩
    bimoduleProd_faces X := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := d.bimoduleProd_faces X
      exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅⟩
    functorProd e he := ⟨d.functorProd e he, mem_strings_of_ends
      (by rw [(d.functorProd_faces e he).2.2.2.1]; exact mem_strings_of_mem (h.bimoduleProd _))
      (by rw [(d.functorProd_faces e he).2.2.2.2.1]; exact mem_strings_of_mem (h.bimoduleProd _))⟩
    functorProd_faces e he := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := d.functorProd_faces e he
      exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄, Subtype.ext h₅,
        Subtype.ext h₆, Subtype.ext h₇⟩
    exists_prod_hom e e' η η' ζ h := d.exists_prod_hom e e' η η' ζ h }

variable (k) in
/-- The cells of presentable tensor categories in the diagram of normal strings. -/
def normalStringCellData : CellData k (normalStrings k) :=
  (moritaCellData k).between (N := constPoints (moritaCondition k))
    ⟨fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩⟩
    isNormalForm_constPoints

end BraidedDualizability.TensModel

end
