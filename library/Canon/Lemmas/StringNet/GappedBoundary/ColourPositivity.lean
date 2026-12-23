/-
The vacuum coefficient of colour operators and their common fixed vector.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Colour
import Canon.Lemmas.StringNet.GappedBoundary.Positivity
import Canon.Lemmas.TensorCat.GappedBoundary.LoopOperator
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Positivity of the colour operators

* `StringNet.SurfaceLattice.vacuumFun_colourOperator_nonneg`,
  `StringNet.SurfaceLattice.vacuumFun_colourOperator_pos`: the vacuum coefficient of the loops of
  a colouring by simple objects, inserted at all vertices.
* `StringNet.SurfaceLattice.exists_ne_zero_colour_fixed`: the common fixed vector of the
  plaquette projectors of the colour operators.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat GappedBoundary
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

/-- A dimension that is a positive real multiple of the identity is a positive scalar. -/
theorem scalarDim_pos_of_dim_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]
    (hdim : ∀ X : C, Simple X →
      ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
    (x : SimpleClass C) : 0 < scalarDim ℂ x.out := by
  obtain ⟨r, hr, h⟩ := hdim x.out inferInstance
  rw [scalarDim, h, endScalar_smul_id ℂ
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C)))]
  exact_mod_cast hr

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [ActionLinear ℂ C M] [IsLocallyFinite ℂ M] [IsSemisimple M]
  {V W E : Type*} (L : SurfaceLattice V W E) (m₀ : SimpleClass M)

section Vertex

omit [IsSpherical C] [IsSemisimple M] [IsLocallyFinite ℂ M] [ActionLinear ℂ C M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [Category.{v₂} M] in
/-- The loops inserted at a bulk vertex, on the unitor. -/
theorem bulkInsert_unitor (split : Bool) {lA rA lB rB lC rC : C} (h1 : lA = lB) (h2 : rB = lC)
    (h3 : rC = rA) (h3' : rA = rC) :
    bulkInsert ℂ split h1 h2 h3 (SimpleClass.unit ℂ C).out (SimpleClass.unit ℂ C).out
        (SimpleClass.unit ℂ C).out (unitorSpin split unitOutIso unitOutIso unitOutIso) =
      colouredUnitor (k := ℂ) split h1 h2 h3' unitOutIso unitOutIso unitOutIso := by
  cases split <;> rfl

omit [IsSpherical C] [IsSemisimple M] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [IsLocallyFinite ℂ M] in
/-- The loops inserted at a boundary vertex, on the unitor. -/
theorem boundaryInsert_unitor (split : Bool) {l r A B : C} (h1 : l = bif split then B else A)
    (h2 : r = bif split then A else B) (h1' : l = if split then B else A)
    (h2' : r = if split then A else B) (y : M) :
    boundaryInsert ℂ split h1 h2 (SimpleClass.unit ℂ C).out y y
        (unitorBoundarySpin y split (unitOutIso (k := ℂ))) =
      colouredBoundaryUnitor (k := ℂ) split y h1' h2' (unitOutIso (k := ℂ)) := by
  cases split <;> rfl

variable (c : L.Plaquette → SimpleClass C)

omit [IsSpherical C] [IsSemisimple M] in
/-- The loops of a colouring at a bulk vertex of unitors. -/
theorem colourFamily_bulk_unitor (v : V) :
    (L.colourFamily ℂ C M fun p => (c p).out).bulk v (SimpleClass.unit ℂ C) (SimpleClass.unit ℂ C)
        (SimpleClass.unit ℂ C) (unitorSpin (L.split v) unitOutIso unitOutIso unitOutIso) =
      L.colouredVacuumSpin (k := ℂ) c v := by
  exact bulkInsert_unitor _ _ _ _ _

omit [IsSpherical C] [IsSemisimple M] in
/-- The loops of a colouring at a boundary vertex of unitors. -/
theorem colourFamily_bdry_unitor (w : W) :
    (L.colourFamily ℂ C M fun p => (c p).out).bdry w (SimpleClass.unit ℂ C) m₀ m₀
        (unitorBoundarySpin m₀.out (L.boundarySplit w) (unitOutIso (k := ℂ))) =
      L.colouredVacuumBoundarySpin m₀ c w := by
  exact boundaryInsert_unitor _ _ _ _ _ _

variable [Fintype V] [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

omit [IsSpherical C] in
/-- Only the vacuum labelling contributes to the coefficient of a colour operator. -/
theorem vacuumFun_colourOperator {act : V → Prop} {actB : W → Prop} :
    vacuumFun ℂ C L m₀ (L.colourOperator ℂ C M (fun p => (c p).out) act actB
        (vacuum ℂ C L m₀)) =
      vacuumFun ℂ C L m₀ (resolved act actB
        ((L.colourFamily ℂ C M fun p => (c p).out).at (vacuumLabels ℂ C m₀)) (fun _ => 𝟙 _)
          (fun _ => 𝟙 _) (vacuum ℂ C L m₀)) := by
  simp only [colourOperator, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun l _ hl =>
    vacuumFun_resolved_eq_zero L m₀ _ _ _ hl

/-- **The vacuum coefficient of a colour operator is nonnegative.** -/
theorem vacuumFun_colourOperator_nonneg (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out) :
    0 ≤ vacuumFun ℂ C L m₀ (L.colourOperator ℂ C M (fun p => (c p).out) (fun _ => True)
      (fun _ => True) (vacuum ℂ C L m₀)) := by
  rw [vacuumFun_colourOperator]
  exact vacuumFun_resolved_nonneg L m₀ c (fun _ => trivial) (fun _ => trivial) _ _ _ _ _ _
    (L.colourFamily_bulk_unitor c) (L.colourFamily_bdry_unitor m₀ c) hd

/-- **The vacuum coefficient of the trivial colour operator is positive.** -/
theorem vacuumFun_colourOperator_pos (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out)
    (hc : ∀ p, c p = SimpleClass.unit ℂ C) :
    0 < vacuumFun ℂ C L m₀ (L.colourOperator ℂ C M (fun p => (c p).out) (fun _ => True)
      (fun _ => True) (vacuum ℂ C L m₀)) := by
  rw [vacuumFun_colourOperator]
  exact vacuumFun_resolved_pos L m₀ c (fun _ => trivial) (fun _ => trivial) _ _ _ _ _ _
    (L.colourFamily_bulk_unitor c) (L.colourFamily_bdry_unitor m₀ c) hd hc

end Vertex

variable [Fintype V] [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] [Fintype L.Plaquette]

include m₀ in
/-- **A common fixed vector of the plaquette projectors** of the colour operators at all
vertices, given their laws. -/
theorem exists_ne_zero_colour_fixed
    (hmul : ∀ s t : L.Plaquette → C,
      L.colourOperator ℂ C M s (fun _ => True) (fun _ => True) *
          L.colourOperator ℂ C M t (fun _ => True) (fun _ => True) =
        L.colourOperator ℂ C M (fun p => s p ⊗ t p) (fun _ => True) (fun _ => True))
    (hiso : ∀ s t : L.Plaquette → C, (∀ p, Nonempty (s p ≅ t p)) →
      L.colourOperator ℂ C M s (fun _ => True) (fun _ => True) =
        L.colourOperator ℂ C M t (fun _ => True) (fun _ => True))
    (hadd : ∀ (p : L.Plaquette) (X : C),
      L.colourOperator ℂ C M (fun q => open Classical in if q = p then X else 𝟙_ C)
          (fun _ => True) (fun _ => True) =
        ∑ᶠ b : SimpleClass C, Module.finrank ℂ (b.out ⟶ X) •
          L.colourOperator ℂ C M (fun q => open Classical in if q = p then b.out else 𝟙_ C)
            (fun _ => True) (fun _ => True))
    (hd : ∀ x : SimpleClass C, 0 < scalarDim ℂ x.out) :
    ∃ y : L.Space ℂ C M, y ≠ 0 ∧ ∀ p, plaquetteProjector ℂ
      (fun s => L.colourOperator ℂ C M s (fun _ => True) (fun _ => True)) p y = y := by
  refine exists_ne_zero_plaquetteProjector_fixed
    (J := fun s => L.colourOperator ℂ C M s (fun _ => True) (fun _ => True)) hmul hiso hadd
    (fun a => (hd a).le) (vacuumFun ℂ C L m₀) (vacuum ℂ C L m₀) (fun f hf => ?_) ?_
  · have h : ∀ p, ∃ x : SimpleClass C, Nonempty (f p ≅ x.out) := fun p => by
      exact SimpleClass.exists_nonempty_iso_out (f p) (hf p)
    choose x hx using h
    rw [hiso f (fun p => (x p).out) hx]
    exact L.vacuumFun_colourOperator_nonneg m₀ x hd
  · rw [hiso (fun _ => 𝟙_ C) (fun _ => (SimpleClass.unit ℂ C).out)
      (fun _ => ⟨(unitOutIso (k := ℂ)).symm⟩)]
    exact L.vacuumFun_colourOperator_pos m₀ (fun _ => SimpleClass.unit ℂ C) hd fun _ => rfl

end StringNet.SurfaceLattice
