/-
The pentagon and triangle defects of a natural family, and the polynomiality of the defect map.
-/
import Canon.Lemmas.AlgebraicGeometry.OpenOrbits
import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.Ocneanu.HomPoly
import Canon.TensorCat.Simples

/-!
# The defect map

`TensorCat.Ocneanu.defect x` collects the pentagon defects
`a ▷ ≫ a ≫ ◁ a - a ≫ a` and the triangle defects `a X 𝟙 Y ≫ X ◁ l Y - r X ▷ Y` of a natural
family `x = (a, l, r)` at the representatives of the classes of simple objects.  The defect map
is a polynomial map, and its derivative is the linearised pentagon and triangle.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The space in which the pentagon and triangle defects take their values: families of
morphisms indexed by tuples of classes of simple objects. -/
abbrev DefectSpace (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] :
    Type (max u v) :=
  (∀ a b c d : SimpleClass C,
      (((a.out ⊗ b.out) ⊗ c.out) ⊗ d.out ⟶ a.out ⊗ (b.out ⊗ (c.out ⊗ d.out)))) ×
    (∀ a b : SimpleClass C, ((a.out ⊗ 𝟙_ C) ⊗ b.out ⟶ a.out ⊗ b.out))

/-- The pentagon and triangle defects of a natural family at the representatives of the classes
of simple objects. -/
noncomputable def defect (x : Change C) : DefectSpace C :=
  (fun a b c d =>
      x.a a.out b.out c.out ▷ d.out ≫ x.a a.out (b.out ⊗ c.out) d.out ≫
          a.out ◁ x.a b.out c.out d.out -
        x.a (a.out ⊗ b.out) c.out d.out ≫ x.a a.out b.out (c.out ⊗ d.out),
    fun a b => x.a a.out (𝟙_ C) b.out ≫ a.out ◁ x.l b.out - x.r a.out ▷ b.out)

variable (k) [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C]

/-- The defect map is polynomial. -/
theorem isPolyMap_defect : PolyMap.IsPolyMap k (defect : Change C → DefectSpace C) := by
  classical
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have ha : ∀ X Y Z : C, PolyMap.IsPolyMap k (fun v : Change C => v.a X Y Z) := fun X Y Z =>
    (Change.aHom k X Y Z).isPolyMap
  have hl : ∀ X : C, PolyMap.IsPolyMap k (fun v : Change C => v.l X) := fun X =>
    (Change.lHom k X).isPolyMap
  have hr : ∀ X : C, PolyMap.IsPolyMap k (fun v : Change C => v.r X) := fun X =>
    (Change.rHom k X).isPolyMap
  refine PolyMap.IsPolyMap.prodMk (p := fun v : Change C => (defect v).1)
    (q := fun v : Change C => (defect v).2) ?_ ?_
  · refine PolyMap.isPolyMap_pi.2 fun a => PolyMap.isPolyMap_pi.2 fun b =>
      PolyMap.isPolyMap_pi.2 fun c => PolyMap.isPolyMap_pi.2 fun d => ?_
    exact ((((ha _ _ _).whiskerRight _).homComp ((ha _ _ _).homComp
      ((ha _ _ _).whiskerLeft _)))).sub ((ha _ _ _).homComp (ha _ _ _))
  · refine PolyMap.isPolyMap_pi.2 fun a => PolyMap.isPolyMap_pi.2 fun b => ?_
    exact ((ha _ _ _).homComp ((hl _).whiskerLeft _)).sub ((hr _).whiskerRight _)

/-- The derivative of the defect map at `x`: the linearised pentagon and triangle. -/
theorem exists_hasPolyDeriv_defect (x : Change C) :
    ∃ L : Change C →ₗ[k] DefectSpace C, PolyMap.HasPolyDeriv k defect x L ∧
      ∀ v : Change C,
        (∀ a b c d : SimpleClass C, (L v).1 a b c d =
          v.a a.out b.out c.out ▷ d.out ≫ x.a a.out (b.out ⊗ c.out) d.out ≫
              a.out ◁ x.a b.out c.out d.out +
            x.a a.out b.out c.out ▷ d.out ≫ v.a a.out (b.out ⊗ c.out) d.out ≫
              a.out ◁ x.a b.out c.out d.out +
            x.a a.out b.out c.out ▷ d.out ≫ x.a a.out (b.out ⊗ c.out) d.out ≫
              a.out ◁ v.a b.out c.out d.out -
            v.a (a.out ⊗ b.out) c.out d.out ≫ x.a a.out b.out (c.out ⊗ d.out) -
            x.a (a.out ⊗ b.out) c.out d.out ≫ v.a a.out b.out (c.out ⊗ d.out)) ∧
        ∀ a b : SimpleClass C, (L v).2 a b =
          v.a a.out (𝟙_ C) b.out ≫ a.out ◁ x.l b.out +
            x.a a.out (𝟙_ C) b.out ≫ a.out ◁ v.l b.out - v.r a.out ▷ b.out :=
  by
  classical
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have ha : ∀ X Y Z : C, PolyMap.HasPolyDeriv k (fun v : Change C => v.a X Y Z) x
      (Change.aHom k X Y Z) := fun X Y Z => (Change.aHom k X Y Z).hasPolyDeriv x
  have hl : ∀ X : C, PolyMap.HasPolyDeriv k (fun v : Change C => v.l X) x (Change.lHom k X) :=
    fun X => (Change.lHom k X).hasPolyDeriv x
  have hr : ∀ X : C, PolyMap.HasPolyDeriv k (fun v : Change C => v.r X) x (Change.rHom k X) :=
    fun X => (Change.rHom k X).hasPolyDeriv x
  have hpent : ∀ a b c d : SimpleClass C, ∃ L : Change C →ₗ[k]
      ((((a.out ⊗ b.out) ⊗ c.out) ⊗ d.out ⟶ a.out ⊗ (b.out ⊗ (c.out ⊗ d.out)))),
      PolyMap.HasPolyDeriv k (fun v : Change C => (defect v).1 a b c d) x L ∧
      ∀ v : Change C, L v =
        v.a a.out b.out c.out ▷ d.out ≫ x.a a.out (b.out ⊗ c.out) d.out ≫
            a.out ◁ x.a b.out c.out d.out +
          x.a a.out b.out c.out ▷ d.out ≫ v.a a.out (b.out ⊗ c.out) d.out ≫
            a.out ◁ x.a b.out c.out d.out +
          x.a a.out b.out c.out ▷ d.out ≫ x.a a.out (b.out ⊗ c.out) d.out ≫
            a.out ◁ v.a b.out c.out d.out -
          v.a (a.out ⊗ b.out) c.out d.out ≫ x.a a.out b.out (c.out ⊗ d.out) -
          x.a (a.out ⊗ b.out) c.out d.out ≫ v.a a.out b.out (c.out ⊗ d.out) := by
    intro a b c d
    refine ⟨_, ((((ha _ _ _).whiskerRight _).homComp ((ha _ _ _).homComp
      ((ha _ _ _).whiskerLeft _)))).sub ((ha _ _ _).homComp (ha _ _ _)), fun v => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Linear.leftComp_apply, PolyMap.whiskerRightHom_apply,
      PolyMap.whiskerLeftHom_apply, Preadditive.comp_add, Change.aHom, LinearMap.coe_mk,
      AddHom.coe_mk]
    abel
  have htri : ∀ a b : SimpleClass C, ∃ L : Change C →ₗ[k]
      ((a.out ⊗ 𝟙_ C) ⊗ b.out ⟶ a.out ⊗ b.out),
      PolyMap.HasPolyDeriv k (fun v : Change C => (defect v).2 a b) x L ∧
      ∀ v : Change C, L v =
        v.a a.out (𝟙_ C) b.out ≫ a.out ◁ x.l b.out +
          x.a a.out (𝟙_ C) b.out ≫ a.out ◁ v.l b.out - v.r a.out ▷ b.out := by
    intro a b
    refine ⟨_, ((ha _ _ _).homComp ((hl _).whiskerLeft _)).sub ((hr _).whiskerRight _),
      fun v => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Linear.leftComp_apply, PolyMap.whiskerRightHom_apply,
      PolyMap.whiskerLeftHom_apply, Change.aHom, Change.lHom, Change.rHom, LinearMap.coe_mk,
      AddHom.coe_mk]
  choose L₁ hL₁ hL₁' using hpent
  choose L₂ hL₂ hL₂' using htri
  refine ⟨LinearMap.prod
    (LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c => LinearMap.pi fun d =>
      L₁ a b c d) (LinearMap.pi fun a => LinearMap.pi fun b => L₂ a b), ?_,
    fun v => ⟨fun a b c d => hL₁' a b c d v, fun a b => hL₂' a b v⟩⟩
  refine PolyMap.HasPolyDeriv.prodMk (p := fun v : Change C => (defect v).1)
    (q := fun v : Change C => (defect v).2) ?_ ?_
  · refine PolyMap.hasPolyDeriv_pi.2 fun a => PolyMap.hasPolyDeriv_pi.2 fun b =>
      PolyMap.hasPolyDeriv_pi.2 fun c => PolyMap.hasPolyDeriv_pi.2 fun d => ?_
    exact hL₁ a b c d
  · refine PolyMap.hasPolyDeriv_pi.2 fun a => PolyMap.hasPolyDeriv_pi.2 fun b => ?_
    exact hL₂ a b

end TensorCat.Ocneanu
