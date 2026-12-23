/-
Images of a free module 2-functor dominate.
-/
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.FreePoint

/-!
# Images of a free module 2-functor dominate

Let `F` out of the regular module have a right biadjoint `G` and let the component of the unit at
the unit object be the left adjoint of some 1-morphism and be nonzero, into a simple object.  Then
the identity of `G (F y)` is a retract of some `w ≫ u_y`, so every 1-morphism `F x ⟶ F y` is a
retract of an image.

* `FarTopology.Fusion.exists_retract_unit`: the retract.
* `FarTopology.Fusion.exists_retract_map`: dominance.
-/

universe w₀ w v u w₁ v₁ u₁

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor

/-- A nonzero 2-morphism to a simple identity from a composite makes the identity a retract. -/
theorem nonempty_retract_of_ne_zero {M : Type u} [Bicategory.{w, v} M] {z : M}
    [∀ a b : M, Preadditive (a ⟶ b)] [IsPresemisimple (z ⟶ z)] [Simple (𝟙 z)] {f : z ⟶ z}
    {c : f ⟶ 𝟙 z} (hc : c ≠ 0) : Nonempty (Retract (𝟙 z) f) := by
  obtain ⟨S, hS, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hc
  have := IsPresemisimple.isIso_of_simple hι
  exact ⟨⟨inv (ι ≫ c) ≫ ι, c, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {N : Type u₁} [Bicategory.{w₁, v₁} N] {B : ModuleTwoCategory MC N}
  {F : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}
  {G : ModuleTwoFunctor B (ModuleTwoCategory.regular MC)}
  {u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ F.comp G}
  {ε : G.comp F ⟶ ModuleTwoFunctor.id B} (h : IsBiadjunction (F := F) (G := G) u ε)

include h in
/-- **Images dominate**: with retracts `𝟙 ⟶ w ≫ u_y ⟶ 𝟙`, every 1-morphism between values of `F`
is a retract of an image. -/
theorem exists_retract_map {y : M}
    (hy : ∃ w : G.obj (F.obj y) ⟶ y,
      Nonempty (Retract (𝟙 (G.obj (F.obj y))) (w ≫ u.trans.app y)))
    {x : M} (t : F.obj x ⟶ F.obj y) : ∃ f : x ⟶ y, Nonempty (Retract t (F.map f)) := by
  obtain ⟨w, ⟨p⟩⟩ := hy
  let Φ := G.toPseudofunctor.mapFunctor (F.obj x) (F.obj y) ⋙
    precomp (G.obj (F.obj y)) (u.trans.app x : x ⟶ G.obj (F.obj x))
  have : Φ.IsEquivalence := isEquivalence_precompUnit u.trans ε.trans h.zig h.zag x (F.obj y)
  let uy : y ⟶ G.obj (F.obj y) := u.trans.app y
  let g : x ⟶ G.obj (F.obj y) := Φ.obj t
  have n : (g ≫ w) ≫ uy ≅ Φ.obj (F.map (g ≫ w)) := u.trans.naturality (g ≫ w)
  let q : Retract g ((g ≫ w) ≫ uy) :=
    ((Retract.ofIso (ρ_ g).symm).trans (p.map (precomp (G.obj (F.obj y)) g))).trans
      (Retract.ofIso (α_ g w uy).symm)
  let q' := q.trans (Retract.ofIso n)
  exact ⟨g ≫ w, ⟨⟨Φ.preimage q'.i, Φ.preimage q'.r, Φ.map_injective
    ((Φ.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (Φ.map_preimage _) (Φ.map_preimage _)).trans
      (q'.retract.trans (Φ.map_id t).symm)))⟩⟩⟩

variable [∀ a b : M, Preadditive (a ⟶ b)] {k : Type w₀} [Field k]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]

include h in
/-- The identity of `G (F y)` is a retract of some `w ≫ u_y`, by a nonzero point and simplicity
at the unit. -/
theorem exists_retract_unit (hF : F.toPseudofunctor.IsLinear k)
    [IsPresemisimple (G.obj (F.obj MC.tensorUnit.unit) ⟶ G.obj (F.obj MC.tensorUnit.unit))]
    [Simple (𝟙 (G.obj (F.obj MC.tensorUnit.unit)))]
    (hne : (𝟙 (F.map (𝟙 MC.tensorUnit.unit)) : F.map (𝟙 MC.tensorUnit.unit) ⟶ _) ≠ 0)
    {v : G.obj (F.obj MC.tensorUnit.unit) ⟶ MC.tensorUnit.unit}
    (adj : Bicategory.Adjunction
      (u.trans.app MC.tensorUnit.unit :
        MC.tensorUnit.unit ⟶ G.obj (F.obj MC.tensorUnit.unit)) v) (y : M) :
    ∃ w : G.obj (F.obj y) ⟶ y, Nonempty (Retract (𝟙 (G.obj (F.obj y))) (w ≫ u.trans.app y)) := by
  let I := MC.tensorUnit.unit
  let uI : I ⟶ G.obj (F.obj I) := u.trans.app I
  let adjI : Bicategory.Adjunction uI v := adj
  have hu : ¬ IsZero uI := fun hz => by
    obtain ⟨η, r, hr, -⟩ := exists_points u.trans ε.trans h.zig h.zag adj
    have : (postcomp I v).Additive := ⟨fun {_ _ a b} =>
      (LocallyLinear.add_whiskerRight (k := k) a b v :)⟩
    have hη : η = 0 := ((postcomp I v).map_isZero hz).eq_of_tgt _ _
    have := hF.additive I I
    refine hne (hr.symm.trans ?_)
    rw [hη]
    exact (congrArg (· ≫ r) ((F.toPseudofunctor.mapFunctor I I).map_zero _ _)).trans zero_comp
  have hc : adjI.counit ≠ 0 := fun hc => hu ((IsZero.iff_id_eq_zero _).2 (by
    have h' := adjI.left_triangle
    have h₀ : uI ◁ (0 : v ≫ uI ⟶ 𝟙 (G.obj (F.obj I))) = 0 := by
      have := LocallyLinear.whiskerLeft_smul (k := k) uI 0 (0 : v ≫ uI ⟶ 𝟙 (G.obj (F.obj I)))
      simpa using this
    simp only [leftZigzag, bicategoricalComp, hc, h₀, comp_zero] at h'
    have h₁ : (λ_ uI).hom ≫ (ρ_ uI).inv = 0 := h'.symm
    calc 𝟙 uI = (λ_ uI).inv ≫ ((λ_ uI).hom ≫ (ρ_ uI).inv) ≫ (ρ_ uI).hom := by simp
      _ = 0 := by rw [h₁]; simp))
  obtain ⟨p⟩ := nonempty_retract_of_ne_zero hc
  obtain ⟨t, ⟨it⟩⟩ := exists_app_unit_iso (F := F.comp G)
    (G := ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)) v
  let p' : Retract ((evalFunctor (F.comp G) (F.comp G) I).obj (𝟙 (F.comp G)))
      ((evalFunctor (F.comp G) (F.comp G) I).obj (t ≫ u)) :=
    p.trans (Retract.ofIso (whiskerRightIso it.symm uI))
  let E := evalFunctor (F.comp G) (F.comp G) I
  let P : Retract (𝟙 (F.comp G)) (t ≫ u) :=
    ⟨E.preimage p'.i, E.preimage p'.r, E.map_injective
      ((E.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (E.map_preimage _) (E.map_preimage _)).trans
        (p'.retract.trans (E.map_id _).symm)))⟩
  exact ⟨t.trans.app y, ⟨P.map (evalFunctor (F.comp G) (F.comp G) y)⟩⟩

end FarTopology.Fusion

end
