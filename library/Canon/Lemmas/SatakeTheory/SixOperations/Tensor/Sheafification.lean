/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Comparison

/-!
# Germs of associated sheaves

A germ of the sheaf associated with a presheaf of rings or of modules comes from a section of the
presheaf, and a section with zero germ vanishes near the point.  So an element that is regular
modulo others over small open sets is so in the stalk.

## Main statements

* `SatakeTheory.SixOperations.isRegularModulo_of_forall_exists`
* `SatakeTheory.SixOperations.exists_moduleGerm_toSheafified`
* `SatakeTheory.SixOperations.exists_map_eq_zero_of_moduleGerm`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite
open ClassicalLanglands.DerivedTensor (ringStalk ringGerm stalkObj moduleGerm)

namespace SatakeTheory.SixOperations

variable {X : TopCat.{u}} {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : R₀ ⟶ R.obj) {U V : Opens X} {x : X}

/-- The germ of a section of a presheaf of rings in the stalk of a sheaf. -/
def sheafGerm (hx : x ∈ U) : R₀.obj (op U) →+* ringStalk R.obj x :=
  (ringGerm R.obj x U hx).comp (α.app (op U)).hom

theorem sheafGerm_map (h : V ≤ U) (hx : x ∈ V) (r : R₀.obj (op U)) :
    sheafGerm α hx (R₀.map (homOfLE h).op r) = sheafGerm α (h hx) r :=
  (congrArg (ringGerm R.obj x V hx)
    (ConcreteCategory.congr_hom (α.naturality (homOfLE h).op) r)).trans
      (ClassicalLanglands.DerivedTensor.ringGerm_res h hx _)

/-- Every element of the stalk is a germ near the point. -/
theorem exists_sheafGerm_eq [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
    (hx : x ∈ U) (r : ringStalk R.obj x) :
    ∃ (V : Opens X) (_ : V ≤ U) (hxV : x ∈ V) (s : R₀.obj (op V)), sheafGerm α hxV s = r := by
  obtain ⟨V, hV, s, rfl⟩ := ClassicalLanglands.DerivedTensor.exists_ringGerm_eq r
  obtain ⟨W, i, ⟨t, ht⟩, hxW⟩ :=
    Presheaf.imageSieve_mem (Opens.grothendieckTopology X) α s x hV
  exact ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, R₀.map (homOfLE inf_le_left).op t,
    (sheafGerm_map α inf_le_left ⟨hxW, hx⟩ t).trans ((congrArg (ringGerm R.obj x W hxW) ht).trans
      (ClassicalLanglands.DerivedTensor.ringGerm_res i.le hxW s))⟩

/-- A section with zero germ vanishes near the point. -/
theorem exists_map_eq_zero_of_sheafGerm
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α] (hx : x ∈ U)
    {r : R₀.obj (op U)} (hr : sheafGerm α hx r = 0) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ R₀.map (homOfLE h).op r = 0 := by
  obtain ⟨W, hxW, i, j, e⟩ := TopCat.Presheaf.germ_eq (C := RingCat.{u}) R.obj x hx hx
    (α.app (op U) r) 0 (hr.trans (map_zero _).symm)
  have e' : α.app (op W) (R₀.map i.op r) = α.app (op W) 0 :=
    (ConcreteCategory.congr_hom (α.naturality i.op) r).trans
      (e.trans ((map_zero _).trans (map_zero _).symm))
  obtain ⟨W', k, hk, hxW'⟩ :=
    Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) α _ _ e' x hxW
  refine ⟨W', k.le.trans i.le, hxW', ?_⟩
  exact (ConcreteCategory.congr_hom (R₀.map_comp i.op k.op) r).trans (hk.trans (map_zero _))

/-- Finitely many elements of the stalk are germs over one open set. -/
theorem exists_forall_sheafGerm_eq {ι : Type*} [Finite ι]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α] (hx : x ∈ U)
    (r : ι → ringStalk R.obj x) :
    ∃ (V : Opens X) (_ : V ≤ U) (hxV : x ∈ V) (s : ι → R₀.obj (op V)),
      ∀ i, sheafGerm α hxV (s i) = r i := by
  have := Fintype.ofFinite ι
  choose V hVU hxV s hs using fun i => exists_sheafGerm_eq α hx (r i)
  have hx' : x ∈ U ⊓ Finset.univ.inf V := ⟨hx, by
    rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
    exact Set.mem_iInter₂.2 fun i _ => hxV i⟩
  have hle : ∀ i, U ⊓ Finset.univ.inf V ≤ V i := fun i =>
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  exact ⟨_, inf_le_left, hx', fun i => R₀.map (homOfLE (hle i)).op (s i), fun i =>
    (sheafGerm_map α (hle i) hx' (s i)).trans (hs i)⟩

/-- **Regular elements in the stalk.**  If `b` is regular modulo the `aᵢ` over arbitrarily small
open sets, then also in the stalk. -/
theorem isRegularModulo_of_forall_exists {ι : Type*} [Fintype ι]
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α] (hx : x ∈ U)
    (a : ι → R₀.obj (op U)) (b : R₀.obj (op U))
    (h : ∀ V ≤ U, x ∈ V → ∃ (W : Opens X) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧ IsRegularModulo
      (fun i => R₀.map (homOfLE hW).op (a i)) (R₀.map (homOfLE hW).op b)) :
    IsRegularModulo (fun i => sheafGerm α hx (a i)) (sheafGerm α hx b) := by
  rintro r ⟨z, hz⟩
  obtain ⟨V, hV, hxV, s, hs⟩ := exists_forall_sheafGerm_eq α hx (fun i : Option ι => i.elim r z)
  have h0 : sheafGerm α hxV (R₀.map (homOfLE hV).op b * s none -
      ∑ i, R₀.map (homOfLE hV).op (a i) * s (some i)) = 0 := by
    simp only [map_sub, map_mul, map_sum, sheafGerm_map α hV hxV, hs]
    exact sub_eq_zero.2 hz
  obtain ⟨V', hV', hxV', e⟩ := exists_map_eq_zero_of_sheafGerm α hxV h0
  obtain ⟨W, hW, hWV, hxW, hreg⟩ := h V' (hV'.trans hV) hxV'
  have hm : ∀ t : R₀.obj (op U), R₀.map (homOfLE hWV).op (R₀.map (homOfLE hV').op
      (R₀.map (homOfLE hV).op t)) = R₀.map (homOfLE hW).op t := fun t => by
    rw [← ConcreteCategory.comp_apply, ← R₀.map_comp, ← ConcreteCategory.comp_apply, ← R₀.map_comp]
    rfl
  have e' := congrArg (R₀.map (homOfLE hWV).op) e
  simp only [map_sub, map_mul, map_sum, map_zero, hm] at e'
  obtain ⟨y, hy⟩ := hreg _ ⟨_, sub_eq_zero.1 e'⟩
  refine ⟨fun i => sheafGerm α hxW (y i), ?_⟩
  have hr' : sheafGerm α hxW (R₀.map (homOfLE hWV).op (R₀.map (homOfLE hV').op (s none))) = r := by
    rw [sheafGerm_map, sheafGerm_map]
    exact hs none
  rw [← hr', hy]
  simp only [smul_eq_mul, map_sum, map_mul, sheafGerm_map α hW hxW]

section Modules

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α] (P : PresheafOfModules.{u} R₀)

/-- The sections of a presheaf of modules as sections of the associated sheaf. -/
def toSheafified (V : Opens X) :
    P.obj (op V) →+ ((PresheafOfModules.sheafification α).obj P).val.obj (op V) :=
  (((PresheafOfModules.sheafificationAdjunction α).unit.app P).app (op V)).hom.toAddMonoidHom

theorem toSheafified_smul (r : R₀.obj (op V)) (p : P.obj (op V)) :
    toSheafified α P V (r • p) = α.app (op V) r • toSheafified α P V p :=
  (((PresheafOfModules.sheafificationAdjunction α).unit.app P).app (op V)).hom.map_smul r p

theorem toSheafified_map (h : V ≤ U) (p : P.obj (op U)) :
    toSheafified α P V (P.map (homOfLE h).op p) =
      ((PresheafOfModules.sheafification α).obj P).val.map (homOfLE h).op (toSheafified α P U p) :=
  PresheafOfModules.naturality_apply ((PresheafOfModules.sheafificationAdjunction α).unit.app P)
    (homOfLE h).op p

/-- Every germ of the associated sheaf comes from a section of the presheaf. -/
theorem exists_moduleGerm_toSheafified (hx : x ∈ U)
    (y : stalkObj ((PresheafOfModules.sheafification α).obj P).val x) :
    ∃ (V : Opens X) (_ : V ≤ U) (hxV : x ∈ V) (p : P.obj (op V)),
      moduleGerm _ V x hxV (toSheafified α P V p) = y := by
  obtain ⟨V, hV, s, rfl⟩ := ClassicalLanglands.DerivedTensor.exists_moduleGerm_eq y
  obtain ⟨W, i, ⟨t, ht⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) s x hV
  refine ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, P.map (homOfLE inf_le_left).op t, ?_⟩
  exact (congrArg (moduleGerm _ _ x _) (toSheafified_map α P inf_le_left t)).trans
    ((ClassicalLanglands.DerivedTensor.moduleGerm_res inf_le_left ⟨hxW, hx⟩ _).trans
      ((congrArg (moduleGerm _ W x hxW) ht).trans
        (ClassicalLanglands.DerivedTensor.moduleGerm_res i.le hxW s)))

/-- A section of the presheaf with zero germ vanishes near the point. -/
theorem exists_map_eq_zero_of_moduleGerm (hx : x ∈ U) {p : P.obj (op U)}
    (hp : moduleGerm _ U x hx (toSheafified α P U p) = 0) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ P.map (homOfLE h).op p = 0 := by
  obtain ⟨W, h, hxW, e⟩ := (ClassicalLanglands.DerivedTensor.moduleGerm_eq_zero_iff hx _).1 hp
  rw [← toSheafified_map] at e
  obtain ⟨W', k, hk, hxW'⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) (X := op W)
    (P.map (homOfLE h).op p) 0 (e.trans (map_zero _).symm) x hxW
  exact ⟨W', k.le.trans h, hxW', (P.map_comp_apply (homOfLE h).op k.op p).trans
    (hk.trans (map_zero _))⟩

end Modules

end SatakeTheory.SixOperations
