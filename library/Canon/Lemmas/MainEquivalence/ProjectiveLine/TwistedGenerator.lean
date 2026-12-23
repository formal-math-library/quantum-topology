import Canon.Lemmas.MainEquivalence.ProjectiveLine.MayerVietoris
import Canon.Lemmas.MainEquivalence.ProjectiveLine.OperatorSplitting

/-!
# Twisted generators on the projective line

Let a category be glued from the two charts of the projective line, with free generators on the
charts. These glue to an object by multiplication with the inverse of the coordinate, the twist of
degree one. The maps to it on the intersection of the charts are the sums of those on the charts, up
to the derivation.

## Main definitions

* `CategoryTheory.Triangulated.LineGenerators.IsFree`: free generators.
* `CategoryTheory.Triangulated.LineGenerators.IsTwisted`: the twist.

## Main results

* `CategoryTheory.Triangulated.GluedPair.eq_zero_of_bijective_difference`: glued objects without
  maps.
* `CategoryTheory.Triangulated.LineGenerators.exists_eq_add`,
  `CategoryTheory.Triangulated.LineGenerators.exists_eq_comp`: the sum and its uniqueness.
-/

noncomputable section

namespace CategoryTheory

open Category Limits Pretriangulated

/-- A localised functor has no maps where there are none before. -/
theorem Functor.LocalizesAt.eq_zero {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} [F.PreservesZeroMorphisms] {X : C} {a : End X}
    (h : F.LocalizesAt a) {Y : C} (hY : ∀ f : X ⟶ Y, f = 0) (g : F.obj X ⟶ F.obj Y) : g = 0 := by
  have := h.isIso
  obtain ⟨N, f, hf⟩ := h.exists_map_eq g
  have := F.isIso_map_pow a N
  rwa [hY f, F.map_zero, Preadditive.IsIso.comp_left_eq_zero] at hf

section

variable {k E C : Type*} [Field k] [Ring E] [Algebra k E] [Category* C] [Preadditive C] [Linear k C]
  {X Y : C} {ρ : E →ₐ[k] (End X)ᵐᵒᵖ} (hρ : Function.Bijective ρ) (g : X ≅ Y)

include hρ g

/-- Maps from an object with known endomorphisms to an isomorphic one. -/
theorem ActionHom.exists_eq_comp (x : X ⟶ Y) :
    ∃ Q, x = (ρ Q).unop ≫ g.hom := by
  obtain ⟨Q, hQ⟩ := hρ.2 (.op (x ≫ g.inv))
  refine ⟨Q, ?_⟩
  rw [hQ, ← Iso.comp_inv_eq]
  rfl

theorem ActionHom.eq_zero_of_comp {d : E} (hd : ∀ Q, d * Q = 0 → Q = 0)
    {x : X ⟶ Y} (hx : (ρ d).unop ≫ x = 0) : x = 0 := by
  obtain ⟨Q, rfl⟩ := ActionHom.exists_eq_comp hρ g x
  rw [← ActionHom.unop_mul_comp, Preadditive.IsIso.comp_right_eq_zero] at hx
  have h0 : ρ (d * Q) = ρ 0 := MulOpposite.unop_injective (hx.trans (by rw [map_zero]; rfl))
  rw [hd Q (hρ.1 h0), map_zero]
  exact zero_comp

end

namespace Triangulated

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] {C₁ : Type u₂}
  [Category.{v₂} C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀] [Preadditive C₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}

namespace GluedPair

variable (P : GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive]

/-- The difference is bijective for isomorphic targets. -/
theorem bijective_difference_of_iso {W F F' : C} (e : F ≅ F')
    (h : Function.Bijective (P.difference W F)) : Function.Bijective (P.difference W F') := by
  let E : (R₀.obj W ⟶ R₀.obj F) × (R₁.obj W ⟶ R₁.obj F) ≃
      (R₀.obj W ⟶ R₀.obj F') × (R₁.obj W ⟶ R₁.obj F') :=
    (R₀.mapIso e).homToEquiv.prodCongr (R₁.mapIso e).homToEquiv
  refine (Function.Bijective.of_comp_iff _ E.bijective).1
    ((iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))).1
      ((S₁.mapIso (R₁.mapIso e)).homToEquiv.bijective.comp h))
  exact (P.difference_comp f.1 f.2 e.hom).symm

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive]
  [Pretriangulated C₀] [HasZeroObject C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [R₀.IsLeftAdjoint] [R₁.IsLeftAdjoint]

/-- There are no maps if all differences are bijective. -/
theorem eq_zero_of_bijective_difference {W F : C}
    (h : ∀ n : ℤ, Function.Bijective (P.difference W (F⟦n⟧))) {n : ℤ} (f : W ⟶ F⟦n⟧) : f = 0 := by
  obtain ⟨κ, -, -, hκ⟩ := P.exists_connecting
  let e := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app F
  have h0 : (R₀.map f, R₁.map f) = 0 := (h n).1 ((P.difference_map f).trans (map_zero _).symm)
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 h0
  obtain ⟨w, hw⟩ := ((hκ W (F⟦n - 1⟧)).2 (f ≫ e.hom)).1 (Prod.ext
    ((R₀.map_comp _ _).trans ((congrArg (· ≫ _) h₀).trans zero_comp))
    ((R₁.map_comp _ _).trans ((congrArg (· ≫ _) h₁).trans zero_comp)))
  rw [← Preadditive.IsIso.comp_right_eq_zero f e.hom, ← hw]
  exact ((hκ W _).1 w).2 ((h (n - 1)).2 w)

end GluedPair

variable {k D E₀ E₁ E : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁]
  [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E}
  {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Linear k C₀] [Linear k C₁] [Linear k C₀₁]

namespace LineGenerators

variable (V : LineGenerators S₀ S₁ L) (P : GluedPair R₀ R₁ S₀ S₁)

/-- The operators are all endomorphisms of the generators, and these have no extensions. -/
structure IsFree [HasShift C₀ ℤ] [HasShift C₁ ℤ] : Prop where
  bijective₀ : Function.Bijective V.ρ₀
  bijective₁ : Function.Bijective V.ρ₁
  bijective : Function.Bijective V.ρ
  eq_zero₀ : ∀ n : ℤ, n ≠ 0 → ∀ f : V.V₀ ⟶ V.V₀⟦n⟧, f = 0
  eq_zero₁ : ∀ n : ℤ, n ≠ 0 → ∀ f : V.V₁ ⟶ V.V₁⟦n⟧, f = 0

/-- **The twist of degree one** of the generators. -/
def IsTwisted (G : C) : Prop :=
  ∃ (g₀ : V.V₀ ≅ R₀.obj G) (g₁ : V.V₁ ≅ R₁.obj G), V.e₀.hom ≫ S₀.map g₀.hom ≫ (P.iso G).hom =
    (V.ρ (ψ₁ L.t₁)).unop ≫ V.e₁.hom ≫ S₁.map g₁.hom

/-- Twists exist. -/
theorem exists_isTwisted : ∃ G, V.IsTwisted P G := by
  let u : V.V ≅ V.V :=
    { hom := (V.ρ (ψ₁ L.t₁)).unop
      inv := (V.ρ (ψ₀ L.t₀)).unop
      hom_inv_id := by
        have h := ActionHom.unop_mul_comp V.ρ (ψ₁ L.t₁) (ψ₀ L.t₀) (𝟙 V.V)
        rw [L.t₁_t₀, map_one, comp_id, comp_id] at h
        exact h.symm
      inv_hom_id := by
        have h := ActionHom.unop_mul_comp V.ρ (ψ₀ L.t₀) (ψ₁ L.t₁) (𝟙 V.V)
        rw [L.t₀_t₁, map_one, comp_id, comp_id] at h
        exact h.symm }
  obtain ⟨G, α, β, h⟩ := P.glue V.V₀ V.V₁ (V.e₀.symm ≪≫ u ≪≫ V.e₁)
  refine ⟨G, α.symm, β.symm, ?_⟩
  have h1 : (P.iso G).hom = S₀.map α.hom ≫ V.e₀.inv ≫ u.hom ≫ V.e₁.hom ≫ S₁.map β.inv := by
    rw [← cancel_mono (S₁.map β.hom), ← h]
    simp [← Functor.map_comp]
  rw [h1, Iso.symm_hom, ← S₀.map_comp_assoc, α.inv_hom_id, S₀.map_id, id_comp,
    V.e₀.hom_inv_id_assoc]
  rfl

variable {V P}

/-- Twists are stable under isomorphisms. -/
theorem IsTwisted.of_iso {G G' : C} (h : V.IsTwisted P G) (e : G ≅ G') : V.IsTwisted P G' := by
  obtain ⟨g₀, g₁, h⟩ := h
  refine ⟨g₀ ≪≫ R₀.mapIso e, g₁ ≪≫ R₁.mapIso e, ?_⟩
  have he := P.natural e.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, assoc, he, reassoc_of% h]

variable (V) in
/-- There are no maps from the generators to an object. -/
def IsAcyclic (_ : GluedPair R₀ R₁ S₀ S₁) (B : C) : Prop :=
  (∀ x : V.V₀ ⟶ R₀.obj B, x = 0) ∧ ∀ x : V.V₁ ⟶ R₁.obj B, x = 0

theorem IsAcyclic.of_iso {B B' : C} (h : V.IsAcyclic P B) (e : B ≅ B') : V.IsAcyclic P B' :=
  ⟨fun x => by
    rw [← Preadditive.IsIso.comp_right_eq_zero x (R₀.map e.inv)]
    exact h.1 _, fun x => by
    rw [← Preadditive.IsIso.comp_right_eq_zero x (R₁.map e.inv)]
    exact h.2 _⟩

/-- There are no maps from a twist to an object without maps from the generators. -/
theorem IsTwisted.bijective_difference [S₀.Additive] [S₁.Additive] {G B : C}
    (hG : V.IsTwisted P G) (hB : V.IsAcyclic P B) : Function.Bijective (P.difference G B) := by
  obtain ⟨g₀, g₁, -⟩ := hG
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨f₀, f₁⟩ _ => Prod.ext ?_ ?_, fun w => ⟨0, ?_⟩⟩
  · exact (Preadditive.IsIso.comp_left_eq_zero g₀.hom _).1 (hB.1 _)
  · exact (Preadditive.IsIso.comp_left_eq_zero g₁.hom _).1 (hB.2 _)
  · rw [map_zero, eq_comm, ← Preadditive.IsIso.comp_left_eq_zero ((P.iso G).inv),
      ← Preadditive.IsIso.comp_left_eq_zero (S₁.map g₁.hom)]
    exact V.localizes₁.eq_zero hB.2 _

variable [HasShift C₀ ℤ] [HasShift C₁ ℤ] (hL : L.IsGenerated) (hV : V.IsFree)

include hV in
/-- There are no maps from the generators to the translates of a twist. -/
theorem IsTwisted.shift [HasShift C ℤ] [R₀.CommShift ℤ] [R₁.CommShift ℤ] {G : C}
    (hG : V.IsTwisted P G) (n : ℤ) : V.IsTwisted P (G⟦n⟧) ∨ V.IsAcyclic P (G⟦n⟧) := by
  obtain rfl | hn := eq_or_ne n 0
  · exact .inl (hG.of_iso ((shiftFunctorZero C ℤ).symm.app G))
  · obtain ⟨g₀, g₁, -⟩ := hG
    refine .inr ⟨fun x => ?_, fun x => ?_⟩
    · let e : R₀.obj (G⟦n⟧) ≅ V.V₀⟦n⟧ :=
        (R₀.commShiftIso n).app G ≪≫ (shiftFunctor C₀ n).mapIso g₀.symm
      rw [← Preadditive.IsIso.comp_right_eq_zero x e.hom]
      exact hV.eq_zero₀ n hn _
    · let e : R₁.obj (G⟦n⟧) ≅ V.V₁⟦n⟧ :=
        (R₁.commShiftIso n).app G ≪≫ (shiftFunctor C₁ n).mapIso g₁.symm
      rw [← Preadditive.IsIso.comp_right_eq_zero x e.hom]
      exact hV.eq_zero₁ n hn _

variable {B : C} (hB : V.IsTwisted P B ∨ V.IsAcyclic P B)

include hL hV hB

/-- The derivations are injective on the maps to a twist. -/
theorem eq_zero_of_comp [CharZero k] [S₁.Additive] :
    (∀ x : V.V₀ ⟶ R₀.obj B, (V.ρ₀ L.d₀).unop ≫ x = 0 → x = 0) ∧
      (∀ x : V.V₁ ⟶ R₁.obj B, (V.ρ₁ L.d₁).unop ≫ x = 0 → x = 0) ∧
        ∀ x : V.V ⟶ S₁.obj (R₁.obj B), (V.ρ (ψ₀ L.d₀)).unop ≫ x = 0 → x = 0 := by
  obtain ⟨g₀, g₁, hg⟩ | ⟨h₀, h₁⟩ := hB
  · obtain ⟨h₀, h₁, h⟩ := hL.eq_zero_of_mul
    exact ⟨fun x => ActionHom.eq_zero_of_comp hV.bijective₀ g₀ h₀,
      fun x => ActionHom.eq_zero_of_comp hV.bijective₁ g₁ h₁,
      fun x => ActionHom.eq_zero_of_comp hV.bijective (V.e₁ ≪≫ S₁.mapIso g₁) h⟩
  · refine ⟨fun x _ => h₀ x, fun x _ => h₁ x, fun x _ => ?_⟩
    rw [← Preadditive.IsIso.comp_left_eq_zero V.e₁.inv]
    exact V.localizes₁.eq_zero h₁ _

/-- Maps to a twist are sums of maps on the charts, up to the derivation. -/
theorem exists_eq_add [S₀.Additive] [S₁.Additive] (w : V.V ⟶ S₁.obj (R₁.obj B)) :
    ∃ (x : V.V₀ ⟶ R₀.obj B) (y : V.V₁ ⟶ R₁.obj B) (z : V.V ⟶ S₁.obj (R₁.obj B)),
      w = V.e₀.hom ≫ S₀.map x ≫ (P.iso B).hom + (V.ρ (ψ₁ L.t₁ ^ 2)).unop ≫ V.e₁.hom ≫ S₁.map y +
        (V.ρ (ψ₀ L.d₀)).unop ≫ z := by
  obtain ⟨g₀, g₁, hg⟩ | ⟨h₀, h₁⟩ := hB
  · obtain ⟨W, rfl⟩ := ActionHom.exists_eq_comp hV.bijective (V.e₁ ≪≫ S₁.mapIso g₁) w
    obtain ⟨Q₀, Q₁, W', hW⟩ := hL.exists_eq_add' (W * ψ₀ L.t₀)
    refine ⟨(V.ρ₀ Q₀).unop ≫ g₀.hom, (V.ρ₁ Q₁).unop ≫ g₁.hom,
      (V.ρ (W' * ψ₁ L.t₁)).unop ≫ V.e₁.hom ≫ S₁.map g₁.hom, ?_⟩
    have h₀ := V.ρ_e₀ Q₀
    have h₁ := V.ρ_e₁ Q₁
    have hW' : W = ψ₀ Q₀ * ψ₁ L.t₁ + ψ₁ L.t₁ ^ 2 * ψ₁ Q₁ + ψ₀ L.d₀ * (W' * ψ₁ L.t₁) := by
      have h := congrArg (· * ψ₁ L.t₁) hW
      simp only [add_mul, mul_assoc, L.t₀_t₁, mul_one] at h
      rw [h]
    rw [S₀.map_comp, S₁.map_comp, assoc (S₀.map _), ← reassoc_of% h₀, hg, ← reassoc_of% h₁]
    simp only [← ActionHom.unop_mul_comp]
    rw [hW', map_add, map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans
      (congrArg (· + _) (Preadditive.add_comp _ _ _ _ _ _))
  · refine ⟨0, 0, 0, ?_⟩
    have hw : w = 0 := by
      rw [← Preadditive.IsIso.comp_left_eq_zero V.e₁.inv]
      exact V.localizes₁.eq_zero h₁ _
    simp [hw]

/-- **The sum is direct.** -/
theorem exists_eq_comp [CharZero k] {x : V.V₀ ⟶ R₀.obj B} {y : V.V₁ ⟶ R₁.obj B}
    {z : V.V ⟶ S₁.obj (R₁.obj B)}
    (h : V.e₀.hom ≫ S₀.map x ≫ (P.iso B).hom + (V.ρ (ψ₁ L.t₁ ^ 2)).unop ≫ V.e₁.hom ≫ S₁.map y =
        (V.ρ (ψ₀ L.d₀)).unop ≫ z) :
    (∃ x', x = (V.ρ₀ L.d₀).unop ≫ x') ∧ ∃ y', y = (V.ρ₁ L.d₁).unop ≫ y' := by
  obtain ⟨g₀, g₁, hg⟩ | ⟨h₀, h₁⟩ := hB
  · obtain ⟨Q₀, rfl⟩ := ActionHom.exists_eq_comp hV.bijective₀ g₀ x
    obtain ⟨Q₁, rfl⟩ := ActionHom.exists_eq_comp hV.bijective₁ g₁ y
    obtain ⟨W, rfl⟩ := ActionHom.exists_eq_comp hV.bijective (V.e₁ ≪≫ S₁.mapIso g₁) z
    have h₀ := V.ρ_e₀ Q₀
    have h₁ := V.ρ_e₁ Q₁
    rw [S₀.map_comp, S₁.map_comp, assoc (S₀.map _), ← reassoc_of% h₀, hg, ← reassoc_of% h₁] at h
    simp only [← ActionHom.unop_mul_comp] at h
    have h2 : ψ₀ Q₀ * ψ₁ L.t₁ + ψ₁ L.t₁ ^ 2 * ψ₁ Q₁ = ψ₀ L.d₀ * W := by
      refine hV.bijective.1 (MulOpposite.unop_injective
        ((cancel_mono (V.e₁ ≪≫ S₁.mapIso g₁).hom).1 (Eq.trans ?_ h)))
      rw [map_add]
      exact Preadditive.add_comp _ _ _ _ _ _
    obtain ⟨⟨V₀, rfl⟩, V₁, rfl⟩ := hL.exists_eq_mul' (Q₀ := Q₀) (Q₁ := Q₁) (W := W * ψ₀ L.t₀) (by
      rw [← mul_assoc, ← h2, add_mul, mul_assoc (ψ₀ Q₀), L.t₁_t₀, mul_one])
    exact ⟨⟨_, ActionHom.unop_mul_comp _ _ _ _⟩, _, ActionHom.unop_mul_comp _ _ _ _⟩
  · exact ⟨⟨0, (h₀ x).trans comp_zero.symm⟩, 0, (h₁ y).trans comp_zero.symm⟩

end LineGenerators

end Triangulated

end CategoryTheory

end
