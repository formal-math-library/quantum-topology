import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The triangle of the unit from an extension of modules

Let inverse image have a section up to equivalence.  If the direct image of the unit is the quotient
of the unit by an ideal, then its unit map is the quotient map, up to an automorphism.  So a
triangle of modules gives the triangle of the unit of the adjunction.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_iso_comp_unit`: the quotient map.
* `SatakeTheory.MainEquivalence.unitTriangleOf`: the triangle, with its boundary in
  `SatakeTheory.MainEquivalence.comp_boundary_unitTriangleOf`.
* `SatakeTheory.MainEquivalence.nonempty_image_iso`: direct images under equivalences.
-/

universe u

open CategoryTheory Category Limits Pretriangulated MonoidalCategory LanglandsSpectral.RankOne
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Modules

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- A linear map through which the quotient map factors is the quotient map up to a unit. -/
theorem exists_iso_mkQ_comp {p : ModuleCat.of R R ⟶ ModuleCat.of R R}
    {q : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I)} (h : p ≫ q = ModuleCat.ofHom I.mkQ) :
    ∃ θ : ModuleCat.of R (R ⧸ I) ≅ ModuleCat.of R (R ⧸ I), ModuleCat.ofHom I.mkQ ≫ θ.hom = q := by
  let v : R ⧸ I := q (1 : R)
  have hq (x : R) : q x = Ideal.Quotient.mk I x * v := by
    have h₁ : q (x • (1 : R)) = x • q (1 : R) := q.hom.map_smul x (1 : R)
    rw [smul_eq_mul, mul_one] at h₁
    exact h₁.trans (Algebra.smul_def x v)
  let w : R ⧸ I := Ideal.Quotient.mk I (p (1 : R))
  have hwv : w * v = 1 := (hq _).symm.trans (ConcreteCategory.congr_hom h (1 : R))
  let θ : (R ⧸ I) ≃ₗ[R] (R ⧸ I) :=
    { LinearMap.mulRight R v with
      invFun := fun x => x * w
      left_inv := fun x => (mul_assoc x v w).trans (by rw [mul_comm v, hwv, mul_one])
      right_inv := fun x => (mul_assoc x w v).trans (by rw [hwv, mul_one]) }
  exact ⟨θ.toModuleIso, ModuleCat.hom_ext (LinearMap.ext fun x => (hq x).symm)⟩

/-- The target of a surjective map is the quotient by the kernel. -/
theorem nonempty_restrictScalars_iso {S : Type u} [CommRing S] {φ : R →+* S}
    (hφ : Function.Surjective φ) (hI : I = RingHom.ker φ) :
    Nonempty ((ModuleCat.restrictScalars φ).obj (.of S S) ≅ ModuleCat.of R (R ⧸ I)) := by
  subst hI
  let e := RingHom.quotientKerEquivOfSurjective hφ
  let a : (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S) ≃ₗ[R] R ⧸ RingHom.ker φ :=
    { e.symm.toAddEquiv with
      map_smul' := fun r x => (map_mul e.symm (φ r) x).trans (congrArg (· * e.symm x)
        ((congrArg e.symm (RingHom.quotientKerEquivOfSurjective_apply_mk hφ r).symm).trans
          (e.symm_apply_apply _))) }
  exact ⟨a.toModuleIso⟩

/-- A principal ideal is the quotient by the annihilator of its generator. -/
theorem nonempty_ideal_iso {t : R} (ht : ∀ a, a ∈ I ↔ ∃ b, a = b * t)
    (ht' : ∀ b, b * t = 0 ↔ b ∈ I) :
    Nonempty (ModuleCat.of R I ≅ ModuleCat.of R (R ⧸ I)) := by
  let f : R →ₗ[R] I := (LinearMap.mulRight R t).codRestrict I fun b => (ht _).2 ⟨b, rfl⟩
  have hf : Function.Surjective f := fun a => ((ht a).1 a.2).imp fun b hb => Subtype.ext hb.symm
  have hf' : LinearMap.ker f = I := Submodule.ext fun b => Subtype.ext_iff.trans (ht' b)
  exact ⟨((f.quotKerEquivOfSurjective hf).symm.trans
    (Submodule.quotEquivOfEq _ _ hf')).toModuleIso⟩

/-- **The unit map is the quotient map**, up to an automorphism, if it reaches all maps. -/
theorem exists_iso_comp_unit {D : Type*} [Category* D] {Φ : ModuleCat.{u} R ⥤ D} [Φ.Full]
    [Φ.Faithful] {P Q : D} (a : Φ.obj (.of R R) ≅ P) (b₀ : Φ.obj (.of R (R ⧸ I)) ≅ Q) {u : P ⟶ Q}
    (hu : ∀ x : P ⟶ Q, ∃ ψ, x = ψ ≫ u) : ∃ b : Φ.obj (.of R (R ⧸ I)) ≅ Q,
      Φ.map (ModuleCat.ofHom I.mkQ) ≫ b.hom = a.hom ≫ u := by
  obtain ⟨q, hq⟩ := Φ.map_surjective (a.hom ≫ u ≫ b₀.inv)
  obtain ⟨ψ, hψ⟩ := hu (a.inv ≫ Φ.map (ModuleCat.ofHom I.mkQ) ≫ b₀.hom)
  obtain ⟨p, hp⟩ := Φ.map_surjective (a.hom ≫ ψ ≫ a.inv)
  obtain ⟨θ, hθ⟩ := exists_iso_mkQ_comp (I := I) (p := p) (q := q) (Φ.map_injective (by
    rw [Φ.map_comp, hp, hq]
    simp only [assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% hψ]
    simp))
  refine ⟨Φ.mapIso θ ≪≫ b₀, ?_⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, ← assoc, ← Φ.map_comp, hθ, hq]
  simp

end Modules

variable {C D M M' : Type*} [Category* C] [Category* D] [Category* M] [Category* M']

/-- The direct images of two objects that correspond under equivalences. -/
theorem nonempty_image_iso {I : D ⥤ C} {S : C ⥤ D} (adj : I ⊣ S) {E : M ⥤ D} [E.IsEquivalence]
    {E' : M' ⥤ C} [E'.IsEquivalence] {X : M ⥤ M'} {H : M' ⥤ M} (adj' : X ⊣ H)
    (e : E ⋙ I ≅ X ⋙ E') (P : M') : Nonempty (E.obj (H.obj P) ≅ S.obj (E'.obj P)) := by
  let a : E ⋙ I ⊣ S ⋙ E.inv := E.asEquivalence.toAdjunction.comp adj
  let b : X ⋙ E' ⊣ E'.inv ⋙ H := adj'.comp E'.asEquivalence.toAdjunction
  let i := (b.rightAdjointUniq (a.ofNatIsoLeft e)).app (E'.obj P)
  exact ⟨E.mapIso (H.mapIso (E'.asEquivalence.unitIso.app P) ≪≫ i) ≪≫
    E.asEquivalence.counitIso.app _⟩

/-- An adjunction under equivalences. -/
theorem nonempty_adjunction_inv {P : D ⥤ C} {L : M' ⥤ D} [L.IsEquivalence] {E : M ⥤ C}
    [E.IsEquivalence] {V : M' ⥤ M} {G : M ⥤ M'} (adj : V ⊣ G) (e : L ⋙ P ≅ V ⋙ E) :
    Nonempty (P ⊣ E.inv ⋙ G ⋙ L) :=
  ⟨((L.asEquivalence.symm.toAdjunction.comp adj).comp E.asEquivalence.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight L.asEquivalence.counitIso P ≪≫
        Functor.leftUnitor _)⟩

/-- Equivalences cancel. -/
theorem nonempty_iso_of_comp {V : D ⥤ M} [V.IsEquivalence] {F F' : M ⥤ C} (i : V ⋙ F ≅ V ⋙ F') :
    Nonempty (F ≅ F') :=
  ⟨(Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight V.asEquivalence.counitIso.symm F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V.inv i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight V.asEquivalence.counitIso F' ≪≫ Functor.leftUnitor F'⟩

variable [MonoidalCategory C] [MonoidalCategory D] {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D}
  (adj : I ⊣ S)

/-- **Maps to the direct image of the unit** factor through the unit map, if inverse image has a
section up to equivalence. -/
theorem exists_eq_comp_unit [MonoidalCategory M] (J : M ⥤ D) [J.Monoidal] [(J ⋙ I).Full]
    (x : 𝟙_ D ⟶ S.obj (𝟙_ C)) : ∃ ψ, x = ψ ≫ adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) := by
  obtain ⟨φ, hφ⟩ := (J ⋙ I).map_surjective (X := 𝟙_ M) (Y := 𝟙_ M)
    (I.map (η J) ≫ (adj.homEquiv _ _).symm x ≫ ε I ≫ I.map (ε J))
  refine ⟨ε J ≫ J.map φ ≫ η J, (adj.homEquiv _ _).symm.injective ?_⟩
  have h : I.map (J.map φ) = _ := hφ
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, I.map_comp, I.map_comp, h]
  simp

variable [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive M] [HasShift M ℤ] [HasZeroObject M]
  [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M] {E : M ⥤ D} [E.CommShift ℤ]
  [E.IsTriangulated] {T : Triangle M} (hT : T ∈ distTriang M) (a : E.obj T.obj₂ ≅ 𝟙_ D)
  (b : E.obj T.obj₃ ≅ S.obj (𝟙_ C))
  (h : E.map T.mor₂ ≫ b.hom = a.hom ≫ adj.homEquiv (𝟙_ D) (𝟙_ C) (η I)) {L : C}
  (l : E.obj (T.obj₁⟦(1 : ℤ)⟧) ≅ S.obj L)

/-- **The triangle of the unit**, from a triangle in another category. -/
def unitTriangleOf : UnitTriangle adj where
  fibre := E.obj T.obj₁
  degree := L
  incl := E.map T.mor₁ ≫ a.hom
  connecting := b.inv ≫ E.map T.mor₃ ≫ (E.commShiftIso (1 : ℤ)).hom.app _
  mem := isomorphic_distinguished _ (E.map_distinguished T hT) _
    (Triangle.isoMk _ _ (Iso.refl _) a.symm b.symm
      ((assoc _ _ _).trans ((congrArg _ a.hom_inv_id).trans ((comp_id _).trans (id_comp _).symm)))
      ((Iso.comp_inv_eq b).2 (((assoc _ _ _).trans ((congrArg _ h).trans
        (a.inv_hom_id_assoc _))).symm))
      ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (comp_id _)))
  cofibreIso := (E.commShiftIso (1 : ℤ)).symm.app _ ≪≫ l

theorem comp_boundary_unitTriangleOf :
    b.hom ≫ (unitTriangleOf adj hT a b h l).boundary = E.map T.mor₃ ≫ l.hom := by
  simp [UnitTriangle.boundary, unitTriangleOf]

end SatakeTheory.MainEquivalence

end
