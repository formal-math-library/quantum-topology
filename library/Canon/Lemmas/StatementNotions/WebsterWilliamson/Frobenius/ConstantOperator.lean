import Canon.Lemmas.StatementNotions.WebsterWilliamson.EmptyWord
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Purity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms

/-!
# The operator on the cohomology of a space

If the Frobenius map multiplies the cohomology of degree `d` by `r ^ d`, the operator on the
hypercohomology of the constant sheaf does so.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

universe w

/-- The image of an endomorphism of all degrees and the morphisms to the shifts of `E`. -/
theorem map_between_transport {C : Type*} [Category* C] [HasShift C ℤ] {E : C} {Φ : C ⥤ C}
    [Φ.CommShift ℤ] (e : Φ.obj E ≅ E) {d s s' : ℤ} (a : ShiftedHom E E d)
    (h : s + d = s') : Φ.map (between a h) ≫ shiftBack e.hom s' =
      shiftBack e.hom s ≫ between (transport Φ e a) h := by
  have h₁ := (shiftFunctorAdd' C d s s' (by lia)).inv.naturality e.hom
  have h₂ : (shiftFunctor C s).map e.hom ≫ (shiftFunctor C s).map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
  dsimp at h₁
  rw [shiftBack, shiftBack, ← Category.assoc, map_between]
  simp only [between, transport, Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂]

/-- If an endofunctor multiplies the endomorphisms of degree `d` of an object by `r ^ d`, an
operator that fixes a universal element multiplies by powers of `r`. -/
theorem map_shiftBack_eq_zpow_smul {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {k : Type*} [Field k] [Linear k C]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] {F : C ⥤ ModuleCat.{w} k} [F.Additive] [F.Linear k]
    {E : C} {Φ : C ⥤ C} [Φ.CommShift ℤ] {θ : F ⟶ Φ ⋙ F} (e : Φ.obj E ≅ E) {r : k}
    (he : ∀ (d : ℤ) (a : ShiftedHom E E d), transport Φ e a = r ^ d • a) {m : ℤ} {u : F.obj (E⟦m⟧)}
    (hu : ∀ X, Function.Surjective fun f : E⟦m⟧ ⟶ X ↦ F.map f u)
    (h : F.map (shiftBack e.hom m) (θ.app _ u) = u) (s : ℤ) (x : F.obj (E⟦s⟧)) :
    F.map (shiftBack e.hom s) (θ.app _ x) = r ^ (s - m) • x := by
  have hF {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
      F.map g (F.map f x) = F.map (f ≫ g) x :=
    (ConcreteCategory.congr_hom (F.map_comp f g) x).symm
  obtain ⟨g, rfl⟩ := hu _ x
  have hs : m + (s - m) = s := by lia
  obtain ⟨a, rfl⟩ := (bijective_between hs).2 g
  have h₁ := ConcreteCategory.congr_hom (θ.naturality (between a hs)) u
  refine (congrArg (F.map (shiftBack e.hom s)) h₁).trans ((hF _ _ _).trans ?_)
  rw [map_between_transport e a hs, he]
  refine (hF _ _ _).symm.trans ((congrArg (F.map _) h).trans ?_)
  have h₂ : between (r ^ (s - m) • a) hs = r ^ (s - m) • between a hs := by simp [between]
  rw [h₂, F.map_smul]
  rfl

/-- An operator that comes from a map `σ` by a transformation comes from every map that is
isomorphic to `σ`. -/
theorem comp_map_eq_of_comp_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {Φ : C ⥤ C}
    (θ : F ⟶ Φ ⋙ F) {Y Y' : C} {V : D} {T : V ⟶ V} {i : V ⟶ F.obj Y} {σ : Φ.obj Y ⟶ Y}
    {σ' : Φ.obj Y' ⟶ Y'} {c : Y ⟶ Y'} (h : T ≫ i = i ≫ θ.app Y ≫ F.map σ)
    (hc : σ ≫ c = Φ.map c ≫ σ') :
    T ≫ i ≫ F.map c = (i ≫ F.map c) ≫ θ.app Y' ≫ F.map σ' := by
  have h₁ := θ.naturality c
  dsimp at h₁
  rw [reassoc_of% h, ← F.map_comp, hc, F.map_comp, Category.assoc, reassoc_of% h₁]

attribute [local instance] sheafLinear

/-- If the classes of degree zero are the scalars, so are the endomorphisms of the shifts of the
constant sheaf. -/
theorem exists_eq_smul_id_shift {k : Type} [CommRing k]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)] {X : TopCat.{0}}
    (hX : ∀ b : CohomologyClass k X 0, ∃ c : k, c • oneClass k X = b) (m : ℤ)
    (f : (constantPlus k X)⟦m⟧ ⟶ (constantPlus k X)⟦m⟧) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (shiftFunctor _ m).map_surjective f
  obtain ⟨c, rfl⟩ := exists_eq_smul_id hX g
  exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

theorem eq_of_apply_smul_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : Module.End k V) {u v : V} {c : k} (hu : u ≠ 0) (huv : u = c • v) (h : S u = u) :
    S v = v := by
  subst huv
  rw [map_smul] at h
  exact smul_right_injective V (left_ne_zero_of_smul hu) h

/-- Let a map of a space multiply the classes of degree `d` by `r ^ d`. Then operators that come
from the inverse image of the shifts of the constant sheaf are multiplications by powers of `r`, if
one of them fixes a nonzero element. -/
theorem eq_zpow_smul_id_of_exists_trans {k : Type} [Field k]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)] {X : TopCat.{0}}
    {φ : X ⟶ X} {r : k} (hφ : ∀ (d : ℤ) (a : CohomologyClass k X d), pullClass φ a = r ^ d • a)
    (hX : ∀ b : CohomologyClass k X 0, ∃ c : k, c • oneClass k X = b)
    {F : DPlus k X ⥤ ModuleCat.{0} k} [F.Additive] [F.Linear k] {m : ℤ}
    (hF : HasUniversalElement F ((constantPlus k X)⟦m⟧)) {V : ℤ → ModuleCat.{0} k}
    {T : ∀ s, V s ⟶ V s} (h : ∃ θ : F ⟶ inverseImagePlus k φ ⋙ F, ∀ s,
      ∃ j : V s ≅ F.obj ((constantPlus k X)⟦s⟧),
        T s ≫ j.hom = j.hom ≫ θ.app _ ≫ F.map (shiftBack (pullConstantIso φ).hom s))
    (hT : ∃ u : V m, u ≠ 0 ∧ T m u = u) (s : ℤ) : T s = r ^ (s - m) • 𝟙 (V s) := by
  obtain ⟨θ, h⟩ := h
  obtain ⟨u, hu, hu'⟩ := hT
  obtain ⟨v, hv⟩ := hF
  have h₁ : F.map (shiftBack (pullConstantIso φ).hom m) (θ.app _ v) = v := by
    obtain ⟨i, hi⟩ := h m
    obtain ⟨f, hf⟩ := (hv _).2 (i.hom u)
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_shift hX _ f
    have h₂ : (F.map (c • 𝟙 ((constantPlus k X)⟦m⟧))).hom v = c • v := by
      rw [F.map_smul, F.map_id]
      rfl
    have h₃ := ConcreteCategory.congr_hom hi u
    exact eq_of_apply_smul_eq ((θ.app _ ≫ F.map (shiftBack (pullConstantIso φ).hom m)).hom)
      (fun h ↦ hu (i.toLinearEquiv.injective (h.trans (map_zero _).symm))) (hf.symm.trans h₂)
      (h₃.symm.trans (congrArg i.hom hu'))
  obtain ⟨j, hj⟩ := h s
  rw [← cancel_mono j.hom, hj]
  ext x
  refine (map_shiftBack_eq_zpow_smul (pullConstantIso φ) hφ (fun X ↦ (hv X).2) h₁ s
    (j.hom x)).trans ?_
  simp

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X : TopCat.{0}} (φ : X ⟶ X)

/-- The operator on the hypercohomology of the shifts of the constant sheaf, by the inverse image.
-/
theorem exists_hypercohomology_constant_iso (t : ℤ) :
    ∃ θ : hypercohomologyPlus X t ⟶ inverseImagePlus ℂ φ ⋙ hypercohomologyPlus X t, ∀ s : ℤ,
      ∃ j : (hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _).obj
          (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))⟦s⟧) ≅
        (hypercohomologyPlus X t).obj ((constantPlus ℂ X)⟦s⟧),
        (hypercohomologyOperator φ t).app _ ≫ j.hom = j.hom ≫ θ.app _ ≫
          (hypercohomologyPlus X t).map (shiftBack (pullConstantIso φ).hom s) := by
  obtain ⟨i, θ, h⟩ := exists_hypercohomology_trans φ t
  refine ⟨θ, fun s ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forgetPlus_constant_shift_iso φ s
  refine ⟨i.app _ ≪≫ (hypercohomologyPlus X t).mapIso c, ?_⟩
  exact comp_map_eq_of_comp_eq θ (h _) hc

/-- The operator on the hypercohomology of the shifts of the constant sheaf. -/
theorem hypercohomologyOperator_constant [Nonempty X] {r : ℂ}
    (hφ : ∀ (d : ℤ) (a : CohomologyClass ℂ X d), pullClass φ a = r ^ d • a)
    (hX : ∀ b : CohomologyClass ℂ X 0, ∃ c : ℂ, c • oneClass ℂ X = b) (t s : ℤ) :
    (hypercohomologyOperator φ t).app
      (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))⟦s⟧) = r ^ (s - -t) • 𝟙 _ :=
  eq_zpow_smul_id_of_exists_trans hφ hX (hasUniversalElement_hypercohomology ℂ X t)
    (V := fun s ↦ (hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _).obj
      (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))⟦s⟧))
    (T := fun _ ↦ (hypercohomologyOperator φ t).app _)
    (exists_hypercohomology_constant_iso φ t) (exists_operator_constant_eq φ t) s

end WebsterWilliamson.FrobeniusSheaf
