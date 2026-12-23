import Canon.Lemmas.RefinedNotions.SatakeTorus.Kuenneth
import Mathlib.CategoryTheory.Simple

/-!
# Equivariant D-modules on the Grassmannian of a torus are sums of delta modules

A basis of the values of an equivariant D-module at the rational points makes it a finite sum of
delta modules, and these are the simple objects.

## Main results

* `RefinedNotions.TorusDModule.exists_isColimit_delta`: every object is a finite sum of delta modules.
* `RefinedNotions.TorusDModule.simple_iff`: the simple objects are the delta modules.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits LanglandsStatement StatementNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

/-- An object with exactly one map for each family of maps from the summands is their sum. -/
theorem nonempty_isColimit_of_existsUnique {C : Type*} [Category* C] {J : Type*} {X : J → C} {A : C}
    (i : ∀ j, X j ⟶ A)
    (h : ∀ (B : C) (f : ∀ j, X j ⟶ B), ∃! φ : A ⟶ B, ∀ j, i j ≫ φ = f j) :
    Nonempty (IsColimit (Cofan.mk A i)) :=
  ⟨Cofan.IsColimit.mk _ (fun t => (h t.pt t.inj).choose)
    (fun t => (h t.pt t.inj).choose_spec.1) fun t m hm => (h t.pt t.inj).choose_spec.2 m hm⟩

variable {k : Type u} [Field k]

/-- A family of spaces that are almost all zero has finitely many basis vectors. -/
theorem finite_sigma_finrank {ι : Type u} (V : ι → ModuleCat.{u} k)
    (h : {y | Nontrivial (V y)}.Finite) : Finite (Σ y, Fin (Module.finrank k (V y))) := by
  have := h.to_subtype
  refine Finite.of_surjective
    (fun j : Σ y : {y | Nontrivial (V y)}, Fin (Module.finrank k (V y)) => ⟨j.1.1, j.2⟩) ?_
  rintro ⟨y, m⟩
  exact ⟨⟨⟨y, Module.nontrivial_of_finrank_pos (R := k) (Fin.pos m)⟩, m⟩, rfl⟩

/-- A linear map given on a basis, as a map of modules. -/
theorem existsUnique_hom_basis {V W : ModuleCat.{u} k} {ι : Type*} (b : Module.Basis ι k V)
    (w : ι → W) : ∃! f : V ⟶ W, ∀ m, f.hom (b m) = w m :=
  ⟨ModuleCat.ofHom (b.constr k w), b.constr_basis k w, fun _ hf =>
    ModuleCat.hom_ext (b.ext fun m => (hf m).trans (b.constr_basis k w m).symm)⟩

/-- A linear map to a line that is not zero is surjective. -/
theorem surjective_of_ne_zero {V L : ModuleCat.{u} k} (e : k ≃ₗ[k] L) {f : V ⟶ L} (hf : f ≠ 0) :
    Function.Surjective f.hom := by
  have h : e.symm.toLinearMap ∘ₗ f.hom ≠ 0 := fun h => hf <| ModuleCat.hom_ext <|
    LinearMap.ext fun v => e.symm.injective ((LinearMap.congr_fun h v).trans (map_zero e.symm).symm)
  exact (EquivLike.comp_surjective f.hom e.symm).1 (LinearMap.surjective h)

/-- A linear map from a line that is not zero is injective. -/
theorem injective_of_line {V L : ModuleCat.{u} k} (e : k ≃ₗ[k] L) {f : L ⟶ V}
    (hf : f.hom (e 1) ≠ 0) : Function.Injective f.hom := by
  refine (injective_iff_map_eq_zero f.hom).2 fun v hv => ?_
  obtain ⟨c, rfl⟩ := e.surjective v
  rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul] at hv
  rw [(smul_eq_zero.1 hv).resolve_right hf, map_zero]

variable [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]

/-- Maps out of an object are given on the basis vectors of its values. -/
theorem existsUnique_hom_of_basis {A B : TorusDModule k M} {n : TorusGrassmannianPoints k M → ℕ}
    (b : ∀ y, Module.Basis (Fin (n y)) k (rationalValue A.crystal y))
    (w : ∀ y, Fin (n y) → rationalValue B.crystal y) :
    ∃! φ : A ⟶ B, ∀ y m, ((TorusDModule.fibre y).map φ).hom (b y m) = w y m := by
  choose f hf hf' using fun y => existsUnique_hom_basis (b y) (w y)
  refine ⟨homOfValues f, fun y m => ?_, fun ψ hψ => Subtype.ext (crystalHom_ext _ fun y => ?_)⟩
  · rw [map_homOfValues]
    exact hf y m
  · exact (hf' y _ (hψ y)).trans (map_homOfValues f y).symm

/-- The delta modules of a basis of the values of an object make it their sum. -/
theorem nonempty_isColimit_of_basis {A : TorusDModule k M} {n : TorusGrassmannianPoints k M → ℕ}
    (b : ∀ y, Module.Basis (Fin (n y)) k (rationalValue A.crystal y))
    {X : (Σ y, Fin (n y)) → TorusDModule k M} (g : ∀ j, rationalValue (X j).crystal j.1)
    (hg : ∀ j (B : TorusDModule k M), Function.Bijective fun φ : X j ⟶ B =>
      ((TorusDModule.fibre j.1).map φ).hom (g j)) (i : ∀ j, X j ⟶ A)
    (hi : ∀ j, ((TorusDModule.fibre j.1).map (i j)).hom (g j) = b j.1 j.2) :
    Nonempty (IsColimit (Cofan.mk A i)) := by
  refine nonempty_isColimit_of_existsUnique i fun B f => ?_
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_hom_of_basis b fun y m =>
    ((TorusDModule.fibre y).map (f ⟨y, m⟩)).hom (g ⟨y, m⟩)
  have h (φ : A ⟶ B) (j : Σ y, Fin (n y)) : i j ≫ φ = f j ↔
      ((TorusDModule.fibre j.1).map φ).hom (b j.1 j.2) =
        ((TorusDModule.fibre j.1).map (f j)).hom (g j) := by
    rw [← hi j, ← (hg j B).1.eq_iff]
    rfl
  exact ⟨φ, fun j => (h φ j).2 (hφ j.1 j.2), fun ψ hψ => hφ' ψ fun y m => (h ψ ⟨y, m⟩).1 (hψ _)⟩

/-- **Every equivariant D-module on the affine Grassmannian of a torus is a finite sum of delta
modules.** -/
theorem exists_isColimit_delta (A : TorusDModule k M) :
    ∃ (J : Type u) (_ : Finite J) (X : J → TorusDModule k M) (i : ∀ j, X j ⟶ A),
      (∀ j, ∃ y, X j = delta y) ∧ Nonempty (IsColimit (Cofan.mk A i)) := by
  obtain ⟨hfin, hsupp, -⟩ := isTorusSatakeFamily_rationalValue A
  have (y : TorusGrassmannianPoints k M) : Module.Finite k (rationalValue A.crystal y) := hfin y
  let b (y : TorusGrassmannianPoints k M) := Module.finBasis k (rationalValue A.crystal y)
  have h (j : Σ y, Fin (Module.finrank k (rationalValue A.crystal y))) :
      ∃ (D : TorusDModule k M) (_ : D = delta j.1) (g : rationalValue D.crystal j.1),
        (∀ B : TorusDModule k M, Function.Bijective fun φ : D ⟶ B =>
          ((TorusDModule.fibre j.1).map φ).hom g) ∧
        ∃ i : D ⟶ A, ((TorusDModule.fibre j.1).map i).hom g = b j.1 j.2 :=
    ⟨delta j.1, rfl, deltaValueEquiv j.1 1, fun B => (deltaCorepresents j.1).homEquiv.bijective,
      deltaDesc (b j.1 j.2), map_deltaDesc _⟩
  choose X hX g hg i hi using h
  exact ⟨_, finite_sigma_finrank _ hsupp, X, i, fun j => ⟨j.1, hX j⟩,
    nonempty_isColimit_of_basis b g hg i hi⟩

/-! ### Simple objects -/

/-- The values of a monomorphism are injective. -/
theorem injective_fibre_map {A B : TorusDModule k M} (φ : A ⟶ B) [Mono φ]
    (y : TorusGrassmannianPoints k M) : Function.Injective ((TorusDModule.fibre y).map φ).hom :=
  fun v w h => by
    have h' : deltaDesc v ≫ φ = deltaDesc w ≫ φ := delta_hom_ext <|
      (congrArg ((TorusDModule.fibre y).map φ).hom (map_deltaDesc v)).trans <| h.trans
        (congrArg ((TorusDModule.fibre y).map φ).hom (map_deltaDesc w)).symm
    exact (map_deltaDesc v).symm.trans ((congrArg (fun ψ : delta y ⟶ A =>
      (TorusDModule.fibre y).map ψ (deltaValueEquiv y 1)) ((cancel_mono φ).1 h')).trans
        (map_deltaDesc w))

/-- Maps of D-modules agree when their values at the rational points do. -/
theorem hom_ext_fibre {A B : TorusDModule k M} {φ ψ : A ⟶ B}
    (h : ∀ y, (TorusDModule.fibre y).map φ = (TorusDModule.fibre y).map ψ) : φ = ψ :=
  Subtype.ext (crystalHom_ext _ h)

/-- The map with zero values. -/
def zeroHom (A B : TorusDModule k M) : A ⟶ B :=
  homOfValues fun _ => 0

theorem fibre_map_zeroHom (A B : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    (TorusDModule.fibre y).map (zeroHom A B) = 0 :=
  map_homOfValues (A := A) (B := B) (fun _ => 0) y

variable (k M) in
/-- The category has zero morphisms. -/
theorem nonempty_hasZeroMorphisms : Nonempty (HasZeroMorphisms (TorusDModule k M)) :=
  ⟨{  zero := fun A B => ⟨zeroHom A B⟩
      comp_zero := fun {A B} f C => hom_ext_fibre fun y => by
        rw [Functor.map_comp]
        exact (congrArg (_ ≫ ·) (fibre_map_zeroHom B C y)).trans
          (comp_zero.trans (fibre_map_zeroHom A C y).symm)
      zero_comp := fun A {B C} f => hom_ext_fibre fun y => by
        rw [Functor.map_comp]
        exact (congrArg (· ≫ _) (fibre_map_zeroHom A B y)).trans
          (zero_comp.trans (fibre_map_zeroHom A C y).symm) }⟩

variable [HasZeroMorphisms (TorusDModule k M)]

/-- The zero morphism is the map with zero values. -/
theorem zeroHom_eq_zero (A B : TorusDModule k M) : zeroHom A B = 0 := by
  have h : zeroHom A B ≫ (0 : B ⟶ B) = zeroHom A B := hom_ext_fibre fun y => by
    rw [Functor.map_comp, fibre_map_zeroHom, zero_comp]
  rw [← h, comp_zero]

/-- A monomorphism to a delta module that is not zero is an isomorphism. -/
theorem isIso_of_mono_of_ne {A : TorusDModule k M} {y : TorusGrassmannianPoints k M}
    (φ : A ⟶ delta y) [Mono φ] (h : φ ≠ 0) : IsIso φ := by
  have hz {z : TorusGrassmannianPoints k M} (hz : z ≠ y) :
      Subsingleton ((TorusDModule.fibre z).obj (delta (k := k) y)) := subsingleton_delta hz
  have hy : (TorusDModule.fibre y).map φ ≠ 0 := fun h0 => by
    refine h ((hom_ext_fibre fun z => ?_).trans (zeroHom_eq_zero A (delta y)))
    rw [fibre_map_zeroHom]
    rcases eq_or_ne z y with rfl | hzy
    · exact h0
    · have := hz hzy
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  refine isIso_of_isIso_values φ fun z => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨injective_fibre_map φ z, ?_⟩
  rcases eq_or_ne z y with rfl | hzy
  · exact surjective_of_ne_zero (deltaValueEquiv z) hy
  · have := hz hzy
    exact fun w => ⟨0, Subsingleton.elim _ _⟩

/-- The zero morphism has zero values. -/
theorem fibre_map_zero (A B : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    (TorusDModule.fibre y).map (0 : A ⟶ B) = 0 := by
  rw [← zeroHom_eq_zero, fibre_map_zeroHom]

/-- A map from a delta module that is not zero is a monomorphism. -/
theorem mono_of_ne {A : TorusDModule k M} {y : TorusGrassmannianPoints k M} (φ : delta y ⟶ A)
    (h : φ ≠ 0) : Mono φ := by
  have hφ (z : TorusGrassmannianPoints k M) : Mono ((TorusDModule.fibre z).map φ) := by
    refine (ModuleCat.mono_iff_injective _).2 ?_
    rcases eq_or_ne z y with rfl | hz
    · refine injective_of_line (deltaValueEquiv z) fun h0 => h (delta_hom_ext (h0.trans ?_))
      rw [fibre_map_zero]
      rfl
    · have : Subsingleton ((TorusDModule.fibre z).obj (delta (k := k) y)) := subsingleton_delta hz
      exact Function.injective_of_subsingleton _
  exact ⟨fun g g' hg => hom_ext_fibre fun z => (cancel_mono ((TorusDModule.fibre z).map φ)).1 <| by
    rw [← Functor.map_comp, ← Functor.map_comp, hg]⟩

/-- **The simple objects are the delta modules.** -/
theorem simple_iff (A : TorusDModule k M) : Simple A ↔ ∃ y, Nonempty (A ≅ delta y) := by
  refine ⟨fun hA => ?_, fun ⟨y, ⟨i⟩⟩ => ?_⟩
  · obtain ⟨y, v, hv⟩ : ∃ y, ∃ v : (TorusDModule.fibre y).obj A, v ≠ 0 := by
      by_contra! h0
      refine id_nonzero A ((hom_ext_fibre fun y => ?_).trans (zeroHom_eq_zero A A))
      exact ModuleCat.hom_ext (LinearMap.ext fun v => by rw [h0 y v, map_zero, map_zero])
    have h : deltaDesc v ≠ 0 := fun h0 => hv ?_
    · have := mono_of_ne _ h
      have := isIso_of_mono_of_nonzero h
      exact ⟨y, ⟨(asIso (deltaDesc v)).symm⟩⟩
    · have h1 := map_deltaDesc v
      rw [h0, fibre_map_zero] at h1
      exact h1.symm
  · have : Simple (delta (k := k) y) := ⟨fun {B} φ _ => ⟨fun _ h0 => ?_, isIso_of_mono_of_ne φ⟩⟩
    · exact Simple.of_iso i
    · have h1 : 𝟙 (delta (k := k) y) = 0 :=
        (IsIso.inv_hom_id φ).symm.trans ((congrArg (inv φ ≫ ·) h0).trans comp_zero)
      have h2 : deltaValueEquiv (k := k) y 1 = 0 :=
        congrArg (fun f => f.hom (deltaValueEquiv y 1)) <|
          ((TorusDModule.fibre y).map_id _).symm.trans <|
            (congrArg (TorusDModule.fibre y).map h1).trans (fibre_map_zero _ _ y)
      exact one_ne_zero ((deltaValueEquiv (k := k) y).injective (h2.trans (map_zero _).symm))

end RefinedNotions.TorusDModule

end
