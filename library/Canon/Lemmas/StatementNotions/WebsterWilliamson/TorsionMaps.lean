import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedMaps
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Objects with torsion maps

The objects such that powers of a number `c` kill the maps from an object `X` to their shifts form
a triangulated subcategory. If `c` is invertible on `X`, then there are no such maps, and the cone
of a map from `X` has the same maps to these objects as its target.

## Main definitions

* `WebsterWilliamson.torsionMaps X c`: the subcategory.

## Main result

* `WebsterWilliamson.exists_exact_maps`: exact sequences for the cone of a map from `X`.
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section

variable (X : D) (c : ℕ)

/-- The objects such that powers of `c` kill the maps from `X` to their shifts. -/
def torsionMaps : ObjectProperty D := fun Y ↦ ∀ (n : ℤ) (f : X ⟶ Y⟦n⟧), ∃ m : ℕ, c ^ m • f = 0

instance : (torsionMaps X c).IsStableUnderRetracts where
  of_retract r h n f := by
    let r' := r.map (shiftFunctor D n)
    obtain ⟨m, hm⟩ := h n (f ≫ r'.i)
    exact ⟨m, by rw [← Category.comp_id f, ← r'.retract, ← Category.assoc,
      ← Preadditive.nsmul_comp, hm, zero_comp]⟩

instance : (torsionMaps X c).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun n _ ↦
    ⟨0, ((shiftFunctor D n).map_isZero (isZero_zero _)).eq_of_tgt _ _⟩⟩
  isStableUnderShiftBy a := ⟨fun Y hY n f ↦ by
    obtain ⟨m, hm⟩ := hY (a + n) (f ≫ (shiftFunctorAdd D a n).inv.app Y)
    exact ⟨m, (cancel_mono ((shiftFunctorAdd D a n).inv.app Y)).1
      (((Preadditive.nsmul_comp ..).trans hm).trans zero_comp.symm)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n f ↦ by
    have hT := Triangle.shift_distinguished T hT n
    obtain ⟨m, hm⟩ := h₃ n (f ≫ ((Triangle.shiftFunctor D n).obj T).mor₂)
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (c ^ m • f)
      ((Preadditive.nsmul_comp ..).trans hm)
    obtain ⟨r, hr⟩ := h₁ n g
    refine ⟨r + m, ?_⟩
    rw [pow_add, mul_smul]
    exact (congrArg (c ^ r • ·) hg).trans (((Preadditive.nsmul_comp ..).symm.trans
      (congrArg (· ≫ _) hr)).trans zero_comp)

end

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (Q : C ⥤ D) [Q.Additive]
  [Q.CommShift ℤ] {c : ℕ} {X Y : C}

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
theorem torsionMaps_of_faithful [Q.Faithful] (h : torsionMaps (Q.obj X) c (Q.obj Y)) :
    torsionMaps X c Y := fun n f ↦ by
  obtain ⟨m, hm⟩ := h n (Q.map f ≫ (Q.commShiftIso n).hom.app Y)
  refine ⟨m, Q.map_injective ((cancel_mono ((Q.commShiftIso n).hom.app Y)).1 ?_)⟩
  rw [Functor.map_nsmul, Preadditive.nsmul_comp, hm, Functor.map_zero, zero_comp]

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- If powers of `c` kill the maps from `X` to the objects that a localisation kills, then the
localisation preserves the objects such that powers of `c` kill the maps to their shifts. -/
theorem torsionMaps_map [IsTriangulated C] {P : ObjectProperty C} [P.IsTriangulated]
    [Q.IsLocalization P.trW] (h : ∀ ⦃N⦄ (f : X ⟶ N), P N → ∃ m : ℕ, c ^ m • f = 0)
    (hY : torsionMaps X c Y) : torsionMaps (Q.obj X) c (Q.obj Y) := fun n f ↦ by
  obtain ⟨m, g, hg⟩ := exists_map_eq_smul Q h (f ≫ (Q.commShiftIso n).inv.app Y)
  obtain ⟨r, hr⟩ := hY n g
  refine ⟨r + m, (cancel_mono ((Q.commShiftIso n).inv.app Y)).1 ?_⟩
  rw [Preadditive.nsmul_comp, pow_add, mul_smul, ← hg, ← Functor.map_nsmul, hr, Functor.map_zero,
    zero_comp]

end

variable {R : Type*} [Ring R] [Linear R D] [∀ n : ℤ, (shiftFunctor D n).Linear R]

/-- Let `Y` be the cone of an endomorphism `s` of `P`, and `Z` the cone of a map from `X` to `Y`. If
there are no maps from `X` to the shifts of an object, then the maps from `Z` to them have exact
sequences with those from `P` and the maps that `s` induces. -/
theorem exists_exact_maps {X Y Z P L : D} {i : X ⟶ Y} {π : Y ⟶ Z} {s : P ⟶ P} {g : P ⟶ Y} {h h'}
    (hT : Triangle.mk i π h ∈ distTriang D) (hT' : Triangle.mk s g h' ∈ distTriang D)
    (hX : ∀ (a : ℤ) (f : X ⟶ L⟦a⟧), f = 0) {a b : ℤ} (hab : a + 1 = b) :
    ∃ (δ : (P ⟶ L⟦a⟧) →ₗ[R] (Z ⟶ L⟦b⟧)) (ε : (Z ⟶ L⟦b⟧) →ₗ[R] (P ⟶ L⟦b⟧)),
      Function.Exact (Linear.leftComp R (L⟦a⟧) s) δ ∧ Function.Exact δ ε ∧
        Function.Exact ε (Linear.leftComp R (L⟦b⟧) s) := by
  let σ := (shiftFunctorAdd' D a 1 b hab).app L
  have hπ : Function.Bijective (Linear.leftComp R (L⟦b⟧) π) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Triangle.yoneda_exact₃ _ hT x hx
      obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (y ≫ σ.hom)
      have : y = 0 := (cancel_mono σ.hom).1 (hz.symm.trans ((congrArg _ (hX a z)).trans
        ((Functor.map_zero _ _ _).trans zero_comp.symm)))
      exact (congrArg (_ ≫ ·) this).trans comp_zero
    · obtain ⟨y, rfl⟩ := Triangle.yoneda_exact₂ _ hT x (hX b _)
      exact ⟨y, rfl⟩
  let e := LinearEquiv.ofBijective _ hπ
  let β : (P ⟶ L⟦a⟧) →ₗ[R] (Y ⟶ L⟦b⟧) :=
    { toFun x := h' ≫ (shiftFunctor D (1 : ℤ)).map x ≫ σ.inv
      map_add' x y := by simp
      map_smul' r x := by simp }
  have h₁ : Function.Exact (Linear.leftComp R (L⟦a⟧) s) β := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT')
        ((shiftFunctor D (1 : ℤ)).map x)
        ((cancel_mono σ.inv).1 ((Category.assoc _ _ _).trans (Eq.trans hx zero_comp.symm)))
      obtain ⟨y, rfl⟩ : ∃ z : P ⟶ L⟦a⟧, (shiftFunctor D (1 : ℤ)).map z = y :=
        (shiftFunctor D (1 : ℤ)).map_surjective y
      refine ⟨-y, (shiftFunctor D (1 : ℤ)).map_injective (Eq.trans ?_ hy.symm)⟩
      change (shiftFunctor D (1 : ℤ)).map (s ≫ (-y)) =
        (-(shiftFunctor D (1 : ℤ)).map s) ≫ (shiftFunctor D (1 : ℤ)).map y
      simp
    · rintro ⟨y, rfl⟩
      have h : h' ≫ (shiftFunctor D (1 : ℤ)).map s = 0 := comp_distTriang_mor_zero₃₁ _ hT'
      change h' ≫ (shiftFunctor D (1 : ℤ)).map (s ≫ y) ≫ σ.inv = 0
      rw [Functor.map_comp, Category.assoc, reassoc_of% h, zero_comp]
  have h₂ : Function.Exact β (Linear.leftComp R (L⟦b⟧) g) := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := Triangle.yoneda_exact₃ _ hT' x hx
      obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (y ≫ σ.hom)
      exact ⟨z, congrArg (h' ≫ ·) ((Iso.comp_inv_eq σ).2 hz)⟩
    · rintro ⟨y, rfl⟩
      have h : g ≫ h' = 0 := comp_distTriang_mor_zero₂₃ _ hT'
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)
  have h₃ : Function.Exact (Linear.leftComp R (L⟦b⟧) g) (Linear.leftComp R (L⟦b⟧) s) := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := Triangle.yoneda_exact₂ _ hT' x hx
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      have h : s ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)
  exact ⟨e.symm.toLinearMap ∘ₗ β, Linear.leftComp R (L⟦b⟧) g ∘ₗ e.toLinearMap,
    h₁.comp_injective e.symm e.symm.injective (map_zero e.symm),
      fun x ↦ (h₂ (e x)).trans (exists_congr fun y ↦ e.symm_apply_eq.symm.trans .rfl),
        fun x ↦ (h₃ x).trans
          ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, (congrArg _ (e.apply_symm_apply y)).trans hy⟩,
            fun ⟨y, hy⟩ ↦ ⟨e y, hy⟩⟩⟩

end WebsterWilliamson
