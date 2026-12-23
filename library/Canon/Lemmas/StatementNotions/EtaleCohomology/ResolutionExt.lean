import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact functors that keep the maps to an acyclic resolution

Let `U` be an exact functor and `i : P' ⟶ U P` a map. If the maps from `P` to the objects of a
resolution of `M` are the maps from `P'` to their images, and these objects have no higher
extensions by `P` and `P'`, then the extensions of `M` by `P` are those of `U M` by `P'`.

## Main definitions

* `EtaleCohomology.restrictExt`: the extensions of `U M` by `P'` that come from those of `M` by `P`.

## Main results

* `EtaleCohomology.RightResolution.bijective_restrictExt`
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {P : A} {P' : B} (i : P' ⟶ U.obj P)

/-- The image of an extension under an exact functor, restricted along a map. -/
def restrictExt (M : A) (n : ℕ) : Ext P M n →+ Ext P' (U.obj M) n :=
  ((Ext.mk₀ i).precomp (U.obj M) (zero_add n)).comp (U.mapExtAddHom P M n)

theorem restrictExt_apply (M : A) (n : ℕ) (x : Ext P M n) :
    restrictExt U i M n x = (Ext.mk₀ i).comp (x.mapExactFunctor U) (zero_add n) :=
  rfl

theorem restrictExt_mk₀ {M : A} (f : P ⟶ M) :
    restrictExt U i M 0 (Ext.mk₀ f) = Ext.mk₀ (i ≫ U.map f) := by
  rw [restrictExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

theorem restrictExt_comp {M M' : A} {a b n : ℕ} (x : Ext P M a) (y : Ext M M' b) (h : a + b = n) :
    restrictExt U i M' n (x.comp y h) = (restrictExt U i M a x).comp (y.mapExactFunctor U) h := by
  rw [restrictExt_apply, restrictExt_apply, Ext.mapExactFunctor_comp, Ext.comp_assoc]
  lia

theorem restrictExt_comp_extClass {S : ShortComplex A} (hS : S.ShortExact) {n : ℕ}
    (x : Ext P S.X₃ n) : restrictExt U i S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (restrictExt U i S.X₃ n x).comp (hS.map_of_exact U).extClass rfl := by
  rw [restrictExt_comp, Ext.mapExactFunctor_extClass]
  rfl

variable {U i} in
/-- Isomorphic objects. -/
theorem bijective_restrictExt_of_iso {M M' : A} (e : M ≅ M') {n : ℕ}
    (h : Function.Bijective (restrictExt U i M n)) :
    Function.Bijective (restrictExt U i M' n) := by
  refine (Function.Bijective.of_comp_iff _ (bijective_comp_mk₀ P n e.hom)).1 ?_
  convert (bijective_comp_mk₀ P' n (U.map e.hom)).comp h using 1
  exact funext fun x ↦ by
    rw [Function.comp_apply, restrictExt_comp, Ext.mapExactFunctor_mk₀]
    rfl

namespace RightResolution

variable {U i}

/-- An exact functor that keeps the maps to an acyclic resolution keeps the extensions. -/
theorem bijective_restrictExt {M : A} (K : RightResolution M)
    (h : ∀ m, Function.Bijective fun f : P ⟶ K.X m ↦ i ≫ U.map f)
    (hP : ∀ (m n : ℕ) (x : Ext P (K.X m) (n + 1)), x = 0)
    (hP' : ∀ (m n : ℕ) (x : Ext P' (U.obj (K.X m)) (n + 1)), x = 0) (n : ℕ) :
    Function.Bijective (restrictExt U i M n) := by
  induction n generalizing M with
  | zero =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      rw [restrictExt_mk₀, Ext.mk₀_eq_zero_iff] at hx
      rw [Ext.mk₀_eq_zero_iff, ← cancel_mono K.ι, zero_comp]
      refine (h 0).1 ?_
      simp only [U.map_comp, reassoc_of% hx, zero_comp, U.map_zero, comp_zero]
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      obtain ⟨f, hf : i ≫ U.map f = g ≫ U.map K.ι⟩ := (h 0).2 (g ≫ U.map K.ι)
      have hf' : f ≫ K.d 0 = 0 := (h 1).1 (by
        dsimp only
        rw [U.map_comp, reassoc_of% hf, ← U.map_comp, K.ι_d, U.map_zero, comp_zero, U.map_zero,
          comp_zero])
      refine ⟨Ext.mk₀ (K.exact_ι.lift f hf'), (restrictExt_mk₀ ..).trans (congrArg Ext.mk₀ ?_)⟩
      rw [← cancel_mono (U.map K.ι), Category.assoc, ← U.map_comp, K.exact_ι.lift_f, hf]
  | succ n ih =>
    have h' := ih (K := K.tail) (fun m ↦ h (m + 1)) (fun m ↦ hP (m + 1)) fun m ↦ hP' (m + 1)
    have hs (y : Ext P' (U.obj (K.X 0)) n) : ∃ x, restrictExt U i (K.X 0) n x = y := by
      cases n with
      | zero =>
        obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
        exact ((h 0).2 g).imp' Ext.mk₀ fun f hf ↦ (restrictExt_mk₀ ..).trans (congrArg _ hf)
      | succ n => exact ⟨0, (map_zero _).trans (hP' 0 n y).symm⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ P K.shortExact_head x (hP 0 n _) rfl
      replace hx := (restrictExt_comp_extClass U i K.shortExact_head y).symm.trans hx
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ P' (K.shortExact_head.map_of_exact U) _ rfl hx
      obtain ⟨z, rfl⟩ := hs z
      have : z.comp (Ext.mk₀ K.head.g) (add_zero n) = y := h'.1 (by
        rw [restrictExt_comp, Ext.mapExactFunctor_mk₀]
        exact hz)
      rw [← this, Ext.comp_assoc_of_second_deg_zero, K.shortExact_head.comp_extClass, Ext.comp_zero]
    · obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ P' (K.shortExact_head.map_of_exact U) y
        (hP' 0 n _) rfl
      obtain ⟨y, rfl⟩ := h'.2 y
      exact ⟨_, restrictExt_comp_extClass U i K.shortExact_head y⟩

end RightResolution

end StatementNotions.EtaleCohomology
