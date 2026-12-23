import Canon.Lemmas.MainEquivalence.StackBundles.Frames
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of a vector bundle inside another one

A frame of a vector bundle gives linear forms on the vector bundles inside it.  At a point over a
field, some of them are coordinates.

## Main definitions

* `LanglandsStatement.StackBundle.coordinatesIn`: the linear forms.

## Main results

* `LanglandsStatement.StackBundle.exists_surjective_coordinatesIn`
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

/-- **As many coordinates as the dimension of a subspace says** are coordinates on it. -/
theorem Module.Basis.exists_surjective_coordinates {F M N : Type*} [Field F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] [AddCommGroup N] [Module F N] {κ : Type*} [Finite κ]
    (b : Module.Basis κ F N) {E : M →ₗ[F] N} (hE : Function.Injective E) {a : ℕ}
    (ha : Module.finrank F M = a) :
    ∃ j : Fin a → κ, Function.Surjective (LinearMap.pi fun i => b.coord (j i) ∘ₗ E) := by
  let l (i : κ) : Module.Dual F M := b.coord i ∘ₗ E
  obtain ⟨I, j, hj, hs, hl⟩ := exists_linearIndependent' F l
  have := _root_.Finite.of_injective j hj
  have := Fintype.ofFinite I
  have h : Function.Injective (LinearMap.pi fun i => l (j i)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => (injective_iff_map_eq_zero _).1 hE v
      (b.ext_elem fun i => ?_)
    have h : Submodule.span F (Set.range l) ≤ LinearMap.ker (Module.Dual.eval F M v) := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun hv i
    exact (h (Submodule.subset_span ⟨i, rfl⟩)).trans (by simp)
  have hI : Fintype.card I = a := le_antisymm
    (hl.fintype_card_le_finrank.trans (Subspace.dual_finrank_eq.trans ha).le)
    (by simpa [ha] using LinearMap.finrank_le_finrank_of_injective h)
  let e := (Fintype.equivFinOfCardEq hI).symm
  refine ⟨j ∘ e, fun z => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [ha, hI])).1 h (z ∘ e.symm)
  exact ⟨v, funext fun i => (congrFun hv (e i)).trans (congrArg z (e.symm_apply_apply i))⟩

namespace LanglandsStatement.StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a r : ℕ} (K : StackBundle X a)
  (V : StackBundle X r) {E : ∀ x : X.obj, K.module x →ₗ[X.p.obj x] V.module x}
  (hE : ∀ {x y : X.obj} (f : x ⟶ y) (v : K.module x), E y (K.map f v) = V.map f (E x v))

/-- Coordinates in frames are natural. -/
theorem basis_repr_map {x y : X.obj} (f : x ⟶ y) (v : V.frames.obj x) (w : V.module x) (i : Fin r) :
    (V.basis (V.frames.map f v)).repr (V.map f w) i = (X.p.map f).hom ((V.basis v).repr w i) := by
  have h : V.map f w = ∑ i, (X.p.map f).hom ((V.basis v).repr w i) •
      V.basis (V.frames.map f v) i := by
    conv_lhs => rw [← (V.basis v).sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun i _ => ((V.map f).map_smulₛₗ _ _).trans ?_
    rw [basis_apply, basis_apply]
    rfl
  rw [h, Module.Basis.repr_sum_self]

variable {K V} in
/-- Some coordinates of a map of bundles in a frame of the target. -/
def coordinatesIn {x : X.obj} (l : K.module x →ₗ[X.p.obj x] V.module x) (v : V.frames.obj x)
    (j : Fin a → Fin r) : K.module x →ₗ[X.p.obj x] Fin a → X.p.obj x :=
  LinearMap.pi fun i => (V.basis v).coord (j i) ∘ₗ l

include hE in
/-- These coordinates are natural. -/
theorem coordinatesIn_map {x y : X.obj} (f : x ⟶ y) (v : V.frames.obj x) {v' : V.frames.obj y}
    (h : V.frames.map f v = v') (j : Fin a → Fin r) (w : K.module x) :
    coordinatesIn (E y) v' j (K.map f w) = (X.p.map f).hom ∘ coordinatesIn (E x) v j w := by
  subst h
  refine funext fun i => ?_
  change (V.basis _).repr (E y (K.map f w)) (j i) = _
  rw [hE]
  exact V.basis_repr_map f v _ _

/-- **Some coordinates of a frame are coordinates** of a bundle inside, over a field. -/
theorem exists_surjective_coordinatesIn {x : X.obj} (hx : IsField (X.p.obj x))
    {l : K.module x →ₗ[X.p.obj x] V.module x} (hl : Function.Injective l) (v : V.frames.obj x) :
    ∃ j, Function.Surjective (coordinatesIn l v j) := by
  let _ := hx.toField
  refine (V.basis v).exists_surjective_coordinates hl ?_
  have h := K.rankAtStalk_eq x ⊥
  rwa [Module.rankAtStalk_eq_finrank_of_free] at h

end LanglandsStatement.StackBundle

end
