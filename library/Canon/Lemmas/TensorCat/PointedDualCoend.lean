import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.PointedFiber
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The coend of `X ⊗ X∨` for the pointed category of a bicharacter

The pointed category `TensorCat.Pointed b` of an abelian group `G` with scalars in `R` has no
direct sums, and the coend `∫ X ⊗ X∨` is a direct sum of copies of the unit, one for each
element of `G`.

* `TensorCat.Pointed.isDualCoend_fiber`: in `R`-modules, the coend is the free module on `G`,
  with the basis vectors as the morphisms `i_L`.
* `TensorCat.Pointed.not_isDualCoend_id`: when `G` has two elements and `R` is not the zero
  ring, no object of the pointed category is the coend.
-/

universe u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory

/-- In `R`-modules the coend `∫ X ⊗ X∨` of the pointed category is the free module on `G`,
the direct sum of one copy of `R` for each object, and `i_L` is the basis vector of the
degree of `L`. -/
theorem isDualCoend_fiber :
    IsDualCoend (fiber b) (ModuleCat.of R (G →₀ R))
      fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg) := by
  refine ⟨fun A B f => fiber_map_comp_eq_of_deg
    (fun L : Pointed b => (ModuleCat.ofHom (Finsupp.lsingle L.deg) :
      (fiber b).obj (L ⊗ (ᘁL : Pointed b)) ⟶ ModuleCat.of R (G →₀ R)))
    (fun A B h => congrArg (fun x : G => ModuleCat.ofHom (Finsupp.lsingle (M := R) x)) h) f,
    fun Z g _ => ?_⟩
  let g' : G → R →ₗ[R] Z := fun x => (g ⟨x⟩).hom
  refine ⟨ModuleCat.ofHom (Finsupp.lsum R g'), fun L => ?_, fun a ha => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    exact Finsupp.lsum_single R g' L.deg r
  · refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun x => LinearMap.ext fun r => ?_)
    have h1 : a.hom (Finsupp.single x r) = g' x r :=
      congrArg (fun p : (fiber b).obj ((⟨x⟩ : Pointed b) ⊗ (ᘁ(⟨x⟩ : Pointed b) : Pointed b)) ⟶
        Z => p.hom r) (ha ⟨x⟩)
    exact h1.trans (Finsupp.lsum_single R g' x r).symm

/-- When `G` has two different elements and `R` is not the zero ring, no object of the pointed
category is the coend `∫ X ⊗ X∨`: the coend lies outside the category. -/
theorem not_isDualCoend_id [Nontrivial R] {x y : G} (hxy : x ≠ y) (F : Pointed b)
    (i : ∀ L : Pointed b, (𝟭 (Pointed b)).obj (L ⊗ (ᘁL : Pointed b)) ⟶ F) :
    ¬ IsDualCoend (𝟭 (Pointed b)) F i := by
  classical
  intro h
  have key : ∀ z : G, ∃ a : F ⟶ 𝟙_ (Pointed b), ∀ L : Pointed b,
      scalar (i L) * scalar a = if L.deg = z then 1 else 0 := by
    intro z
    let g : ∀ L : Pointed b, L ⊗ (ᘁL : Pointed b) ⟶ 𝟙_ (Pointed b) :=
      fun L => ofScalar (if L.deg = z then 1 else 0) (by simp)
    obtain ⟨a, ha, -⟩ := h.2 g fun A B f =>
      whiskerRight_comp_eq_of_deg g (fun A B hAB => by simp [g, hAB]) f
    exact ⟨a, fun L => by simpa [g] using congrArg scalar (ha L)⟩
  obtain ⟨a, ha⟩ := key x
  obtain ⟨c, hc⟩ := key y
  have h1 := ha ⟨x⟩
  have h2 := ha ⟨y⟩
  have h3 := hc ⟨y⟩
  simp only [if_true] at h1 h3
  rw [if_neg (Ne.symm hxy)] at h2
  have h4 : scalar a = 0 := by
    calc scalar a = scalar (i ⟨y⟩) * scalar c * scalar a := by rw [h3, one_mul]
      _ = scalar (i ⟨y⟩) * scalar a * scalar c := by ring
      _ = 0 := by rw [h2, zero_mul]
  rw [h4, mul_zero] at h1
  exact zero_ne_one h1

end Pointed

end TensorCat
