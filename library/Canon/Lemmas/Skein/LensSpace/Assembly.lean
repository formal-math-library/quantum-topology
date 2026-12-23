import Canon.Lemmas.Skein.LensSpace.Presentation
import Canon.Skein.TorusThreaded

/-!
# Gluing two solid tori along the thickened torus: the algebra

Let `Φ` be a surjective linear map from the skein algebra of the torus onto a module `N`, to be
thought of as induced by the inclusion of a thickened torus in a three-manifold that is the union
of two open solid tori.  Suppose that the kernel of `Φ` is the sum of the kernel of the map `s`
induced by the inclusion in the first solid torus, which is the left ideal `J` of Frohman and
Gelca, and of the kernel of the inclusion in the second one, which is `s` after the map `Γ` of
the skein algebra induced by the inverse `(-q p; b -a)` of the gluing matrix `(a p; b q)`.  Then
`N` is the skein module of the lens space in the presentation of Frohman and Gelca.

The skein algebra of the torus enters through any isomorphism `Υ` onto the symmetric part of the
quantum torus which sends `(m, n)_T` to `e (m, n) + e (-m, -n)`.

Main results:

* `Skein.mem_map_torusGluing_iff`: the image of `J` under the gluing map is the preimage of `J`
  under the gluing map of the inverse matrix.
* `Skein.exists_lensSkein_linearEquiv_of_torus`: the isomorphism of the skein module of the lens
  space with `N`.
-/

namespace Skein

open QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ}

/-- For a gluing matrix `(a p; b q)` of determinant `-1`, an element of the skein algebra of the
torus lies in the image of the left ideal of the solid torus under the gluing map exactly when
the gluing map of the inverse matrix `(-q p; b -a)` sends it into the left ideal. -/
theorem mem_map_torusGluing_iff (hdet : a * q - b * p = -1)
    (k : symmetricSubalgebra A detForm) :
    k ∈ ((solidTorusIdeal R A).restrictScalars R).map (torusGluing R A a b p q) ↔
      torusGluing R A (-q) b p (-a) k ∈ solidTorusIdeal R A := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h : torusGluing R A (-q) b p (-a) (torusGluing R A a b p q j) = j := by
      refine torusGluing_torusGluing R A ?_ j
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    rw [h]
    exact hj
  · intro hk
    exact ⟨_, hk, torusGluing_torusGluing_inv R A hdet k⟩

variable (Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R A ≃ₐ[R]
    symmetricSubalgebra (R := R) A detForm)
  (hΥ : ∀ m n : ℤ, Υ (torusThreaded R A (m, n)) = threaded A detForm (m, n))

include hΥ in
/-- **The skein module of a union of two solid tori.**  Let `Φ` be a surjective linear map from
the skein algebra of the torus onto a module `N`, let `s` be a linear map whose kernel is the left
ideal of the solid torus, and let `Γ` be a linear map of the skein algebra of the torus that fixes
the unit and sends `(m, n)_T` to `(-q m + p n, b m - a n)_T`, as the inverse of a gluing matrix
`(a p; b q)` of determinant `-1` does.  If the kernel of `Φ` is the sum of the kernels of `s` and
of `s ∘ Γ`, then `N` is isomorphic to the skein module of the lens space in the presentation of
Frohman and Gelca, the image under `Φ` of an element of the skein algebra of the torus being its
class `1 ⊗ k` pushed into the second solid torus. -/
theorem exists_lensSkein_linearEquiv_of_torus (hdet : a * q - b * p = -1)
    {N V : Type*} [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    (Φ : SkeinAlgebra Surface.torusOrientation R A →ₗ[R] N) (hΦ : Function.Surjective Φ)
    (s : SkeinAlgebra Surface.torusOrientation R A →ₗ[R] V)
    (hs : ∀ x, s x = 0 ↔ Υ x ∈ solidTorusIdeal R A)
    (Γ : SkeinAlgebra Surface.torusOrientation R A →ₗ[R]
      SkeinAlgebra Surface.torusOrientation R A) (hΓ1 : Γ 1 = 1)
    (hΓ : ∀ m n : ℤ, Γ (torusThreaded R A (m, n))
      = torusThreaded R A (-q * m + p * n, b * m + -a * n))
    (hker : LinearMap.ker Φ = LinearMap.ker s ⊔ LinearMap.ker (s ∘ₗ Γ)) :
    ∃ e : LensSkein R A a b p q ≃ₗ[R] N, ∀ x, e (lensClass R A a b p q (Υ x)) = Φ x := by
  have hsymm : ∀ m n : ℤ, Υ.symm (threaded A detForm (m, n)) = torusThreaded R A (m, n) :=
    fun m n => (Υ.symm_apply_eq).mpr (hΥ m n).symm
  -- the map `Γ` is the gluing map of the inverse matrix
  have hΥΓ : ∀ x, Υ (Γ x) = torusGluing R A (-q) b p (-a) (Υ x) := by
    have h : Υ.toLinearMap ∘ₗ Γ ∘ₗ Υ.symm.toLinearMap = torusGluing R A (-q) b p (-a) := by
      apply LinearMap.ext_on (span_threaded_pair R A)
      rintro k (rfl | ⟨z, rfl⟩)
      · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, hΓ1,
          torusGluing_one]
      · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
        rw [show z = (z.1, z.2) from rfl, hsymm, hΓ, hΥ, torusGluing_threaded]
    intro x
    have h' := congrArg (fun f => f (Υ x)) h
    simpa using h'
  have hker' : LinearMap.ker (Φ ∘ₗ Υ.symm.toLinearMap) = lensIdeal R A a b p q := by
    ext k
    rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← LinearMap.mem_ker,
      hker, lensIdeal]
    constructor
    · intro hk
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hk
      have e : k = Υ y + Υ z := by rw [← map_add, hyz, AlgEquiv.apply_symm_apply]
      rw [e]
      refine Submodule.add_mem_sup ((hs y).mp hy) ?_
      rw [mem_map_torusGluing_iff R A hdet, ← hΥΓ]
      exact (hs (Γ z)).mp hz
    · intro hk
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hk
      rw [← hyz, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · exact LinearMap.mem_ker.mpr ((hs _).mpr (by rwa [AlgEquiv.apply_symm_apply]))
      · rw [LinearMap.mem_ker, LinearMap.comp_apply]
        refine (hs _).mpr ?_
        rw [hΥΓ, AlgEquiv.apply_symm_apply]
        exact (mem_map_torusGluing_iff R A hdet z).mp hz
  obtain ⟨e, he⟩ := exists_lensSkein_linearEquiv R A hdet (Φ ∘ₗ Υ.symm.toLinearMap)
    (hΦ.comp Υ.symm.surjective) hker'
  refine ⟨e, fun x => ?_⟩
  rw [he, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]

end Skein
