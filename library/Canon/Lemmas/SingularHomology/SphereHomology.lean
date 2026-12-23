import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Singular homology of spheres

The singular homology of the standard spheres
`S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, for Mathlib's singular homology
functor `AlgebraicTopology.singularHomologyFunctor` with coefficients in an object `A` of an
abelian category with coproducts:

* `AlgebraicTopology.isZero_singularHomologyFunctor_sphere`: `H_k(S^d; A) = 0` for `k ≠ 0, d`;
* `AlgebraicTopology.nonempty_singularHomologyFunctor_sphere_iso`: `H_d(S^d; A) ≅ A` for `d ≠ 0`;
* `AlgebraicTopology.nonempty_singularHomologyFunctor_zero_sphere_iso`: `H_0(S^d; A) ≅ A` for
  `d ≠ 0`;
* `AlgebraicTopology.nonempty_singularHomologyFunctor_zero_sphere_zero_iso`:
  `H_0(S^0; A) ≅ A ⊞ A`.

For coefficients in a module `M` over a ring these read `Subsingleton`, `≃ₗ[R] M` and
`≃ₗ[R] M × M` (`subsingleton_singularHomology_sphere`, `nonempty_singularHomology_sphere_linearEquiv`,
`nonempty_singularHomology_zero_sphere_linearEquiv`,
`nonempty_singularHomology_zero_sphere_zero_linearEquiv`).

The proof is the usual induction on `d`: the sphere `S^(d+1)` is covered by the complements `U`,
`V` of two antipodal points, which are contractible, and `U ∩ V` is homotopy equivalent to `S^d`.
For such a cover the Mayer-Vietoris sequence gives `H_(n+1)(X) ≅ H_n(U ∩ V)` for `n ≠ 0`
(`SingularHomology.isIso_mayerVietorisδ`) and identifies `H_1(X)` with the kernel of the
augmentation `H_0(U ∩ V) ⟶ A` (`SingularHomology.mayerVietoris_exact_singularHomology₀ε`); this
kernel is `A` for the two-point space `S^0` and zero for a path-connected space.
-/

universe v u

open CategoryTheory Limits SingularHomology

namespace AlgebraicTopology

section Sphere

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (A : C)

/-- The zero-dimensional sphere has exactly two path components. -/
theorem exists_zerothHomotopy_sphere_zero :
    ∃ a b : ZerothHomotopy (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)),
      a ≠ b ∧ ∀ c, c = a ∨ c = b := by
  have := EuclideanSpace.discreteTopology_sphere_zero
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨Quotient.mk _ v, Quotient.mk _ (-v), ?_, ?_⟩
  · intro h
    have hj : Joined v (-v) := Quotient.exact h
    exact ne_neg_of_mem_unit_sphere ℝ v hj.eq_of_totallyDisconnectedSpace
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      rcases Metric.eq_or_eq_neg_of_finrank_eq_one finrank_euclideanSpace_fin v x with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])

/-- The homology of the standard spheres in positive degrees, both cases at once. -/
theorem singularHomologyFunctor_sphere_aux (d : ℕ) : ∀ k : ℕ, k ≠ 0 →
    (k ≠ d → IsZero (((singularHomologyFunctor C k).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))) ∧
    (k = d → Nonempty (((singularHomologyFunctor C k).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ≅ A)) := by
  induction d with
  | zero =>
    intro k hk
    have := EuclideanSpace.discreteTopology_sphere_zero
    exact ⟨fun _ => isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C k A
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) hk, fun h => absurd h hk⟩
  | succ d ih =>
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hUV := Metric.interior_compl_singleton_union_interior_compl_neg_sphere v
    have := Metric.contractibleSpace_sphere_compl_singleton v
    have := Metric.contractibleSpace_sphere_compl_singleton (-v)
    obtain ⟨e⟩ := EuclideanSpace.nonempty_homotopyEquiv_sphere_compl_pair d v
    have hU : ∀ n, n ≠ 0 → IsZero (((singularHomologyFunctor C n).obj A).obj
        (TopCat.of ↥({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))) :=
      fun n hn => isZero_singularHomologyFunctor_of_contractibleSpace A hn _
    have hV : ∀ n, n ≠ 0 → IsZero (((singularHomologyFunctor C n).obj A).obj
        (TopCat.of ↥({-v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)))) :=
      fun n hn => isZero_singularHomologyFunctor_of_contractibleSpace A hn _
    cases m with
    | zero =>
      have hε := singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom e.toFun) A
      have hiso : IsIso (((singularHomologyFunctor C 0).obj A).map (TopCat.ofHom e.toFun)) :=
        (singularHomologyIsoOfHomotopyEquiv A 0 e).isIso_hom
      cases d with
      | zero =>
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have := mono_mayerVietorisδ A _ _ hUV 0 (hU 1 one_ne_zero) (hV 1 one_ne_zero)
        have hK := (mayerVietoris_exact_singularHomology₀ε A _ _ hUV).fIsKernel
        obtain ⟨a, b, hab, hc⟩ := exists_zerothHomotopy_sphere_zero
        obtain ⟨i, w, ⟨hi⟩⟩ := exists_isLimit_kernelFork_singularHomology₀ε
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) A hab hc
        exact KernelFork.nonempty_iso_of_isLimit hε.symm hK
          (KernelFork.isLimitOfIsoComp hi
            (((singularHomologyFunctor C 0).obj A).map (TopCat.ofHom e.toFun)))
      | succ d =>
        refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
        have := EuclideanSpace.pathConnectedSpace_sphere d
        have hmono : Mono ((TopCat.of ↥(({v}ᶜ : Set (Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (d + 1 + 1 + 1))) 1)) ∩ {-v}ᶜ)).singularHomology₀ε A) := by
          rw [← hε]
          infer_instance
        have := mono_mayerVietorisδ A _ _ hUV 0 (hU 1 one_ne_zero) (hV 1 one_ne_zero)
        refine IsZero.of_mono_eq_zero (mayerVietorisδ A _ _ hUV 0) ?_
        rw [← cancel_mono ((TopCat.of ↥(({v}ᶜ : Set (Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (d + 1 + 1 + 1))) 1)) ∩ {-v}ᶜ)).singularHomology₀ε A),
          zero_comp]
        exact mayerVietorisδ_comp_singularHomology₀ε A _ _ hUV
    | succ m =>
      have := isIso_mayerVietorisδ A _ _ hUV (m + 1) (hU _ (Nat.succ_ne_zero _))
        (hV _ (Nat.succ_ne_zero _)) (hU _ (Nat.succ_ne_zero _)) (hV _ (Nat.succ_ne_zero _))
      have i := asIso (mayerVietorisδ A _ _ hUV (m + 1)) ≪≫
        singularHomologyIsoOfHomotopyEquiv A (m + 1) e
      obtain ⟨h₁, h₂⟩ := ih (m + 1) (Nat.succ_ne_zero _)
      refine ⟨fun h => (h₁ (by omega)).of_iso i, fun h => ?_⟩
      obtain ⟨j⟩ := h₂ (Nat.succ.inj h)
      exact ⟨i ≪≫ j⟩

variable {A} in
/-- **Homology of spheres**: the singular homology of the sphere `S^d` vanishes in every degree
other than `0` and `d`. -/
theorem isZero_singularHomologyFunctor_sphere {k d : ℕ} (hk : k ≠ 0) (hkd : k ≠ d) :
    IsZero (((singularHomologyFunctor C k).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
  (singularHomologyFunctor_sphere_aux A d k hk).1 hkd

/-- **Homology of spheres**: for `d ≠ 0` the singular homology of the sphere `S^d` in degree `d`
is the coefficient object. -/
theorem nonempty_singularHomologyFunctor_sphere_iso {d : ℕ} (hd : d ≠ 0) :
    Nonempty (((singularHomologyFunctor C d).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ≅ A) :=
  (singularHomologyFunctor_sphere_aux A d d hd).2 rfl

/-- For `d ≠ 0` the zeroth singular homology of the sphere `S^d` is the coefficient object. -/
theorem nonempty_singularHomologyFunctor_zero_sphere_iso {d : ℕ} (hd : d ≠ 0) :
    Nonempty (((singularHomologyFunctor C 0).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ≅ A) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have := EuclideanSpace.pathConnectedSpace_sphere d
  exact ⟨asIso ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)
    ).singularHomology₀ε A)⟩

/-- The zeroth singular homology of the two-point sphere `S^0` is the sum of two copies of the
coefficient object. -/
theorem nonempty_singularHomologyFunctor_zero_sphere_zero_iso :
    Nonempty (((singularHomologyFunctor C 0).obj A).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) ≅ A ⊞ A) := by
  have := EuclideanSpace.discreteTopology_sphere_zero
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv : -v ≠ v := (ne_neg_of_mem_unit_sphere ℝ v).symm
  have hx : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1, x = v ∨ x = -v :=
    Metric.eq_or_eq_neg_of_finrank_eq_one finrank_euclideanSpace_fin v
  classical
  let j : (∐ fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => A) ≅ A ⊞ A :=
    { hom := Sigma.desc fun x => if x = v then biprod.inl else biprod.inr
      inv := biprod.desc (Sigma.ι (fun _ => A) v) (Sigma.ι (fun _ => A) (-v))
      hom_inv_id := by
        ext x
        rcases hx x with rfl | rfl
        · simp
        · simp [hv]
      inv_hom_id := by
        ext <;> simp [hv] }
  exact ⟨singularHomologyFunctorZeroOfTotallyDisconnectedSpace C A
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) ≪≫ j⟩

end Sphere

section Module

variable {R : Type u} [Ring R] (M : ModuleCat.{v} R)

variable {M} in
/-- The singular homology of the sphere `S^d` with coefficients in a module vanishes in every
degree other than `0` and `d`. -/
theorem subsingleton_singularHomology_sphere {k d : ℕ} (hk : k ≠ 0) (hkd : k ≠ d) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{v} R) k).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
  ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_sphere hk hkd)

/-- For `d ≠ 0` the singular homology of the sphere `S^d` in degree `d` with coefficients in a
module `M` is `M`. -/
theorem nonempty_singularHomology_sphere_linearEquiv {d : ℕ} (hd : d ≠ 0) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{v} R) d).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) ≃ₗ[R] M) :=
  (nonempty_singularHomologyFunctor_sphere_iso M hd).map Iso.toLinearEquiv

/-- For `d ≠ 0` the zeroth singular homology of the sphere `S^d` with coefficients in a module
`M` is `M`. -/
theorem nonempty_singularHomology_zero_sphere_linearEquiv {d : ℕ} (hd : d ≠ 0) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{v} R) 0).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) ≃ₗ[R] M) :=
  (nonempty_singularHomologyFunctor_zero_sphere_iso M hd).map Iso.toLinearEquiv

/-- The zeroth singular homology of the two-point sphere `S^0` with coefficients in a module `M`
is `M × M`. -/
theorem nonempty_singularHomology_zero_sphere_zero_linearEquiv :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{v} R) 0).obj M).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1))) ≃ₗ[R] M × M) :=
  (nonempty_singularHomologyFunctor_zero_sphere_zero_iso M).map fun i =>
    (i ≪≫ ModuleCat.biprodIsoProd M M).toLinearEquiv

end Module

end AlgebraicTopology
