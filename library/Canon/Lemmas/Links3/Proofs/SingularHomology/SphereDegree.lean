import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Published3.SingularHomology.SphereDegree

/-!
# The degree of a map of spheres

The proofs use the degree of a continuous map `f : Sⁿ → Sⁿ` for every `n`, with the value `0` if
there is no degree or more than one. For `n > 0` it is the official degree. For `n = 0` only the
identity has a degree, which is `1`.

## Main results

* `isSphereDegree_iff`, `sphereDegree_eq`: the spheres of positive dimension.
* `isSphereDegree_zero_iff`, `sphereDegree_zero`: the sphere `S⁰`.
-/

open CategoryTheory Metric

namespace Published3.Links.SphereDegree

section Pos

variable {n : ℕ} (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))

/-- On a sphere of positive dimension the integers `d` such that `f` has degree `d` are the official
ones. -/
theorem isSphereDegree_iff (d : ℤ) :
    TopCat.IsSphereDegree (n := n + 1) (TopCat.ofHom f) d ↔ IsSphereDegree f d :=
  ModuleCat.hom_ext_iff.trans LinearMap.ext_iff

/-- On a sphere of positive dimension the degree is the official one. -/
theorem sphereDegree_eq :
    TopCat.sphereDegree (n := n + 1) (TopCat.ofHom f) = sphereDegree f := by
  have hf : IsSphereDegree f (sphereDegree f) := (exists_isSphereDegree f).choose_spec
  obtain ⟨i⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℤ ℤ) n.succ_ne_zero
  let e : (TopCat.singularHomology ℤ (n + 1)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ≃+ ℤ := i.toAddEquiv
  have hu (d : ℤ) (hd : IsSphereDegree f d) : d = sphereDegree f := by
    have h := congrArg e ((hd (e.symm 1)).symm.trans (hf (e.symm 1)))
    rw [map_zsmul, map_zsmul, e.apply_symm_apply] at h
    simpa using h
  have h : ∃! d, TopCat.IsSphereDegree (n := n + 1) (TopCat.ofHom f) d :=
    ⟨sphereDegree f, (isSphereDegree_iff f _).2 hf,
      fun d hd => hu d ((isSphereDegree_iff f d).1 hd)⟩
  rw [TopCat.sphereDegree, dif_pos h]
  exact hu _ ((isSphereDegree_iff f _).1 h.exists.choose_spec)

end Pos

section Zero

variable (f : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))

/-- On `S⁰` only the identity has a degree, and its degree is `1`. -/
theorem isSphereDegree_zero_iff (d : ℤ) :
    TopCat.IsSphereDegree (n := 0) (TopCat.ofHom f) d ↔ f = ContinuousMap.id _ ∧ d = 1 := by
  have := EuclideanSpace.discreteTopology_sphere_zero
  let e := AlgebraicTopology.singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ)
    (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
  constructor
  · intro h
    have hx (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
        Finsupp.single (ZerothHomotopy.mk (f x)) (1 : ℤ) =
          Finsupp.single (ZerothHomotopy.mk x) d := by
      apply e.symm.injective
      refine (AlgebraicTopology.singularHomologyZeroLinearEquiv_symm_single_map
        (ModuleCat.of ℤ ℤ) f x (1 : ℤ)).symm.trans
          ((congrArg (fun φ => φ.hom (e.symm (Finsupp.single (ZerothHomotopy.mk x) (1 : ℤ))))
            h).trans ?_)
      refine (map_zsmul e.symm d _).symm.trans (congrArg e.symm ?_)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hx' (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      (Finsupp.single_eq_single_iff _ _ _ _).1 (hx x)
    refine ⟨ContinuousMap.ext fun x => ?_, ?_⟩
    · exact ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
        ((hx' x).resolve_right fun h => one_ne_zero h.1).1
    · exact ((hx' ⟨EuclideanSpace.single 0 1, by simp⟩).resolve_right
        fun h => one_ne_zero h.1).2.symm
  · rintro ⟨rfl, rfl⟩
    exact ((TopCat.singularHomology ℤ 0).map_id _).trans (one_smul _ _).symm

open Classical in
/-- On `S⁰` the degree is `1` for the identity and `0` for the other maps. -/
theorem sphereDegree_zero :
    TopCat.sphereDegree (n := 0) (TopCat.ofHom f) = if f = ContinuousMap.id _ then 1 else 0 := by
  split_ifs with hf
  · have h : ∃! d, TopCat.IsSphereDegree (n := 0) (TopCat.ofHom f) d :=
      ⟨1, (isSphereDegree_zero_iff f 1).2 ⟨hf, rfl⟩,
        fun d hd => ((isSphereDegree_zero_iff f d).1 hd).2⟩
    rw [TopCat.sphereDegree, dif_pos h]
    exact ((isSphereDegree_zero_iff f _).1 h.exists.choose_spec).2
  · rw [TopCat.sphereDegree, dif_neg]
    exact fun h => hf ((isSphereDegree_zero_iff f _).1 h.exists.choose_spec).1

end Zero

end Published3.Links.SphereDegree
