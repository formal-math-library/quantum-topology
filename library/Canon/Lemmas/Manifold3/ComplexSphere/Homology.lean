import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.CWComplex.CellularComparison

/-!
# The homology of the unit sphere of `ℂ²`

The unit sphere of `ℂ²` is homeomorphic to the unit sphere of Euclidean four-space, so its
integral singular homology vanishes in degrees one and two and is infinite cyclic in degree
three. The rotations `(z, w) ↦ (a z, b w)` are homotopic to the identity and act trivially on
homology; a homeomorphism of the sphere acts on the third homology by a sign.
-/

open Metric AlgebraicTopology CategoryTheory

namespace Manifold3.ComplexSphere

/-- The unit sphere of `ℂ²` is path-connected. -/
theorem pathConnectedSpace : PathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  have h : IsPathConnected (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    refine isPathConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_real]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- The integral singular homology of the unit sphere of `ℂ²` is that of the unit sphere of
Euclidean four-space, to which it is homeomorphic. -/
private theorem nonempty_homology_linearEquiv_real (n : ℕ) :
    Nonempty ((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology n
      ≃ₗ[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)))) :=
  nonempty_homeomorph_real_sphere.map fun e =>
    singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n e

/-- The first integral homology of the unit sphere of `ℂ²` vanishes. -/
theorem subsingleton_homology_one :
    Subsingleton
      ((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 1) := by
  obtain ⟨e⟩ := nonempty_homology_linearEquiv_real 1
  have h := subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := 1) (d := 3) (by norm_num) (by norm_num)
  exact e.toEquiv.subsingleton

/-- The second integral homology of the unit sphere of `ℂ²` vanishes. -/
theorem subsingleton_homology_two :
    Subsingleton
      ((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 2) := by
  obtain ⟨e⟩ := nonempty_homology_linearEquiv_real 2
  have h := subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := 2) (d := 3) (by norm_num) (by norm_num)
  exact e.toEquiv.subsingleton

/-- The third integral homology of the unit sphere of `ℂ²` is infinite cyclic. -/
theorem nonempty_homology_three_linearEquiv :
    Nonempty ((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3
      ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_homology_linearEquiv_real 3
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 3) (by norm_num)
  exact ⟨(e.trans f).trans ULift.moduleEquiv⟩

/-- The rotation by the points `exp (t α)` and `exp (t β)` of the circle depends continuously on
the time `t` and on the point of the sphere. -/
private theorem continuous_rot_exp (α β : ℝ) :
    Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      rot (Circle.exp ((p.1 : ℝ) * α)) (Circle.exp ((p.1 : ℝ) * β)) p.2 := by
  rw [continuous_induced_rng, ← (PiLp.homeomorph 2 (fun _ : Fin 2 => ℂ)).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  have hx : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (p.2 : EuclideanSpace ℂ (Fin 2)) i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
      (continuous_subtype_val.comp continuous_snd)
  have hexp : ∀ γ : ℝ, Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      ((Circle.exp ((p.1 : ℝ) * γ) : Circle) : ℂ) := fun γ =>
    continuous_subtype_val.comp (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  fin_cases i
  · exact (hexp α).mul hx
  · exact (hexp β).mul hx

/-- The rotations `(z, w) ↦ (a z, b w)` of the unit sphere of `ℂ²` act trivially on its integral
homology: they are homotopic to the identity. -/
theorem homologyMap_rot (a b : Circle) (n : ℕ)
    (c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology n) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ
      ((rot a b : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
      n).hom c = c := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  have hhom : ContinuousMap.Homotopic
      (ContinuousMap.id (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
      ((rot (Circle.exp α) (Circle.exp β) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
    ⟨{ toFun := fun p => rot (Circle.exp ((p.1 : ℝ) * α)) (Circle.exp ((p.1 : ℝ) * β)) p.2
       continuous_toFun := continuous_rot_exp α β
       map_zero_left := fun x => by
        show rot (Circle.exp ((0 : ℝ) * α)) (Circle.exp ((0 : ℝ) * β)) x = x
        rw [zero_mul, zero_mul, Circle.exp_zero, rot_one_one]
       map_one_left := fun x => by
        show rot (Circle.exp ((1 : ℝ) * α)) (Circle.exp ((1 : ℝ) * β)) x = _
        rw [one_mul, one_mul]
        rfl }⟩
  have h := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) n
    (X := TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    (f := TopCat.ofHom (ContinuousMap.id (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
    (g := TopCat.ofHom ((rot (Circle.exp α) (Circle.exp β) :
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
        C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
    hhom
  have h1 := CategoryTheory.Functor.map_id
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
    (TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
  exact congrArg (fun φ => φ.hom c) (h.symm.trans h1)

/-- A homeomorphism of the unit sphere of `ℂ²` acts on its third integral homology by a
sign. -/
theorem homologyMap_homeomorph_eq_or_eq_neg
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (∀ c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3,
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
        3).hom c = c) ∨
    (∀ c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3,
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
        3).hom c = -c) := by
  obtain ⟨φ⟩ := nonempty_homology_three_linearEquiv
  -- the maps induced by `H` and by its inverse are inverse to each other
  have hcomp : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (H.symm :
        C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (H :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) =
      𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    congr 1
    exact TopCat.hom_ext (ContinuousMap.ext fun x => H.apply_symm_apply x)
  obtain ⟨F, hF⟩ : ∃ F : (singularChainComplexB ℤ
      (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3 →ₗ[ℤ]
      (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3,
      F = (HomologicalComplex.homologyMap (singularChainMap ℤ
        (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
        3).hom := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (singularChainComplexB ℤ
      (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3 →ₗ[ℤ]
      (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3,
      G = (HomologicalComplex.homologyMap (singularChainMap ℤ
        (H.symm :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
        3).hom := ⟨_, rfl⟩
  have hFG : ∀ c, F (G c) = c := by
    intro c
    rw [hF, hG]
    exact congrArg (fun ψ => ψ.hom c) hcomp
  rw [← hF]
  -- a linear endomorphism of an infinite cyclic group is the multiplication by an integer
  have key : ∀ (L : (singularChainComplexB ℤ
      (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3 →ₗ[ℤ]
      (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3)
      (c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3),
      φ (L c) = φ c * φ (L (φ.symm 1)) := by
    intro L c
    have hc : c = φ c • φ.symm 1 := by
      apply φ.injective
      rw [map_zsmul, φ.apply_symm_apply]
      simp
    calc φ (L c) = φ (L (φ c • φ.symm 1)) := by rw [← hc]
      _ = φ c • φ (L (φ.symm 1)) := by rw [map_zsmul, map_zsmul]
      _ = φ c * φ (L (φ.symm 1)) := by simp
  have huv : φ (F (φ.symm 1)) * φ (G (φ.symm 1)) = 1 := by
    rw [mul_comm, ← key F (G (φ.symm 1)), hFG, φ.apply_symm_apply]
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ huv) with hu | hu
  · left
    intro c
    apply φ.injective
    rw [key F c, hu, mul_one]
  · right
    intro c
    apply φ.injective
    rw [key F c, hu, map_neg, mul_neg, mul_one]

end Manifold3.ComplexSphere
