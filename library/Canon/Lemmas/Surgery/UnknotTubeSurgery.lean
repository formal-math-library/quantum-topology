/-
Filling the complement of the open radial tube of the unknot of the 3-sphere.
-/
import Canon.Lemmas.Surgery.UnknotSphereFilling
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Manifold3.SolidTorusSurgery

/-!
# Surgery along the radial tube of the unknot

The radial tube `Surgery.Unknot.radialTube` of the great circle `x₂ = x₃ = 0` of `S³` is a map
of the solid torus `S¹ × D²`. The complement of the image of the open solid torus is the exterior
`x₂² + x₃² ≥ 1/2`, and the curve `u ↦ (uᵠ, uᵖ)` of the boundary torus of the solid torus goes to
the curve `Surgery.Unknot.torusCurve q p`. So the Dehn fillings of the complement of the open
tube along the image of the curve `u ↦ (uᵠ, uᵖ)` are known from the fillings of the exterior.

* `Surgery.Unknot.exists_isDehnFilling_radialTube_iff`: they are the Dehn fillings of the
  exterior along the curve `u ↦ (uᵠ, uᵖ)/√2`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_solidTorus_iff`: they are the Dehn fillings of
  the solid torus `D² × S¹` along the curve `u ↦ (uᵠ, uᵖ)`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_twist_iff`: they only depend on the class of
  `q` modulo `p`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_one_int_iff`: for `p = 1` they are the spaces
  homeomorphic to `S³`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_zero_one_iff`: for `p = 0`, `q = 1` they are
  the spaces homeomorphic to `S¹ × S²`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_lensSpace_iff`: for `p ≥ 1` and `q` coprime to
  `p` they are the spaces homeomorphic to the lens space `L(p, q)`.
* `Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling_radialTube`,
  `Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnFilling_radialTube`: their
  fundamental group and their first integral homology group are cyclic of order `|p|`.
* `Surgery.Unknot.exists_isDehnFilling_radialTube_sphere_iff`: the 3-sphere is one of them
  exactly when `p = ± 1`.
-/

universe u

open Set Metric Topology

noncomputable section

namespace Surgery.Unknot

/-- **Fillings of the complement of the open radial tube.** A space is a Dehn filling of the
complement of the image of the open solid torus under the radial tube of the unknot, along the
image of the boundary torus and of the curve `u ↦ (uᵠ, uᵖ)`, exactly if it is a Dehn filling of
the exterior `x₂² + x₃² ≥ 1/2` along its boundary torus and the curve `u ↦ (uᵠ, uᵖ)/√2`. -/
theorem exists_isDehnFilling_radialTube_iff (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus)
        (fun _ : Fin 1 => torusCurve q p) W := by
  have hE : (radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :=
    compl_radialTube_image_open
  have hX : (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}) :
      Fin 1 → Set ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) =
      fun _ => Subtype.val ⁻¹'
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
    funext _
    rw [radialTube_image_boundary]
  have hmem : ∀ u : Circle, radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩) ∈
      (radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
    intro u
    rw [hE]
    exact tubeFun_circle_mem (u ^ q) (u ^ p)
  constructor
  · rintro ⟨c, hc, hfill⟩
    rw [hX] at hfill
    exact (Manifold3.isDehnFilling_subtype_congr hE _ (fun _ => c) (fun _ => torusCurve q p)
      (fun _ u => hc u) W).1 hfill
  · intro hfill
    refine ⟨fun u => ⟨_, hmem u⟩, fun u => rfl, ?_⟩
    rw [hX]
    exact (Manifold3.isDehnFilling_subtype_congr hE _ _ (fun _ => torusCurve q p)
      (fun _ u => rfl) W).2 hfill

/-- A space is a Dehn filling of the complement of the open radial tube of the unknot, along the
image of the curve `u ↦ (uᵠ, uᵖ)`, exactly if it is a Dehn filling of the solid torus `D² × S¹`
along the curve `u ↦ (uᵠ, uᵖ)` of its boundary torus: the complement is a solid torus whose
meridian is the longitude of the tube. -/
theorem exists_isDehnFilling_radialTube_solidTorus_iff (p q : ℤ) (W : Type*)
    [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ p)) W :=
  (exists_isDehnFilling_radialTube_iff p q W).trans (isDehnFilling_exterior_torusCurve_iff q p W)

/-- The Dehn fillings of the complement of the open radial tube of the unknot along the image of
the curve `u ↦ (uᵠ, uᵖ)` only depend on the class of `q` modulo `p`: twist the exterior. -/
theorem exists_isDehnFilling_radialTube_twist_iff (k p q : ℤ) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ (q + k * p), ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      ∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
        Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W :=
  (exists_isDehnFilling_radialTube_iff p (q + k * p) W).trans
    ((isDehnFilling_exterior_twist_iff k q p W).trans
      (exists_isDehnFilling_radialTube_iff p q W).symm)

/-- The Dehn fillings of the complement of the open radial tube of the unknot along the image of
the curve `u ↦ (uᵠ, u)`, which runs once along the meridian and `q` times along the longitude of
the tube, are exactly the spaces homeomorphic to the 3-sphere. -/
theorem exists_isDehnFilling_radialTube_one_int_iff (q : ℤ) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ (1 : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ (1 : ℤ))).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ W) :=
  (exists_isDehnFilling_radialTube_iff 1 q W).trans (isDehnFilling_exterior_one_int_iff q W)

/-- The Dehn fillings of the complement of the open radial tube of the unknot along the image of
the longitude `u ↦ (u, 1)` of the solid torus are exactly the spaces homeomorphic to
`S¹ × S²`. -/
theorem exists_isDehnFilling_radialTube_zero_one_iff (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ (1 : ℤ), ⟨((u ^ (0 : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ (0 : ℤ))).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W) :=
  (exists_isDehnFilling_radialTube_iff 0 1 W).trans (isDehnFilling_exterior_longitude_iff W)

/-- For `p ≥ 1` and `q` coprime to `p`, the Dehn fillings of the complement of the open radial
tube of the unknot along the image of the curve `u ↦ (uᵠ, uᵖ)` are exactly the spaces
homeomorphic to the lens space `L(p, q)`. -/
theorem exists_isDehnFilling_radialTube_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ (p : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ (p : ℤ))).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) ↔
      Nonempty (Manifold3.LensSpace p q ≃ₜ W) :=
  (exists_isDehnFilling_radialTube_solidTorus_iff (p : ℤ) q W).trans
    (isDehnFilling_solidTorus_lensSpace_iff p hp q hpq)

/-- A Dehn filling of the complement of the open radial tube of the unknot along the image of the
curve `u ↦ (uᵠ, uᵖ)` is path connected, and its fundamental group is cyclic of order `|p|`,
infinite cyclic for `p = 0`, at every base point. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling_radialTube {p q : ℤ} {W : Type*}
    [TopologicalSpace W]
    (h : ∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W) :
    PathConnectedSpace W ∧
      ∀ x : W, Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((exists_isDehnFilling_radialTube_solidTorus_iff p q W).1 h)

/-- The first integral homology group of a Dehn filling of the complement of the open radial tube
of the unknot along the image of the curve `u ↦ (uᵠ, uᵖ)` is cyclic of order `|p|`, infinite
cyclic for `p = 0`. The homology is the singular homology of Mathlib with coefficients in a
module `B₀` isomorphic to `ℤ`. -/
theorem nonempty_homologyOne_linearEquiv_of_isDehnFilling_radialTube {p q : ℤ} {W : Type u}
    [TopologicalSpace W]
    (h : ∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) W)
    {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) := by
  obtain ⟨hW, hπ⟩ := nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling_radialTube h
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨e⟩ := hπ x
  exact ⟨(Hurewicz.homologyOneEquivOfMulEquiv ψ x e).trans (TensorProduct.lid ℤ (ZMod p.natAbs))⟩

/-- **Surgeries along the unknot which give the 3-sphere.** The 3-sphere is a Dehn filling of the
complement of the open radial tube of the unknot along the image of the curve `u ↦ (uᵠ, uᵖ)`
exactly when `p = ± 1`: the curve runs once along the meridian of the tube. -/
theorem exists_isDehnFilling_radialTube_sphere_iff (p q : ℤ) :
    (∃ c : Circle → ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        radialTube (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
      Manifold3.IsDehnFilling ↥(radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
        (fun _ : Fin 1 => Subtype.val ⁻¹' (radialTube '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ↔
      p = 1 ∨ p = -1 :=
  (exists_isDehnFilling_radialTube_solidTorus_iff p q _).trans
    (isDehnFilling_solidTorus_sphere_iff q p)

end Surgery.Unknot
