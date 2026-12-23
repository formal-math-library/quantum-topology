import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Contractible

/-!
# Topology of the standard spheres: the cover by two punctured spheres

The facts about the unit spheres `S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`
that the computation of their homology by the Mayer-Vietoris sequence consumes:

* a sphere with one point removed is contractible;
* a sphere `S^(d+1)` with two antipodal points removed is homotopy equivalent to `S^d`;
* the two punctured spheres are open and cover the sphere;
* `S^0` consists of two points and is discrete, and `S^(d+1)` is path connected.

All of them come from stereographic projection.
-/

open Set Metric Module

namespace Metric

section Punctured

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real normed space with the origin removed is homotopy equivalent to its unit sphere. -/
theorem nonempty_homotopyEquiv_compl_zero_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv ↥({0}ᶜ : Set F) (sphere (0 : F) 1)) := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))
  exact ⟨((homeomorphUnitSphereProd F).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl _).prodCongr c)).trans
    (Homeomorph.prodPUnit _).toHomotopyEquiv⟩

/-- The sphere of radius `r` about `c` is the sphere of radius `r` about the origin,
translated. -/
noncomputable def sphereHomeomorphSphereZero (c : F) (r : ℝ) : sphere c r ≃ₜ sphere (0 : F) r :=
  (Homeomorph.addRight (-c)).subtype fun x => by
    simp [mem_sphere_iff_norm, sub_eq_add_neg]

/-- A linear isometric equivalence restricts to a homeomorphism of the unit spheres. -/
noncomputable def sphereHomeomorphOfLinearIsometryEquiv {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (e : F ≃ₗᵢ[ℝ] F') : sphere (0 : F) 1 ≃ₜ sphere (0 : F') 1 :=
  e.toHomeomorph.subtype fun x => by simp

end Punctured

section Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stereographic projection from `v` identifies the unit sphere with `v` removed with the
hyperplane orthogonal to `v`. -/
noncomputable def sphereComplSingletonHomeomorph (v : sphere (0 : E) 1) :
    ↥({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

theorem sphereComplSingletonHomeomorph_neg (v : sphere (0 : E) 1)
    (h : -v ∈ ({v}ᶜ : Set (sphere (0 : E) 1))) :
    sphereComplSingletonHomeomorph v ⟨-v, h⟩ = 0 :=
  stereographic_apply_neg v

/-- The unit sphere of a real inner product space with one point removed is contractible. -/
theorem contractibleSpace_sphere_compl_singleton (v : sphere (0 : E) 1) :
    ContractibleSpace ↥({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (sphereComplSingletonHomeomorph v).contractibleSpace

/-- Stereographic projection from `v` identifies the unit sphere with the two antipodal points
`v` and `-v` removed with the hyperplane orthogonal to `v` with its origin removed. -/
noncomputable def sphereComplPairHomeomorph (v : sphere (0 : E) 1) :
    ↥(({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ) ≃ₜ ↥({0}ᶜ : Set (ℝ ∙ (v : E))ᗮ) where
  toFun x := ⟨sphereComplSingletonHomeomorph v ⟨x.1, x.2.1⟩, fun hx => x.2.2 (by
    have hv : -v ∈ ({v}ᶜ : Set (sphere (0 : E) 1)) := (ne_neg_of_mem_unit_sphere ℝ v).symm
    have := (sphereComplSingletonHomeomorph v).injective
      ((mem_singleton_iff.1 hx).trans (sphereComplSingletonHomeomorph_neg v hv).symm)
    exact congrArg Subtype.val this)⟩
  invFun y := ⟨((sphereComplSingletonHomeomorph v).symm y.1).1,
    ((sphereComplSingletonHomeomorph v).symm y.1).2, fun hy => y.2 (by
      have hv : -v ∈ ({v}ᶜ : Set (sphere (0 : E) 1)) := (ne_neg_of_mem_unit_sphere ℝ v).symm
      have h1 : (sphereComplSingletonHomeomorph v).symm y.1 = ⟨-v, hv⟩ := Subtype.ext hy
      have h2 := congrArg (sphereComplSingletonHomeomorph v) h1
      rw [Homeomorph.apply_symm_apply, sphereComplSingletonHomeomorph_neg] at h2
      exact h2)⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The two punctured spheres `S ∖ {v}` and `S ∖ {-v}` are open and cover the unit sphere. -/
theorem interior_compl_singleton_union_interior_compl_neg_sphere (v : sphere (0 : E) 1) :
    interior ({v}ᶜ : Set (sphere (0 : E) 1)) ∪ interior {-v}ᶜ = univ := by
  rw [isOpen_compl_singleton.interior_eq, isOpen_compl_singleton.interior_eq,
    ← compl_inter, compl_univ_iff, ← subset_empty_iff]
  rintro x ⟨hx, hx'⟩
  exact ne_neg_of_mem_unit_sphere ℝ v ((mem_singleton_iff.1 hx).symm.trans hx')

/-- The unit sphere of an `(n + 1)`-dimensional real inner product space with two antipodal
points removed is homotopy equivalent to the standard sphere of dimension `n - 1`, the unit
sphere of `EuclideanSpace ℝ (Fin n)`. -/
theorem nonempty_homotopyEquiv_sphere_compl_pair {n : ℕ} (hE : finrank ℝ E = n + 1)
    (v : sphere (0 : E) 1) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(({v}ᶜ : Set (sphere (0 : E) 1)) ∩ {-v}ᶜ)
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  obtain ⟨c⟩ := nonempty_homotopyEquiv_compl_zero_sphere (F := (ℝ ∙ (v : E))ᗮ)
  exact ⟨((sphereComplPairHomeomorph v).toHomotopyEquiv.trans c).trans
    (sphereHomeomorphOfLinearIsometryEquiv (OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere v)).repr).toHomotopyEquiv⟩

/-- The unit sphere of a one-dimensional real inner product space consists of two antipodal
points. -/
theorem eq_or_eq_neg_of_finrank_eq_one (hE : finrank ℝ E = 1) (v x : sphere (0 : E) 1) :
    x = v ∨ x = -v := by
  by_contra h
  rw [not_or] at h
  have : Fact (finrank ℝ E = 0 + 1) := ⟨hE⟩
  have hK : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  have hv : -v ∈ ({v}ᶜ : Set (sphere (0 : E) 1)) := (ne_neg_of_mem_unit_sphere ℝ v).symm
  have hx : x ∈ ({v}ᶜ : Set (sphere (0 : E) 1)) := h.1
  let e := (sphereComplSingletonHomeomorph v).trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 0 (ne_zero_of_mem_unit_sphere v)).repr.toHomeomorph
  have := e.injective (Subsingleton.elim (e ⟨x, hx⟩) (e ⟨-v, hv⟩))
  exact h.2 (congrArg Subtype.val this)

end Stereographic

end Metric

namespace EuclideanSpace

/-- The zero-dimensional sphere `S^0`, the unit sphere of `EuclideanSpace ℝ (Fin 1)`, has exactly
two points: a point `v` and its antipode. -/
noncomputable def sphereZeroEquivBool (v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ Bool where
  toFun x := open Classical in decide (x = v)
  invFun b := cond b v (-v)
  left_inv x := by
    rcases eq_or_eq_neg_of_finrank_eq_one finrank_euclideanSpace_fin v x with h | h
    · simp [h]
    · have : ¬ (-v = v) := (ne_neg_of_mem_unit_sphere ℝ v).symm
      simp [h, this]
  right_inv b := by
    have : ¬ (-v = v) := (ne_neg_of_mem_unit_sphere ℝ v).symm
    cases b <;> simp [this]

/-- The zero-dimensional sphere `S^0` is discrete. -/
theorem discreteTopology_sphere_zero :
    DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Finite.of_equiv Bool (sphereZeroEquivBool v).symm
  infer_instance

/-- The zero-dimensional sphere `S^0` is homeomorphic to the discrete space with two points. -/
noncomputable def sphereZeroHomeomorphBool (v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ Bool :=
  have := discreteTopology_sphere_zero
  Homeomorph.ofDiscrete (sphereZeroEquivBool v)

/-- The standard sphere `S^(d+1)` of positive dimension is path connected. -/
theorem pathConnectedSpace_sphere (d : ℕ) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos d)

/-- The standard sphere `S^(d+1)` with two antipodal points removed is homotopy equivalent to
the standard sphere `S^d`. -/
theorem nonempty_homotopyEquiv_sphere_compl_pair (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ↥(({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)) ∩ {-v}ᶜ)
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  Metric.nonempty_homotopyEquiv_sphere_compl_pair finrank_euclideanSpace_fin v

end EuclideanSpace
