import Canon.Geometry.Manifold.Bordism.FullyExtended
import Canon.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.OfForm
import Mathlib.Topology.UnitInterval

/-!
# The orientation induced by a framing of a stabilised tangent bundle

Let `M` be a manifold modelled on a finite-dimensional real vector space `E` and let `φ` be a
`D`-framing of `M` (`Manifold.DFraming`): a trivialization of the bundle `ℝ^(D - dim E) ⊕ TM`.
On the fibre over a point `x` it is a linear isomorphism `φ.fiberEquiv x` from
`ℝ^(D - dim E) × T_x M` to `ℝ^(D - dim E) × E`.  Since Mathlib's tangent space at `x` is the
model vector space `E`, read in the preferred chart at `x`, this isomorphism has a determinant
`φ.fiberDet x`.

## Main results

* `Orientation.map_prod_eq_prod_iff`: an automorphism `T` of `A × E` carries the product of an
  orientation of `A` and an orientation `o` of `E` to the product with another orientation `ω`
  of `E` exactly when `o` is `ω` or `-ω` according to the sign of the determinant of `T`.
* `LinearEquiv.det_pos_iff_of_continuous`: the sign of the determinant is constant along a
  pointwise continuous path of linear automorphisms.
* `Manifold.DFraming.eventually_fiberDet_mul_pos`: the sign of `φ.fiberDet` changes from chart
  to chart as the determinant of the change of coordinates of the tangent bundle.
* `Manifold.DFraming.exists_orientation`: for orientations of `ℝ^(D - dim E)` and of `E`, the
  manifold has an orientation whose product with the first is carried by `φ` to the product of
  the two.
* `Manifold.DFraming.fiberDet_pos_iff_of_continuous`: the sign of `fiberDet` at a point is
  constant along a continuous family of framings.
-/

open Bundle Module Set
open scoped Manifold Topology

namespace Orientation

variable {A E : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] [AddCommGroup E]
  [Module ℝ E] [FiniteDimensional ℝ E]

/-- Two orientations of the second factor with the same product with an orientation of the first
factor are equal. -/
theorem eq_of_prod_eq_prod {ωA : Orientation ℝ A (Fin (finrank ℝ A))}
    {o o' : Orientation ℝ E (Fin (finrank ℝ E))}
    (h : Orientation.prod ωA o = Orientation.prod ωA o') : o = o' := by
  rcases Orientation.eq_or_eq_neg o o' (Fintype.card_fin _) with h' | h'
  · exact h'
  · rw [h', prod_neg_right] at h
    exact absurd h.symm (Module.Ray.ne_neg_self _)

/-- A linear automorphism `T` of `A × E` carries the product of an orientation of `A` and an
orientation `o` of `E` to the product of the same orientation of `A` and an orientation `ω` of
`E` exactly when `o` is `ω`, if the determinant of `T` is positive, and `-ω`, if it is
negative. -/
theorem map_prod_eq_prod_iff (T : (A × E) ≃ₗ[ℝ] A × E) (ωA : Orientation ℝ A (Fin (finrank ℝ A)))
    (ω o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation.map (Fin (finrank ℝ (A × E))) T (Orientation.prod ωA o) = Orientation.prod ωA ω ↔
      o = if 0 < LinearMap.det (T : A × E →ₗ[ℝ] A × E) then ω else -ω := by
  rw [Orientation.map_eq_det_inv_smul _ _ (Fintype.card_fin _)]
  have hne : LinearMap.det (T : A × E →ₗ[ℝ] A × E) ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hu : (((LinearEquiv.det T)⁻¹ : ℝˣ) : ℝ) < 0 := by
      rw [Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
      exact inv_lt_zero.2 hneg
    rw [if_neg (not_lt.2 hneg.le), Module.Ray.units_smul_of_neg _ hu, ← prod_neg_right]
    exact ⟨fun h => by rw [← eq_of_prod_eq_prod h, neg_neg_eq], fun h => by rw [h, neg_neg_eq]⟩
  · have hu : (0 : ℝ) < (((LinearEquiv.det T)⁻¹ : ℝˣ) : ℝ) := by
      rw [Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
      exact inv_pos.2 hpos
    rw [if_pos hpos, Module.Ray.units_smul_of_pos _ hu]
    exact ⟨eq_of_prod_eq_prod, fun h => by rw [h]⟩

/-- Following a linear automorphism `T` of `A × E` by one of positive determinant does not change
the orientations of `E` whose product with an orientation of `A` is carried to a given product
orientation. -/
theorem map_trans_prod_eq_prod_iff_of_det_pos (T S : (A × E) ≃ₗ[ℝ] A × E)
    (hS : 0 < LinearMap.det (S : A × E →ₗ[ℝ] A × E))
    (ωA : Orientation ℝ A (Fin (finrank ℝ A))) (ω o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation.map (Fin (finrank ℝ (A × E))) (T.trans S) (Orientation.prod ωA o) =
        Orientation.prod ωA ω ↔
      Orientation.map (Fin (finrank ℝ (A × E))) T (Orientation.prod ωA o) =
        Orientation.prod ωA ω := by
  have hdet : LinearMap.det ((T.trans S : (A × E) ≃ₗ[ℝ] A × E) : A × E →ₗ[ℝ] A × E) =
      LinearMap.det (S : A × E →ₗ[ℝ] A × E) * LinearMap.det (T : A × E →ₗ[ℝ] A × E) := by
    rw [← LinearMap.det_comp]
    rfl
  rw [map_prod_eq_prod_iff, map_prod_eq_prod_iff, hdet]
  by_cases h : 0 < LinearMap.det (T : A × E →ₗ[ℝ] A × E)
  · rw [if_pos h, if_pos (mul_pos hS h)]
  · rw [if_neg h, if_neg fun h' => h ((mul_pos_iff_of_pos_left hS).1 h')]

/-- Following a linear automorphism `T` of `A × E` by one of negative determinant reverses the
orientations of `E` whose product with an orientation of `A` is carried to a given product
orientation. -/
theorem map_trans_prod_eq_prod_iff_of_det_neg (T S : (A × E) ≃ₗ[ℝ] A × E)
    (hS : LinearMap.det (S : A × E →ₗ[ℝ] A × E) < 0)
    (ωA : Orientation ℝ A (Fin (finrank ℝ A))) (ω o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation.map (Fin (finrank ℝ (A × E))) (T.trans S) (Orientation.prod ωA o) =
        Orientation.prod ωA ω ↔
      Orientation.map (Fin (finrank ℝ (A × E))) T (Orientation.prod ωA (-o)) =
        Orientation.prod ωA ω := by
  have hdet : LinearMap.det ((T.trans S : (A × E) ≃ₗ[ℝ] A × E) : A × E →ₗ[ℝ] A × E) =
      LinearMap.det (S : A × E →ₗ[ℝ] A × E) * LinearMap.det (T : A × E →ₗ[ℝ] A × E) := by
    rw [← LinearMap.det_comp]
    rfl
  have hne : LinearMap.det (T : A × E →ₗ[ℝ] A × E) ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  rw [map_prod_eq_prod_iff, map_prod_eq_prod_iff, hdet]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos (mul_pos_of_neg_of_neg hS h), if_neg (not_lt.2 h.le)]
    exact ⟨fun h' => by rw [h'], fun h' => by rw [← neg_neg_eq o, h', neg_neg_eq]⟩
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hS h).le), if_pos h]
    exact ⟨fun h' => by rw [h', neg_neg_eq], fun h' => by rw [← h', neg_neg_eq]⟩

end Orientation

/-- Along a path of linear automorphisms of a finite-dimensional real normed space that is
continuous on every vector, the determinant keeps its sign. -/
theorem LinearEquiv.det_pos_iff_of_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : unitInterval → V ≃ₗ[ℝ] V)
    (hT : ∀ v, Continuous fun t => T t v) (s t : unitInterval) :
    0 < LinearMap.det (T s : V →ₗ[ℝ] V) ↔ 0 < LinearMap.det (T t : V →ₗ[ℝ] V) := by
  have hcont : Continuous fun t => LinearMap.det (T t : V →ₗ[ℝ] V) := by
    have h : ∀ t, LinearMap.det (T t : V →ₗ[ℝ] V) =
        (LinearMap.toMatrix (finBasis ℝ V) (finBasis ℝ V) (T t : V →ₗ[ℝ] V)).det :=
      fun t => (LinearMap.det_toMatrix _ _).symm
    simp_rw [h]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    exact ((finBasis ℝ V).coord i).continuous_of_finiteDimensional.comp (hT _)
  have hne : ∀ t, LinearMap.det (T t : V →ₗ[ℝ] V) ≠ 0 :=
    fun t => (LinearEquiv.isUnit_det' (T t)).ne_zero
  have key : ∀ a b : unitInterval, 0 < LinearMap.det (T a : V →ₗ[ℝ] V) →
      0 < LinearMap.det (T b : V →ₗ[ℝ] V) := by
    intro a b ha
    by_contra hb
    obtain ⟨c, hc⟩ := intermediate_value_univ b a hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hb, ha.le⟩)
    exact hne c hc
  exact ⟨key s t, key t s⟩

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- The tangent spaces of a manifold modelled on a finite-dimensional space are
finite-dimensional. -/
instance finiteDimensional_tangentSpace (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

namespace DFraming

/-- The homeomorphism of the total space of `ℝ^(D - dim E) ⊕ TM` with the product given by a
`D`-framing. -/
noncomputable def toHomeomorph (φ : DFraming I M D) :
    TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) ≃ₜ
      M × (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) :=
  φ.toFraming.toTrivialization.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [φ.toFraming.toTrivialization.source_eq, φ.toFraming.baseSet_eq_univ, preimage_univ])
    (by rw [φ.toFraming.toTrivialization.target_eq, φ.toFraming.baseSet_eq_univ, univ_prod_univ])

/-- The homeomorphism of a framing is its trivialization. -/
theorem toHomeomorph_apply (φ : DFraming I M D)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    φ.toHomeomorph p = φ.toFraming.toTrivialization p :=
  rfl

/-- A framing covers the identity of the manifold. -/
theorem toTrivialization_fst (φ : DFraming I M D)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    (φ.toFraming.toTrivialization p).1 = p.proj :=
  φ.toFraming.toTrivialization.coe_fst (by
    rw [φ.toFraming.toTrivialization.source_eq, φ.toFraming.baseSet_eq_univ]
    exact mem_univ _)

/-- The linear isomorphism of the fibre of `ℝ^(D - dim E) ⊕ TM` over the point `x` with
`ℝ^(D - dim E) × E` given by a `D`-framing. -/
noncomputable def fiberEquiv (φ : DFraming I M D) (x : M) :
    (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E :=
  @Trivialization.linearEquivAt ℝ M (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) _ _ _ _ _ _ _ _
    φ.toFraming.toTrivialization φ.toFraming.isLinear x
    (φ.toFraming.baseSet_eq_univ ▸ mem_univ x)

/-- The fibre isomorphism of a framing is the second component of its trivialization. -/
theorem fiberEquiv_apply (φ : DFraming I M D) (x : M)
    (w : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x) :
    φ.fiberEquiv x w = (φ.toFraming.toTrivialization ⟨x, w⟩).2 :=
  rfl

/-- The inverse of the homeomorphism of a framing, on the fibre over `x`, is the inverse of the
fibre isomorphism. -/
theorem toHomeomorph_symm_apply (φ : DFraming I M D) (x : M)
    (w : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) :
    φ.toHomeomorph.symm (x, w) = ⟨x, (φ.fiberEquiv x).symm w⟩ := by
  rw [Homeomorph.symm_apply_eq, toHomeomorph_apply]
  exact Prod.ext (φ.toTrivialization_fst ⟨x, (φ.fiberEquiv x).symm w⟩).symm
    ((φ.fiberEquiv x).apply_symm_apply w).symm

/-- The fibre isomorphism of a framing at `x` as a linear automorphism of `ℝ^(D - dim E) × E`,
the tangent space at `x` being the model vector space `E` read in the preferred chart at
`x`. -/
noncomputable def fiberAut (φ : DFraming I M D) (x : M) :
    (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E :=
  φ.fiberEquiv x

/-- The determinant of the fibre isomorphism of a framing at `x`, the tangent space at `x` being
the model vector space `E` read in the preferred chart at `x`. -/
noncomputable def fiberDet (φ : DFraming I M D) (x : M) : ℝ :=
  LinearMap.det (φ.fiberAut x : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)

/-- The determinant of a fibre isomorphism is not zero. -/
theorem fiberDet_ne_zero (φ : DFraming I M D) (x : M) : φ.fiberDet x ≠ 0 :=
  (LinearEquiv.isUnit_det' (φ.fiberAut x)).ne_zero

/-- Near `x₀`, the product of the determinants of a framing at `x` and at `x₀` has the sign of
the determinant of the change of coordinates of the tangent bundle from the preferred chart at
`x` to the preferred chart at `x₀`. -/
theorem eventually_fiberDet_mul_pos (φ : DFraming I M D) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, 0 < φ.fiberDet x * φ.fiberDet x₀ * (tangentCoordChange I x x₀ x).det := by
  classical
  let b := finBasis ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
  -- the inverse images of the basis vectors, read in the chart at `x₀`
  let f : M → Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)) →
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E := fun x j =>
    (((φ.fiberAut x).symm (b j)).1, tangentCoordChange I x x₀ x ((φ.fiberAut x).symm (b j)).2)
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun j => by
    have hs : Continuous fun x : M => φ.toHomeomorph.symm (x, b j) :=
      φ.toHomeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hs' : (fun x : M => φ.toHomeomorph.symm (x, b j)) =
        fun x => ⟨x, (φ.fiberEquiv x).symm (b j)⟩ := funext fun x => φ.toHomeomorph_symm_apply x _
    rw [hs'] at hs
    exact ((FiberBundle.continuousAt_totalSpace
      (F := EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) _ (x₀ := x₀)).1 hs.continuousAt).2
  have hcont : ContinuousAt (fun x => b.det (f x)) x₀ := b.continuous_det.continuousAt.comp hf
  have hval : ∀ x, b.det (f x) = (tangentCoordChange I x x₀ x).det * (φ.fiberDet x)⁻¹ := by
    intro x
    let Q : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E :=
      (LinearMap.id.prodMap (tangentCoordChange I x x₀ x : E →ₗ[ℝ] E)) ∘ₗ
        ((φ.fiberAut x).symm : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    have h := Basis.det_comp_basis b b Q
    rw [Basis.equiv_refl, LinearEquiv.refl_toLinearMap, LinearMap.comp_id] at h
    have h2 : f x = ⇑Q ∘ ⇑b := rfl
    rw [h2, h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      LinearEquiv.det_coe_symm]
    rfl
  have h0 : b.det (f x₀) = (φ.fiberDet x₀)⁻¹ := by
    have h1 : tangentCoordChange I x₀ x₀ x₀ = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
    rw [hval, h1]
    show LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) * _ = _
    rw [LinearMap.det_id, one_mul]
  have hpos : 0 < b.det (f x₀) * b.det (f x₀) :=
    mul_self_pos.2 (by rw [h0]; exact inv_ne_zero (φ.fiberDet_ne_zero x₀))
  have hcont' : ContinuousAt (fun x => b.det (f x) * b.det (f x₀)) x₀ :=
    hcont.mul continuousAt_const
  filter_upwards [hcont'.eventually (lt_mem_nhds hpos)] with x hx
  rw [hval, h0] at hx
  have hx₁ := φ.fiberDet_ne_zero x
  have hx₂ := φ.fiberDet_ne_zero x₀
  have e : φ.fiberDet x * φ.fiberDet x₀ * (tangentCoordChange I x x₀ x).det =
      (tangentCoordChange I x x₀ x).det * (φ.fiberDet x)⁻¹ * (φ.fiberDet x₀)⁻¹ *
        ((φ.fiberDet x) ^ 2 * (φ.fiberDet x₀) ^ 2) := by
    field_simp
  rw [e]
  exact mul_pos hx (mul_pos (sq_pos_iff.2 hx₁) (sq_pos_iff.2 hx₂))

/-- A framing carries the product of an orientation of `ℝ^(D - dim E)` and an orientation `o`
of the tangent space at `x` to the product with an orientation `ω` of `E` exactly when `o` is
`ω` or `-ω`, read in the preferred chart at `x`, according to the sign of the determinant of
the framing at `x`. -/
theorem map_fiberEquiv_prod_eq_iff (φ : DFraming I M D) (x : M)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA o) = _root_.Orientation.prod ωA ω ↔
      o = if 0 < φ.fiberDet x then ω else -ω :=
  _root_.Orientation.map_prod_eq_prod_iff (φ.fiberAut x) ωA ω o

/-- At each point exactly one orientation of the tangent space is carried, with an orientation
of `ℝ^(D - dim E)`, to the product orientation by a framing. -/
theorem eq_of_map_fiberEquiv_prod_eq (φ : DFraming I M D) (x : M)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    {o o' : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (h : _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA o) = _root_.Orientation.prod ωA ω)
    (h' : _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA o') = _root_.Orientation.prod ωA ω) :
    o = o' :=
  ((φ.map_fiberEquiv_prod_eq_iff x ωA ω o).1 h).trans
    ((φ.map_fiberEquiv_prod_eq_iff x ωA ω o').1 h').symm

/-- A framing of the stabilised tangent bundle orients the manifold: for an orientation of
`ℝ^(D - dim E)` and an orientation `ω` of `E` there is an orientation of the manifold whose
product with the first, on every fibre, is carried by the framing to the product of the two. -/
theorem exists_orientation (φ : DFraming I M D)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ o : Orientation I M, ∀ x,
      _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA (o.toFun x)) =
          _root_.Orientation.prod ωA ω := by
  obtain ⟨o, ho⟩ := Orientation.exists_of_sign ω φ.fiberDet φ.eventually_fiberDet_mul_pos
  exact ⟨o, fun x => (φ.map_fiberEquiv_prod_eq_iff x ωA ω (o.toFun x)).2 (ho x)⟩

/-- Along a family of framings, indexed by the unit interval, that is continuous in the
parameter and the vector together, the sign of the determinant at a point is constant. -/
theorem fiberDet_pos_iff_of_continuous (K : unitInterval → DFraming I M D)
    (hK : Continuous fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (K q.1).toFraming.toTrivialization q.2) (x : M) (s t : unitInterval) :
    0 < (K s).fiberDet x ↔ 0 < (K t).fiberDet x :=
  LinearEquiv.det_pos_iff_of_continuous (fun t => (K t).fiberAut x)
    (fun v => continuous_snd.comp (hK.comp (Continuous.prodMk_left
      (⟨x, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I))))) s t

/-- Along a family of framings, indexed by the unit interval, that is continuous in the
parameter and the vector together, the orientations of a tangent space whose product with an
orientation of `ℝ^(D - dim E)` is carried to a given product orientation do not change. -/
theorem map_fiberEquiv_prod_eq_iff_of_continuous (K : unitInterval → DFraming I M D)
    (hK : Continuous fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (K q.1).toFraming.toTrivialization q.2) (x : M) (s t : unitInterval)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        ((K s).fiberEquiv x) (_root_.Orientation.prod ωA o) = _root_.Orientation.prod ωA ω ↔
      _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        ((K t).fiberEquiv x) (_root_.Orientation.prod ωA o) = _root_.Orientation.prod ωA ω := by
  rw [map_fiberEquiv_prod_eq_iff, map_fiberEquiv_prod_eq_iff]
  by_cases h0 : 0 < (K s).fiberDet x
  · rw [if_pos h0, if_pos ((fiberDet_pos_iff_of_continuous K hK x s t).1 h0)]
  · rw [if_neg h0, if_neg fun h1 => h0 ((fiberDet_pos_iff_of_continuous K hK x s t).2 h1)]

end DFraming

end Manifold
