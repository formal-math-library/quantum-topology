import Canon.Tangle.Higher.Framing
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Local equations, tangent spaces and framings in a manifold: first properties

The local equations of `HigherTangle.IsLocalEquationAt` and the tangent space
`HigherTangle.tangentSpaceAt` of a subset of a manifold only depend on the subset near the point.
For a vector space, as a manifold modelled on itself with its framing by itself, they are the
local equations and the tangent space of `Canon.Bordism.Higher`, the Gauss plane is the normal
plane, and a framing in the sense of `HigherTangle.Framing` is a nullhomotopy of the map of
normal planes (`HigherTangle.Framing.ofEuclidean`).
-/

open scoped Manifold ContDiff Topology

namespace HigherTangle

open Module

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A tangent vector of `X` at `x` is tangent to `M₀` when the derivative of every transverse
local equation of `M₀` at `x` kills it. -/
theorem mem_tangentSpaceAt_iff {M₀ : Set X} {x : X} {v : TangentSpace I x} :
    v ∈ tangentSpaceAt I M₀ x ↔ ∀ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquationAt I M₀ x F →
      fderiv ℝ F (extChartAt I x x) v = 0 := by
  simp only [tangentSpaceAt, Submodule.mem_iInf]
  exact Iff.rfl

/-- The tangent space lies in the kernel of the derivative of each local equation. -/
theorem tangentSpaceAt_le_ker {M₀ : Set X} {x : X} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquationAt I M₀ x F) :
    tangentSpaceAt I M₀ x ≤
      LinearMap.ker (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) :=
  fun _ hv => mem_tangentSpaceAt_iff.mp hv c F hF

/-- For an open set `U` containing `x`, the sets `M₀ ∩ U` and `M₀` have the same local equations
at `x`. -/
theorem isLocalEquationAt_inter_iff {M₀ U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) {c : ℕ}
    (F : E → Fin c → ℝ) : IsLocalEquationAt I (M₀ ∩ U) x F ↔ IsLocalEquationAt I M₀ x F := by
  obtain ⟨U', hU', hUU'⟩ := (continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := I) x)) U hU
  have hxU' : extChartAt I x x ∈ U' := by
    have : extChartAt I x x ∈ (extChartAt I x).symm ⁻¹' U ∩ (extChartAt I x).target :=
      ⟨by simpa using hx, mem_extChartAt_target x⟩
    rw [hUU'] at this
    exact this.1
  have key : ∀ V : Set E, (extChartAt I x).symm ⁻¹' (M₀ ∩ U) ∩ (extChartAt I x).target ∩ (U' ∩ V) =
      (extChartAt I x).symm ⁻¹' M₀ ∩ (extChartAt I x).target ∩ (U' ∩ V) := by
    intro V
    ext y
    have := Set.ext_iff.mp hUU' y
    simp only [Set.mem_inter_iff, Set.mem_preimage] at this ⊢
    tauto
  constructor
  · rintro ⟨h1, h2, V, hV, hxV, h⟩
    refine ⟨h1, h2, U' ∩ V, hU'.inter hV, ⟨hxU', hxV⟩, ?_⟩
    rw [← key V]
    ext y
    have := Set.ext_iff.mp h y
    simp only [Set.mem_inter_iff] at this ⊢
    tauto
  · rintro ⟨h1, h2, V, hV, hxV, h⟩
    refine ⟨h1, h2, U' ∩ V, hU'.inter hV, ⟨hxU', hxV⟩, ?_⟩
    rw [key V]
    ext y
    have := Set.ext_iff.mp h y
    simp only [Set.mem_inter_iff] at this ⊢
    tauto

/-- The tangent space at `x` only depends on the part of `M₀` in an open set containing `x`. -/
theorem tangentSpaceAt_inter_of_isOpen {M₀ U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    tangentSpaceAt I (M₀ ∩ U) x = tangentSpaceAt I M₀ x := by
  ext v
  simp only [mem_tangentSpaceAt_iff, isLocalEquationAt_inter_iff hU hx]

end Ambient

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The dimension of a subspace of `E` stabilised by all of `W`. -/
theorem finrank_prod_top [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (T : Submodule ℝ E) :
    finrank ℝ (T.prod (⊤ : Submodule ℝ W)) = finrank ℝ T + finrank ℝ W := by
  let f : (T.prod (⊤ : Submodule ℝ W)) ≃ₗ[ℝ] T × W :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [f.finrank_eq, finrank_prod]

/-- The dimensions of the tangent space of a subset, of the stabilising space and of the Gauss
plane add up to the dimension of the space in which the framing takes its values. -/
theorem StableFraming.finrank_gaussPlane_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (τ : StableFraming I X W V) (M₀ : Set X) (x : X) :
    finrank ℝ (tangentSpaceAt I M₀ x) + finrank ℝ W + finrank ℝ (τ.gaussPlane M₀ x) =
      finrank ℝ V := by
  have h := Submodule.finrank_add_finrank_orthogonal
    (((tangentSpaceAt I M₀ x).prod ⊤).map (τ.equivAt x : TangentSpace I x × W →ₗ[ℝ] V))
  have h1 : finrank ℝ (((tangentSpaceAt I M₀ x).prod ⊤).map
      (τ.equivAt x : TangentSpace I x × W →ₗ[ℝ] V)) =
      finrank ℝ ((tangentSpaceAt I M₀ x).prod (⊤ : Submodule ℝ W)) :=
    LinearEquiv.finrank_map_eq (τ.equivAt x).toLinearEquiv _
  have h2 : finrank ℝ ((tangentSpaceAt I M₀ x).prod (⊤ : Submodule ℝ W)) =
      finrank ℝ (tangentSpaceAt I M₀ x) + finrank ℝ W := finrank_prod_top (E := E) _
  rw [StableFraming.gaussPlane]
  omega

end Dimension

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a vector space, as a manifold modelled on itself, the local equations are those of
`HigherBord.IsLocalEquation`: the chart is the identity and there is no boundary. -/
theorem isLocalEquationAt_self_iff {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ} :
    IsLocalEquationAt 𝓘(ℝ, E) M x F ↔ HigherBord.IsLocalEquation M x F := by
  simp only [IsLocalEquationAt, HigherBord.IsLocalEquation, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, PartialEquiv.refl_symm, PartialEquiv.refl_target,
    Set.preimage_id, Set.inter_univ, modelWithCornersSelf_coe, Set.range_id,
    posTangentConeAt_univ, Set.mem_univ, true_and, Function.Surjective]

/-- In a vector space, as a manifold modelled on itself, the tangent space of a subset is that of
`HigherBord.tangentSpace`. -/
theorem tangentSpaceAt_self [FiniteDimensional ℝ E] (M : Set E) (x : E) :
    tangentSpaceAt 𝓘(ℝ, E) M x = HigherBord.tangentSpace M x := by
  refine Submodule.ext fun (v : E) => ?_
  have h := mem_tangentSpaceAt_iff (I := 𝓘(ℝ, E)) (M₀ := M) (x := x) (v := v)
  simp only [isLocalEquationAt_self_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id_eq] at h
  exact h.trans HigherBord.mem_tangentSpace_iff.symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For the framing of a Euclidean space by itself, the Gauss plane of a subset at a point is the
orthogonal complement of its tangent space: the normal plane. -/
theorem StableFraming.gaussPlane_self (M : Set V) (x : V) :
    (StableFraming.self V).gaussPlane M x = (HigherBord.tangentSpace M x)ᗮ := by
  have h : ((tangentSpaceAt 𝓘(ℝ, V) M x).prod ⊤).map
      ((StableFraming.self V).equivAt x : TangentSpace 𝓘(ℝ, V) x × (Fin 0 → ℝ) →ₗ[ℝ] V) =
      HigherBord.tangentSpace M x := by
    rw [← tangentSpaceAt_self]
    exact Submodule.prod_map_fst _ _
  rw [StableFraming.gaussPlane, h]

variable {c : ℕ} {M : Set V} {P₀ : Submodule ℝ V}

/-- A framing of a subset `M` of a Euclidean space, for the framing of the space by itself, from
local equations of `M` and a nullhomotopy of the map of normal planes of `M`. -/
def Framing.ofEuclidean
    (isSubmanifold : ∀ x ∈ M, ∃ F : V → Fin c → ℝ, HigherBord.IsLocalEquation M x F)
    (toFun : M → unitInterval → RealGrassmannian c V)
    (continuous_toFun : Continuous fun p : M × unitInterval => toFun p.1 p.2)
    (map_zero : ∀ x : M, (toFun x 0).toSubmodule = (HigherBord.tangentSpace M (x : V))ᗮ)
    (map_one : ∀ x : M, (toFun x 1).toSubmodule = P₀) :
    Framing (StableFraming.self V) c M P₀ where
  isSubmanifold x hx := (isSubmanifold x hx).imp fun _ h => isLocalEquationAt_self_iff.mpr h
  toFun := toFun
  continuous_toFun := continuous_toFun
  map_zero x := (map_zero x).trans (StableFraming.gaussPlane_self M x).symm
  map_one := map_one

/-- A subset of a Euclidean space with a framing has local equations. -/
theorem Framing.exists_isLocalEquation (F : Framing (StableFraming.self V) c M P₀) (x : V)
    (hx : x ∈ M) : ∃ G : V → Fin c → ℝ, HigherBord.IsLocalEquation M x G :=
  (F.isSubmanifold x hx).imp fun _ h => isLocalEquationAt_self_iff.mp h

/-- A framing of a subset of a Euclidean space starts at the normal planes. -/
theorem Framing.map_zero_eq (F : Framing (StableFraming.self V) c M P₀) (x : M) :
    (F.toFun x 0).toSubmodule = (HigherBord.tangentSpace M (x : V))ᗮ :=
  (F.map_zero x).trans (StableFraming.gaussPlane_self M x)

end Flat

end HigherTangle
