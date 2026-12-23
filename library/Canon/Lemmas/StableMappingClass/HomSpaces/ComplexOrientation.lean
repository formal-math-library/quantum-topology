import Canon.Lemmas.LinearAlgebra.Orientation.TopForm
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Compactness.Compact

/-!
# The orientation of a surface whose tangent planes are complex lines

Let each tangent plane of a compact surface map injectively into `ℝ^∞`, continuously in the
point, onto a plane closed under `(u₂ₖ, u₂ₖ₊₁) ↦ (-u₂ₖ₊₁, u₂ₖ)`.  The area forms of the pairs of
coordinates are then nonnegative multiples of one another on each plane, and finitely many of
them orient the surface.

## Main definitions

* `StableMappingClass.HomSpaces.pairForm P n k`: the area form of the `k`th pair of coordinates.

## Main results

* `StableMappingClass.HomSpaces.exists_orientation_of_complexLines`
* `StableMappingClass.HomSpaces.preservesAt_of_complexLines`
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {T T' : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']

/-- The area form of a pair of coordinates, pulled back; meant for `n = 2`. -/
def pairForm (P : T →ₗ[ℝ] ℕ → ℝ) (n k : ℕ) : T [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).compLinearMap
    (LinearMap.pi fun i : Fin n => (LinearMap.proj (2 * k + i.1)).comp P)

/-- The value of a pair form is a determinant. -/
theorem pairForm_apply (P : T →ₗ[ℝ] ℕ → ℝ) (n k : ℕ) (v : Fin n → T) :
    pairForm P n k v = Matrix.det (Matrix.of fun i j : Fin n => P (v i) (2 * k + j.1)) :=
  rfl

/-- A plane with complex image has a basis on which every pair form is nonnegative and one is
positive. -/
theorem exists_basis_pairForm {n : ℕ} (hn : n = 2) (P : T →ₗ[ℝ] ℕ → ℝ) (hP : Injective P)
    (hT : finrank ℝ T = n) (hJ : ∀ u, ∃ v, ∀ k,
      P v (2 * k) = -P u (2 * k + 1) ∧ P v (2 * k + 1) = P u (2 * k)) :
    ∃ b : Basis (Fin n) ℝ T, (∀ k, 0 ≤ pairForm P n k b) ∧ ∃ k, 0 < pairForm P n k b := by
  subst hn
  obtain ⟨u, hu⟩ : ∃ u : T, u ≠ 0 := by
    have : Nontrivial T := nontrivial_of_finrank_pos (R := ℝ) (by rw [hT]; norm_num)
    exact exists_ne 0
  obtain ⟨v, hv⟩ := hJ u
  have hval : ∀ k, pairForm P 2 k ![u, v] = P u (2 * k) ^ 2 + P u (2 * k + 1) ^ 2 := fun k => by
    rw [pairForm_apply, Matrix.det_fin_two]
    simp [(hv k).1, (hv k).2]
    ring
  obtain ⟨k, hk⟩ : ∃ k, 0 < pairForm P 2 k ![u, v] := by
    obtain ⟨m, hm⟩ : ∃ m, P u m ≠ 0 := by
      by_contra h
      exact hu (hP ((funext fun m => not_not.1 fun hm => h ⟨m, hm⟩ : P u = 0).trans
        (map_zero P).symm))
    refine ⟨m / 2, ?_⟩
    rw [hval]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [show 2 * (m / 2) = m by omega]
      positivity
    · rw [show 2 * (m / 2) + 1 = m by omega]
      positivity
  have hli : LinearIndependent ℝ ![u, v] := by
    by_contra h
    exact hk.ne' (AlternatingMap.map_linearDependent (pairForm P 2 k) ![u, v] h)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT]), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨fun j => by rw [hval]; positivity, k, hk⟩

/-- Bases positive on some pair form have one orientation. -/
theorem orientation_eq_of_pairForm {n : ℕ} {P : T →ₗ[ℝ] ℕ → ℝ} {b₀ b : Basis (Fin n) ℝ T}
    (h₀ : ∀ k, 0 ≤ pairForm P n k b₀) {k : ℕ} (hk : 0 < pairForm P n k b) :
    b.orientation = b₀.orientation := by
  have hne : pairForm P n k ≠ 0 := fun h => by simp [h] at hk
  rw [(b.orientation_eq_rayOfNeZero_iff _ hne).2 hk,
    (b₀.orientation_eq_rayOfNeZero_iff _ hne).2
      ((h₀ k).lt_of_ne (AlternatingMap.apply_basis_ne_zero b₀ _ hne).symm)]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S]

/-- The rank of the plane, as it occurs in the type of orientations of a surface. -/
abbrev planeRank : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin 2))

/-- **The orientation by complex lines**: bases positive on some pair form are positive. -/
theorem exists_orientation_of_complexLines [CompactSpace S]
    (P : ∀ x : S, TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℕ → ℝ) (hP : ∀ x, Injective (P x))
    (hJ : ∀ x u, ∃ v, ∀ k,
      P x v (2 * k) = -P x u (2 * k + 1) ∧ P x v (2 * k + 1) = P x u (2 * k))
    (hc : ∀ (x₀ : S) (u : EuclideanSpace ℝ (Fin 2)) (m : ℕ),
      ContinuousAt (fun x => P x (tangentCoordChange (𝓡∂ 2) x₀ x x u) m) x₀) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) S, ∀ x (b : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) x)),
      (∃ k, 0 < pairForm (P x) planeRank k b) → b.orientation = o.toFun x := by
  classical
  have hν : planeRank = 2 := finrank_euclideanSpace_fin
  choose b₀ hb₀ using fun x => exists_basis_pairForm hν (P x) (hP x) rfl (hJ x)
  have hcont : ∀ k (x₀ : S) (w : Fin planeRank → EuclideanSpace ℝ (Fin 2)), ContinuousAt
      (fun x => pairForm (P x) planeRank k fun i => tangentCoordChange (𝓡∂ 2) x₀ x x (w i)) x₀ :=
    fun k x₀ w => (continuous_id.matrix_det).continuousAt.comp (x := x₀)
      (f := fun x => Matrix.of fun i j : Fin planeRank =>
        P x (tangentCoordChange (𝓡∂ 2) x₀ x x (w i)) (2 * k + j.1))
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hc x₀ (w i) _)
  -- finitely many pair forms suffice
  have hopen : ∀ k, IsOpen {x : S | pairForm (P x) planeRank k ≠ 0} := fun k =>
    isOpen_iff_mem_nhds.2 fun x₀ hx₀ => by
      let e : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) x₀) :=
        Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
      have hne := AlternatingMap.apply_basis_ne_zero e _ hx₀
      have hval : (pairForm (P x₀) planeRank k fun i => tangentCoordChange (𝓡∂ 2) x₀ x₀ x₀ (e i)) =
          pairForm (P x₀) planeRank k e :=
        congrArg (pairForm (P x₀) planeRank k)
          (funext fun i => tangentCoordChange_self (mem_extChartAt_source x₀))
      filter_upwards [(hcont k x₀ e).eventually (isOpen_ne.mem_nhds (hval.trans_ne hne))] with
        x hx h
      exact hx (by rw [h]; rfl)
  obtain ⟨s, hs⟩ := (isCompact_univ (X := S)).elim_finite_subcover _ hopen fun x _ =>
    mem_iUnion.2 ((hb₀ x).2.imp fun k hk h => by simp [h] at hk)
  let Ω : ∀ x : S, TangentSpace (𝓡∂ 2) x [⋀^Fin planeRank]→ₗ[ℝ] ℝ := fun x =>
    ∑ k ∈ s, pairForm (P x) planeRank k
  have hsum : ∀ x (v : Fin planeRank → TangentSpace (𝓡∂ 2) x),
      Ω x v = ∑ k ∈ s, pairForm (P x) planeRank k v := fun x v =>
    map_sum (⟨⟨fun f => f v, rfl⟩, fun _ _ => rfl⟩ :
      (TangentSpace (𝓡∂ 2) x [⋀^Fin planeRank]→ₗ[ℝ] ℝ) →+ ℝ) _ s
  have hΩ : ∀ x, 0 < Ω x (b₀ x) := fun x => by
    obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    rw [hsum]
    exact Finset.sum_pos' (fun j _ => (hb₀ x).1 j)
      ⟨k, hk, ((hb₀ x).1 k).lt_of_ne (AlternatingMap.apply_basis_ne_zero _ _ hkx).symm⟩
  have hΩ0 : ∀ x, Ω x ≠ 0 := fun x h => by simpa [h] using hΩ x
  refine ⟨⟨fun x => rayOfNeZero ℝ (Ω x) (hΩ0 x),
    Manifold.eventually_map_tangentCoordChange_rayOfNeZero Ω hΩ0 fun x₀ w => ?_⟩,
    fun x b ⟨k, hk⟩ => ?_⟩
  · refine ((tendsto_finsetSum s fun k _ => hcont k x₀ w).congr'
      (Eventually.of_forall fun x => (hsum x _).symm)).trans_eq ?_
    exact congrArg 𝓝 (hsum x₀ _).symm
  · rw [orientation_eq_of_pairForm (hb₀ x).1 hk]
    exact ((b₀ x).orientation_eq_rayOfNeZero_iff _ (hΩ0 x)).2 (hΩ x)

/-- A map whose differential respects the maps into `ℝ^∞` preserves these orientations. -/
theorem preservesAt_of_complexLines {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) 1 S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
    (φ : S → S') (x : S) (P : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℕ → ℝ)
    (P' : TangentSpace (𝓡∂ 2) (φ x) →ₗ[ℝ] ℕ → ℝ)
    (ho : ∀ b : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) x),
      (∃ k, 0 < pairForm P planeRank k b) → b.orientation = o.toFun x)
    (ho' : ∀ b : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) (φ x)),
      (∃ k, 0 < pairForm P' planeRank k b) → b.orientation = o'.toFun (φ x))
    (hP : Injective P) (hJ : ∀ u, ∃ v, ∀ k,
      P v (2 * k) = -P u (2 * k + 1) ∧ P v (2 * k + 1) = P u (2 * k))
    (hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x))
    (hd : ∀ u, P' (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x u) = P u) :
    o.PreservesAt o' φ x := by
  obtain ⟨b, -, k, hk⟩ := exists_basis_pairForm finrank_euclideanSpace_fin P hP rfl hJ
  let A : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (φ x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x).toLinearMap hbij
  refine ⟨A, fun v => rfl, ?_⟩
  change _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (φ x)) (Equiv.refl (Fin planeRank))
    (_root_.Orientation.map (Fin planeRank) A (o.toFun x)) = _
  rw [_root_.Orientation.reindex_refl, Equiv.refl_apply]
  rw [← ho b ⟨k, hk⟩, ← Basis.orientation_map]
  refine ho' (b.map A) ⟨k, lt_of_lt_of_eq hk ?_⟩
  rw [pairForm_apply, pairForm_apply]
  exact congrArg Matrix.det (congrArg Matrix.of (funext fun i => funext fun j =>
    (congrFun (hd (b i)) _).symm))

end StableMappingClass.HomSpaces
