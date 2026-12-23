/-
The integral of the form of a top cocycle is its value on a fundamental cycle.
-/
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Periods
import Canon.Lemmas.Manifold.CechDeRham.TwoForms
import Canon.Lemmas.Manifold.CechDeRham.WedgeTwo
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle

/-!
# The evaluation of forms of cocycles

On a closed oriented manifold the integral of the form of a singular cocycle of top degree, for a
fine partition of unity, is the value of the cocycle on a smooth fundamental cycle.  On a
four-manifold the wedge of the forms of two two-cocycles integrates to the value of their cup
product.

## Main results

* `CechDeRham.Retract.integral_form`: the evaluation.
* `CechDeRham.Retract.integral_wedgeForms_form`: the cup product.
-/

open Set Metric CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham.Retract

open Manifold

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] (R : Retract n M) {A : Type*} [Fintype A]
  {ρ : A → M → ℝ} {p : A → M} {δ : ℝ}

/-- The periods of the form of a cocycle of positive degree are its values. -/
theorem chainIntegral_form (hρ : IsPartition (𝓡 n) ρ)
    (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ)
    (hδ : 2 * δ ≤ R.radius) {φ : singularCochain M ℝ (m + 1)}
    (hφ : singularCoboundary ℝ M ℝ (m + 1) φ = 0)
    {z : SmoothSimplex (𝓡 n) M (m + 1) →₀ ℤ} (hz : chainBoundary m z = 0) :
    chainIntegral (𝓡 n) (R.form ρ p φ) z =
      Finsupp.linearCombination ℤ φ (toSingularChain (m + 1) z) := by
  set U : Set (EuclideanSpace ℝ (Fin R.dim)) := thickening R.radius (range R.emb) with hUdef
  have hU : IsOpen U := isOpen_thickening
  set c : (SmoothSimplex (𝓡 n) M (m + 1) →₀ ℤ) →+ ℝ :=
    ((Finsupp.linearCombination ℤ φ).comp (toSingularChain (m + 1))).toAddMonoidHom with hc
  have hc0 : ∀ B, c (chainBoundary (m + 1) B) = 0 := fun B => by
    show Finsupp.linearCombination ℤ φ (toSingularChain (m + 1) (chainBoundary (m + 1) B)) = 0
    rw [← singularChainBoundary_toSingularChain,
      ← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  obtain ⟨ε, hε, hεR, hεp⟩ := R.exists_forall_dist_proj
    (δ := R.radius - δ - δ / 2) (by linarith [R.radius_pos])
  have hgood : ∀ x, ∃ B S : Set (EuclideanSpace ℝ (Fin R.dim)), B ∈ 𝓝 (R.emb x) ∧ Convex ℝ B ∧
      B ⊆ U ∧ B ⊆ S ∧ Convex ℝ S ∧ S ⊆ U ∧
      ∀ w ∈ B, ∀ a, R.proj w ∈ tsupport (ρ a) → R.emb (p a) ∈ S := by
    intro x
    have hsub : ball (R.emb x) R.radius ⊆ U := fun w hw =>
      mem_thickening_iff.2 ⟨_, mem_range_self x, mem_ball.1 hw⟩
    refine ⟨ball (R.emb x) ε, ball (R.emb x) R.radius, ball_mem_nhds _ hε, convex_ball _ _,
      (ball_subset_ball hεR).trans hsub, ball_subset_ball hεR, convex_ball _ _, hsub,
      fun w hw a ha => mem_ball.2 ?_⟩
    calc dist (R.emb (p a)) (R.emb x)
        ≤ dist (R.emb (R.proj w)) (R.emb (p a)) + dist (R.emb (R.proj w)) (R.emb x) :=
          dist_triangle_left _ _ _
      _ < R.radius := by
          linarith [hp a _ ha, hεp x w hw, dist_nonneg (x := R.emb (R.proj w)) (y := R.emb (p a))]
  obtain ⟨-, -, h⟩ := PeriodRealisation.chainIntegral_cochainForm_tupleCochain
    (I := 𝓡 n) (J := 𝓡 n) (j := id) contMDiff_id R.smooth_emb hU R.smooth_proj R.proj_emb hU
    R.smooth_proj (fun _ _ => rfl) hρ (p := fun a => R.emb (p a)) hgood c hc0
  have hform : R.form ρ p φ = cochainForm (𝓡 n) ρ (m + 1) (fun a =>
      PeriodRealisation.tupleCochain hU R.smooth_proj c ((fun b => R.emb (p b)) ∘ a)) := by
    refine funext fun x => cochainForm_congr fun a ha => ?_
    have hnear : R.Near R.radius (p ∘ a) := (near_of_mem_tsupport R hp ha).mono hδ
    have hhull : convexHull ℝ (range ((fun b => R.emb (p b)) ∘ a)) ⊆ U :=
      (convexHull_min (range_subset_iff.2 fun i => mem_ball.2 (hnear i 0)) (convex_ball _ _)).trans
        fun w hw => mem_thickening_iff.2 ⟨_, mem_range_self (p (a 0)), mem_ball.1 hw⟩
    rw [PeriodRealisation.tupleCochain, dif_pos hhull]
    show φ (R.straight (p ∘ a)) = Finsupp.linearCombination ℤ φ
      (toSingularChain (m + 1) (Finsupp.single _ 1))
    rw [toSingularChain_single, Finsupp.linearCombination_single, one_smul]
    refine congrArg φ (SingularSimplex.ext_toMap fun s => ?_)
    rw [toMap_straight R hnear]
    exact (SmoothSimplex.toSingular_apply
      (PeriodRealisation.tupleSimplex hU R.smooth_proj _ hhull) s).symm
  rw [hform, h z hz]
  have hid : pushChain (contMDiff_id (I := 𝓡 n) (M := M) (n := ∞)) (m + 1) z = z :=
    Finsupp.mapDomain_id
  rw [hid]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [CompactSpace M] (R : Retract (m + 1) M)

/-- The integral is additive on smooth forms of top degree. -/
private theorem integral_add_form [T2Space M] [IsManifold (𝓡 (m + 1)) 1 M] [Nonempty M]
    (o : Orientation (𝓡 (m + 1)) M)
    {α β : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 (m + 1)) α) (hβ : IsSmoothForm (𝓡 (m + 1)) β) :
    integral (𝓡 (m + 1)) o (α + β) =
      integral (𝓡 (m + 1)) o α + integral (𝓡 (m + 1)) o β := by
  have key : ∀ c : SmoothSimplex (𝓡 (m + 1)) M (m + 1) →₀ ℤ,
      chainIntegral (𝓡 (m + 1)) (α + β) c =
        chainIntegral (𝓡 (m + 1)) α c + chainIntegral (𝓡 (m + 1)) β c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg]
      exact add_add_add_comm _ _ _ _
    | single σ k =>
      have hσ := σ.integral_add hα hβ
      first
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, mul_add]
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, smul_add]
        | simp [chainIntegral, hσ, mul_add]
  have hadd : IsSmoothForm (𝓡 (m + 1)) (α + β) := by
    first
      | exact hα.add hβ
      | exact fun x₀ => (hα x₀).add (hβ x₀)
  obtain ⟨c, -, -, hint⟩ := exists_isFundamentalCycle_integral_eq o
  rw [hint _ hadd, hint _ hα, hint _ hβ, key]

/-- **The integral of the form of a top cocycle is its value on a fundamental cycle.** -/
theorem integral_form [T2Space M] [IsManifold (𝓡 (m + 1)) 1 M] [Nonempty M]
    (o : Orientation (𝓡 (m + 1)) M) {ρ : A → M → ℝ} {p : A → M}
    (hρ : IsPartition (𝓡 (m + 1)) ρ)
    (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ)
    (hδ : 2 * δ ≤ R.radius) {φ : singularCochain M ℝ (m + 1)}
    (hφ : singularCoboundary ℝ M ℝ (m + 1) φ = 0)
    {z : singularChain M (m + 1)} (hz : IsFundamentalCycle o z) :
    integral (𝓡 (m + 1)) o (R.form ρ p φ) = Finsupp.linearCombination ℤ φ z := by
  obtain ⟨c, hc, hcz, hint⟩ := exists_isFundamentalCycle_integral_eq o
  rw [hint _ (R.isSmoothForm_form hρ φ), R.chainIntegral_form hρ hp hδ hφ hc]
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hcz
  have h0 : Finsupp.linearCombination ℤ φ (singularChainBoundary M (m + 1 + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  rwa [hw, map_sub, sub_eq_zero] at h0

section FourManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] (R : Retract 4 M)

/-- **The wedge of the forms of two cocycles integrates to the value of their cup product.** -/
theorem integral_wedgeForms_form [T2Space M] [IsManifold (𝓡 4) 1 M] [Nonempty M]
    (o : Orientation (𝓡 4) M) {ρ : A → M → ℝ} {p : A → M} (hρ : IsPartition (𝓡 4) ρ)
    (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ)
    (hδ : 2 * δ ≤ R.radius) {φ ψ : singularCochain M ℝ 2}
    (hφ : singularCoboundary ℝ M ℝ 2 φ = 0) (hψ : singularCoboundary ℝ M ℝ 2 ψ = 0)
    {z : singularChain M 4} (hz : IsFundamentalCycle o z) :
    integral (𝓡 4) o (wedgeForms (R.form ρ p φ) (R.form ρ p ψ)) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) z := by
  have hclosed : ∀ χ : singularCochain M ℝ 2, singularCoboundary ℝ M ℝ 2 χ = 0 →
      ∀ x, ∀ v : Fin 4 → M, (∀ i, ∃ a, x ∈ tsupport (ρ a) ∧ p a = v i) →
        coboundary (R.pull χ) v = 0 := by
    intro χ hχ x v hv
    choose a ha hav using hv
    obtain rfl : p ∘ a = v := funext hav
    rw [R.coboundary_pull χ ((near_of_mem_tsupport R hp ha).mono hδ), hχ]
    rfl
  obtain ⟨γ, hγ, h⟩ := exists_wedgeForms_cochainForm hρ p (R.pull φ) (R.pull ψ)
    (hclosed φ hφ) (hclosed ψ hψ)
  have hcup : cochainForm (𝓡 4) ρ 4 (fun a => cupTwo (R.pull φ) (R.pull ψ) (p ∘ a)) =
      R.form ρ p (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) := by
    refine funext fun x => cochainForm_congr fun a ha => ?_
    exact (R.pull_cochainCup φ ψ ((near_of_mem_tsupport R hp ha).mono hδ)).symm
  have hadd : ∀ {α β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ},
      IsSmoothForm (𝓡 4) α → IsSmoothForm (𝓡 4) β →
        integral (𝓡 4) o (α + β) = integral (𝓡 4) o α + integral (𝓡 4) o β :=
    fun hα hβ => integral_add_form (m := 3) o hα hβ
  rw [form, form, h, hcup, hadd (R.isSmoothForm_form hρ _) hγ.extDeriv,
    integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm hγ, add_zero]
  have hcoc : singularCoboundary ℝ M ℝ 4 (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (X := M) (LinearMap.mul ℝ ℝ)
      (LinearMap.mem_ker.2 hφ) (LinearMap.mem_ker.2 hψ))
  exact integral_form (m := 3) R o hρ hp hδ hcoc hz

end FourManifold

end CechDeRham.Retract
