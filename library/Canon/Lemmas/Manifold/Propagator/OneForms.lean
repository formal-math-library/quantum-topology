/-
Closed one-forms on a connected manifold with finite first homology are exact.
-/
import Canon.Lemmas.Covering.CocyclePotential
import Canon.Lemmas.Manifold.Propagator.ConvexCover
import Canon.Lemmas.Manifold.Propagator.Retraction
import Canon.Lemmas.Manifold.Propagator.ZeroForms
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Closed one-forms when the first homology is finite

Local primitives of a closed one-form are a local cocycle with values in `ℝ`.  Its holonomy is a
homomorphism from the fundamental group to a torsion-free abelian group, so it is trivial when
`H₁(M; ℤ)` is finite, and the covering of the cocycle has a section: a primitive.

## Main results

* `FundamentalGroup.eq_one_of_finite_homology`: homomorphisms to torsion-free abelian groups.
* `Manifold.exists_extDeriv_eq_of_finite_homology`: closed one-forms are exact.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

open AlgebraicTopology in
/-- A homomorphism from the fundamental group of a space with finite first homology to a
torsion-free commutative group is trivial. -/
theorem FundamentalGroup.eq_one_of_finite_homology {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X)
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))]
    {G : Type*} [CommGroup G] [IsMulTorsionFree G] (f : FundamentalGroup X x →* G) : f = 1 := by
  have : Finite (Additive (Abelianization (FundamentalGroup X x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x).symm.toEquiv
  have : Finite (Abelianization (FundamentalGroup X x)) := Finite.of_equiv _ Additive.toMul
  ext p
  have h : IsOfFinOrder (f p) := by
    rw [← Abelianization.lift_apply_of f p]
    exact (Abelianization.lift f).isOfFinOrder (isOfFinOrder_of_finite _)
  exact h.eq_one'

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every point has an open preconnected neighbourhood on which closed forms of positive degree
are exact. -/
theorem exists_nhd_exact {q : ℕ} (x : M)
    {ν : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hν : IsSmoothForm I ν)
    (hd : extDeriv I ν = 0) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ ζ, IsSmoothFormOn I U ζ ∧ ∀ y ∈ U, extDeriv I ζ y = ν y := by
  set φ := extChartAt I x
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))
  set O := φ.source ∩ φ ⁻¹' Metric.ball (φ x) ρ
  have hOo : IsOpen O :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  have him : φ '' O = Metric.ball (φ x) ρ := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => hy.2) fun z hz =>
      ⟨φ.symm z, ⟨φ.map_target (hρt hz), ?_⟩, φ.right_inv (hρt hz)⟩
    show φ (φ.symm z) ∈ Metric.ball (φ x) ρ
    rwa [φ.right_inv (hρt hz)]
  have hc : ContractsToPoints I O :=
    contractsToPoints_of_convex (a := x) inter_subset_left (by rw [him]; exact convex_ball _ _)
  have hxO : x ∈ O := ⟨mem_extChartAt_source x, Metric.mem_ball_self hρ⟩
  obtain ⟨G, hG, h1, h0⟩ := hc x hxO
  exact ⟨O, hOo, hxO, exists_extDeriv_eq_of_const hOo hG h1 h0 (hν.isSmoothFormOn O)
    fun y _ => by rw [hd]; rfl⟩

/-- **Closed one-forms are exact when the first homology is finite.** -/
theorem exists_extDeriv_eq_of_finite_homology [LocallyPathConnectedSpace M]
    [PathConnectedSpace M]
    [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
    {ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hν : IsSmoothForm I ν)
    (hd : extDeriv I ν = 0) :
    ∃ g : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ, IsSmoothForm I g ∧ extDeriv I g = ν := by
  choose U hUo hxU ζ hζ hζd using fun x => exists_nhd_exact x hν hd
  have hdiff : ∀ (a b : M), ∀ z ∈ U a ∩ U b,
      ∀ᶠ y in 𝓝 z, ζ a y ![] - ζ b y ![] = ζ a z ![] - ζ b z ![] := fun a b z hz =>
    ((((hζ a).mono inter_subset_left).sub ((hζ b).mono inter_subset_right)).eventually_eq
      ((hUo a).inter (hUo b)) (fun y hy => by
        rw [((hζ a).mono inter_subset_left).extDeriv_sub ((hζ b).mono inter_subset_right) hy,
          hζd a y hy.1, hζd b y hy.2, sub_self]) hz).mono fun y hy => hy
  let φ : M → M → Multiplicative ℝ := fun a y => Multiplicative.ofAdd (ζ a y ![] - ζ a a ![])
  have hφ : IsLocalCocycle φ :=
    { self := fun a => by simp [φ]
      trans := fun a => by
        filter_upwards [(hUo a).mem_nhds (hxU a)] with b hb
        filter_upwards [hdiff a b b ⟨hb, hxU b⟩] with z hz
        simp only [φ, ← ofAdd_add]
        congr 1
        linarith }
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨g, hg⟩ := hφ.exists_potential x₀ (FundamentalGroup.eq_one_of_finite_homology x₀ _)
  set Z : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
      (Multiplicative.toAdd (g x))
  let C : M → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ := fun a y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0)
      (Multiplicative.toAdd (g a) - ζ a a ![])
  have hloc : ∀ a, ∀ᶠ y in 𝓝 a, Z y = (ζ a + C a) y := fun a => by
    filter_upwards [hg a] with y hy
    ext v
    show Multiplicative.toAdd (g y) = ζ a y v + (Multiplicative.toAdd (g a) - ζ a a ![])
    rw [hy, Subsingleton.elim v ![]]
    simp only [φ, toAdd_mul, toAdd_ofAdd]
    ring
  have hconst : ∀ (a : M) (c : ℝ), IsSmoothFormOn I (U a) fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) c := fun a c =>
    (isSmoothForm_constOfIsEmpty_const c).isSmoothFormOn _
  refine ⟨Z, isSmoothForm_of_forall_contDiffWithinAt fun a => ?_, funext fun a => ?_⟩
  · obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 (hloc a)
    exact (((hζ a).add (hconst a _)).mono inter_subset_right).congr (hWo.inter (hUo a))
      (fun y hy => hW y hy.1) a ⟨haW, hxU a⟩
  · obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 (hloc a)
    rw [extDeriv_congr_of_eqOn hWo hW haW, (hζ a).extDeriv_add (hconst a _) (hxU a),
      hζd a a (hxU a), extDeriv_constOfIsEmpty_const, Pi.zero_apply, add_zero]

end Manifold
