/-
Tests for Poincaré–Lefschetz duals of real first cohomology classes.
-/
import Canon.AlgebraicTopology.SingularHomology.CapProduct
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Manifold.Models.ClosedBall
import Canon.Manifold3.RealClass.Sanity
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Lemmas.Manifold3.LefschetzDualUnique
import Canon.Manifold3.RealLefschetzDual

/-!
# Tests for `Manifold3.IsRealLefschetzDual`

* The cap product of a single simplex is the value on its front edge times its back face; it is
  the cap product of singular chains, passed to relative chains.
* The cap product of a cocycle with a chain whose boundary lies on `∂N` is a relative cycle, so
  as soon as there is a fundamental cycle every class has a dual.
* The relation is homogeneous, and reversing the orientation changes the sign.
* On a compact manifold, with or without boundary, a class has at most one dual.
* The three-torus: the class of a winding number has a nonzero dual, which is not dual to `0`
  and pairs to `1`, not to `-1`, with the cup product of the two other winding classes.
* The closed ball: `0` is dual to `0`.  The half-space, which is not compact: nothing is dual.
-/


noncomputable section

namespace Manifold3.RealLefschetzDualSanity

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

variable (N) in
/-- The relative chains of `(N, ∂N)`. -/
abbrev relChains : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)

/-- The relative chain of one singular simplex. -/
def relSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌) : (relChains N).X n :=
  ((toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).f n).hom
    (singularChainComplexB.ofSimplex ℝ n
      ⟨fun t => ⟨SingularSimplex.toMap σ t, Set.mem_univ _⟩,
        (SingularSimplex.toMap σ).continuous.subtype_mk _⟩)

/-- The boundary of a relative simplex is the alternating sum of its faces. -/
theorem d_relSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n + 1⦌) :
    ((relChains N).d (n + 1) n).hom (relSimplex σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        relSimplex ((TopCat.toSSet.obj (TopCat.of N)).δ i σ) := by
  have h := congrArg (fun φ => φ.hom (singularChainComplexB.ofSimplex ℝ (n + 1)
      (⟨fun t => ⟨SingularSimplex.toMap σ t, Set.mem_univ _⟩,
        (SingularSimplex.toMap σ).continuous.subtype_mk _⟩ :
          C(stdSimplex ℝ (Fin (n + 2)), (Set.univ : Set N)))))
    ((toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).comm
      (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  rw [singularChainComplexB.d_ofSimplex, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 2

/-- A simplex in `∂N` is zero in the relative chains. -/
theorem relSimplex_eq_zero {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ (𝓡∂ 3).boundary N) : relSimplex σ = 0 := by
  let b : C(stdSimplex ℝ (Fin (n + 1)), (𝓡∂ 3).boundary N) :=
    ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩,
      (SingularSimplex.toMap σ).continuous.subtype_mk _⟩
  have h := congrArg (fun φ => (φ.f n).hom (singularChainComplexB.ofSimplex ℝ n b))
    (Limits.cokernel.condition (inclusionChainMap ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
      (Set.subset_univ _)))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
    ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [inclusionChainMap, singularChainComplexB.map_ofSimplex] at h
  exact h

/-- Value.  The cap product with one simplex with coefficient `a` is `a α(σ₀₁) σ₁₂₃`. -/
theorem relativeCap_single (α : singularCochain N ℝ 1)
    (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋3⦌) (a : ℤ) :
    relativeCap α (Finsupp.single σ a) =
      ((a : ℝ) * α ((TopCat.toSSet.obj (TopCat.of N)).map (frontFace 1 3).op σ)) •
        relSimplex ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 2 3).op σ) := by
  rw [relativeCap, Finsupp.sum_single_index]
  · rfl
  · simp

/-- The cap product is additive in the chain. -/
theorem relativeCap_add (α : singularCochain N ℝ 1) (μ ν : singularChain N 3) :
    relativeCap α (μ + ν) = relativeCap α μ + relativeCap α ν := by
  unfold relativeCap
  refine Finsupp.sum_add_index' (fun σ => ?_) (fun σ a b => ?_)
  · simp
  · rw [← add_smul, ← add_mul, ← Int.cast_add]

/-- The cap product with the negative chain. -/
theorem relativeCap_neg (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
    relativeCap α (-μ) = -relativeCap α μ := by
  have h0 : relativeCap α (0 : singularChain N 3) = 0 := Finsupp.sum_zero_index
  have h := relativeCap_add α μ (-μ)
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The cap product is homogeneous in the cochain. -/
theorem relativeCap_smul (r : ℝ) (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
    relativeCap (r • α) μ = r • relativeCap α μ := by
  unfold relativeCap
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The edge from the vertex `a` to the vertex `b`. -/
def edge {n : ℕ} (a b : Fin (n + 1)) (h : a ≤ b) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The map `τ ↦ α(τ₀₁) τ₁₂` from `2`-chains to relative `1`-chains. -/
def capTwo (α : singularCochain N ℝ 1) : singularChain N 2 →ₗ[ℤ] (relChains N).X 1 :=
  Finsupp.linearCombination ℤ fun τ =>
    α ((TopCat.toSSet.obj (TopCat.of N)).map (frontFace 1 2).op τ) •
      relSimplex ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 1 2).op τ)

/-- Boundary formula: `∂ (α ∩ μ) = - α ∩ ∂μ` for a cocycle `α`. -/
theorem d_relativeCap {α : singularCochain N ℝ 1} (hα : α ∈ singularCocyclesB ℝ N ℝ 1)
    (μ : singularChain N 3) :
    ((relChains N).d 2 1).hom (relativeCap α μ) = -capTwo α (singularChainBoundary N 3 μ) := by
  induction μ using Finsupp.induction_linear with
  | zero =>
    have h0 : relativeCap α (0 : singularChain N 3) = 0 := Finsupp.sum_zero_index
    rw [h0, map_zero, map_zero, map_zero, neg_zero]
  | add μ ν hμ hν => rw [relativeCap_add, map_add, hμ, hν, map_add, map_add, neg_add]
  | single σ a =>
    let S := TopCat.toSSet.obj (TopCat.of N)
    let e : ∀ i j : Fin 4, i ≤ j → S _⦋1⦌ := fun i j h => S.map (edge i j h).op σ
    have hd : ∀ (i : Fin 4) (f : ⦋1⦌ ⟶ ⦋2⦌),
        S.map f.op (S.δ i σ) = S.map (f ≫ SimplexCategory.δ i).op σ := fun i f => by
      rw [op_comp, Functor.map_comp]; rfl
    have hd' : ∀ (i : Fin 3) (f : ⦋2⦌ ⟶ ⦋3⦌),
        S.δ i (S.map f.op σ) = S.map (SimplexCategory.δ i ≫ f).op σ := fun i f => by
      rw [op_comp, Functor.map_comp]; rfl
    have hedge : ∀ (f : ⦋1⦌ ⟶ ⦋3⦌) (i j : Fin 4) (h : i ≤ j),
        f.toOrderHom 0 = i → f.toOrderHom 1 = j → S.map f.op σ = e i j h := fun f i j h h0 h1 => by
      obtain rfl : f = edge i j h := by
        ext k
        fin_cases k
        · exact congrArg Fin.val h0
        · exact congrArg Fin.val h1
      rfl
    have hcoc : α (e 1 2 (by decide)) - α (e 0 2 (by decide)) + α (e 0 1 (by decide)) = 0 := by
      have hfront : singularCoboundary ℝ N ℝ 1 α (S.map (frontFace 2 3).op σ) = 0 :=
        congrFun (LinearMap.mem_ker.1 hα) _
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk] at hfront
      erw [Fin.sum_univ_three] at hfront
      rw [hd' 0, hd' 1, hd' 2, hedge _ 1 2 (by decide) rfl rfl, hedge _ 0 2 (by decide) rfl rfl,
        hedge _ 0 1 (by decide) rfl rfl] at hfront
      simpa [sub_eq_add_neg] using hfront
    rw [relativeCap_single, map_smul, d_relSimplex]
    erw [Fin.sum_univ_three]
    rw [hedge (frontFace 1 3) 0 1 (by decide) rfl rfl, hd' 0, hd' 1, hd' 2,
      hedge _ 2 3 (by decide) rfl rfl, hedge _ 1 3 (by decide) rfl rfl,
      hedge _ 1 2 (by decide) rfl rfl]
    have hb : singularChainBoundary N 3 (Finsupp.single σ a) =
        ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ) * a) • Finsupp.single (S.δ i σ) 1 := by
      change (∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lmapDomain ℤ ℤ (S.δ i))
        (Finsupp.single σ a) = _
      simp [LinearMap.sum_apply, Finsupp.smul_single]
    rw [hb, map_sum]
    simp only [map_smul, capTwo, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_four]
    rw [hd 0, hd 0, hd 1, hd 1, hd 2, hd 2, hd 3, hd 3,
      hedge _ 1 2 (by decide) rfl rfl, hedge _ 2 3 (by decide) rfl rfl,
      hedge _ 0 2 (by decide) rfl rfl, hedge _ 2 3 (by decide) rfl rfl,
      hedge _ 0 1 (by decide) rfl rfl, hedge _ 1 3 (by decide) rfl rfl,
      hedge _ 0 1 (by decide) rfl rfl, hedge _ 1 2 (by decide) rfl rfl]
    have h02 : α (e 0 2 (by decide)) = α (e 0 1 (by decide)) + α (e 1 2 (by decide)) := by
      linarith [hcoc]
    rw [h02]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, neg_mul, one_mul, mul_neg, neg_neg, pow_succ, mul_one,
      ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module

/-- Property.  The cap product of a cocycle with a chain whose boundary lies in `∂N` is a cycle
relative to `∂N`. -/
theorem isCycle_relativeCap {α : singularCochain N ℝ 1} (hα : α ∈ singularCocyclesB ℝ N ℝ 1)
    {μ : singularChain N 3}
    (hμ : singularChainBoundary N 3 μ ∈ singularChainsIn N ((𝓡∂ 3).boundary N) 2) :
    IsCycle ℝ (relChains N) 2 (relativeCap α μ) := by
  refine (isCycle_succ_iff ℝ 1 _).2 ?_
  rw [d_relativeCap hα, neg_eq_zero]
  obtain ⟨c, hc⟩ := hμ
  rw [← hc]
  refine DFunLike.congr_fun
    (Finsupp.lhom_ext (φ := (capTwo α).comp (Finsupp.lmapDomain ℤ ℤ _)) (ψ := 0) fun τ b => ?_) c
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, capTwo, Finsupp.linearCombination_single]
  rw [relSimplex_eq_zero fun t => ?_, smul_zero, smul_zero]
  exact (SingularSimplex.toMap
    ((TopCat.toSSet.obj (TopCat.of ((𝓡∂ 3).boundary N))).map (backFace 1 2).op τ) t).2

variable [IsManifold (𝓡∂ 3) 1 N] [ConnectedSpace N] {x₀ : N}
  {o : Manifold.Orientation (𝓡∂ 3) N} {v : RealFirstCohomology N x₀}
  {z : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2}

/-- Property.  Where there is a fundamental cycle every class has a dual. -/
theorem exists_isRealLefschetzDual [PathConnectedSpace N] {μ : singularChain N 3}
    (hμ : Manifold.IsFundamentalCycle o μ) (v : RealFirstCohomology N x₀) :
    ∃ z, IsRealLefschetzDual o v z := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneEquivHom ℝ N ℝ x₀).symm v)
  refine ⟨_, μ, φ.1, hμ, φ.2, fun γ => ?_, isCycle_relativeCap φ.2 hμ.2.1, rfl⟩
  rw [← singularCohomologyOneEquivHom_mk x₀ φ γ, hφ, LinearEquiv.apply_symm_apply]

/-- Property.  The relation is homogeneous. -/
theorem isRealLefschetzDual_smul (h : IsRealLefschetzDual o v z) (r : ℝ) :
    IsRealLefschetzDual o (r • v) (r • z) := by
  obtain ⟨μ, α, hμ, hα, hv, hc, rfl⟩ := h
  refine ⟨μ, r • α, hμ, Submodule.smul_mem _ r hα, fun γ => ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, hv γ]
    rfl
  · rw [relativeCap_smul]
    exact IsCycle.smul ℝ 2 r hc
  · rw [relativeCap_smul]
    exact cycleClass_smul ℝ 2 r _ hc

/-- Property.  Reversing the orientation negates the dual. -/
theorem isRealLefschetzDual_neg_orientation (h : IsRealLefschetzDual o v z) :
    IsRealLefschetzDual (-o) v (-z) := by
  obtain ⟨μ, α, hμ, hα, hv, hc, rfl⟩ := h
  refine ⟨-μ, α, hμ.neg_of_toFun_eq_neg (fun _ => rfl), hα, hv, ?_, ?_⟩
  · rw [relativeCap_neg]
    exact IsCycle.neg ℝ 2 hc
  · rw [relativeCap_neg]
    exact cycleClass_neg ℝ 2 _ hc

/-- Property.  Nothing is dual to anything on a space that is not compact. -/
theorem compactSpace_of_isRealLefschetzDual {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N] [ConnectedSpace N] {x₀ : N}
    {o : Manifold.Orientation (𝓡∂ 3) N} {v : RealFirstCohomology N x₀}
    {z : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) : CompactSpace N := by
  obtain ⟨μ, -, hμ, -⟩ := h
  exact Manifold.IsFundamentalCycle.compactSpace (d := 2) hμ

/-- Example.  On the closed ball `0` is dual to `0`. -/
theorem isRealLefschetzDual_closedBall (x₀ : Manifold.ClosedBall 3) :
    IsRealLefschetzDual (Manifold.ClosedBall.orientation 3) (0 : RealFirstCohomology _ x₀) 0 := by
  obtain ⟨z, hz⟩ := exists_isRealLefschetzDual
    (Manifold.ClosedBall.isFundamentalCycle_ballChain 3) (0 : RealFirstCohomology _ x₀)
  simpa using isRealLefschetzDual_smul hz 0

/-- The half-space is connected: it is convex. -/
local instance : ConnectedSpace (EuclideanHalfSpace 3) :=
  isConnected_iff_connectedSpace.1 <| (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 3)).toLinearMap.isLinear 0).isConnected ⟨0, by simp⟩

/-- Non-example.  On the half-space, which is not compact, nothing is dual to anything. -/
theorem not_isRealLefschetzDual_halfSpace (o : Manifold.Orientation (𝓡∂ 3) (EuclideanHalfSpace 3))
    (x₀ : EuclideanHalfSpace 3) (v : RealFirstCohomology (EuclideanHalfSpace 3) x₀)
    (z : relativeHomology ℝ (Set.univ : Set (EuclideanHalfSpace 3))
      ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) (Set.subset_univ _) 2) :
    ¬ IsRealLefschetzDual o v z := fun h => by
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := compactSpace_of_isRealLefschetzDual h
  have hcl : IsClosed ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := (𝓡∂ 3).isClosed_boundary one_ne_zero
  exact not_isCompact_boundary_halfSpace hcl.isCompact

/-- Property.  On a compact manifold, with or without boundary, a class has at most one dual:
neither the fundamental cycle nor the representing cocycle matters. -/
theorem isRealLefschetzDual_unique {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [CompactSpace N]
    [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) N] [ConnectedSpace N] {x₀ : N}
    {o : Manifold.Orientation (𝓡∂ 3) N} {v : RealFirstCohomology N x₀}
    {z z' : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) (h' : IsRealLefschetzDual o v z') : z = z' :=
  h.unique h'

/-! ### Closed manifolds -/

section Closed

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [BoundarylessManifold (𝓡∂ 3) N]

variable (N) in
/-- Without boundary the chains of the boundary vanish in the chains of the manifold. -/
theorem inclusion_comp_val_eq_zero :
    inclusionChainMap ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) ≫
      singularChainMap ℝ (⟨Subtype.val, continuous_subtype_val⟩ : C((Set.univ : Set N), N)) =
      0 := by
  have : IsEmpty ((𝓡∂ 3).boundary N) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    infer_instance
  ext n : 1
  refine SSet.chainComplex_hom_ext fun s => ?_
  exact isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))

variable (N) in
/-- Without boundary relative chains are absolute chains. -/
def absoluteChains : relChains N ⟶ singularChainComplexB ℝ N :=
  Limits.cokernel.desc _ _ (inclusion_comp_val_eq_zero N)

/-- A relative simplex goes to that simplex. -/
theorem absoluteChains_relSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌) :
    ((absoluteChains N).f n).hom (relSimplex σ) =
      singularChainComplexB.ofSimplex ℝ n (SingularSimplex.toMap σ) := by
  have h := congrArg (fun φ => (φ.f n).hom (singularChainComplexB.ofSimplex ℝ n
      (⟨fun t => ⟨SingularSimplex.toMap σ t, Set.mem_univ _⟩,
        (SingularSimplex.toMap σ).continuous.subtype_mk _⟩ :
          C(stdSimplex ℝ (Fin (n + 1)), (Set.univ : Set N)))))
    (Limits.cokernel.π_desc (inclusionChainMap ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
      (Set.subset_univ _)) (singularChainMap ℝ ⟨Subtype.val, continuous_subtype_val⟩)
      (inclusion_comp_val_eq_zero N))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  rw [singularChainComplexB.map_ofSimplex]
  rfl

/-- A cochain `φ` takes on the cap product of `α` and `μ` the value of `α ∪ φ` on `μ`. -/
theorem eval_absoluteChains_relativeCap (α : singularCochain N ℝ 1) (φ : singularCochain N ℝ 2)
    (μ : singularChain N 3) :
    singularChainEval ℝ 2 φ (((absoluteChains N).f 2).hom (relativeCap α μ)) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2 α φ) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [relativeCap, Finsupp.sum_zero_index]; simp
  | add μ ν hμ hν => rw [relativeCap_add, map_add, map_add, hμ, hν, map_add]
  | single σ a =>
    rw [relativeCap_single, map_smul, map_smul, absoluteChains_relSimplex,
      singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainEval_singularSimplexChain, Finsupp.linearCombination_single, cochainCup_apply]
    simp only [smul_eq_mul, zsmul_eq_mul, LinearMap.mul_apply']
    erw [Equiv.symm_apply_apply]
    ring

variable (N) in
/-- Without boundary the passage to absolute chains is injective on homology. -/
theorem injective_homologyMap_absoluteChains (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (absoluteChains N) n).hom := by
  have h : absoluteChains N ≫ singularChainMap ℝ (⟨fun x => ⟨x, Set.mem_univ x⟩,
        continuous_id.subtype_mk _⟩ : C(N, (Set.univ : Set N))) ≫
      toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) =
      𝟙 (relChains N) := by
    refine (Limits.coequalizer.hom_ext ?_)
    refine (Limits.cokernel.π_desc_assoc _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← singularChainMap_comp]
    exact (congrArg (· ≫ toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
      (Set.subset_univ _)) (singularChainMap_id (R := ℝ) (X := (Set.univ : Set N)))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  intro a b hab
  have h' := congrArg (fun f => HomologicalComplex.homologyMap f n) h
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h'
  have ha := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') a
  have hb := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') b
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    at ha hb
  rw [← ha, ← hb, hab]

/-- Property.  On a closed manifold a class has at most one dual: neither the fundamental cycle
nor the cocycle matters. -/
theorem eq_of_isRealLefschetzDual [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold (𝓡∂ 3) 1 N] {x₀ : N} {o : Manifold.Orientation (𝓡∂ 3) N}
    {v : RealFirstCohomology N x₀}
    {z z' : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) (h' : IsRealLefschetzDual o v z') : z = z' := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨μ, α, hμ, hα, hv, hc, rfl⟩ := h
  obtain ⟨μ', α', hμ', hα', hv', hc', rfl⟩ := h'
  have hclass : (Submodule.Quotient.mk ⟨α, hα⟩ : singularCohomologyB ℝ N ℝ 1) =
      Submodule.Quotient.mk ⟨α', hα'⟩ := by
    refine (singularCohomologyOneEquivHom ℝ N ℝ x₀).injective (AddMonoidHom.ext fun γ => ?_)
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ.toMul)
    have hγ : γ = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
      rw [show Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath γ.toMul from hp]
      rfl
    rw [hγ, singularCohomologyOneEquivHom_mk, singularCohomologyOneEquivHom_mk]
    exact (hv p).trans (hv' p).symm
  refine injective_homologyMap_absoluteChains N 2 ?_
  erw [homologyMap_cycleClass ℝ (absoluteChains N) 2 _ hc,
    homologyMap_cycleClass ℝ (absoluteChains N) 2 _ hc']
  refine eq_of_forall_kronecker_eq fun φ => ?_
  rw [singularCohomologyB.kronecker_mk_cycleClass ℝ φ _ (isCycle_map ℝ (absoluteChains N) 2 _ hc),
    singularCohomologyB.kronecker_mk_cycleClass ℝ φ _ (isCycle_map ℝ (absoluteChains N) 2 _ hc'),
    eval_absoluteChains_relativeCap, eval_absoluteChains_relativeCap]
  rw [linearCombination_eq_of_homologous (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) hα φ.2)
    (hμ'.exists_boundary_eq_sub hμ)]
  have hb : (α - α') ∈ singularCoboundariesB ℝ N ℝ 1 :=
    singularCohomologyB.mk_eq_zero_iff.1
      (show (Submodule.Quotient.mk (⟨α, hα⟩ - ⟨α', hα'⟩ : singularCocyclesB ℝ N ℝ 1) :
          singularCohomologyB ℝ N ℝ 1) = 0 by
        rw [Submodule.Quotient.mk_sub, hclass, sub_self])
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ.1
    (show cochainCup (LinearMap.mul ℝ ℝ) 1 2 (α - α') φ.1 ∈
      singularCoboundariesB ℝ N ℝ (2 + 1) from
      cochainCup_mem_singularCoboundaries_left (p := 1) (q := 2) (LinearMap.mul ℝ ℝ) hb φ.2)
  have h0 := congrArg (fun χ => Finsupp.linearCombination ℤ χ μ') hψ
  erw [linearCombination_singularCoboundary_eq (R := ℝ), hμ'.boundary_eq_zero, map_zero,
    map_sub] at h0
  rw [LinearMap.sub_apply] at h0
  erw [linearCombination_sub_fun] at h0
  exact sub_eq_zero.1 h0.symm

end Closed

/-! ### The three-torus -/

/-- The flat three-torus is connected. -/
local instance : ConnectedSpace (Manifold.FlatTorus 3) :=
  have := Manifold.FlatTorus.isPathConnected_torus 3
  inferInstance

/-- The three-torus `ℝ³ / ℤ³`, charted over the half-space. -/
abbrev Torus : Type := Manifold.OverHalfSpace 3 (Manifold.FlatTorus 3)

/-- The torus has no boundary. -/
theorem boundary_torus : (𝓡∂ 3).boundary Torus = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Relative chains of the torus relative to its empty boundary are absolute chains. -/
def toAbsolute : relChains Torus ⟶ singularChainComplexB ℝ Torus :=
  absoluteChains Torus

/-- A cochain `φ` takes on the cap product of `α` and `μ` the value of `α ∪ φ` on `μ`. -/
theorem eval_relativeCap (α : singularCochain Torus ℝ 1) (φ : singularCochain Torus ℝ 2)
    (μ : singularChain Torus 3) :
    singularChainEval ℝ 2 φ ((toAbsolute.f 2).hom (relativeCap α μ)) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2 α φ) μ :=
  eval_absoluteChains_relativeCap α φ μ

/-- The second and third winding cocycles cupped. -/
def areaCocycle : singularCochain Torus ℝ 2 :=
  cochainCup (S := TopCat.toSSet.obj (TopCat.of Torus)) (LinearMap.mul ℝ ℝ) 1 1
    (Manifold.FlatTorus.windingCocycle (1 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
    (Manifold.FlatTorus.windingCocycle (2 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)

/-- The cup product of the three winding cocycles takes the value `1` on the cube. -/
theorem cup_cubeCycle :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2
      (Manifold.FlatTorus.windingCocycle (0 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
      (cochainCup (LinearMap.mul ℝ ℝ) 1 1
        (Manifold.FlatTorus.windingCocycle (1 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
        (Manifold.FlatTorus.windingCocycle (2 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)))
      (Manifold.FlatTorus.cubeCycle 3) = 1 := by
  open Manifold.FlatTorus in
  have hterm : ∀ (π : Equiv.Perm (Fin 3)), cochainCup (LinearMap.mul ℝ ℝ) 1 2
      (windingCocycle (0 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
      (cochainCup (LinearMap.mul ℝ ℝ) 1 1
        (windingCocycle (1 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
        (windingCocycle (2 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1))
      (SingularSimplex.affineSimplex (projMap 3) (cubeVertex π)) =
      if π = 1 then (1 : ℝ) else 0 := by
    intro π
    have h1 : cubeVertex π ∘ (frontFace 1 (1 + 2)).toOrderHom =
        ![cubeVertex π 0, cubeVertex π 1] := by funext j; fin_cases j <;> rfl
    have h2 : cubeVertex π ∘ (backFace 2 (1 + 2)).toOrderHom =
        ![cubeVertex π 1, cubeVertex π 2, cubeVertex π 3] := by funext j; fin_cases j <;> rfl
    have h3 : ![cubeVertex π 1, cubeVertex π 2, cubeVertex π 3] ∘ (frontFace 1 (1 + 1)).toOrderHom =
        ![cubeVertex π 1, cubeVertex π 2] := by funext j; fin_cases j <;> rfl
    have h4 : ![cubeVertex π 1, cubeVertex π 2, cubeVertex π 3] ∘ (backFace 1 (1 + 1)).toOrderHom =
        ![cubeVertex π 2, cubeVertex π 3] := by funext j; fin_cases j <;> rfl
    have hedge : ∀ (i : Fin 3) (k : Fin 3), (windingCocycle i : singularCochain (Manifold.FlatTorus 3) ℝ 1)
        (SingularSimplex.affineSimplex (projMap 3) ![cubeVertex π k.castSucc, cubeVertex π k.succ]) =
        if π k = i then (1 : ℝ) else 0 := by
      intro i k
      rw [windingCocycle_affineSimplex i _ _ (if ((π.symm i : Fin 3) : ℕ) < k then 1 else 0)
        (if ((π.symm i : Fin 3) : ℕ) < k + 1 then 1 else 0)]
      · have : (π k = i) ↔ π.symm i = k := by rw [Equiv.symm_apply_eq]; exact eq_comm
        simp only [this, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · rw [cubeVertex_apply]; simp
      · rw [cubeVertex_apply]; simp
    rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
      h1, h2, cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
      h3, h4]
    have e0 := hedge 0 0
    have e1 := hedge 1 1
    have e2 := hedge 2 2
    simp only [LinearMap.mul_apply']
    erw [e0, e1, e2]
    have hiff : (π = 1) ↔ π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨a, b, c⟩; ext j; fin_cases j <;> simp [a, b, c]
    simp only [hiff, ite_and]
    split_ifs <;> simp
  open Manifold.FlatTorus in
  rw [cubeCycle, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
  · rw [map_zsmul, affineChain, Finsupp.linearCombination_single, hterm, if_pos rfl]
    simp
  · intro π _ hπ
    rw [map_zsmul, affineChain, Finsupp.linearCombination_single, hterm, if_neg hπ]
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Value.  On the three-torus some class has a nonzero dual. -/
theorem exists_isRealLefschetzDual_ne_zero :
    ∃ (x₀ : Torus) (v : RealFirstCohomology Torus x₀)
      (z : relativeHomology ℝ (Set.univ : Set Torus) ((𝓡∂ 3).boundary Torus) (Set.subset_univ _) 2),
      IsRealLefschetzDual (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
        v z ∧ z ≠ 0 := by
  have : PathConnectedSpace Torus := Manifold.FlatTorus.isPathConnected_torus 3
  have hμ : Manifold.IsFundamentalCycle
      (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3) := by
    convert (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 2).overHalfSpace using 1
    rw [Finsupp.lmapDomain_apply]
    exact ((Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id).symm
  let x₀ : Torus := Manifold.FlatTorus.proj 0
  let α : singularCocyclesB ℝ Torus ℝ 1 := Manifold.FlatTorus.windingCocycle (0 : Fin 3)
  have hc := isCycle_relativeCap α.2 hμ.2.1
  refine ⟨x₀, singularCohomologyOneEquivHom ℝ Torus ℝ x₀ (Submodule.Quotient.mk α), _,
    ⟨_, α.1, hμ, α.2, fun γ => (singularCohomologyOneEquivHom_mk x₀ α γ).symm, hc, rfl⟩, ?_⟩
  intro h0
  have h1 := congrArg (HomologicalComplex.homologyMap toAbsolute 2).hom h0
  erw [homologyMap_cycleClass ℝ toAbsolute 2 _ hc] at h1
  replace h1 := h1.trans (map_zero _)
  let φ : singularCocyclesB ℝ Torus ℝ 2 := ⟨areaCocycle,
    cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
      (Manifold.FlatTorus.windingCocycle (1 : Fin 3)).2
      (Manifold.FlatTorus.windingCocycle (2 : Fin 3)).2⟩
  have h2 := congrArg (singularCohomologyB.kronecker ℝ Torus ℝ 2 (Submodule.Quotient.mk φ)) h1
  rw [singularCohomologyB.kronecker_mk_cycleClass ℝ φ _ (isCycle_map ℝ toAbsolute 2 _ hc)] at h2
  replace h2 := h2.trans (map_zero _)
  rw [eval_relativeCap] at h2
  exact one_ne_zero (cup_cubeCycle.symm.trans h2)

/-- The cycle class of a cap product of the torus pairs with the area cocycle to the value of
`α ∪ area`. -/
theorem kronecker_toAbsolute_cycleClass (α : singularCochain Torus ℝ 1) (μ : singularChain Torus 3)
    (hc : IsCycle ℝ (relChains Torus) 2 (relativeCap α μ)) :
    singularCohomologyB.kronecker ℝ Torus ℝ 2 (Submodule.Quotient.mk
      (⟨areaCocycle, cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
        (Manifold.FlatTorus.windingCocycle (1 : Fin 3)).2
        (Manifold.FlatTorus.windingCocycle (2 : Fin 3)).2⟩ : singularCocyclesB ℝ Torus ℝ 2))
      ((HomologicalComplex.homologyMap toAbsolute 2).hom
        (cycleClass ℝ (relChains Torus) 2 (relativeCap α μ))) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2 α areaCocycle) μ := by
  erw [homologyMap_cycleClass ℝ toAbsolute 2 _ hc,
    singularCohomologyB.kronecker_mk_cycleClass ℝ _ _ (isCycle_map ℝ toAbsolute 2 _ hc)]
  exact eval_relativeCap α areaCocycle μ

/-- Non-example.  On the three-torus the cap product of the first winding cocycle with the cube is
not dual to `0`. -/
theorem not_isRealLefschetzDual_zero_torus :
    ¬ IsRealLefschetzDual (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      (0 : RealFirstCohomology Torus (Manifold.FlatTorus.proj 0))
      (cycleClass ℝ (relativeChainComplex ℝ (Set.univ : Set Torus) ((𝓡∂ 3).boundary Torus)
        (Set.subset_univ _)) 2 (relativeCap
          (Manifold.FlatTorus.windingCocycle (0 : Fin 3) : singularCocyclesB ℝ Torus ℝ 1).1
          (Manifold.FlatTorus.cubeCycle 3))) := by
  have : PathConnectedSpace Torus := Manifold.FlatTorus.isPathConnected_torus 3
  have hμ : Manifold.IsFundamentalCycle
      (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3) := by
    convert (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 2).overHalfSpace using 1
    rw [Finsupp.lmapDomain_apply]
    exact ((Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id).symm
  let α₀ : singularCocyclesB ℝ Torus ℝ 1 := Manifold.FlatTorus.windingCocycle (0 : Fin 3)
  have h1 := kronecker_toAbsolute_cycleClass α₀.1 _ (isCycle_relativeCap α₀.2 hμ.2.1)
  rw [show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2 α₀.1 areaCocycle)
    (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3) = 1 from cup_cubeCycle] at h1
  let x₀ : Torus := Manifold.FlatTorus.proj 0
  rintro ⟨μ, α, hμ', hα, hv, hc, hz⟩
  have h2 := kronecker_toAbsolute_cycleClass α μ hc
  have hd : α ∈ singularCoboundariesB ℝ Torus ℝ 1 := by
    have h0 : singularCohomologyOneEquivHom ℝ Torus ℝ x₀ (Submodule.Quotient.mk ⟨α, hα⟩) = 0 := by
      refine AddMonoidHom.ext fun γ => ?_
      obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
      obtain ⟨p⟩ := γ
      exact (singularCohomologyOneEquivHom_mk x₀ ⟨α, hα⟩ p).trans (hv p)
    exact singularCohomologyB.mk_eq_zero_iff.1
      ((singularCohomologyOneEquivHom ℝ Torus ℝ x₀).injective (h0.trans (map_zero _).symm))
  obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ.1 hd
  have h3 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 2
      (singularCoboundary ℝ Torus ℝ 0 ψ) areaCocycle) μ = 0 :=
    Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left (S := (𝓡∂ 3).boundary Torus) (p := 0) (q := 2)
      rfl hμ'.2.1 ψ
      (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
        (Manifold.FlatTorus.windingCocycle (1 : Fin 3)).2
        (Manifold.FlatTorus.windingCocycle (2 : Fin 3)).2)
      (fun σ hσ => by
        have := hσ (stdSimplex.vertex 0)
        rw [boundary_torus] at this
        exact this.elim)
  erw [hz] at h2
  exact one_ne_zero (h1.symm.trans (h2.trans h3))

/-- Value.  On the three-torus every dual of the first winding class gives the second winding
class cupped with the third the value `1`, not `-1`. -/
theorem kronecker_area_eq_one {x₀ : Torus} {v : RealFirstCohomology Torus x₀}
    (hv : ∀ γ : Path x₀ x₀, v (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk γ))) =
      (Manifold.FlatTorus.windingCocycle (0 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
        (SingularSimplex.ofPath γ))
    {z : relativeHomology ℝ (Set.univ : Set Torus) ((𝓡∂ 3).boundary Torus) (Set.subset_univ _) 2}
    (hz : IsRealLefschetzDual (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      v z)
    (hφ : areaCocycle ∈ singularCocyclesB ℝ Torus ℝ 2) :
    singularCohomologyB.kronecker ℝ Torus ℝ 2 (Submodule.Quotient.mk ⟨areaCocycle, hφ⟩)
      ((HomologicalComplex.homologyMap toAbsolute 2).hom z) = 1 := by
  have : PathConnectedSpace Torus := Manifold.FlatTorus.isPathConnected_torus 3
  have hcube : Manifold.IsFundamentalCycle
      (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3) := by
    convert (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 2).overHalfSpace using 1
    rw [Finsupp.lmapDomain_apply]
    exact ((Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id).symm
  obtain ⟨μ, α, hμ, hα, hαv, hc, rfl⟩ := hz
  erw [homologyMap_cycleClass ℝ toAbsolute 2 _ hc]
  rw [singularCohomologyB.kronecker_mk_cycleClass ℝ ⟨areaCocycle, hφ⟩ _
    (isCycle_map ℝ toAbsolute 2 _ hc), eval_relativeCap]
  let α₀ : singularCocyclesB ℝ Torus ℝ 1 := Manifold.FlatTorus.windingCocycle (0 : Fin 3)
  have hclass : (Submodule.Quotient.mk ⟨α, hα⟩ : singularCohomologyB ℝ Torus ℝ 1) =
      Submodule.Quotient.mk α₀ := by
    refine (singularCohomologyOneEquivHom ℝ Torus ℝ x₀).injective (AddMonoidHom.ext fun γ => ?_)
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ.toMul)
    have hγ : γ = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
      rw [show Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath γ.toMul from hp]
      rfl
    rw [hγ, singularCohomologyOneEquivHom_mk, singularCohomologyOneEquivHom_mk]
    exact (hαv p).trans (hv p)
  obtain ⟨w, hw⟩ := hcube.exists_boundary_eq_sub hμ
  have hcup := cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) hα hφ
  rw [linearCombination_eq_of_homologous hcup ⟨w, hw⟩]
  refine Eq.trans ?_ cup_cubeCycle
  have hb : (α - (α₀ : singularCochain Torus ℝ 1)) ∈ singularCoboundariesB ℝ Torus ℝ 1 :=
    singularCohomologyB.mk_eq_zero_iff.1
      (show (Submodule.Quotient.mk (⟨α, hα⟩ - α₀) : singularCohomologyB ℝ Torus ℝ 1) = 0 by
        rw [Submodule.Quotient.mk_sub, hclass, sub_self])
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ.1
    (show cochainCup (LinearMap.mul ℝ ℝ) 1 2 (α - (α₀ : singularCochain Torus ℝ 1)) areaCocycle ∈
      singularCoboundariesB ℝ Torus ℝ (2 + 1) from
      cochainCup_mem_singularCoboundaries_left (p := 1) (q := 2) (LinearMap.mul ℝ ℝ) hb hφ)
  have h0 := congrArg (fun χ => Finsupp.linearCombination ℤ χ
    (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3)) hψ
  simp only at h0
  erw [linearCombination_singularCoboundary_eq (R := ℝ), hcube.boundary_eq_zero, map_zero,
    map_sub] at h0
  rw [LinearMap.sub_apply] at h0
  erw [linearCombination_sub_fun] at h0
  exact sub_eq_zero.1 h0.symm

/-- Value.  On the three-torus some dual of the first winding class pairs to `1` with the second
winding class cupped with the third. -/
theorem exists_isRealLefschetzDual_area :
    ∃ (x₀ : Torus) (v : RealFirstCohomology Torus x₀)
      (z : relativeHomology ℝ (Set.univ : Set Torus) ((𝓡∂ 3).boundary Torus) (Set.subset_univ _) 2)
      (hφ : areaCocycle ∈ singularCocyclesB ℝ Torus ℝ 2),
      (∀ γ : Path x₀ x₀, v (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk γ))) =
        (Manifold.FlatTorus.windingCocycle (0 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
          (SingularSimplex.ofPath γ)) ∧
      IsRealLefschetzDual (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
        v z ∧
      singularCohomologyB.kronecker ℝ Torus ℝ 2 (Submodule.Quotient.mk ⟨areaCocycle, hφ⟩)
        ((HomologicalComplex.homologyMap toAbsolute 2).hom z) = 1 := by
  have : PathConnectedSpace Torus := Manifold.FlatTorus.isPathConnected_torus 3
  have hμ : Manifold.IsFundamentalCycle
      (Manifold.OverHalfSpace.orientation 3 (Manifold.FlatTorus.orientation 3))
      (show singularChain Torus 3 from Manifold.FlatTorus.cubeCycle 3) := by
    convert (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 2).overHalfSpace using 1
    rw [Finsupp.lmapDomain_apply]
    exact ((Finsupp.mapDomain_congr fun σ _ => rfl).trans Finsupp.mapDomain_id).symm
  let x₀ : Torus := Manifold.FlatTorus.proj 0
  let v : RealFirstCohomology Torus x₀ := singularCohomologyOneEquivHom ℝ Torus ℝ x₀
    (Submodule.Quotient.mk (Manifold.FlatTorus.windingCocycle (0 : Fin 3)))
  have hv : ∀ γ : Path x₀ x₀, v (Additive.ofMul (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))) =
      (Manifold.FlatTorus.windingCocycle (0 : Fin 3) : singularCochain (Manifold.FlatTorus 3) ℝ 1)
        (SingularSimplex.ofPath γ) := fun γ => singularCohomologyOneEquivHom_mk x₀ _ γ
  have hφ : areaCocycle ∈ singularCocyclesB ℝ Torus ℝ 2 :=
    cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
      (Manifold.FlatTorus.windingCocycle (1 : Fin 3)).2
      (Manifold.FlatTorus.windingCocycle (2 : Fin 3)).2
  obtain ⟨z, hz⟩ := exists_isRealLefschetzDual hμ v
  exact ⟨x₀, v, z, hφ, hv, hz, kronecker_area_eq_one hv hz hφ⟩

/-- Property.  On the three-torus the dual of a class is unique. -/
theorem eq_of_isRealLefschetzDual_torus {o : Manifold.Orientation (𝓡∂ 3) Torus} {x₀ : Torus}
    {v : RealFirstCohomology Torus x₀}
    {z z' : relativeHomology ℝ (Set.univ : Set Torus) ((𝓡∂ 3).boundary Torus) (Set.subset_univ _) 2}
    (h : IsRealLefschetzDual o v z) (h' : IsRealLefschetzDual o v z') : z = z' :=
  eq_of_isRealLefschetzDual h h'

/-! ### The cap product of chains -/

/-- Link.  The cap product is the absolute cap product of singular chains of the library, with
front edge and back face, followed by the passage to relative chains. -/
theorem relativeCap_eq_capProduct {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N]
    (π : ((TopCat.singularChainComplex ℝ).obj (TopCat.of N)).X 2 →ₗ[ℝ] (relChains N).X 2)
    (hπ : ∀ s, π (TopCat.simplexChain ℝ s) = relSimplex s)
    (φ : (TopCat.singularCochainComplex ℝ (ModuleCat.of ℝ ℝ) (TopCat.of N)).X 1)
    (μ : singularChain N 3) :
    relativeCap (fun s => ModuleCat.Hom.hom φ (TopCat.simplexChain ℝ s)) μ =
      π (TopCat.capProduct ℝ (TopCat.of N) 1 2
        (μ.sum fun σ a => (a : ℝ) • TopCat.simplexChain ℝ σ) φ) := by
  have h1 : frontFace 1 3 = SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) := by
    ext i; fin_cases i <;> rfl
  have h2 : backFace 2 3 = SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl := by
    ext i; fin_cases i <;> rfl
  induction μ using Finsupp.induction_linear with
  | zero => simp [relativeCap]
  | add μ ν hμ hν =>
    rw [relativeCap_add, hμ, hν, Finsupp.sum_add_index' (fun σ => by simp)
      (fun σ a b => by rw [Int.cast_add, add_smul]), map_add, LinearMap.add_apply, map_add]
  | single σ a =>
    rw [relativeCap_single, Finsupp.sum_single_index (by simp), map_smul, LinearMap.smul_apply,
      map_smul, h1, h2]
    unfold TopCat.capProduct
    erw [SSet.isColimitChainComplexXCofan_desc_apply]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
    change _ = (a : ℝ) • π (ModuleCat.Hom.hom φ (TopCat.simplexChain ℝ
        ((TopCat.toSSet.obj (TopCat.of N)).map
          (SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega)).op σ)) •
      TopCat.simplexChain ℝ ((TopCat.toSSet.obj (TopCat.of N)).map
        (SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl).op σ))
    rw [map_smul, hπ, smul_smul]

end Manifold3.RealLefschetzDualSanity

end
