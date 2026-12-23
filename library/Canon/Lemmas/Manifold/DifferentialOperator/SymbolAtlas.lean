/-
Symbols written with the generating operators of a finite atlas.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.SymbolFamily
import Canon.Lemmas.Manifold.EllipticPatch.Atlas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Symbols in an atlas

Over a finite atlas the generating operators of all the patches, with smooth coefficients, realise
a set of symbols which is dense among the continuous families.  The coefficients with elliptic
symbol form an open set.

## Main definitions

* `Manifold.smoothCoefficients`: the smooth families of coefficients inside the continuous ones.
* `Manifold.atlasSymbol`, `Manifold.atlasOp`: the symbol and the operator of a family.

## Main results

* `Manifold.exists_symbolAtlas`: an atlas with cut-offs adapted to two bundles.
* `Manifold.isPrincipalSymbol_atlasOp`: the symbol of the operator of a family.
* `Manifold.exists_atlas_coefficients`: every continuous family of symbols has continuous
  coefficients.
* `Manifold.isOpen_isEllipticSymbol_atlasSymbol`: ellipticity is open in the coefficients.
* `Manifold.dense_smoothCoefficients`: smooth coefficients are dense.
-/

open Bundle Set EllipticPatch EllipticTorus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

omit [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 F' W]
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
variable (F V F' W) in
/-- An atlas fitting two bundles, with cut-offs equal to one near the supports of the weights. -/
theorem exists_symbolAtlas [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] :
    ∃ (A : Atlas n M) (θ : Fin A.card → C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯),
      (∀ j, tsupport (θ j) ⊆ (A.patch j).chart.source) ∧
      (∀ j, ∀ x ∈ tsupport (A.weight j), θ j =ᶠ[𝓝 x] fun _ => 1) ∧
      A.Fits F V ∧ A.Fits F' W := by
  obtain ⟨A, hA⟩ := exists_atlas (n := n)
    (fun p : M => (trivializationAt F V p).baseSet ∩ (trivializationAt F' W p).baseSet)
    fun p => Filter.inter_mem
      ((trivializationAt F V p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p))
      ((trivializationAt F' W p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W p))
  have h : ∀ j, ∃ f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, tsupport f ⊆ (A.patch j).chart.source ∧
      ∀ x ∈ tsupport (A.weight j), f =ᶠ[𝓝 x] fun _ => 1 := fun j => by
    obtain ⟨U, hUo, hKU, hUs⟩ := normal_exists_closure_subset (isClosed_tsupport (A.weight j))
      (A.patch j).chart.open_source (A.tsupport_subset j)
    obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 n) (n := (⊤ : ℕ∞))
      (isClosed_tsupport (A.weight j)) (hKU.trans (hUo.subset_interior_iff.2 subset_closure))
    refine ⟨f, (closure_minimal (fun x hx => ?_) isClosed_closure).trans hUs,
      eventually_nhdsSet_iff_forall.1 h1⟩
    by_contra hxU
    exact hx (h0 x hxU)
  choose θ hθ h1 using h
  exact ⟨A, θ, hθ, h1, fun i => (hA i).trans inter_subset_left,
    fun i => (hA i).trans inter_subset_right⟩

/-- Multiplication of sections by a smooth scalar function. -/
def smulSmoothScalar (a : M → 𝕜) (ha : ContMDiff (𝓡 n) 𝓘(ℝ, 𝕜) ∞ a) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V where
  toFun s := ⟨fun x => a x • s.1 x, contMDiff_section_smul ha s.2⟩
  map_add' s t := Subtype.ext (funext fun x => smul_add (a x) (s.1 x) (t.1 x))
  map_smul' c s := Subtype.ext (funext fun x => smul_comm (a x) c (s.1 x))

variable (n M 𝕜) in
/-- The smooth families of coefficients. -/
def smoothCoefficients (κ : Type*) [Fintype κ] : Submodule 𝕜 C(M, κ → 𝕜) where
  carrier := {c | ContMDiff (𝓡 n) 𝓘(ℝ, κ → 𝕜) ∞ c}
  add_mem' ha hb := ha.add hb
  zero_mem' := contMDiff_const
  smul_mem' r _ ha :=
    ((contDiff_id.const_smul r).contMDiff (n := ∞)).comp ha

/-- Smooth coefficients are dense. -/
theorem dense_smoothCoefficients [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
    (κ : Type*) [Fintype κ] : Dense (smoothCoefficients n M 𝕜 κ : Set C(M, κ → 𝕜)) := by
  refine Metric.dense_iff.2 fun f ε hε => ?_
  obtain ⟨g, hg, -⟩ := f.continuous.exists_contMDiff_approx (𝓡 n) (⊤ : ℕ∞)
    (continuous_const (y := ε)) fun _ => hε
  refine ⟨⟨g, g.contMDiff.continuous⟩, ?_, g.contMDiff⟩
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
  exact hg

variable (A : Atlas n M) (θ : Fin A.card → C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
  (hθ : ∀ j, tsupport (θ j) ⊆ (A.patch j).chart.source) (hV : A.Fits F V) (hW : A.Fits F' W)
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] (bF : Module.Basis ι 𝕜 F) (bF' : Module.Basis ι' 𝕜 F')
  [FiniteDimensional 𝕜 F] (m : ℕ)

/-- The indices of the generating operators. -/
abbrev SymbolIndex (ι ι' : Type*) : Type _ := Fin A.card × degreeIndices n m × ι × ι'

/-- The symbol of a family of coefficients at a point. -/
def atlasSymbol (c : SymbolIndex A m ι ι' → 𝕜) (x : M) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    V x →ₗ[𝕜] W x :=
  ∑ a, c a • patchSymbol (θ a.1) (A.patch a.1) (trivializationAt F V (A.center a.1))
    (trivializationAt F' W (A.center a.1)) (indexList (a.2.1 : Fin n → ℕ))
    (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) (bF' a.2.2.2) x ξ

/-- The generating operator of an index. -/
def atlasGenerator (a : SymbolIndex A m ι ι') :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W :=
  patchOp (θ a.1) (A.patch a.1) (hθ a.1) (trivializationAt F V (A.center a.1))
    (trivializationAt F' W (A.center a.1)) (hV a.1) (hW a.1) (indexList (a.2.1 : Fin n → ℕ))
    (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) (bF' a.2.2.2)

/-- A component of a smooth family of coefficients is smooth. -/
theorem contMDiff_coefficient {κ : Type*} [Fintype κ] (c : smoothCoefficients n M 𝕜 κ) (a : κ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, 𝕜) ∞ fun x => c.1 x a :=
  ((contDiff_apply ℝ 𝕜 a).contMDiff (n := ∞)).comp c.2

/-- The operator of a smooth family of coefficients, linear in the family. -/
def atlasOp : smoothCoefficients n M 𝕜 (SymbolIndex A m ι ι') →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W where
  toFun c := ∑ a, smulSmoothScalar (fun x => c.1 x a) (contMDiff_coefficient c a) ∘ₗ
    atlasGenerator A θ hθ hV hW bF bF' m a
  map_add' c c' := LinearMap.ext fun s => Subtype.ext (funext fun x => by
    simp [LinearMap.sum_apply, smulSmoothScalar, add_smul, Finset.sum_add_distrib])
  map_smul' r c := LinearMap.ext fun s => Subtype.ext (funext fun x => by
    simp [LinearMap.sum_apply, smulSmoothScalar, mul_smul, Finset.smul_sum])

/-- The value of the operator of a family of coefficients. -/
theorem atlasOp_apply (c : smoothCoefficients n M 𝕜 (SymbolIndex A m ι ι'))
    (s : contMDiffSections (𝓡 n) 𝕜 F V) (x : M) :
    (atlasOp A θ hθ hV hW bF bF' m c s).1 x =
      ∑ a, c.1 x a • (atlasGenerator A θ hθ hV hW bF bF' m a s).1 x := by
  simp [atlasOp, LinearMap.sum_apply, smulSmoothScalar]

/-- The operator of a family of coefficients has order `m`. -/
theorem isDifferentialOperator_atlasOp (c : smoothCoefficients n M 𝕜 (SymbolIndex A m ι ι')) :
    IsDifferentialOperator m (atlasOp A θ hθ hV hW bF bF' m c) := by
  refine IsDifferentialOperator.sum _ fun a _ => ?_
  have h := (isDifferentialOperator_of_pointwise (F := F') (V := W) (F' := F') (W := W)
    (D := smulSmoothScalar (fun x => c.1 x a) (contMDiff_coefficient c a))
    (fun x => c.1 x a • LinearMap.id) fun s x => rfl).comp
      (isDifferentialOperator_patchOp (θ a.1) (A.patch a.1) (hθ a.1)
        (trivializationAt F V (A.center a.1)) (trivializationAt F' W (A.center a.1)) (hV a.1)
        (hW a.1) (indexList (a.2.1 : Fin n → ℕ))
        (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) (bF' a.2.2.2))
  rw [Nat.zero_add, length_indexList_degreeIndices a.2.1.2] at h
  exact h

/-- **The symbol of the operator of a family of coefficients.** -/
theorem isPrincipalSymbol_atlasOp (c : smoothCoefficients n M 𝕜 (SymbolIndex A m ι ι')) :
    IsPrincipalSymbol m (atlasOp A θ hθ hV hW bF bF' m c)
      fun x => atlasSymbol A θ bF bF' m (c.1 x) x := by
  intro x f hf s
  rw [atlasOp_apply]
  simp only [atlasSymbol, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hL := length_indexList_degreeIndices a.2.1.2
  have h := patchOp_apply_pow (θ a.1) (A.patch a.1) (hθ a.1)
    (trivializationAt F V (A.center a.1)) (trivializationAt F' W (A.center a.1)) (hV a.1) (hW a.1)
    (indexList (a.2.1 : Fin n → ℕ))
    (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) (bF' a.2.2.2) f s hf
  rw [hL] at h
  rw [atlasGenerator, h, LinearMap.smul_apply, smul_comm]

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [VectorBundle 𝕜 F' W] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- The symbol of a family is homogeneous of degree `m`. -/
theorem atlasSymbol_smul (c : SymbolIndex A m ι ι' → 𝕜) {x : M} (r : ℝ)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ bF bF' m c x (r • ξ) =
      ((r ^ m : ℝ) : 𝕜) • atlasSymbol A θ bF bF' m c x ξ := by
  rw [atlasSymbol, atlasSymbol, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm ((r ^ m : ℝ) : 𝕜), patchSymbol, patchSymbol, smul_smul ((r ^ m : ℝ) : 𝕜),
    ← RCLike.ofReal_mul]
  refine congrArg (fun t : ℝ => c a • ((t : 𝕜) • _)) ?_
  simp only [prod_map_indexList, smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← degree, ← length_indexList, length_indexList_degreeIndices a.2.1.2]
  ring

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [VectorBundle 𝕜 F' W] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- The symbol is linear in the coefficients. -/
theorem atlasSymbol_combination (p q : 𝕜) (c c' : SymbolIndex A m ι ι' → 𝕜) (x : M)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ bF bF' m (p • c + q • c') x ξ =
      p • atlasSymbol A θ bF bF' m c x ξ + q • atlasSymbol A θ bF bF' m c' x ξ := by
  simp [atlasSymbol, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

variable [FiniteDimensional 𝕜 F']

include hθ hV hW in
omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- **Every continuous family of symbols has continuous coefficients.** -/
theorem exists_atlas_coefficients [IsManifold (𝓡 n) ∞ M] [∀ x, IsScalarTower ℝ 𝕜 (W x)] {Q : Type*} [TopologicalSpace Q]
    (h1 : ∀ j, ∀ x ∈ tsupport (A.weight j), θ j =ᶠ[𝓝 x] fun _ => 1)
    {σ : Q → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (hσ : IsContinuousSymbolFamily (F := F) (F' := F') m σ) :
    ∃ c : C(Q × M, SymbolIndex A m ι ι' → 𝕜),
      ∀ (q : Q × M) (ξ : TangentSpace (𝓡 n) q.2 →L[ℝ] ℝ),
        atlasSymbol A θ bF bF' m (c q) q.2 ξ = σ q.1 q.2 ξ := by
  choose c hc using fun j => exists_patch_coefficients (θ j) (A.patch j) (hθ j)
    (trivializationAt F V (A.center j)) (trivializationAt F' W (A.center j)) (hV j) (hW j)
    bF bF' (A.weight j) (A.tsupport_subset j) (h1 j) hσ.1 hσ.continuous_apply
  refine ⟨ContinuousMap.pi fun a => c a.1 a.2.1 a.2.2.1 a.2.2.2, fun q ξ => LinearMap.ext
    fun v => ?_⟩
  simp only [atlasSymbol, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousMap.pi_eval]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hc]
  rw [← Finset.sum_smul, ← RCLike.ofReal_sum, A.sum_eq_one, RCLike.ofReal_one, one_smul]

include hθ hV hW in
omit [FiniteDimensional 𝕜 F'] in
/-- **Ellipticity is open in the coefficients.** -/
theorem isOpen_isEllipticSymbol_atlasSymbol [CompactSpace M] [T2Space M]
    (h1 : ∀ j, ∀ x ∈ tsupport (A.weight j), θ j =ᶠ[𝓝 x] fun _ => 1) :
    IsOpen {c : C(M, SymbolIndex A m ι ι' → 𝕜) |
      IsEllipticSymbol fun x => atlasSymbol (F := F) (V := V) (F' := F') (W := W)
        A θ bF bF' m (c x) x} := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  let K : Fin A.card → Set M := fun j => tsupport (A.weight j)
  have hK : ∀ j x, x ∈ K j → x ∈ (A.patch j).chart.source := fun j x hx => A.tsupport_subset j hx
  let Ψ : ∀ j, C(M, SymbolIndex A m ι ι' → 𝕜) ×
      (Metric.sphere (0 : Fin n → ℝ) 1 × K j) → F →L[𝕜] F' := fun j z =>
    LinearMap.toContinuousLinearMap
      (((trivializationAt F' W (A.center j)).linearEquivAt 𝕜 (z.2.2 : M)
          (hW j (hK j _ z.2.2.2)) : W z.2.2 →ₗ[𝕜] F') ∘ₗ
        atlasSymbol A θ bF bF' m (z.1 z.2.2) z.2.2
          (mvfderiv (𝓡 n) (cutLinear (θ j) (A.patch j) (hθ j) z.2.1) z.2.2) ∘ₗ
        (((trivializationAt F V (A.center j)).linearEquivAt 𝕜 (z.2.2 : M)
          (hV j (hK j _ z.2.2.2))).symm : F →ₗ[𝕜] V z.2.2))
  have hΨ : ∀ j, Continuous (Ψ j) := fun j => by
    refine continuous_clm_apply.2 fun v => ?_
    let u : contMDiffSections (𝓡 n) 𝕜 F V := cutoffFrame (θ j) (trivializationAt F V (A.center j))
      ((hθ j).trans (hV j)) v
      ⟨fun _ => (1 : 𝕜), mem_contMDiffSections_trivial_iff.2 (contMDiff_const (c := (1 : 𝕜)))⟩
    let d : SymbolIndex A m ι ι' → Fin n → Fin n → M → ℝ := fun a i k =>
      patchDerivFun (θ a.1) (A.patch a.1) (Pi.single i 1)
        (cutLinear (θ j) (A.patch j) (hθ j) (Pi.single k 1))
    let w : SymbolIndex A m ι ι' → contMDiffSections (𝓡 n) 𝕜 F' W := fun a =>
      cutoffFrame (θ a.1) (trivializationAt F' W (A.center a.1)) ((hθ a.1).trans (hW a.1))
        (bF' a.2.2.2)
        ⟨fun _ => (1 : 𝕜), mem_contMDiffSections_trivial_iff.2 (contMDiff_const (c := (1 : 𝕜)))⟩
    let l : SymbolIndex A m ι ι' → M → 𝕜 := fun a =>
      (cutoffCoord (θ a.1) (trivializationAt F V (A.center a.1)) ((hθ a.1).trans (hV a.1))
        (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) u).1
    have hl : ∀ a, Continuous (l a) := fun a =>
      (mem_contMDiffSections_trivial_iff.1 (cutoffCoord (θ a.1)
        (trivializationAt F V (A.center a.1)) ((hθ a.1).trans (hV a.1))
        (LinearMap.toContinuousLinearMap (bF.coord a.2.2.1)) u).2).continuous
    have hd : ∀ a i k, Continuous (d a i k) := fun a i k =>
      (contMDiff_patchDerivFun (θ a.1) (A.patch a.1) (hθ a.1) _
        (cutLinear (θ j) (A.patch j) (hθ j) (Pi.single k 1)).contMDiff).continuous
    have hw : ∀ a, Continuous fun x : K j =>
        (trivializationAt F' W (A.center j) ⟨(x : M), (w a).1 x⟩).2 := fun a =>
      continuous_snd.comp <| (trivializationAt F' W (A.center j)).continuousOn.comp_continuous
        ((w a).2.continuous.comp continuous_subtype_val)
        fun x => (trivializationAt F' W (A.center j)).mem_source.2 (hW j (hK j _ x.2))
    refine (?_ : Continuous fun z : C(M, SymbolIndex A m ι ι' → 𝕜) ×
      (Metric.sphere (0 : Fin n → ℝ) 1 × K j) => ∑ a,
      (z.1 z.2.2 a * ((∏ i, (∑ k, (z.2.1 : Fin n → ℝ) k * d a i k z.2.2) ^
        (a.2.1 : Fin n → ℕ) i : ℝ) : 𝕜) * l a z.2.2) •
        (trivializationAt F' W (A.center j) ⟨(z.2.2 : M), (w a).1 z.2.2⟩).2).congr fun z => ?_
    · refine continuous_finsetSum _ fun a _ => Continuous.smul ?_ ((hw a).comp (by fun_prop))
      refine (Continuous.mul ?_ (RCLike.continuous_ofReal.comp ?_)).mul
        ((hl a).comp (by fun_prop))
      · exact (continuous_apply a).comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      · exact continuous_finsetProd _ fun i _ => (continuous_finsetSum _ fun k _ =>
          ((continuous_apply k).comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_snd))).mul ((hd a i k).comp (by fun_prop))).pow _
    · obtain ⟨c, η, ⟨x, hx⟩⟩ := z
      set E := (trivializationAt F V (A.center j)).linearEquivAt 𝕜 x (hV j (hK j x hx))
      set E' := (trivializationAt F' W (A.center j)).linearEquivAt 𝕜 x (hW j (hK j x hx))
      set ξ := mvfderiv (𝓡 n) (cutLinear (θ j) (A.patch j) (hθ j) (η : Fin n → ℝ)) x
      show _ = E' (atlasSymbol A θ bF bF' m (c x) x ξ (E.symm v))
      rw [atlasSymbol, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      show _ • E' ((w a).1 x) = _
      by_cases hxa : x ∈ (A.patch a.1).chart.source
      · have hξ : ∀ i, θ a.1 x * ξ (patchVec (A.patch a.1) i x) =
            ∑ k, (η : Fin n → ℝ) k * d a i k x := fun i => by
          rw [show ξ = _ from eq_sum_mvfderiv_cutLinear (θ j) (A.patch j) (hθ j) (hK j x hx)
            (h1 j x hx) ξ]
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show d a i k x = _ from patchDerivFun_eq_mvfderiv _ _ i _ hxa,
            show ξ (patchVec (A.patch j) k x) = _ from
              mvfderiv_cutLinear_patchVec (θ j) (A.patch j) (hθ j) _ k (hK j x hx) (h1 j x hx)]
          ring
        rw [LinearMap.smul_apply, map_smul, patchSymbol_apply _ _ _ _ _ _ _ (hV a.1 hxa),
          map_smul, smul_smul, prod_map_indexList]
        simp only [w, l, u, cutoffFrame_apply, cutoffCoord_apply, map_smul, smul_smul, hξ,
          (h1 j x hx).self_of_nhds, E, Bundle.Trivialization.linearEquivAt_symm_apply]
        refine congrArg (· • E' _) ?_
        simp only [RCLike.ofReal_one, one_smul, mul_one]
        push_cast
        ring
      · rw [patchSymbol_eq_zero _ _ (hθ a.1) _ _ _ _ _ hxa]
        simp [l, image_eq_zero_of_notMem_tsupport fun h => hxa (hθ a.1 h)]
  set O : Set (F →L[𝕜] F') := range ((↑) : (F ≃L[𝕜] F') → F →L[𝕜] F')
  have hO : ∀ T, T ∈ O ↔ Function.Bijective T := fun T =>
    ⟨fun ⟨e, he⟩ => he ▸ e.bijective, fun h =>
      ⟨(LinearEquiv.ofBijective T.toLinearMap h).toContinuousLinearEquiv, rfl⟩⟩
  have : {c : C(M, SymbolIndex A m ι ι' → 𝕜) | IsEllipticSymbol fun x => atlasSymbol (F := F)
      (V := V) (F' := F') (W := W) A θ bF bF' m (c x) x} =
      ⋂ j, {c | ∀ q ∈ (univ : Set (Metric.sphere (0 : Fin n → ℝ) 1 × K j)), Ψ j (c, q) ∈ O} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_univ, forall_const, hO]
    have hiff : ∀ j (q : Metric.sphere (0 : Fin n → ℝ) 1 × K j), Function.Bijective (Ψ j (c, q)) ↔
        Function.Bijective (atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ bF bF' m
          (c q.2) q.2
          (mvfderiv (𝓡 n) (cutLinear (θ j) (A.patch j) (hθ j) q.1) q.2)) := fun j q => by
      show Function.Bijective (⇑((trivializationAt F' W (A.center j)).linearEquivAt 𝕜 (q.2 : M)
          (hW j (hK j _ q.2.2))) ∘ _ ∘ ⇑((trivializationAt F V (A.center j)).linearEquivAt 𝕜
          (q.2 : M) (hV j (hK j _ q.2.2))).symm) ↔ _
      rw [Function.Bijective.of_comp_iff' (LinearEquiv.bijective _),
        Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)]
      rfl
    constructor
    · refine fun h j q => (hiff j q).2 (h _ _ fun h0 => ?_)
      have : (q.1 : Fin n → ℝ) = 0 := funext fun k => by
        rw [← mvfderiv_cutLinear_patchVec (θ j) (A.patch j) (hθ j) (q.1 : Fin n → ℝ) k
          (hK j _ q.2.2) (h1 j _ q.2.2), h0]
        rfl
      simpa [this] using q.1.2
    · intro h x ξ hξ
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((A.sum_eq_one x).trans_ne one_ne_zero)
      have hx : x ∈ K j := subset_tsupport _ hj
      set η : Fin n → ℝ := fun k => ξ (patchVec (A.patch j) k x)
      have hη : η ≠ 0 := fun h0 => hξ (eq_zero_of_apply_patchVec _ (hK j x hx) ξ (congrFun h0))
      have hu : ‖η‖⁻¹ • η ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by simp [norm_smul, hη]
      have hb := (hiff j (⟨_, hu⟩, ⟨x, hx⟩)).1 (h j _)
      have he : ξ = ‖η‖ • mvfderiv (𝓡 n) (cutLinear (θ j) (A.patch j) (hθ j) (‖η‖⁻¹ • η)) x :=
        sub_eq_zero.1 <| eq_zero_of_apply_patchVec (A.patch j) (hK j x hx) _ fun k => by
          simp [mvfderiv_cutLinear_patchVec _ _ _ _ k (hK j x hx) (h1 j x hx), η, hη]
      show Function.Bijective (atlasSymbol A θ bF bF' m (c x) x ξ)
      rw [he, atlasSymbol_smul]
      exact (LinearEquiv.smulOfNeZero 𝕜 (W x) _ (RCLike.ofReal_ne_zero.2
        (pow_ne_zero m (norm_ne_zero_iff.2 hη)))).bijective.comp hb
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iff_mem_nhds.2 fun c hc => ?_
  have : CompactSpace (K j) := isCompact_iff_compactSpace.1 (isClosed_tsupport _).isCompact
  refine isCompact_univ.eventually_forall_of_forall_eventually fun q hq =>
    (hΨ j).continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds (hc q hq))

end Manifold
