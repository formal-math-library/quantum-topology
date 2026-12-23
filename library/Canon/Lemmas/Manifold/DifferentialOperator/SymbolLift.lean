/-
Symbols written with the generating operators of a patch.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.SymbolCoefficient
import Canon.Lemmas.Analysis.EllipticTorus.Partial
import Canon.Lemmas.Manifold.DifferentialOperator.GeneratorSymbol

/-!
# Symbols in a patch

A patch, a cut-off and two trivialisations give generating operators, one for each list of
coordinates, linear form and vector of the fibres.  Every continuous family of homogeneous
symbols, multiplied by a weight with support where the cut-off is one, is a combination of the
symbols of these operators with continuous coefficients.

## Main definitions

* `Manifold.patchOp`, `Manifold.patchSymbol`: the generating operators and their symbols.
* `Manifold.cutLinear`: the cut-off linear functions of the coordinates.
* `Manifold.degreeIndices n m`: the multi-indices of degree `m`.

## Main results

* `Manifold.patchOp_apply_pow`: the symbol of a generating operator.
* `Manifold.exists_patch_coefficients`: continuous coefficients of a family of symbols.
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
  (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M) (hθ : tsupport θ ⊆ P.chart.source)
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (e' : Trivialization F' (π F' W)) [MemTrivializationAtlas e']
  (he : P.chart.source ⊆ e.baseSet) (he' : P.chart.source ⊆ e'.baseSet)

/-- The generating operator of a list of coordinates, a linear form and a vector. -/
def patchOp (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F') :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W :=
  cutoffFrame θ e' (hθ.trans he') w ∘ₗ patchDerivList θ P hθ L ∘ₗ cutoffCoord θ e (hθ.trans he) l

/-- A generating operator has the order of its list. -/
theorem isDifferentialOperator_patchOp (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F') :
    IsDifferentialOperator L.length (patchOp θ P hθ e e' he he' L l w) := by
  have h := (isDifferentialOperator_cutoffFrame (𝕜 := 𝕜) θ e' (hθ.trans he') w).comp
    ((isDifferentialOperator_patchDerivList (𝕜 := 𝕜) θ P hθ L).comp
      (isDifferentialOperator_cutoffCoord θ e (hθ.trans he) l))
  simpa [patchOp] using h

/-- The symbol of a generating operator. -/
def patchSymbol (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F') (x : M)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) : V x →ₗ[𝕜] W x :=
  ((θ x * θ x * (L.map fun i => θ x * ξ (patchVec P i x)).prod : ℝ) : 𝕜) •
    ((l : F →ₗ[𝕜] 𝕜) ∘ₗ e.linearMapAt 𝕜 x).smulRight (e'.symm x w)

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [MemTrivializationAtlas e'] in
/-- The value of the symbol of a generating operator on a vector. -/
theorem patchSymbol_apply (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F') {x : M}
    (hx : x ∈ e.baseSet) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) (v : V x) :
    patchSymbol θ P e e' L l w x ξ v =
      (((θ x * θ x * (L.map fun i => θ x * ξ (patchVec P i x)).prod : ℝ) : 𝕜) *
        l (e ⟨x, v⟩).2) • e'.symm x w := by
  simp [patchSymbol, hx, smul_smul]

include hθ in
omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [MemTrivializationAtlas e'] in
/-- The symbol of a generating operator vanishes where the cut-off does. -/
theorem patchSymbol_eq_zero (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F') {x : M}
    (hx : x ∉ P.chart.source) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    patchSymbol θ P e e' L l w x ξ = 0 := by
  simp [patchSymbol, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)]

/-- **The symbol of a generating operator.** -/
theorem patchOp_apply_pow (L : List (Fin n)) (l : F →L[𝕜] 𝕜) (w : F')
    (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 F V) {x : M} (hf : f x = 0) :
    (patchOp θ P hθ e e' he he' L l w (contMDiffSections.smulFun (f ^ L.length) s)).1 x =
      (L.length.factorial : 𝕜) • patchSymbol θ P e e' L l w x (mvfderiv (𝓡 n) f x) (s.1 x) := by
  by_cases hx : x ∈ P.chart.source
  · have hc : cutoffCoord θ e (hθ.trans he) l (contMDiffSections.smulFun (f ^ L.length) s) =
        contMDiffSections.smulFun (f ^ L.length) (cutoffCoord θ e (hθ.trans he) l s) :=
      Subtype.ext (funext fun y => isDifferentialOperator_zero_iff.1
        (isDifferentialOperator_cutoffCoord θ e (hθ.trans he) l) _ s y)
    show ((θ x : 𝕜) * (patchDerivList θ P hθ L (cutoffCoord θ e (hθ.trans he) l _)).1 x) •
      e'.symm x w = _
    rw [hc, patchDerivList_apply_pow θ P hθ L f _ hf, patchSymbol_apply θ P e e' L l w (he hx),
      smul_smul, cutoffCoord_apply]
    refine congrArg (· • e'.symm x w) ?_
    simp only [patchDerivFun_eq_mvfderiv θ P _ f hx]
    push_cast
    ring
  · have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)
    show ((θ x : 𝕜) * (patchDerivList θ P hθ L (cutoffCoord θ e (hθ.trans he) l _)).1 x) •
      e'.symm x w = _
    rw [patchSymbol_eq_zero θ P hθ e e' L l w hx, LinearMap.zero_apply, smul_zero, h0,
      RCLike.ofReal_zero, zero_mul, zero_smul]

/-- A linear function of the coordinates, cut off. -/
def cutLinear (a : Fin n → ℝ) : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => θ x * ∑ i, a i * P.chart x i, fun x => by
    by_cases hx : x ∈ P.chart.source
    · have h : ContDiff ℝ ∞ fun y : Fin n → ℝ => ∑ i, a i * y i := by fun_prop
      exact (θ.contMDiff x).mul (h.contMDiff.contMDiffAt.comp x
        (P.contMDiffOn_chart.contMDiffAt (P.chart.open_source.mem_nhds hx)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]⟩

/-- The differential of a cut-off linear function where the cut-off is one. -/
theorem mvfderiv_cutLinear_patchVec (a : Fin n → ℝ) (i : Fin n) {x : M}
    (hx : x ∈ P.chart.source) (h1 : θ =ᶠ[𝓝 x] fun _ => 1) :
    mvfderiv (𝓡 n) (cutLinear θ P hθ a) x (patchVec P i x) = a i := by
  have h := patchDerivFun_eq_mvfderiv θ P i (cutLinear θ P hθ a) hx
  rw [h1.self_of_nhds, one_mul] at h
  rw [← h, patchDerivFun, h1.self_of_nhds, one_smul]
  set T : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j, a j • ContinuousLinearMap.proj j
  have hev : (cutLinear θ P hθ a : M → ℝ) ∘ P.chart.symm =ᶠ[𝓝 (P.chart x)] T := by
    have hs : Filter.Tendsto P.chart.symm (𝓝 (P.chart x)) (𝓝 x) := by
      have := P.chart.continuousAt_symm (P.chart.map_source hx)
      rwa [ContinuousAt, P.chart.left_inv hx] at this
    filter_upwards [hs.eventually h1, P.chart.open_target.mem_nhds (P.chart.map_source hx)]
      with y hy hyt
    show θ (P.chart.symm y) * ∑ j, a j * P.chart (P.chart.symm y) j = T y
    rw [hy, one_mul, P.chart.right_inv hyt]
    simp [T]
  rw [hev.fderiv_eq, T.fderiv]
  simp [T, Pi.single_apply]

/-- Where the cut-off is one, a cotangent vector is the combination of the differentials of the
coordinates with its values at the coordinate vectors. -/
theorem eq_sum_mvfderiv_cutLinear {x : M} (hx : x ∈ P.chart.source) (h1 : θ =ᶠ[𝓝 x] fun _ => 1)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    ξ = ∑ i, ξ (patchVec P i x) • mvfderiv (𝓡 n) (cutLinear θ P hθ (Pi.single i 1)) x :=
  sub_eq_zero.1 <| eq_zero_of_apply_patchVec P hx _ fun j => by
    simp [mvfderiv_cutLinear_patchVec θ P hθ _ j hx h1, Pi.single_apply]

variable (n) in
/-- The multi-indices of degree `m`. -/
def degreeIndices (m : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Fin m → Fin n)).image fun r i =>
    (Finset.univ.filter fun k => r k = i).card

/-- The list of a multi-index of degree `m` has length `m`. -/
theorem length_indexList_degreeIndices {m : ℕ} {α : Fin n → ℕ} (hα : α ∈ degreeIndices n m) :
    (indexList α).length = m := by
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hα
  rw [length_indexList, degree]
  exact ((Finset.card_eq_sum_card_fiberwise fun k _ => Finset.mem_univ (r k)).symm).trans
    (Finset.card_fin m)

/-- The value of a multilinear map on the diagonal, grouped by multi-indices. -/
theorem multilinear_diagonal_eq_sum {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G]
    [Module ℝ G] {m : ℕ} (T : MultilinearMap ℝ (fun _ : Fin m => E) G) (d : Fin n → E)
    (a : Fin n → ℝ) : (T fun _ => ∑ i, a i • d i) = ∑ α ∈ degreeIndices n m, (∏ i, a i ^ α i) •
      ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin n =>
        (fun i => (Finset.univ.filter fun k => r k = i).card) = α), T fun k => d (r k) := by
  rw [T.map_sum, ← Finset.sum_fiberwise_of_maps_to (t := degreeIndices n m)
    (g := fun (r : Fin m → Fin n) i => (Finset.univ.filter fun k => r k = i).card)
    fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ r)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [T.map_smul_univ, ← (Finset.mem_filter.1 hr).2]
  refine congrArg (· • _) ?_
  rw [← Finset.prod_fiberwise Finset.univ r]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Finset.prod_congr rfl fun k hk => congrArg a (Finset.mem_filter.1 hk).2, Finset.prod_const]

section Coefficients

variable {Q : Type*} [TopologicalSpace Q] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
  (bF : Module.Basis ι 𝕜 F) (bF' : Module.Basis ι' 𝕜 F') [FiniteDimensional 𝕜 F]
  [FiniteDimensional 𝕜 F']

include hθ he he' in
omit [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] [NormedSpace ℝ F']
  [IsScalarTower ℝ 𝕜 F'] in
/-- **Continuous coefficients of a family of symbols.** -/
theorem exists_patch_coefficients [IsManifold (𝓡 n) ∞ M] (ρ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ P.chart.source) (h1 : ∀ x ∈ tsupport ρ, θ =ᶠ[𝓝 x] fun _ => 1) {m : ℕ}
    {σ : Q → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (hT : ∀ q x, ∃ T : MultilinearMap ℝ (fun _ : Fin m => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      (V x →ₗ[𝕜] W x), ∀ ξ, σ q x ξ = T fun _ => ξ)
    (hσ : ∀ (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 F V),
      Continuous fun q : Q × M =>
        TotalSpace.mk' F' q.2 (σ q.1 q.2 (mvfderiv (𝓡 n) f q.2) (s.1 q.2))) :
    ∃ c : degreeIndices n m → ι → ι' → C(Q × M, 𝕜),
      ∀ (q : Q × M) (ξ : TangentSpace (𝓡 n) q.2 →L[ℝ] ℝ) (v : V q.2),
        ∑ α : degreeIndices n m, ∑ i, ∑ i', c α i i' q •
          patchSymbol θ P e e' (indexList (α : Fin n → ℕ))
            (LinearMap.toContinuousLinearMap (bF.coord i)) (bF' i') q.2 ξ v =
          ((ρ q.2 : ℝ) : 𝕜) • σ q.1 q.2 ξ v := by
  classical
  let u : ι → contMDiffSections (𝓡 n) 𝕜 F V := fun i => cutoffFrame θ e (hθ.trans he) (bF i)
    ⟨fun _ => (1 : 𝕜), mem_contMDiffSections_trivial_iff.2 (contMDiff_const (c := (1 : 𝕜)))⟩
  let val : (Fin n → ℝ) → ι → ι' → C(Q × M, 𝕜) := fun a i i' =>
    ⟨fun q => ((ρ q.2 : ℝ) : 𝕜) * bF'.coord i' (e' ⟨q.2,
        σ q.1 q.2 (mvfderiv (𝓡 n) (cutLinear θ P hθ a) q.2) ((u i).1 q.2)⟩).2, by
      refine continuous_iff_continuousAt.2 fun q => ?_
      by_cases hq : q.2 ∈ e'.baseSet
      · refine ((RCLike.continuous_ofReal.comp
          (ρ.contMDiff.continuous.comp continuous_snd)).continuousAt).mul ?_
        exact ((LinearMap.toContinuousLinearMap (bF'.coord i')).continuous.continuousAt).comp
          (((continuous_snd.continuousAt).comp (e'.continuousAt (e'.mem_source.2 hq))).comp
            (hσ (cutLinear θ P hθ a) (u i)).continuousAt)
      · refine (continuousAt_const (y := (0 : 𝕜))).congr ?_
        filter_upwards [continuous_snd.continuousAt
          ((isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hq (he' (hρ h)))] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, RCLike.ofReal_zero, zero_mul]⟩
  choose comb hcomb using fun α : degreeIndices n m =>
    EllipticFredholm.exists_coefficient_combination (W := 𝕜) (degreeIndices n m) α.2
  refine ⟨fun α i i' => (comb α).sum fun a r => (r : 𝕜) • val a i i', fun q ξ v => ?_⟩
  have hc : ∀ α i i', ((comb α).sum fun a r => (r : 𝕜) • val a i i') q =
      (comb α).sum fun a r => r • val a i i' q := fun α i i' => by
    simp [Finsupp.sum, ContinuousMap.coe_sum, RCLike.real_smul_eq_coe_mul]
  by_cases hx : q.2 ∈ tsupport ρ
  swap
  · have h0 := image_eq_zero_of_notMem_tsupport hx
    simp [val, h0, Finsupp.sum]
  have hs : q.2 ∈ P.chart.source := hρ hx
  have hθ1 : θ q.2 = 1 := (h1 _ hx).self_of_nhds
  set E : V q.2 ≃ₗ[𝕜] F := e.linearEquivAt 𝕜 q.2 (he hs)
  set E' : W q.2 ≃ₗ[𝕜] F' := e'.linearEquivAt 𝕜 q.2 (he' hs)
  obtain ⟨T, hT⟩ := hT q.1 q.2
  set d : Fin n → (TangentSpace (𝓡 n) q.2 →L[ℝ] ℝ) := fun j =>
    mvfderiv (𝓡 n) (cutLinear θ P hθ (Pi.single j 1)) q.2
  let G : ι → ι' → (TangentSpace (𝓡 n) q.2 →L[ℝ] ℝ) → 𝕜 := fun i i' η =>
    ((ρ q.2 : ℝ) : 𝕜) * bF'.coord i' (E' (σ q.1 q.2 η (E.symm (bF i))))
  let φ : ι → ι' → (V q.2 →ₗ[𝕜] W q.2) →ₗ[ℝ] 𝕜 := fun i i' =>
    { toFun := fun L => ((ρ q.2 : ℝ) : 𝕜) * bF'.coord i' (E' (L (E.symm (bF i))))
      map_add' := fun L L' => by simp [mul_add]
      map_smul' := fun r L => by
        simp only [LinearMap.smul_apply, RingHom.id_apply]
        rw [← algebraMap_smul 𝕜 r (L (E.symm (bF i))), map_smul, map_smul, smul_eq_mul,
          RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
        ring }
  let A : ι → ι' → (Fin n → ℕ) → 𝕜 := fun i i' α => ∑ r ∈ Finset.univ.filter
    (fun r : Fin m → Fin n => (fun j => (Finset.univ.filter fun k => r k = j).card) = α),
      φ i i' (T fun k => d (r k))
  have hG : ∀ i i' η, G i i' η =
      ∑ α ∈ degreeIndices n m, (∏ j, η (patchVec P j q.2) ^ α j) • A i i' α := fun i i' η => by
    show φ i i' (σ q.1 q.2 η) = _
    rw [hT η]
    conv_lhs => rw [eq_sum_mvfderiv_cutLinear θ P hθ hs (h1 _ hx) η]
    rw [multilinear_diagonal_eq_sum, map_sum]
    simp [A, d, map_sum, Finset.smul_sum]
  have hval : ∀ a i i', val a i i' q =
      ∑ α ∈ degreeIndices n m, (∏ j, a j ^ α j) • A i i' α := fun a i i' => by
    have h := hG i i' (mvfderiv (𝓡 n) (cutLinear θ P hθ a) q.2)
    simp only [mvfderiv_cutLinear_patchVec θ P hθ a _ hs (h1 _ hx)] at h
    refine Eq.trans ?_ h
    simp [val, G, u, hθ1, E, E']
  have hcoef : ∀ α : degreeIndices n m, ∀ i i',
      ((comb α).sum fun a r => (r : 𝕜) • val a i i') q = A i i' α := fun α i i' => by
    simp only [hc, hval]
    exact (hcomb α (A i i')).symm
  have hsym : ∀ (α : Fin n → ℕ) i i', patchSymbol θ P e e' (indexList α)
      (LinearMap.toContinuousLinearMap (bF.coord i)) (bF' i') q.2 ξ v =
      (((∏ j, ξ (patchVec P j q.2) ^ α j : ℝ) : 𝕜) * bF.coord i (E v)) • E'.symm (bF' i') :=
    fun α i i' => by
    rw [patchSymbol_apply θ P e e' _ _ _ (he hs), hθ1, prod_map_indexList]
    simp [E, E']
  simp only [hcoef, hsym, smul_smul, ← mul_assoc]
  calc ∑ α : degreeIndices n m, ∑ i, ∑ i',
        (A i i' α * ((∏ j, ξ (patchVec P j q.2) ^ (α : Fin n → ℕ) j : ℝ) : 𝕜) *
          bF.coord i (E v)) • E'.symm (bF' i')
      = ∑ i, ∑ i', (G i i' ξ * bF.coord i (E v)) • E'.symm (bF' i') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, hG i i' ξ,
          Finset.sum_coe_sort (degreeIndices n m) fun α =>
            A i i' α * ((∏ j, ξ (patchVec P j q.2) ^ α j : ℝ) : 𝕜)]
        refine congrArg (fun c => (c * bF.coord i (E v)) • E'.symm (bF' i')) ?_
        exact Finset.sum_congr rfl fun α _ => by rw [RCLike.real_smul_eq_coe_mul, mul_comm]
    _ = ((ρ q.2 : ℝ) : 𝕜) • σ q.1 q.2 ξ v := by
        have hv : v = ∑ i, bF.coord i (E v) • E.symm (bF i) := by
          conv_lhs => rw [← E.symm_apply_apply v, ← bF.sum_repr (E v), map_sum]
          simp
        have hw : ∀ y : W q.2, ∑ i', bF'.coord i' (E' y) • E'.symm (bF' i') = y := fun y => by
          conv_rhs => rw [← E'.symm_apply_apply y, ← bF'.sum_repr (E' y), map_sum]
          simp
        conv_rhs => rw [hv, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_smul]
        conv_rhs => rw [← hw (σ q.1 q.2 ξ (E.symm (bF i))), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [smul_smul]
        refine congrArg (· • E'.symm (bF' i')) ?_
        show ((ρ q.2 : ℝ) : 𝕜) * _ * _ = _
        ring

end Coefficients

end Manifold
