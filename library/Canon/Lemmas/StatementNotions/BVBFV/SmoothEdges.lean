/-
The values of lists of edges when the propagator changes by a smooth form.
-/
import Canon.Lemmas.StatementNotions.BVBFV.FaceSum

/-!
# Smooth changes of the form of the edges

When the points of a graph collapse at an interior point, a smooth form tends to its value there,
a form of the base point alone.  Two such factors multiply to zero, so a smooth change of the
propagator adds to the value of a list of edges the values of the lists with one edge struck out.

## Main results

* `StatementNotions.BVBFV.exists_isClusterEdgeLimit_of_smooth`: the limit of a smooth form.
* `StatementNotions.BVBFV.exists_edgesValue_add_smooth`: **the change of the values.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

/-- A factor of even degree moves to the front. -/
theorem wedgeValue_front (hm : Even m) (δ : V [⋀^Fin m]→L[ℝ] ℝ) (post : List (HomForm V)) :
    ∀ (pre : List (HomForm V)) {N : ℕ} (w : Fin N → V),
      wedgeValue (pre ++ ⟨m, δ⟩ :: post) w = wedgeValue (⟨m, δ⟩ :: (pre ++ post)) w
  | [], _, _ => rfl
  | a :: pre, N, w => by
    refine (wedgeValue_cons_congr (c := 1) a ?_
      (fun M y => (wedgeValue_front hm δ post pre y).trans (one_mul _).symm) w).trans ?_
    · simp only [degreeSum_append, degreeSum]
      omega
    rw [one_mul, wedgeValue_swap]
    show (-1) ^ (a.1 * m) * _ = _
    rw [(hm.mul_left _).neg_one_pow, one_mul]
    rfl

/-- A product with two factors of even degree whose product is zero vanishes. -/
theorem wedgeValue_front_front_eq_zero (hm : Even m) {δ : V [⋀^Fin m]→L[ℝ] ℝ}
    (hδ : ∀ (N : ℕ) (w : Fin N → V), wedgeValue [⟨m, δ⟩, ⟨m, δ⟩] w = 0) (l : List (HomForm V))
    {N : ℕ} (w : Fin N → V) : wedgeValue (⟨m, δ⟩ :: ⟨m, δ⟩ :: l) w = 0 := by
  have h := wedgeValue_front hm δ [] (⟨m, δ⟩ :: l) w
  rw [List.append_nil] at h
  exact h.symm.trans ((wedgeValue_front hm δ [⟨m, δ⟩] l w).symm.trans
    (wedgeValue_append_eq_zero l hδ w))

/-- **A form of even degree and square zero added to each factor** adds the products with one
factor replaced by it. -/
theorem wedgeValue_map_add {J : Type*} (hm : Even m) (F : J → V [⋀^Fin m]→L[ℝ] ℝ)
    {δ : V [⋀^Fin m]→L[ℝ] ℝ}
    (hδ : ∀ (N : ℕ) (w : Fin N → V), wedgeValue [⟨m, δ⟩, ⟨m, δ⟩] w = 0) {N : ℕ} {w : Fin N → V} :
    ∀ (es : List J) (pre : List (HomForm V)),
      wedgeValue (pre ++ es.map fun e => ⟨m, F e + δ⟩) w =
        wedgeValue (pre ++ es.map fun e => ⟨m, F e⟩) w +
          ∑ k : Fin es.length,
            wedgeValue (⟨m, δ⟩ :: (pre ++ (es.eraseIdx k).map fun e => ⟨m, F e⟩)) w
  | [], pre => by simp
  | e :: es, pre => by
    have h1 := wedgeValue_map_add hm F hδ (w := w) es (pre ++ [⟨m, F e⟩])
    have h2 := wedgeValue_map_add hm F hδ (w := w) es (⟨m, δ⟩ :: pre)
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      wedgeValue_front_front_eq_zero hm hδ, Finset.sum_const_zero, add_zero] at h1 h2
    rw [List.map_cons, wedgeValue_add, h1, wedgeValue_front hm δ, h2]
    refine Eq.trans ?_ (congrArg (_ + ·) (Fin.sum_univ_succ _).symm)
    simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ,
      List.map_cons]
    ring

end Algebra

variable {n j m q : ℕ} {P : PolarisedManifold n}

/-- The square of a form of the base point vanishes above the dimension. -/
theorem wedgeValue_baseForm_baseForm (hm : n + 1 < 2 * m)
    (δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → InteriorSpace n j) :
    wedgeValue [⟨m, baseForm δ⟩, ⟨m, baseForm δ⟩] w = 0 := by
  refine (wedgeValue_map_comp [(⟨m, δ⟩ : HomForm _), ⟨m, δ⟩] (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1)) w).trans
    (wedgeValue_eq_zero_of_finrank_lt ?_ _)
  simp only [finrank_euclideanSpace_fin, degreeSum]
  omega

/-- **Forms of the base point in front** of a product give a combination of its values on lists of
basis vectors. -/
theorem exists_baseCoefficient (j : ℕ) (B : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (d : ℕ) (a : (Fin d → Fin (n + 1)) → ℝ), ∀ A : List (HomForm (InteriorSpace n j)),
      wedgeValue (B.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++ A)
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i)) =
        ∑ i, a i * wedgeValue A
          (Fin.append (fun b => ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b), 0))
            fun b => (0, interiorFrame n j b)) := by
  by_cases h : q < degreeSum B
  · exact ⟨0, fun _ => 0, fun A => by
      rw [wedgeValue_append_frame_eq_zero B A h]; simp⟩
  have hq : degreeSum B + (q - degreeSum B) = q := by omega
  obtain ⟨a, ha⟩ := exists_coefficients (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (baseProduct (wedgeForm (degreeSum B) B) (ContinuousLinearMap.id ℝ _) (v ∘ Fin.cast hq))
  refine ⟨_, a, fun A => ?_⟩
  have hA : A.map (·.comp (((ContinuousLinearMap.id ℝ _).comp
      (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))).prod
        (ContinuousLinearMap.snd ℝ _ _))) = A :=
    (List.map_congr_left fun f _ => rfl).trans (List.map_id A)
  conv_lhs => rw [← hA]
  rw [wedgeValue_append_frame B A (ContinuousLinearMap.id ℝ _) hq v (interiorFrame n j)]
  refine (ha (fibreContraction (q - degreeSum B) (interiorFrame n j) A)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [fibreContraction_apply]
  rfl

/-- **A smooth form tends to its value at the point**, on the base vectors alone. -/
theorem exists_isClusterEdgeLimit_of_smooth {μ : P.PairForm m}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ,
      IsClusterEdgeLimit μ x fun _ =>
        δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _) := by
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set X := e x with hX
  let D := Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) μ
  obtain ⟨hnhds, -⟩ := interior_chart_facts hx
  refine ⟨(D (X, X)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)), fun j ε u a b _ => ?_⟩
  let g : Fin (j + 2) → ℝ → InteriorSpace n j → EuclideanSpace ℝ (Fin (n + 1)) := fun v t z =>
    X + z.1 + t • interiorRelative ε z.2 v
  let L : Fin (j + 2) → ℝ → InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v t =>
    ContinuousLinearMap.fst ℝ _ _ +
      t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)
  have hg : ∀ v t (z : InteriorSpace n j), HasFDerivAt (g v t) (L v t) z := fun v t z =>
    ((hasFDerivAt_fst).const_add X).add
      (((hasFDerivAt_interiorRelative ε z.2 v).comp z hasFDerivAt_snd).const_smul t)
  have hgt : ∀ v, Tendsto (fun t => g v t (0, u)) (𝓝[>] 0) (𝓝 X) := fun v =>
    ((by fun_prop : Continuous fun t => g v t (0, u)).tendsto' 0 X (by simp [g])).mono_left
      nhdsWithin_le_nhds
  have hsrc : ∀ v t, g v t (0, u) ∈ interior e.target →
      ∀ᶠ z in 𝓝 ((0, u) : InteriorSpace n j), g v t z ∈ e.target := fun v t hv =>
    (hg v t (0, u)).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hv)
  have hD : ContinuousAt D (X, X) := by
    refine ((hμ (x, x)).continuousOn).continuousAt ?_
    rw [extChartAt_prod]
    exact prod_mem_nhds hnhds hnhds
  have hlim : Tendsto (fun t => (D (g a t (0, u), g b t (0, u))).compContinuousLinearMap
      ((L a t).prod (L b t))) (𝓝[>] 0)
      (𝓝 ((D (X, X)).compContinuousLinearMap ((L a 0).prod (L b 0)))) := by
    refine Manifold.contDiff_alternating_compContinuousLinearMap.continuous.continuousAt.tendsto
      |>.comp (Tendsto.prodMk_nhds (hD.tendsto.comp ((hgt a).prodMk_nhds (hgt b))) ?_)
    have hL : ∀ v, Continuous (L v) := fun v =>
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hL a).prodMk (hL b))).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hlim' : (D (X, X)).compContinuousLinearMap ((L a 0).prod (L b 0)) =
      edgeTerm (fun _ => ((D (X, X)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ _ _)) ε u (a, b) :=
    ContinuousAlternatingMap.ext fun z => congrArg (D (X, X)) (funext fun i => by
      simp [L, interiorEdgeDeriv])
  rw [hlim'] at hlim
  refine hlim.congr' ?_
  filter_upwards [(hgt a).eventually (interior_mem_nhds.2 hnhds),
    (hgt b).eventually (interior_mem_nhds.2 hnhds)] with t ha hb
  have h := comp_prod_mfderiv_eq (I := 𝓡∂ (n + 1)) μ
    (f := fun z => interiorPoints x ε t z a) (f' := fun z => interiorPoints x ε t z b)
    (g := g a t) (g' := g b t) (z := ((0, u) : InteriorSpace n j)) (x₀ := x)
    (hg a t _).differentiableAt (hsrc a t ha) EventuallyEq.rfl
    (hg b t _).differentiableAt (hsrc b t hb) EventuallyEq.rfl
  rw [(hg a t _).fderiv, (hg b t _).fderiv] at h
  exact h.symm

/-- Limits at an edge add up. -/
theorem isClusterEdgeLimit_add {η μ : P.PairForm m} {x : P.M}
    {α β : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
    (hα : IsClusterEdgeLimit η x α) (hβ : IsClusterEdgeLimit μ x β) :
    IsClusterEdgeLimit (η + μ) x (α + β) := fun j ε u a b h => by
  have hsum : edgeTerm (α + β) ε u (a, b) = edgeTerm α ε u (a, b) + edgeTerm β ε u (a, b) :=
    ContinuousAlternatingMap.ext fun _ => rfl
  rw [hsum]
  exact ((hα j ε u a b h).add (hβ j ε u a b h)).congr fun t =>
    ContinuousAlternatingMap.ext fun _ => rfl

variable {η : P.PairForm n} {x : P.M} {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- The product of the limit forms of edges is integrable over the relative positions. -/
theorem integrableOn_interiorFaceValue_of_limit (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    {es : List (Fin (j + 2) × Fin (j + 2))} (hes : ∀ e ∈ es, e.1 ≠ e.2) (ε : ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (interiorFaceValue α ε es v) (interiorDomain ε) := by
  let G : GaugeData n P.M P.N :=
    { incl := P.incl, aPart := ∅, Res := Empty, deg := nofun, chi := nofun, chiDual := nofun,
      eta := η }
  let f : Fin (j + 2) × Fin (j + 2) → PointFactor n (j + 2) 0 P.M P.N := fun e =>
    .edge (Sum.inl e.1) (Sum.inl e.2)
  have hf : ∀ a ∈ es.map f, a.IsRegular := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    exact fun h => hes e he (Sum.inl.inj h)
  have h := integrableOn_interiorFaceValue (α := α) (ε := ε) (K := 1) (es := es)
    (s := interiorDomain ε) (fun i =>
      (integrableOn_clusterProduct (G := G) rfl hη hf hx ε i).congr_fun (fun u hu => ?_)
        (isOpen_interiorSliceDomain ε).measurableSet) v
  · simpa only [one_mul] using h
  refine (Tendsto.limUnder_eq ?_).trans (one_mul _).symm
  refine (tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ)) es
    (f := fun t e => ((f e).hom G (interiorPoints x ε t (0, u)) fun b => b.elim0).comp
      (interiorPointsDeriv x ε t u)) (H := interiorEdgeForm α ε u)
    (fun e he => tendstoFactor_mk ((hα j ε u e.1 e.2 (hu.ne (hes e he))).congr fun t =>
      ContinuousAlternatingMap.ext fun _ => rfl)) _).congr fun t => ?_
  rw [clusterProduct, List.map_map, List.map_map]
  rfl

/-- **A smooth form adds to the value of a list of edges the values with one edge struck out.** -/
theorem exists_edgesValue_add_smooth {n j q : ℕ} {P : PolarisedManifold n} (hn : Even n)
    (hn0 : n ≠ 0) {η μ : P.PairForm n} (hη : IsSmoothOnTwoPoints P η)
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (α α' : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
      (d : ℕ) (a : (Fin d → Fin (n + 1)) → ℝ),
      IsClusterEdgeLimit η x α ∧ IsClusterEdgeLimit (η + μ) x α' ∧
      ∀ es : List (Fin (j + 2) × Fin (j + 2)), (∀ e ∈ es, e.1 ≠ e.2) →
        edgesValue α' v es = edgesValue α v es + ∑ i, a i * ∑ k : Fin es.length,
          edgesValue α (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b))
            (es.eraseIdx k) := by
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hη hx
  obtain ⟨δ, hδ⟩ := exists_isClusterEdgeLimit_of_smooth hμ hx
  obtain ⟨d, a, ha⟩ := exists_baseCoefficient j [⟨n, δ⟩] v
  refine ⟨α, _, d, a, hα, isClusterEdgeLimit_add hα hδ, fun es hes => ?_⟩
  set β : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
      fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)
  have hdim : n + 1 < 2 * n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hval : ∀ (ε : ℝ) (u : ConfigurationVector n j 1), interiorFaceValue (α + β) ε es v u =
      interiorFaceValue α ε es v u + ∑ i, a i * ∑ k : Fin es.length,
        interiorFaceValue α ε (es.eraseIdx k)
          (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) u := fun ε u => by
    refine (wedgeValue_map_add hn (edgeTerm α ε u)
      (fun N w => wedgeValue_baseForm_baseForm hdim δ w) es []).trans (congrArg (_ + ·) ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => ha _
  have hint : ∀ ε : ℝ, ∫ u in interiorDomain ε, interiorFaceValue (α + β) ε es v u =
      (∫ u in interiorDomain ε, interiorFaceValue α ε es v u) + ∑ i, a i * ∑ k : Fin es.length,
        ∫ u in interiorDomain ε, interiorFaceValue α ε (es.eraseIdx k)
          (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) u := fun ε => by
    have hk : ∀ (k : Fin es.length) (i : Fin d → Fin (n + 1)), IntegrableOn
        (interiorFaceValue α ε (es.eraseIdx k)
          fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) (interiorDomain ε) :=
      fun k i => integrableOn_interiorFaceValue_of_limit hη hx hα
        (fun e he => hes e (List.mem_of_mem_eraseIdx he)) ε _
    simp only [hval]
    rw [integral_add (integrableOn_interiorFaceValue_of_limit hη hx hα hes ε v)
        (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun k _ => hk k i).const_mul _),
      integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun k _ => hk k i).const_mul _]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hk k i]
  simp only [edgesValue, hint, Finset.sum_sub_distrib, mul_sub]
  ring

end StatementNotions.BVBFV
