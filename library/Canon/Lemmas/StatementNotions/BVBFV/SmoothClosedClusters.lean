/-
Closed clusters of split Chern–Simons theory with a mark do not see smooth forms.
-/
import Canon.Lemmas.StatementNotions.BVBFV.ClosedClusterFaces
import Canon.Lemmas.StatementNotions.BVBFV.LocalInterior

/-!
# Smooth changes and closed clusters with a mark

If a smooth form is added to the propagator of split Chern–Simons theory, the sum over the marks of
the clusters changes by those with one edge struck out.  These have two external fields, so they
vanish if the localised changes by the mark have no hidden faces.  So the value of the clusters
alone depends on the singularity of the propagator only.

## Main results

* `StatementNotions.BVBFV.joiningSum_boundaryData`: residual fields do not matter.
* `StatementNotions.BVBFV.markedClusterTotal_nil_add_smooth`: the sums over the marks.
* `StatementNotions.BVBFV.closedClusterSeries_eq_of_smooth`: **the value of the clusters alone.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {J : Type*}

/-- The sum over the places of the mark, by its place at the first item or later. -/
theorem sum_markedList_cons (I : Bool × J → HomForm V) (pre : List (HomForm V)) (e : J)
    (es : List J) {N : ℕ} (w : Fin N → V) :
    ∑ k : Fin (e :: es).length, wedgeValue (pre ++ (markedList (e :: es) k).map I) w =
      wedgeValue (pre ++ I (true, e) :: es.map fun e => I (false, e)) w +
        ∑ k : Fin es.length, wedgeValue (pre ++ I (false, e) :: (markedList es k).map I) w := by
  refine (Fin.sum_univ_succ _).trans (congrArg (· + _) ?_)
  refine congrArg (fun l => wedgeValue (pre ++ l) w) ?_
  show I (true, e) :: (es.map (Prod.mk false)).map I = _
  rw [List.map_map]
  rfl

/-- **A form of even degree and square zero added to each unmarked item** adds the sums over the
lists with one item struck out and the form in front. -/
theorem sum_markedList_map_add (hm : Even m) {F : J → V [⋀^Fin m]→L[ℝ] ℝ}
    {δ : V [⋀^Fin m]→L[ℝ] ℝ}
    (hδ : ∀ (N : ℕ) (w : Fin N → V), wedgeValue [⟨m, δ⟩, ⟨m, δ⟩] w = 0)
    {I I' : Bool × J → HomForm V} (hI : ∀ e, I (false, e) = ⟨m, F e⟩)
    (hI' : ∀ e, I' (false, e) = ⟨m, F e + δ⟩) (h : ∀ e, I' (true, e) = I (true, e)) {N : ℕ}
    {w : Fin N → V} : ∀ (es : List J) (pre : List (HomForm V)),
      ∑ k : Fin es.length, wedgeValue (pre ++ (markedList es k).map I') w =
        ∑ k : Fin es.length, wedgeValue (pre ++ (markedList es k).map I) w +
          ∑ i : Fin es.length, ∑ k : Fin (es.eraseIdx i).length,
            wedgeValue (⟨m, δ⟩ :: (pre ++ (markedList (es.eraseIdx i) k).map I)) w
  | [], pre => by simp
  | e :: es, pre => by
    have h1 := sum_markedList_map_add hm hδ hI hI' h (w := w) es (pre ++ [⟨m, F e⟩])
    have h2 := sum_markedList_map_add hm hδ hI hI' h (w := w) es (⟨m, δ⟩ :: pre)
    have h3 := wedgeValue_map_add hm F hδ (w := w) es (pre ++ [I (true, e)])
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      wedgeValue_front_front_eq_zero hm hδ, Finset.sum_const_zero, add_zero] at h1 h2 h3
    have h5 : ∀ f : List J → ℝ, ∑ i : Fin (e :: es).length, f ((e :: es).eraseIdx i) =
        f es + ∑ i : Fin es.length, f (e :: es.eraseIdx i) := fun f => Fin.sum_univ_succ _
    rw [sum_markedList_cons, sum_markedList_cons, h]
    simp only [hI, hI'] at h1 h2 h3 ⊢
    have h6 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin es.length)) = Finset.univ)
      fun i _ => sum_markedList_cons I (⟨m, δ⟩ :: pre) e (es.eraseIdx i) w
    refine Eq.trans ?_ (congrArg (_ + ·) ((h5 fun es => ∑ k : Fin es.length,
      wedgeValue (⟨m, δ⟩ :: (pre ++ (markedList es k).map I)) w).trans
        (congrArg (_ + ·) h6)).symm)
    simp only [wedgeValue_add, wedgeValue_front hm δ, Finset.sum_add_distrib, h1, h2, h3,
      List.cons_append, hI]
    ring

end Algebra

section Edges

variable {n q j d : ℕ} {P : PolarisedManifold n} {η γ : P.PairForm n} {θ : P.PairForm q} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- **A smooth form adds to the sum over the places of a mark the sums with one edge struck
out.** -/
theorem exists_markedTotal_add_smooth (hn : Even n) (hn0 : n ≠ 0) (hη : IsSmoothOnTwoPoints P η)
    (hθ : IsSmoothOnTwoPoints P θ)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    (hμ : IsClusterEdgeLimit θ x μ) {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
    (hδ : IsClusterEdgeLimit γ x fun _ =>
      δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (d' : ℕ) (a : (Fin d' → Fin (n + 1)) → ℝ),
      ∀ es : List (Fin (j + 2) × Fin (j + 2)), (∀ e ∈ es, e.1 ≠ e.2) →
        markedTotal μ (α + fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)) []
            es v =
          markedTotal μ α [] es v + ∑ i, a i * ∑ k : Fin es.length,
            markedTotal μ α [] (es.eraseIdx k)
              fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b) := by
  obtain ⟨d', a, ha⟩ := exists_baseCoefficient j [⟨n, δ⟩] v
  refine ⟨d', a, fun es hes => ?_⟩
  set β : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
      fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)
  have hdim : n + 1 < 2 * n := by
    obtain ⟨k, hk⟩ := hn
    omega
  -- the sum over the places of the integrals
  let S : (EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ) →
      ∀ {d : ℕ}, (Fin d → EuclideanSpace ℝ (Fin (n + 1))) → List (Fin (j + 2) × Fin (j + 2)) →
        ℝ → ℝ := fun α _ v es ε =>
    ∑ k : Fin es.length, ∫ u in interiorDomain ε, markedValue μ α [] (markedList es k) v ε u
  have htotal : ∀ α {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) es,
      markedTotal μ α [] es v = S α v es 1 - S α v es (-1) := fun α d v es => by
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_sub_distrib _ _)
    rw [degreeSum, zero_add, (hn.mul_left _).neg_one_pow, one_mul]
    rfl
  have hval : ∀ (ε : ℝ) (u : ConfigurationVector n j 1),
      ∑ k : Fin es.length, markedValue μ (α + β) [] (markedList es k) v ε u =
        ∑ k : Fin es.length, markedValue μ α [] (markedList es k) v ε u +
          ∑ k : Fin es.length, ∑ k' : Fin (es.eraseIdx k).length, ∑ i, a i *
            markedValue μ α [] (markedList (es.eraseIdx k) k')
              (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε u := by
    intro ε u
    refine (sum_markedList_map_add hn (F := edgeTerm α ε u) (I := markedItemForm μ α ε u)
      (I' := markedItemForm μ (α + β) ε u) (fun N w => wedgeValue_baseForm_baseForm hdim δ w)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) es []).trans (congrArg (_ + ·) ?_)
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ha _
  have hk : ∀ {η' : P.PairForm n} {α'}, IsSmoothOnTwoPoints P η' → IsClusterEdgeLimit η' x α' →
      ∀ {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
      {es' : List (Fin (j + 2) × Fin (j + 2))}, (∀ e ∈ es', e ∈ es) → ∀ k : Fin es'.length,
        IntegrableOn (markedValue μ α' [] (markedList es' k) v ε) (interiorDomain ε) :=
    fun hη' hα' d v ε es' h k => integrableOn_markedValue_of_limit hη' hθ hx hα' hμ
      (fun e he => hes _ (h _ (mem_markedList he))) [] ε v
  have hsum : ∀ ε, S (α + β) v es ε = S α v es ε + ∑ i, a i * ∑ k : Fin es.length,
      S α (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) (es.eraseIdx k) ε :=
    fun ε => by
    have h₁ := hk (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hη).add
      (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hγ))))
      (isClusterEdgeLimit_add hα hδ) v ε fun _ h => h
    have h₂ := hk hη hα v ε fun _ h => h
    have h₃ := fun (k : Fin es.length) (i : Fin d' → Fin (n + 1)) =>
      hk hη hα (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε
        fun _ => List.mem_of_mem_eraseIdx (i := k)
    refine (integral_finsetSum _ fun k _ => h₁ k).symm.trans ?_
    simp only [hval]
    rw [integral_add (integrable_finsetSum _ fun k _ => h₂ k) (integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun k' _ => integrable_finsetSum _ fun i _ =>
          (h₃ k i k').const_mul _), integral_finsetSum _ fun k _ => h₂ k,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
        integrable_finsetSum _ fun i _ => (h₃ k i k').const_mul _]
    refine congrArg (_ + ·) ?_
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, integral_finsetSum _ fun k' _ => integrable_finsetSum _ fun i _ =>
      (h₃ k i k').const_mul _]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [integral_finsetSum _ fun i _ => (h₃ k i k').const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp only [htotal, hsum, Finset.sum_sub_distrib, mul_sub]
  ring

end Edges

section Clusters

variable {P : PolarisedManifold 2} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤]
  [LieAlgebra ℝ 𝔤] {j d : ℕ} {G : GaugeData 2 P.M P.N} {θ : P.PairForm 1} {γ : P.PairForm 2}
  {p : P.M}
  {μ : EuclideanSpace ℝ (Fin (2 + 1)) →
    (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1))) [⋀^Fin 1]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (2 + 1)) →
    (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1))) [⋀^Fin 2]→L[ℝ] ℝ}
  {δ : EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Closed clusters with a mark do not see smooth changes of the propagator**, as the clusters
with the mark and external fields vanish. -/
theorem markedClusterTotal_nil_add_smooth (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hV : (Interaction.splitChernSimons P.M B e).IsUnimodular) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hθ : IsSmoothOnTwoPoints P θ)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) γ)
    (hp : (𝓡∂ (2 + 1)).IsInteriorPoint p) (hμ : IsClusterEdgeLimit θ p μ)
    (hα : IsClusterEdgeLimit G.eta p α) (hδ : IsClusterEdgeLimit γ p fun _ =>
      δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _))
    (h : LocalFacesVanish (Interaction.splitChernSimons P.M B e) G θ)
    (v : Fin d → EuclideanSpace ℝ (Fin (2 + 1))) :
    markedClusterTotal (Interaction.splitChernSimons P.M B e) G μ
        (α + fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)) j
        ([] : List (ι ⊕ ι)).get p v =
      markedClusterTotal (Interaction.splitChernSimons P.M B e) G μ α j
        ([] : List (ι ⊕ ι)).get p v := by
  obtain ⟨d', a, ha⟩ := exists_markedTotal_add_smooth (j := j) even_two two_ne_zero heta hθ hγ hp hα
    hμ hδ v
  have hc : ∀ (t : (Interaction.splitChernSimons P.M B e).Monomial) (x : P.M),
      (Interaction.splitChernSimons P.M B e).coeffAt t x =
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0)
          (6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆)⟩ := fun _ _ => rfl
  rw [markedClusterTotal_eq_joiningSum hc, markedClusterTotal_eq_joiningSum hc, joiningSum_congr ha,
    joiningSum_add_sum, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((joiningSum_sum_eraseIdx B e hB hU G
    [] fun es => markedTotal μ α [] es fun b =>
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (i b)).trans (mul_eq_zero_of_right _ ?_))
  refine Finset.sum_eq_zero fun i' _ => (markedClusterTotal_eq_joiningSum hc _ p _).symm.trans ?_
  exact markedClusterTotal_eq_zero_of_local hincl heta hθ hμ hα hp hc (fun _ => le_rfl) hcme hV h _
    (by simp) i

end Clusters

section Residual

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  (G : GaugeData n P.M P.N)

/-- Corresponding joinings have the same edges. -/
theorem joinEdges_inclusionJoins {τ : Fin (j + 2) → V.Monomial}
    (Q : HalfEdge V (G.boundaryData G.eta) τ
      ([] : List ((G.boundaryData G.eta).variables ι).Point) →
        Option (HalfEdge V (G.boundaryData G.eta) τ [])) :
    joinEdges τ (inclusionJoins V G [] τ Q) = joinEdges τ Q := by
  have h := insertionList_inclusion (V := V) (τ := τ) G []
  refine joinEdges_eq.trans (Eq.trans ?_ joinEdges_eq.symm)
  refine (congrArg (List.filterMap _) h).trans ((List.filterMap_map ..).trans
    (List.filterMap_congr fun g _ => ?_))
  have hv : ∀ g, insertionVertex (inclusionInsertion V G [] τ g) = insertionVertex g := by
    rintro (g | g)
    · rfl
    · exact (g.1 : Fin 0).elim0
  simp only [comp_def, edgeAt, field_inclusionInsertion, inclusionJoins_apply, Option.map_map, hv]

/-- **The sum over the joinings does not see residual fields.** -/
theorem joiningSum_boundaryData (c : V.Monomial → ℝ) (w : List (ι ⊕ ι))
    (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    joiningSum V (G.boundaryData G.eta) c j w F = joiningSum V G c j w F := by
  classical
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_equiv (inclusionJoins V G [] τ) (fun Q => ?_) fun Q _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isJoining_inclusionJoins G [] Q).symm
  let e : {h // Q h = none} ≃ {h // inclusionJoins V G [] τ Q h = none} :=
    (inclusionInsertion V G [] τ).subtypeEquiv fun h => by simp [inclusionJoins_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun σ => ?_
  have hσ : ∀ h, Equiv.arrowCongr e (Equiv.refl _) σ (e h) = σ h := fun h => by simp
  refine if_congr (and_congr ?_ ?_) ?_ rfl
  · rw [show (Equiv.arrowCongr e (Equiv.refl _) σ) = σ ∘ e.symm from rfl]
    exact (Function.Bijective.of_comp_iff σ e.symm.bijective).symm
  · refine Iff.trans ?_ e.surjective.forall.symm
    refine forall_congr' fun h => ?_
    rw [hσ, show (e h).1 = inclusionInsertion V G [] τ h.1 from rfl, field_inclusionInsertion]
  have hrank := collapsedRank_inclusionJoins G [] Q
    (fun h => if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)
    (fun h => if hh : inclusionJoins V G [] τ Q h = none then
      (Equiv.arrowCongr e (Equiv.refl _) σ ⟨h, hh⟩).1 else 0) fun h hh => by
      rw [dif_pos hh, dif_pos (show inclusionJoins V G [] τ Q (inclusionInsertion V G [] τ h) =
        none by rw [inclusionJoins_apply, hh]; rfl)]
      exact congrArg Fin.val (hσ ⟨h, hh⟩)
  have hord := actionOrder_inclusion G [] (collapsedRank V G τ _ (inclusionJoins V G [] τ Q)
    fun h => if hh : inclusionJoins V G [] τ Q h = none then
      (Equiv.arrowCongr e (Equiv.refl _) σ ⟨h, hh⟩).1 else 0)
  rw [hrank] at hord
  have key : ∀ (ec ec' : ℕ) (L L' : List (ℤ × ℕ)) (r r' : ℝ), ec = ec' → L = L' → r = r' →
      hbarMonomial
          (((-1) ^ (n + 1) * Complex.I) ^ ec * (((sortingSign L : ℤˣ) : ℤ) : ℂ) * (r : ℂ)) ec =
        hbarMonomial
          (((-1) ^ (n + 1) * Complex.I) ^ ec' * (((sortingSign L' : ℤˣ) : ℤ) : ℂ) * (r' : ℂ))
          ec' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ (internalEdgeCount_inclusionJoins G [] Q).symm hord.symm
    (congrArg (fun es => _ * F es) (joinEdges_inclusionJoins G Q).symm)

end Residual

section Series

variable {P : PolarisedManifold 2} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤]
  [LieAlgebra ℝ 𝔤] {W U : ResidualSpace P} {θ : P.PairForm 1} {γ : P.PairForm 2}

/-- **The value of the clusters alone depends on the singularity of the propagator only**, for a
mark whose localised changes have no hidden faces. -/
theorem closedClusterSeries_eq_of_smooth (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤)
    (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hV : (Interaction.splitChernSimons P.M B e).IsUnimodular) (hθ : IsSmoothOnTwoPoints P θ)
    (hlocal : LocalFacesVanish (Interaction.splitChernSimons P.M B e) W.gaugeData θ)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) γ)
    (he : ∀ x : P.M × P.M, x.1 ≠ x.2 → U.propagator x = W.propagator x + γ x) :
    closedClusterSeries (Interaction.splitChernSimons P.M B e) U.gaugeData θ =
      closedClusterSeries (Interaction.splitChernSimons P.M B e) W.gaugeData θ := by
  have hc : ∀ (t : (Interaction.splitChernSimons P.M B e).Monomial) (x : P.M),
      (Interaction.splitChernSimons P.M B e).coeffAt t x =
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0)
          (6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆)⟩ := fun _ _ => rfl
  refine PowerSeries.ext fun K => ?_
  rw [closedClusterSeries, closedClusterSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine if_congr Iff.rfl (congrArg _ (closedClusterSum_congr (isStokesGaugeData U)
    (isStokesGaugeData W) hθ rfl (fun p hp => ?_) _)) rfl
  obtain ⟨μ, -, hμ⟩ := exists_clusterEdgeLimit hθ hp
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit W.smooth_propagator hp
  obtain ⟨δ, hδ⟩ := exists_isClusterEdgeLimit_of_smooth hγ hp
  refine ⟨μ, _, α, hμ, isClusterEdgeLimit_congr hp (isClusterEdgeLimit_add hα hδ) he, hα,
    fun j w d a => ?_⟩
  obtain rfl : w = ([] : List (ι ⊕ ι)).get := funext fun i => i.elim0
  have hres : ∀ F, joiningSum (Interaction.splitChernSimons P.M B e) U.gaugeData
      (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) j [] F =
        joiningSum (Interaction.splitChernSimons P.M B e) W.gaugeData
          (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) j [] F := fun F =>
    (joiningSum_boundaryData U.gaugeData _ _ F).symm.trans ((joiningSum_withForms
      (G := W.gaugeData.boundaryData W.gaugeData.eta) U.propagator (fun r => r.elim)
        (fun r => r.elim) _ F).trans (joiningSum_boundaryData W.gaugeData _ _ F))
  refine ((markedClusterTotal_eq_joiningSum hc _ p _).trans ((hres _).trans
    (markedClusterTotal_eq_joiningSum hc _ p _).symm)).trans ?_
  exact markedClusterTotal_nil_add_smooth B e hB hU hcme hV rfl W.smooth_propagator hθ hγ hp hμ hα
    hδ hlocal _

end Series

end StatementNotions.BVBFV
