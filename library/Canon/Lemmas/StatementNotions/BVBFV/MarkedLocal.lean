/-
Clusters with a marked edge for localised changes without hidden faces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorVanishing
import Canon.Lemmas.StatementNotions.BVBFV.LocalFaces
import Canon.Lemmas.StatementNotions.BVBFV.LocalisedEdges
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# Marked edges and localised changes

For constant coefficients the hidden faces of a localised change `η + d (f θ)` are those of
`η + f p dθ` less the clusters with `θ` on one edge, with `df` in front.

## Main results

* `StatementNotions.BVBFV.hiddenFaceTotal_boundaryData_of_limit`: **the hidden faces.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n q j d : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- Constant coefficients come in front of the sum over the places of the mark. -/
theorem markedTotal_constants {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (τ : Fin (j + 2) → V.Monomial) (p : P.M) (es : List (Fin (j + 2) × Fin (j + 2)))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    markedTotal μ α (coeffList V τ p) es v =
      ((List.finRange (j + 2)).map fun i => c (τ i)).prod * markedTotal μ α [] es v := by
  have hcoeff : (coeffList V τ p).map
      (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) =
      (List.finRange (j + 2)).map fun i => (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
        (InteriorSpace n j) (Fin 0) (c (τ i))⟩ : HomForm (InteriorSpace n j)) := by
    rw [coeffList, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, hc]
    exact Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun _ => rfl))
  have hdeg : degreeSum (coeffList V τ p) = 0 := by
    rw [degreeSum_coeffList]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact congrArg Sigma.fst (hc (τ i) p)
  have hval : ∀ L ε (u : ConfigurationVector n j 1), markedValue μ α (coeffList V τ p) L v ε u =
      ((List.finRange (j + 2)).map fun i => c (τ i)).prod * markedValue μ α [] L v ε u :=
    fun L ε u => by
      rw [markedValue, hcoeff, wedgeValue_constants_append]
      rfl
  rw [markedTotal, markedTotal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [markedFace, hval, integral_const_mul, hdeg, degreeSum]
  ring

/-- **The clusters with a mark of constant coefficients** as a sum over joinings. -/
theorem markedClusterTotal_eq_joiningSum {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (w : List (ι ⊕ ι)) (p : P.M) (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    markedClusterTotal V G μ α j w.get p v =
      joiningSum V G c j w fun es => markedTotal μ α [] es v := by
  classical
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr (by congr!) fun Q _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => ⇑s)
    (fun σ hσ => Equiv.ofBijective σ (Finset.mem_filter.1 hσ).2.1) (fun s hs => ?_) (fun σ hσ => ?_)
    (fun s _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl) fun s _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s.bijective, (Finset.mem_filter.1 hs).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2.2⟩
  · rw [joinEdges_eq_clusterEdges, markedTotal_constants hc]

/-- A one-form with value one on the first vector and zero on the others, in front. -/
theorem wedgeValue_one_append {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : W [⋀^Fin 1]→L[ℝ] ℝ} (l : List (HomForm W)) {D : ℕ} {e : W} (he : a (fun _ => e) = 1)
    {v : Fin d → W} (hv : ∀ i, a (fun _ => v i) = 0) {f : Fin D → W}
    (hf : ∀ i, a (fun _ => f i) = 0) :
    wedgeValue (⟨1, a⟩ :: l) (Fin.append (Fin.cons e v : Fin (d + 1) → W) f) =
      wedgeValue l (Fin.append v f) := by
  have hvf : ∀ i, a (fun _ => Fin.append v f i) = 0 := fun i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left, hv]
    · rw [Fin.append_right, hf]
  rw [Fin.append_cons, ← wedgeValue_congr_cast, wedgeValue_cons_one, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by rw [Fin.cons_succ, hvf, zero_mul, mul_zero]]
  simp [he, Fin.removeNth_zero]

/-- A one-form with value one on the vector `e` and zero on the others, in front. -/
theorem markedTotal_one_cons {a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 1]→L[ℝ] ℝ}
    {e : EuclideanSpace ℝ (Fin (n + 1))} (he : a (fun _ => e) = 1)
    {v : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hv : ∀ i, a (fun _ => v i) = 0)
    (es : List (Fin (j + 2) × Fin (j + 2))) :
    markedTotal μ α [⟨1, a⟩] es (Fin.cons e v) = -markedTotal μ α [] es v := by
  have hcons : (fun i => (((Fin.cons e v : Fin (d + 1) → _) i, 0) : InteriorSpace n j)) =
      Fin.cons (e, 0) fun i => (v i, 0) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  have hval : ∀ L ε (u : ConfigurationVector n j 1),
      markedValue μ α [⟨1, a⟩] L (Fin.cons e v) ε u = markedValue μ α [] L v ε u :=
    fun L ε u => by
      rw [markedValue, hcons]
      exact wedgeValue_one_append
        (a := a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1)))
        (L.map (markedItemForm μ α ε u)) (e := (e, 0)) (v := fun i => (v i, 0)) he hv
        fun i => a.map_coord_zero 0 rfl
  rw [markedTotal, markedTotal, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [markedFace, hval, degreeSum, add_zero, pow_add, pow_one]
  ring

section Local

variable [Fintype ι] [DecidableEq ι] {m : ℕ} {P : PolarisedManifold (m + 1)}
  {V : Interaction (m + 1) P.M ι} {G : GaugeData (m + 1) P.M P.N} {θ : P.PairForm m} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
    EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin (m + 1)]→L[ℝ] ℝ}
  {μ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
    EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin m]→L[ℝ] ℝ}

/-- **The hidden faces of a localised change** on three or more vertices. -/
theorem hiddenFaceTotal_boundaryData_of_limit {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x = ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (m + 1 + 1))) (Fin 0) (c t)⟩)
    {η₀ η : P.PairForm (m + 1)} (hη₀ : IsSmoothOnTwoPoints P η₀) (hθ : IsSmoothOnTwoPoints P θ)
    (hx : (𝓡∂ (m + 1 + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η₀ x α)
    (hμ : IsClusterEdgeLimit θ x μ) {a : EuclideanSpace ℝ (Fin (m + 1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsClusterEdgeLimit η x (α + baseTimesEdge a μ)) (hj : 1 ≤ j) (w : List (ι ⊕ ι))
    (v : Fin d → EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    hiddenFaceTotal V (G.boundaryData η) j w x v = joiningSum V G c j w (edgesValue α v) -
      joiningSum V G c j w fun es => markedTotal μ α [⟨1, a⟩] es v := by
  refine (hiddenFaceTotal_boundaryData (G := G.withForms η G.chi G.chiDual) w x v).trans
    ((hiddenFaceTotal_eq_joiningSum (G := G.withForms η G.chi G.chiDual) hc hη hj w v).trans
      ((joiningSum_withForms η G.chi G.chiDual w _).trans ?_))
  refine (joiningSum_congr fun es hes => ?_).trans ((joiningSum_add_sum (T := Unit)
    (edgesValue α v) (fun _ => -1) fun _ es => markedTotal μ α [⟨1, a⟩] es v).trans ?_)
  · rw [edgesValue_add_baseTimesEdge hη₀ hθ hx hα hμ a v hes]
    simp [sub_eq_add_neg]
  · simp [hbarMonomial, sub_eq_add_neg]

end Local

end StatementNotions.BVBFV
