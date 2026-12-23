/-
The limit of the product on a collapsing cluster with a mark on one of its edges.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.EdgeSymmetry
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Limit

/-!
# The limit on a cluster with a marked edge

At an interior point the product of the coefficients and of the forms of edges of a collapsing
cluster, some of which carry a form `λ` of another degree, tends to the product of the coefficients
at the point and the limit forms of the edges, which is integrable over the relative positions.

## Main definitions

* `QuantisationTheory.BVBFV.IsClusterEdgeLimit`: the limit form of an edge in every cluster.
* `QuantisationTheory.BVBFV.markedValue`, `QuantisationTheory.BVBFV.markedFace`: the limit product
  and the difference of its integrals.
* `QuantisationTheory.BVBFV.markedTotal`: the signed sum over the places of one mark.

## Main results

* `QuantisationTheory.BVBFV.exists_clusterEdgeLimit`: the limit exists in any degree.
* `QuantisationTheory.BVBFV.tendstoFactor_clusterItem`: **the limit of each factor.**
* `QuantisationTheory.BVBFV.integrableOn_markedValue`: **the integrability.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n j m q d : ℕ}

section Forms

variable (μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
  (α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)

/-- The limit form of an edge which may carry the mark. -/
def markedItemForm (ε : ℝ) (u : ConfigurationVector n j 1) :
    Bool × (Fin (j + 2) × Fin (j + 2)) → HomForm (InteriorSpace n j)
  | (true, e) => ⟨q, edgeTerm μ ε u e⟩
  | (false, e) => ⟨n, edgeTerm α ε u e⟩

/-- The limit product of coefficients and edges, on base vectors and the frame. -/
def markedValue (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (L : List (Bool × (Fin (j + 2) × Fin (j + 2))))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) (u : ConfigurationVector n j 1) : ℝ :=
  wedgeValue (A.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
      L.map (markedItemForm μ α ε u))
    (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))

/-- The difference of its integrals over the two halves. -/
def markedFace (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (L : List (Bool × (Fin (j + 2) × Fin (j + 2))))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∫ u in interiorDomain 1, markedValue μ α A L v 1 u) -
    ∫ u in interiorDomain (-1), markedValue μ α A L v (-1) u

/-- A list of edges with the one at the place `k` marked. -/
def markedList {J : Type*} (es : List J) (k : Fin es.length) : List (Bool × J) :=
  (es.map (Prod.mk false)).set k (true, es.get k)

/-- The edges keep their ends. -/
theorem mem_markedList {J : Type*} {es : List J} {k : Fin es.length} {e : Bool × J}
    (he : e ∈ markedList es k) : e.2 ∈ es := by
  rcases List.mem_or_eq_of_mem_set he with h | rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact ha
  · exact es.get_mem k

/-- The sum over the places of the mark, with the signs of the degrees before it. -/
def markedTotal (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (es : List (Fin (j + 2) × Fin (j + 2))) (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ k : Fin es.length, (-1) ^ (degreeSum A + k.1 * n) * markedFace μ α A (markedList es k) v

end Forms

variable {P : PolarisedManifold n}

/-- The limit of a form at an edge, in every collapsing cluster at an interior point. -/
def IsClusterEdgeLimit (η : P.PairForm m) (x : P.M)
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ) : Prop :=
  ∀ (j : ℕ) (ε : ℝ) (u : ConfigurationVector n j 1) (a b : Fin (j + 2)),
    interiorRelative ε u a ≠ interiorRelative ε u b →
    Tendsto (fun t =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ
        from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
            (0, u)).prod
        (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
            (0, u))))
      (𝓝[>] 0) (𝓝 (edgeTerm α ε u (a, b)))

/-- **The limit exists in any degree** and kills radial vectors. -/
theorem exists_clusterEdgeLimit {η : P.PairForm m} (hη : IsSmoothOnTwoPoints P η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ α : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ,
      (∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → α w v = 0) ∧
      IsClusterEdgeLimit η x α := by
  obtain ⟨F, hF⟩ := hη.2 x
  exact ⟨edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x),
    fun w hw v i c hv => nearbyExtension_radial_eq_zero_of_degree hF hx hw v i c hv,
    fun j ε u a b hab => tendsto_edge_self hF hx ε u hab⟩

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} (lam : P.PairForm q)
  (τ'' : Fin (j + 2) → V.Monomial)

variable (V) in
/-- The coefficients of the vertices of a cluster at a point. -/
def coeffList (x : P.M) : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (List.finRange (j + 2)).map fun i => V.coeffAt (τ'' i) x

/-- The degree of the coefficients. -/
theorem degreeSum_coeffList (x : P.M) :
    degreeSum (coeffList V τ'' x) =
      ((List.finRange (j + 2)).map fun i => V.coeffDegree (τ'' i)).sum :=
  degreeSum_map _ _ _

/-- The factor of a vertex or of an edge which may carry the mark. -/
def clusterItemFactor :
    Fin (j + 2) ⊕ Bool × (Fin (j + 2) × Fin (j + 2)) → PointFactor n (j + 2) 0 P.M P.N
  | Sum.inl i => PointFactor.point (Sum.inl i) (V.coeffDegree (τ'' i)) (V.coeff (τ'' i))
  | Sum.inr (true, e) => PointFactor.pair (Sum.inl e.1) (Sum.inl e.2) q lam
  | Sum.inr (false, e) => PointFactor.edge (Sum.inl e.1) (Sum.inl e.2)

/-- The vertices and then the edges. -/
def clusterItems {J : Type*} (L : List J) : List (Fin (j + 2) ⊕ J) :=
  (List.finRange (j + 2)).map Sum.inl ++ L.map Sum.inr

variable {lam τ''} {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {p : P.M} {ε : ℝ} {u : ConfigurationVector n j 1}

/-- The limits of the items. -/
def clusterItemForm (μ : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (τ'' : Fin (j + 2) → V.Monomial) (p : P.M) (ε : ℝ) (u : ConfigurationVector n j 1) :
    Fin (j + 2) ⊕ Bool × (Fin (j + 2) × Fin (j + 2)) → HomForm (InteriorSpace n j) :=
  Sum.elim (fun i => (V.coeffAt (τ'' i) p).comp (ContinuousLinearMap.fst ℝ _ _))
    (markedItemForm μ α ε u)

/-- **The limit of each factor.** -/
theorem tendstoFactor_clusterItem (hμ : IsClusterEdgeLimit lam p μ)
    (hα : IsClusterEdgeLimit G.eta p α) (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    (hu : u ∈ interiorDomain ε) (a : Fin (j + 2) ⊕ Bool × (Fin (j + 2) × Fin (j + 2)))
    (ha : ∀ e, a = Sum.inr e → e.2.1 ≠ e.2.2) :
    TendstoFactor (𝓝[>] (0 : ℝ))
      (fun t => ((clusterItemFactor lam τ'' a).hom G (interiorPoints p ε t (0, u))
        fun b => b.elim0).comp (interiorPointsDeriv p ε t u))
      (clusterItemForm μ α τ'' p ε u a) := by
  rcases a with i | ⟨b | b, e⟩
  · exact tendstoFactor_mk (((tendstoWithDeriv_interiorPoints hp ε u i).tendsto_pullback
      (((V.isSmooth _ p).continuousOn _ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin p))).congr fun t =>
          ContinuousAlternatingMap.ext fun _ => rfl)
  · exact tendstoFactor_mk ((hα j ε u e.1 e.2 (hu.ne (ha _ rfl))).congr fun t =>
      ContinuousAlternatingMap.ext fun _ => rfl)
  · exact tendstoFactor_mk ((hμ j ε u e.1 e.2 (hu.ne (ha _ rfl))).congr fun t =>
      ContinuousAlternatingMap.ext fun _ => rfl)

/-- The forms of the items make the limit product. -/
theorem map_clusterItemForm (L : List (Bool × (Fin (j + 2) × Fin (j + 2)))) :
    (clusterItems L).map (clusterItemForm μ α τ'' p ε u) =
      (coeffList V τ'' p).map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
        L.map (markedItemForm μ α ε u) := by
  simp [clusterItems, clusterItemForm, coeffList, List.map_map, Function.comp_def]

/-- **The limit product is integrable over the relative positions**, on vectors of the standard
basis. -/
theorem integrableOn_markedValue (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hlam : IsSmoothOnTwoPoints P lam) (hμ : IsClusterEdgeLimit lam p μ)
    (hα : IsClusterEdgeLimit G.eta p α) (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))} (hL : ∀ e ∈ L, e.2.1 ≠ e.2.2) (ε : ℝ)
    (i : Fin d → Fin (n + 1)) :
    IntegrableOn (markedValue μ α (coeffList V τ'' p) L
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) ε)
      (interiorDomain ε) := by
  have hS : ∀ f ∈ (clusterItems L).map (clusterItemFactor lam τ''), f.IsRegular := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    rcases a with i | ⟨b | b, e⟩
    · exact V.isSmooth _
    · exact fun h => hL (false, e) (by simpa [clusterItems] using ha) (Sum.inl.inj h)
    · exact ⟨fun h => hL (true, e) (by simpa [clusterItems] using ha) (Sum.inl.inj h), hlam⟩
  refine (integrableOn_clusterProduct hincl heta hS hp ε i).congr_fun (fun u hu => ?_)
    (isOpen_interiorSliceDomain ε).measurableSet
  refine Tendsto.limUnder_eq ?_
  have h := tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ)) (clusterItems L)
    (f := fun t a => ((clusterItemFactor lam τ'' a).hom G (interiorPoints p ε t (0, u))
      fun b => b.elim0).comp (interiorPointsDeriv p ε t u))
    (H := clusterItemForm μ α τ'' p ε u) (fun a ha => tendstoFactor_clusterItem hμ hα hp hu a
      fun e he => by subst he; exact hL e (by simpa [clusterItems] using ha))
    (Fin.append (fun a => (((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a), 0) :
      InteriorSpace n j)) fun a => (0, interiorFrame n j a))
  rw [map_clusterItemForm] at h
  refine h.congr fun t => ?_
  rw [clusterProduct, List.map_map, List.map_map]
  rfl

end QuantisationTheory.BVBFV
