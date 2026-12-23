/-
The face of a glued graph with a mark inside the cluster.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorMarks
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorSplit

/-!
# A glued graph with a mark inside the collapsing cluster

At a collapse of the cluster at an interior point the product of a glued graph with `λ` on an
internal edge tends to a combination, with coefficients of the outer graph alone, of the limit
products of the cluster with the mark.  So the faces with the marks inside add up to such a
combination of the sums over the places of the mark.

## Main results

* `QuantisationTheory.BVBFV.tendsto_markedProduct_glue`: the limit.
* `QuantisationTheory.BVBFV.sum_markedClusterFace_glue`: **the faces with the marks inside.**
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q} {K j o r : ℕ} {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- The place of a head among the edges. -/
abbrev edgeIndex (k : Fin (clusterHeads Q).length) : Fin (clusterEdges Q).length :=
  k.cast (List.length_map _).symm

/-- The point of an insertion of the cluster. -/
theorem vertex_clusterInsertion
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    (clusterInsertion e (l := l) g).vertex = Sum.inl (e (Sum.inl (insertionVertex g))) := by
  rcases g with g | g
  · rfl
  · exact g.1.elim0

/-- The slots of a cluster: its vertices and its heads. -/
theorem innerFactorSlots_eq : innerFactorSlots e Q =
    ((List.finRange (j + 2)).map fun i => Sum.inl (Sum.inl i)) ++
      (clusterHeads Q).map Sum.inr := rfl

/-- The inner factors with the mark are the items of the cluster, pulled back. -/
theorem map_innerFactorSlots_set (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N)
    (k : Fin (clusterHeads Q).length) :
    ((innerFactorSlots e Q).map (slotHom (glueGraph e s P') x y ∘ innerSlot e)).set (j + 2 + k)
        ((PointFactor.pair (clusterInsertion e (l := l) ((clusterHeads Q).get k)).vertex
          (clusterInsertion e (l := l)
            ((Q ((clusterHeads Q).get k)).getD ((clusterHeads Q).get k))).vertex q lam).hom G x y) =
      (clusterItems (markedList (clusterEdges Q) (edgeIndex e k))).map fun a =>
        ((clusterItemFactor lam (fun i => τ (e (Sum.inl i))) a).hom G
          (fun i => x (e (Sum.inl i))) fun b => b.elim0).comp (clusterProjection l e) := by
  have hpair : ∀ {d : ℕ} (f : P.PairForm d) (a b : Fin (j + 2)),
      (PointFactor.pair (Sum.inl (e (Sum.inl a)) : Fin K ⊕ Fin (boundaryCount G l))
          (Sum.inl (e (Sum.inl b))) d f).hom G x y =
        ((PointFactor.pair (Sum.inl a : Fin (j + 2) ⊕ Fin 0) (Sum.inl b) d f).hom G
          (fun i => x (e (Sum.inl i))) fun b => b.elim0).comp (clusterProjection l e) :=
            fun f a b =>
    Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun _ => rfl))
  have hedge : ∀ g ∈ clusterHeads Q,
      slotHom (glueGraph e s P') x y (innerSlot e (Sum.inr g)) =
        ((clusterItemFactor lam (fun i => τ (e (Sum.inl i)))
          (Sum.inr (false, (insertionVertex g, insertionVertex ((Q g).getD g))))).hom G
          (fun i => x (e (Sum.inl i))) fun b => b.elim0).comp (clusterProjection l e) :=
            fun g hg => by
    obtain ⟨g', hg', -⟩ := exists_join_of_mem_clusterHeads hg
    rw [← hom_slotPointFactor, innerSlot, slotPointFactor_edge (glueGraph_internal e s hg'),
      vertex_clusterInsertion, vertex_clusterInsertion, hg', Option.getD_some]
    exact hpair G.eta _ _
  rw [innerFactorSlots_eq, clusterItems, List.map_append, List.map_append,
    List.set_append_right _ _ (by simp), markedList]
  simp only [List.map_map, List.map_set, List.length_map, List.length_finRange,
    add_tsub_cancel_left]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun i _ => ?_)
    (congrArg₂ (fun L b => List.set L k.1 b) ?_ ?_)
  · exact Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun _ => rfl))
  · show _ = List.map _ ((clusterHeads Q).map fun g => (insertionVertex g,
      insertionVertex ((Q g).getD g)))
    rw [List.map_map]
    exact List.map_congr_left hedge
  · rw [vertex_clusterInsertion, vertex_clusterInsertion]
    refine (hpair lam _ _).trans ?_
    have hes : (clusterEdges Q).get (edgeIndex e k) =
        (insertionVertex ((clusterHeads Q).get k),
          insertionVertex ((Q ((clusterHeads Q).get k)).getD ((clusterHeads Q).get k))) :=
      List.getElem_map _
    simp only [hes]
    rfl

/-- The degrees before the mark in the cluster. -/
theorem sum_slotDegree_take_innerFactorSlots (x : P.M) (k : Fin (clusterHeads Q).length) :
    (((innerFactorSlots e Q).take (j + 2 + k)).map (slotDegree (innerTarget e Q))).sum =
      degreeSum (coeffList V (fun i => τ (e (Sum.inl i))) x) + k.1 * n := by
  rw [innerFactorSlots_eq, List.take_append, List.take_of_length_le (by simp),
    List.map_append, List.sum_append, List.map_map, ← List.map_take, List.map_map,
    degreeSum_coeffList]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [List.length_map, List.length_finRange, add_tsub_cancel_left]
  refine (congrArg List.sum (List.map_congr_left (g := fun _ => n) fun g _ => rfl)).trans ?_
  simp

variable {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}

/-- **The product of a glued graph with a mark inside at a collapse**: the sign of the outer graph
times that of the cluster times a fixed combination of the limit products with the mark. -/
theorem tendsto_markedProduct_glue (hG : IsStokesGaugeData P G) (hq : q + 1 = n)
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) (hw : ∀ g, w (s g) = g.1.field)
    (hP' : IsOuterGraph w P') (hx : Injective x') (hy : Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i)) (hμ : IsClusterEdgeLimit lam (x' 0) μ)
    (hα : IsClusterEdgeLimit G.eta (x' 0) α) (k : Fin (clusterHeads Q).length)
    {i : Fin (graphSlots V G τ l (glueGraph e s P')).length}
    (hi : (graphSlots V G τ l (glueGraph e s P')).get i =
      Sum.inr (clusterInsertion e ((clusterHeads Q).get k)))
    {ε : ℝ} {u : ConfigurationVector n j 1} (hu : u ∈ interiorDomain ε) {D : ℕ}
    (v : Fin D → ConfigurationVector n (o + 1) (boundaryCount G l)) {d : ℕ}
    {coef : (Fin d → Fin (n + 1)) → ℝ}
    (hc : IsFaceCoefficient j (outerForms w P' x' y) v d coef) :
    Tendsto (fun t => signValue (graphSign (glueGraph e s P')) *
      (-1) ^ slotDegreeSum (glueGraph e s P')
        ((graphSlots V G τ l (glueGraph e s P')).take i) *
      wedgeValue (valueList G (markedFactors lam (glueGraph e s P') i)
          (interiorClusterPoints e x' ε t u) y)
        (interiorClusterDeriv e (x' 0) ε t u ∘
          Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) (𝓝[>] 0)
      (𝓝 (signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l)) *
          clusterSign e s) * (-1) ^ outerDegreeSum w P' *
        ((-1) ^ (degreeSum (coeffList V (fun i => τ (e (Sum.inl i))) (x' 0)) + k.1 * n) *
          ∑ a, coef a * markedValue μ α (coeffList V (fun i => τ (e (Sum.inl i))) (x' 0))
            (markedList (clusterEdges Q) (edgeIndex e k))
            (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) ε u))) := by
  classical
  let τ'' : Fin (j + 2) → V.Monomial := fun i => τ (e (Sum.inl i))
  set L := markedList (clusterEdges Q) (edgeIndex e k)
  obtain ⟨g', hg', -⟩ := exists_join_of_mem_clusterHeads ((clusterHeads Q).get_mem k)
  have hglue : (glueGraph e s P') (clusterInsertion e ((clusterHeads Q).get k)) =
      Sum.inl (clusterInsertion e g') := glueGraph_internal e s hg'
  let X := ConfigurationVector n (o + 1) (boundaryCount G l) × ConfigurationVector n j 1
  let Dt : ℝ → X →L[ℝ] ConfigurationVector n K (boundaryCount G l) :=
    fun t => interiorClusterDeriv e (x' 0) ε t u
  let z : ℝ → Fin K → P.M := fun t => interiorClusterPoints e x' ε t u
  have hin : ∀ t v, z t (e (Sum.inl v)) = interiorPoints (x' 0) ε t (0, u) v := fun t v => by
    simp [z, interiorClusterPoints]
  have hout : ∀ t i, z t (e (Sum.inr i)) = x' i.succ := fun t i => by
    simp [z, interiorClusterPoints, Fin.tail]
  have hDin : ∀ t v, (bulkProjection n (e (Sum.inl v))).comp (Dt t) =
      ((bulkProjection n v).comp (interiorPointsDeriv (m := 0) (x' 0) ε t u)).comp
        (collapseProjection n j o _) := fun t v => by
    refine ContinuousLinearMap.ext fun a => ?_
    simp [Dt, interiorClusterDeriv, interiorPointsDeriv, collapseProjection]
    rfl
  have hDout : ∀ t, (outerProjection l e).comp (Dt t) =
      (tailProjection (l := l)).comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1)) :=
    fun t => ContinuousLinearMap.ext fun a => by
      refine Prod.ext (funext fun i => ?_) rfl
      simp [Dt, interiorClusterDeriv, outerProjection, tailProjection]
  have hDclu : ∀ t, (clusterProjection l e).comp (Dt t) =
      (interiorPointsDeriv (x' 0) ε t u).comp (collapseProjection n j o _) := fun t =>
    ContinuousLinearMap.ext fun a => Prod.ext
      (funext fun v => DFunLike.congr_fun (hDin t v) a) rfl
  let f : ℝ → OuterSlot V G r (fun i => τ (e (Sum.inr i))) l ⊕
      (Fin (j + 2) ⊕ Bool × (Fin (j + 2) × Fin (j + 2))) → HomForm X := fun t => Sum.elim
    (fun a => ⟨outerDegree P' a, outerFormAt P' (fun i => z t (e (Sum.inr i))) y
      ((outerProjection l e).comp (Dt t)) (fun a => (slotInsertion e s a).point (z t) y)
      (fun a => ((slotInsertion e s a).pointDeriv y).comp (Dt t)) a⟩)
    fun a => (((clusterItemFactor lam τ'' a).hom G (interiorPoints (x' 0) ε t (0, u))
      fun b => b.elim0).comp (interiorPointsDeriv (x' 0) ε t u)).comp (collapseProjection n j o _)
  let H : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l ⊕
      (Fin (j + 2) ⊕ Bool × (Fin (j + 2) × Fin (j + 2))) → HomForm X := Sum.elim
    (fun a => ⟨outerDegree P' a, (outerFormAt P' (Fin.tail x') y (tailProjection (l := l))
      (outerPoint x' y) (outerPointDeriv y) a).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ _ _)⟩)
    fun a => (clusterItemForm μ α τ'' (x' 0) ε u a).comp (collapseProjection n j o _)
  set items := (outerFactorSlots w P').map Sum.inl ++ (clusterItems L).map Sum.inr
  have hlim : ∀ a ∈ items, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => f t a) (H a) := by
    intro a ha
    rcases a with a | a
    · refine tendstoFactor_mk (tendsto_outerFormAt e s hG.incl_eq hG.smooth_eta
        (fun a => hG.isSmoothForm_residualFieldForm a) hP' hx hy hint (z := z) hout hDout
        (fun v => ?_) a)
      simp only [hin, hDin]
      exact (tendstoWithDeriv_interiorPoints (hint 0) ε u v).comp (collapseProjection n j o _)
    · have ha' : a ∈ clusterItems L := by simpa [items] using ha
      obtain ⟨d', a', a₀, hta, hH, hev⟩ := tendstoFactor_clusterItem (G := G) (τ'' := τ'') hμ hα
        (hint 0) hu a fun e' he' => by
          subst he'
          exact clusterEdges_loopless hQ _ (mem_markedList (by simpa [clusterItems] using ha'))
      exact ⟨d', fun t => (a' t).compContinuousLinearMap (collapseProjection n j o _),
        a₀.compContinuousLinearMap (collapseProjection n j o _),
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (collapseProjection n j o _)).continuous.tendsto _).comp hta,
        show (clusterItemForm μ α τ'' (x' 0) ε u a).comp _ = _ by rw [hH]; rfl,
        hev.mono fun t ht => (congrArg (HomForm.comp · _) ht).trans rfl⟩
  have h := (tendsto_wedgeValue_map items hlim
      (Fin.append (fun i => (v i, (0 : ConfigurationVector n j 1))) fun i =>
        ((0 : ConfigurationVector n (o + 1) (boundaryCount G l)), interiorFrame n j i))).const_mul
    (signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l)) *
      clusterSign e s) * (-1) ^ (outerDegreeSum w P' +
        (degreeSum (coeffList V τ'' (x' 0)) + k.1 * n)))
  refine Tendsto.congr ?_ (h.trans_eq ?_)
  · intro t
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.1
      (show (innerFactorSlots e Q)[j + 2 + k.1]? = some (Sum.inr ((clusterHeads Q).get k)) by
        rw [innerFactorSlots_eq, List.getElem?_append_right (by simp)]
        simp)
    have hval : valueList G (markedFactors lam (glueGraph e s P') i) (z t) y =
        ((graphSlots V G τ l (glueGraph e s P')).map (slotHom (glueGraph e s P') (z t) y)).set i
          ((PointFactor.pair (clusterInsertion e (l := l) ((clusterHeads Q).get k)).vertex
            (clusterInsertion e (l := l) g').vertex q lam).hom G (z t) y) := by
      rw [valueList, markedFactors_eq hi hglue, List.map_set, map_value_graphPointFactors]
      rfl
    refine Eq.symm ?_
    rw [hval, graphSign_mul_wedgeValue_glueGraph_set e s hQ hw hP' hG.deg_le (k := ⟨_, hk⟩)
      (hi.trans (congrArg (innerSlot e) hget).symm) (z t) y _
      (hq.trans (congrArg (slotDegree (innerTarget e Q)) hget).symm) _,
      sum_slotDegree_take_innerFactorSlots e (x' 0) k,
      show g' = (Q ((clusterHeads Q).get k)).getD ((clusterHeads Q).get k) by rw [hg']; rfl,
      map_innerFactorSlots_set e s (z t) y k, ← wedgeValue_map_comp]
    refine congrArg (_ * wedgeValue · _) ?_
    simp only [items, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun a _ => ?_)
      (List.map_congr_left fun a _ => ?_)
    · exact slotFactor_outerSlot e s P' _ y (Dt t) a
    · show ((PointFactor.hom G _ _ _).comp (clusterProjection l e)).comp (Dt t) = _
      rw [funext (hin t)]
      refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun z => ?_))
      exact congrArg _ (funext fun i => DFunLike.congr_fun (hDclu t) (z i))
  · congr 1
    have h2 := hc ((clusterItems L).map (clusterItemForm μ α τ'' (x' 0) ε u))
    simp only [map_clusterItemForm] at h2
    simp only [markedValue]
    rw [← h2, ← map_clusterItemForm, pow_add]
    simp only [items, List.map_append, List.map_map, outerForms]
    simp only [mul_assoc]
    rfl

open Classical in
/-- **The faces with the marks inside**: a combination, with coefficients of the outer graph
alone, of the sums over the places of the mark in the cluster. -/
theorem sum_markedClusterFace_glue (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) {S : InteriorStratum K}
    (hin : ∀ v, e (Sum.inl v) ∈ S.1) (hout : ∀ v, e (Sum.inr v) ∉ S.1)
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) (hw : ∀ g, w (s g) = g.1.field)
    (hP' : IsOuterGraph w P') (hx : Injective x') (hy : Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i)) (hμ : IsClusterEdgeLimit lam (x' 0) μ)
    (hα : IsClusterEdgeLimit G.eta (x' 0) α)
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) {C : ℝ}
    (hC : ∀ L, interiorClusterFace e P.orientation L x' y v = C *
      ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' 1 t u) y)
            (interiorClusterDeriv e (x' 0) 1 t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) -
        ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' (-1) t u) y)
            (interiorClusterDeriv e (x' 0) (-1) t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))))
    {d : ℕ} {coef : (Fin d → Fin (n + 1)) → ℝ}
    (hc : IsFaceCoefficient j (outerForms w P' x' y) v d coef) :
    ∑ i ∈ (edgeSlotSet (glueGraph e s P')).filter
        (fun i => (Sum.inr S : Stratum K (boundaryCount G l)) ∈ markStrata (glueGraph e s P') i),
      signValue (graphSign (glueGraph e s P')) *
        (-1) ^ slotDegreeSum (glueGraph e s P')
          ((graphSlots V G τ l (glueGraph e s P')).take i) *
        interiorClusterFace e P.orientation
          (valueList G (markedFactors lam (glueGraph e s P') i)) x' y v =
      ∑ a, C * (signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
          (-1) ^ outerDegreeSum w P') * coef a * (signValue (clusterSign e s) *
        markedTotal μ α (coeffList V (fun i => τ (e (Sum.inl i))) (x' 0)) (clusterEdges Q)
          (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b))) := by
  set Γ := glueGraph e s P'
  set A := coeffList V (fun i => τ (e (Sum.inl i))) (x' 0)
  set σo := signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
    (-1) ^ outerDegreeSum w P'
  set σc := signValue (clusterSign e s)
  let bs : (Fin d → Fin (n + 1)) → Fin d → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun a b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)
  let F' : Fin (clusterHeads Q).length → ℝ := fun k =>
    ∑ a, C * σo * coef a * (σc * ((-1) ^ (degreeSum A + k.1 * n) *
      markedFace μ α A (markedList (clusterEdges Q) (edgeIndex e k)) (bs a)))
  refine Eq.trans (sum_markStrata_glueGraph e s hin hout hQ hw hP' _ F' fun k i hi => ?_) ?_
  · have hsq : signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
        (signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i)) =
        (1 : ℝ) := by
      rw [mul_mul_mul_comm, signValue_mul_self, one_mul, ← pow_add,
        Even.neg_one_pow ⟨_, rfl⟩]
    set σ := signValue (graphSign Γ) * (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i)
    set L := markedList (clusterEdges Q) (edgeIndex e k)
    have hL : ∀ e' ∈ L, e'.2.1 ≠ e'.2.2 := fun e' he' =>
      clusterEdges_loopless hQ _ (mem_markedList he')
    have hpart : ∀ ε : ℝ, σ * (∫ u in interiorDomain (n := n) (j := j) ε,
        limUnder (𝓝[>] 0) fun t =>
          wedgeValue (valueList G (markedFactors lam Γ i) (interiorClusterPoints e x' ε t u) y)
            (interiorClusterDeriv e (x' 0) ε t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) =
        σo * σc * (-1) ^ (degreeSum A + k.1 * n) *
          ∑ a, coef a * ∫ u in interiorDomain ε, markedValue μ α A L (bs a) ε u := by
      intro ε
      simp only [Finset.mul_sum, ← integral_const_mul]
      rw [← integral_finsetSum _ fun a _ =>
        ((integrableOn_markedValue hG.incl_eq hG.smooth_eta hlam hμ hα (hint 0) hL ε a).const_mul
          (coef a)).const_mul _]
      refine setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => ?_
      have h := (tendsto_markedProduct_glue e s hG hq hQ hw hP' hx hy hint hμ hα k hi hu v
        hc).const_mul σ
      rw [(h.congr fun t => by rw [← mul_assoc, hsq, one_mul]).limUnder_eq, ← mul_assoc, hsq,
        one_mul, signValue_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [A, σo, σc, L]
        ring
    show σ * _ = F' k
    rw [hC, mul_left_comm, mul_sub, hpart, hpart, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [markedFace]
    ring
  · simp only [F']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [markedTotal, Finset.mul_sum, Finset.mul_sum]
    exact (finCongr (List.length_map _).symm).sum_comp fun k : Fin (clusterEdges Q).length =>
      C * σo * coef a * (σc * ((-1) ^ (degreeSum A + k.1 * n) *
        markedFace μ α A (markedList (clusterEdges Q) k) (bs a)))

end QuantisationTheory.BVBFV
