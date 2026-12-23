/-
The values of lists of edges when the propagator changes by a localised form.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.StatementNotions.BVBFV.LocalisedLimit
import Canon.Lemmas.StatementNotions.BVBFV.SmoothEdges

/-!
# Localised changes of the form of the edges

If a one-form of the base point times another form is added to the form of each edge, then one edge
at a time takes the other form, as two one-forms of the base point multiply to zero.  So the value
of a list of edges changes by the sum over the places of one mark, with the one-form in front.

## Main results

* `StatementNotions.BVBFV.wedgeValue_map_add_one`: the algebra.
* `StatementNotions.BVBFV.edgesValue_add_baseTimesEdge`: **the change of the values.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A factor moves to the front with the sign of the degrees that it passes. -/
theorem wedgeValue_move_front (a : HomForm V) (post : List (HomForm V)) :
    ∀ (pre : List (HomForm V)) {N : ℕ} (w : Fin N → V),
      wedgeValue (pre ++ a :: post) w =
        (-1) ^ (degreeSum pre * a.1) * wedgeValue (a :: (pre ++ post)) w
  | [], _, _ => by simp [degreeSum]
  | b :: pre, N, w => by
    refine (wedgeValue_cons_congr b (c := (-1) ^ (degreeSum pre * a.1)) ?_
      (fun M y => wedgeValue_move_front a post pre y) w).trans ?_
    · simp only [degreeSum_append, degreeSum]
      omega
    · rw [wedgeValue_swap, ← mul_assoc, ← pow_add]
      simp only [degreeSum, List.cons_append]
      rw [add_comm, ← add_mul]

/-- The square of a one-form is zero. -/
theorem wedgeValue_one_one_eq_zero (a : V [⋀^Fin 1]→L[ℝ] ℝ) (l : List (HomForm V)) {N : ℕ}
    (w : Fin N → V) : wedgeValue (⟨1, a⟩ :: ⟨1, a⟩ :: l) w = 0 := by
  have h := wedgeValue_swap ⟨1, a⟩ ⟨1, a⟩ l w
  simp only [mul_one, pow_one] at h
  linarith

/-- **A one-form times other forms added to the factors**: one factor at a time takes the other
form, and the one-form comes in front. -/
theorem wedgeValue_map_add_one {J : Type*} {q : ℕ} (a : V [⋀^Fin 1]→L[ℝ] ℝ)
    (F : J → V [⋀^Fin (q + 1)]→L[ℝ] ℝ) (H : J → V [⋀^Fin q]→L[ℝ] ℝ) {I : Bool × J → HomForm V}
    (hF : ∀ e, I (false, e) = ⟨q + 1, F e⟩) (hH : ∀ e, I (true, e) = ⟨q, H e⟩) {N : ℕ}
    {w : Fin N → V} :
    ∀ (es : List J) (pre : List (HomForm V)),
      wedgeValue (pre ++ es.map fun e =>
          ⟨q + 1, F e + wedgeForm (q + 1) [⟨1, a⟩, ⟨q, H e⟩]⟩) w =
        wedgeValue (pre ++ es.map fun e => ⟨q + 1, F e⟩) w +
          ∑ k : Fin es.length, (-1) ^ (degreeSum pre + k.1 * (q + 1)) *
            wedgeValue (⟨1, a⟩ :: (pre ++ (markedList es k).map I)) w
  | [], pre => by simp
  | e :: es, pre => by
    have h1 := wedgeValue_map_add_one a F H hF hH (w := w) es (pre ++ [⟨q + 1, F e⟩])
    have h2 := wedgeValue_map_add_one a F H hF hH (w := w) es (⟨1, a⟩ :: pre ++ [⟨q, H e⟩])
    simp only [List.append_assoc, List.cons_append, List.nil_append, degreeSum_append,
      wedgeValue_one_one_eq_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1 h2
    rw [List.map_cons, wedgeValue_add, h1, ← wedgeValue_merge pre _ ⟨1, a⟩ ⟨q, H e⟩
      (Nat.add_comm 1 q), wedgeValue_move_front ⟨1, a⟩, h2]
    refine Eq.trans ?_ (congrArg (_ + ·) (Fin.sum_univ_succ _).symm)
    have hmark : (markedList (e :: es) 0).map I = ⟨q, H e⟩ :: es.map fun e => ⟨q + 1, F e⟩ := by
      simp [markedList, hF, hH]
    have hsucc : ∀ k : Fin es.length, (markedList (e :: es) k.succ).map I =
        ⟨q + 1, F e⟩ :: (markedList es k).map I := fun k => by
      simp [markedList, hF]
    have hdeg : ∀ k : Fin es.length, degreeSum pre + degreeSum [(⟨q + 1, F e⟩ : HomForm V)] +
        k.1 * (q + 1) = degreeSum pre + k.succ.1 * (q + 1) := fun k => by
      simp only [degreeSum, Fin.val_succ]
      ring
    simp only [hsucc, hdeg]
    erw [hmark]
    rw [List.map_cons, add_right_comm, add_assoc]
    simp only [Fin.val_zero, zero_mul, add_zero, mul_one]

end Algebra

variable {n q j d : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {θ : P.PairForm q} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- The limit product of edges with a mark is integrable over the relative positions. -/
theorem integrableOn_markedValue_of_limit (hη : IsSmoothOnTwoPoints P η)
    (hθ : IsSmoothOnTwoPoints P θ) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hα : IsClusterEdgeLimit η x α) (hμ : IsClusterEdgeLimit θ x μ)
    {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))} (hL : ∀ e ∈ L, e.2.1 ≠ e.2.2)
    (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1))))) (ε : ℝ)
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (markedValue μ α A L v ε) (interiorDomain ε) := by
  obtain ⟨d', a, ha⟩ := exists_baseCoefficient j A v
  have hsum : markedValue μ α A L v ε = fun u => ∑ i, a i * markedValue μ α [] L
      (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε u :=
    funext fun u => ha _
  rw [hsum]
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
  let G : GaugeData n P.M P.N :=
    { incl := P.incl, aPart := ∅, Res := Empty, deg := nofun, chi := nofun, chiDual := nofun,
      eta := η }
  let f : Bool × (Fin (j + 2) × Fin (j + 2)) → PointFactor n (j + 2) 0 P.M P.N := fun e =>
    bif e.1 then .pair (Sum.inl e.2.1) (Sum.inl e.2.2) q θ else .edge (Sum.inl e.2.1) (Sum.inl e.2.2)
  have hf : ∀ a ∈ L.map f, a.IsRegular := fun a ha => by
    obtain ⟨⟨_ | _, e⟩, he, rfl⟩ := List.mem_map.1 ha
    · exact fun h => hL _ he (Sum.inl.inj h)
    · exact ⟨fun h => hL _ he (Sum.inl.inj h), hθ⟩
  refine (integrableOn_clusterProduct (G := G) rfl hη hf hx ε i).congr_fun (fun u hu => ?_)
    (isOpen_interiorSliceDomain ε).measurableSet
  refine Tendsto.limUnder_eq ((tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ)) L
    (f := fun t e => ((f e).hom G (interiorPoints x ε t (0, u)) fun b => b.elim0).comp
      (interiorPointsDeriv x ε t u)) (H := markedItemForm μ α ε u) (fun e he => ?_) _).congr
      fun t => ?_)
  · rcases e with ⟨_ | _, e⟩
    · exact tendstoFactor_mk ((hα j ε u e.1 e.2 (hu.ne (hL _ he))).congr fun t =>
        ContinuousAlternatingMap.ext fun _ => rfl)
    · exact tendstoFactor_mk ((hμ j ε u e.1 e.2 (hu.ne (hL _ he))).congr fun t =>
        ContinuousAlternatingMap.ext fun _ => rfl)
  · rw [clusterProduct, List.map_map, List.map_map]
    rfl

/-- **A one-form of the base point times another form added to the form of the edges** changes the
value of a list of edges by the sum over the places of one mark. -/
theorem edgesValue_add_baseTimesEdge {m j d : ℕ} {P : PolarisedManifold (m + 1)}
    {η : P.PairForm (m + 1)} {θ : P.PairForm m} (hη : IsSmoothOnTwoPoints P η)
    (hθ : IsSmoothOnTwoPoints P θ) {x : P.M} (hx : (𝓡∂ (m + 1 + 1)).IsInteriorPoint x)
    {α : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    {μ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 + 1))) [⋀^Fin m]→L[ℝ] ℝ}
    (hα : IsClusterEdgeLimit η x α) (hμ : IsClusterEdgeLimit θ x μ)
    (a : EuclideanSpace ℝ (Fin (m + 1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Fin d → EuclideanSpace ℝ (Fin (m + 1 + 1))) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hes : ∀ e ∈ es, e.1 ≠ e.2) :
    edgesValue (α + baseTimesEdge a μ) v es =
      edgesValue α v es - markedTotal μ α [⟨1, a⟩] es v := by
  have hval : ∀ (ε : ℝ) (u : ConfigurationVector (m + 1) j 1),
      interiorFaceValue (α + baseTimesEdge a μ) ε es v u = interiorFaceValue α ε es v u +
        ∑ k : Fin es.length, (-1) ^ (k.1 * (m + 1)) *
          markedValue μ α [⟨1, a⟩] (markedList es k) v ε u := fun ε u => by
    have h := wedgeValue_map_add_one (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _
      (ConfigurationVector (m + 1) j 1))) (edgeTerm α ε u) (edgeTerm μ ε u)
      (I := markedItemForm μ α ε u) (fun _ => rfl) (fun _ => rfl)
      (w := Fin.append (fun i => ((v i, 0) : InteriorSpace (m + 1) j))
        fun i => (0, interiorFrame (m + 1) j i)) es []
    simp only [List.nil_append, degreeSum, zero_add] at h
    refine Eq.trans ?_ h
    refine congrArg (fun L => wedgeValue L _) (List.map_congr_left fun e _ => ?_)
    rw [← edgeTerm_baseTimesEdge]
    rfl
  have hint : ∀ ε : ℝ, ∫ u in interiorDomain ε, interiorFaceValue (α + baseTimesEdge a μ) ε es v u =
      (∫ u in interiorDomain ε, interiorFaceValue α ε es v u) +
        ∑ k : Fin es.length, (-1) ^ (k.1 * (m + 1)) *
          ∫ u in interiorDomain ε, markedValue μ α [⟨1, a⟩] (markedList es k) v ε u := fun ε => by
    have hk : ∀ k : Fin es.length, IntegrableOn
        (markedValue μ α [⟨1, a⟩] (markedList es k) v ε) (interiorDomain ε) := fun k =>
      integrableOn_markedValue_of_limit hη hθ hx hα hμ (fun e he => hes _ (mem_markedList he))
        [⟨1, a⟩] ε v
    simp only [hval]
    rw [integral_add (integrableOn_interiorFaceValue_of_limit hη hx hα hes ε v)
        (integrable_finsetSum _ fun k _ => (hk k).const_mul _),
      integral_finsetSum _ fun k _ => (hk k).const_mul _]
    simp only [integral_const_mul]
  have htotal : markedTotal μ α [⟨1, a⟩] es v = -∑ k : Fin es.length, (-1) ^ (k.1 * (m + 1)) *
      markedFace μ α [⟨1, a⟩] (markedList es k) v := by
    rw [markedTotal, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [degreeSum, add_zero, pow_add, pow_one]
    ring
  rw [htotal]
  simp only [edgesValue, hint, markedFace, mul_sub, Finset.sum_sub_distrib]
  ring

end StatementNotions.BVBFV
