/-
The weights of the graphs with two vertices and four leaves.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Graphs
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.PointPair

/-!
# The weights of the graphs with two vertices and four leaves

The weight of such a graph is additive in the propagator, as there is one edge.  For the pull-back
of a form `θ` along the first point it is a sign times the product of two integrals over the
manifold, one for each vertex.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.withEta`: the Feynman rules with another propagator.
* `QuantisationTheory.BVBFV.TwoVertexThree.graphSign`: the sign of a graph.
* `QuantisationTheory.BVBFV.TwoVertexThree.vertexForms`: the forms at a vertex.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.graphWeight_withEta_add`: **additivity.**
* `QuantisationTheory.BVBFV.TwoVertexThree.graphWeight_firstPoint`: **the factorised weight.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

/-! ### Signs -/

/-- The exponent of the sign of moving parameters, from degrees and positions. -/
def signatureParity {N : ℕ} (pd : Fin N → ℤ) : List (ℕ × Option (Fin N)) → ℤ
  | [] => 0
  | s :: ss => (s.1 : ℤ) * (ss.map fun g => g.2.elim 0 pd).sum + signatureParity pd ss

/-- The sign of bringing parameters to the left, from degrees and positions. -/
def signatureSign {N : ℕ} (pd : Fin N → ℤ) (ss : List (ℕ × Option (Fin N))) (dim : ℕ) : ℤˣ :=
  (signatureParity pd ss + (dim : ℤ) * (ss.map fun g => g.2.elim 0 pd).sum).negOnePow *
    sortingSign (ss.filterMap fun s => s.2.map fun a => (pd a, a.1))

/-- The parameter sign is the sign of the degrees and positions. -/
theorem parameterSign_eq_signatureSign {n k m : ℕ} {W : GradedSpace} {l : List W.Point}
    (fs : List (Factor n k m l.length)) (dim : ℕ) :
    parameterSign fs dim =
      signatureSign (fun a => W.degree (l.get a).1) (fs.map fun f => (f.1.1, f.2)) dim := by
  have hpd : ∀ o : Option (Fin l.length),
      o.elim 0 (fun a => W.degree (l.get a).1) = parameterDegree l o := fun o => by
    rcases o with _ | a <;> rfl
  have hpar : parameterParity fs =
      signatureParity (fun a => W.degree (l.get a).1) (fs.map fun f => (f.1.1, f.2)) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp only [parameterParity, List.map_cons, signatureParity, ih, List.map_map,
        Function.comp_def, hpd]
  rw [parameterSign, signatureSign, hpar]
  simp only [List.map_map, Function.comp_def, hpd, List.filterMap_map]
  rfl

/-- The rank of a place. -/
def slotRank (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (h : Slot) : ℕ :=
  2 + match graphCode i place h, slotField (τ h.1) h.2 with
    | Sum.inl g, Sum.inr _ => 2 * (3 * g.1.1 + g.2.1) + 1
    | _, _ => 2 * (3 * h.1.1 + h.2.1)

/-- Degree and position of the factor at a place, the degrees of the leaves given. -/
def slotSignature (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (q : Fin 4 → ℕ)
    (h : Slot) : Option (ℕ × Option (Fin 4)) :=
  match graphCode i place h, slotField (τ h.1) h.2 with
  | Sum.inl _, Sum.inl _ => some (2, none)
  | Sum.inl _, Sum.inr _ => none
  | Sum.inr a, _ => some (q a, some a)

/-- The sign of a graph, from the degrees `p`, `pa`, `pb` of the basis elements. -/
def graphSign (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (p pa pb : ℕ) : ℤˣ :=
  sortingSign ((List.finRange 2).flatMap fun v => ((0 : ℤ), v.1) ::
      (List.finRange 3).map fun s => ((1 : ℤ), slotRank τ i place (v, s))) *
    signatureSign ![(p : ℤ) - 2, 1 - (p : ℤ), 1 - (pa : ℤ), (pb : ℤ) - 2]
      ([(0, none), (0, none)] ++
        allSlots.filterMap (slotSignature τ i place ![2 + 1 - p, p, pa, 2 + 1 - pb])) 6

variable {P : PolarisedManifold 2} (G : GaugeData 2 P.M P.N)

/-- The Feynman rules with another propagator. -/
abbrev withEta (e : P.PairForm 2) : GaugeData 2 P.M P.N :=
  { G with eta := e }

/-- The pull-back of a two-form along the first point. -/
def firstPoint (θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ) : P.PairForm 2 :=
  fun p => (show EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin 2]→L[ℝ] ℝ from
    θ p.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)

/-- The representative `χ_r`. -/
abbrev leafA (r : G.Res) : SomeForm P :=
  ⟨G.deg r, G.chi r⟩

/-- The representative `χ^r`. -/
abbrev leafB (r : G.Res) : SomeForm P :=
  ⟨2 + 1 - G.deg r, G.chiDual r⟩

/-- The forms of the four leaves. -/
def leafForms (r ra rb : G.Res) : Fin 4 → SomeForm P :=
  ![leafB G r, leafA G r, leafA G ra, leafB G rb]

/-- The form at a place when the edge carries `θ` at its first point. -/
def slotForm (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (f : Fin 4 → SomeForm P)
    (θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ) (h : Slot) :
    Option (SomeForm P) :=
  match graphCode i place h, slotField (τ h.1) h.2 with
  | Sum.inl _, Sum.inl _ => some ⟨2, θ⟩
  | Sum.inl _, Sum.inr _ => none
  | Sum.inr a, _ => some (f a)

/-- The forms at a vertex. -/
def vertexForms (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (f : Fin 4 → SomeForm P)
    (θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2) :
    List (SomeForm P) :=
  [(v, 0), (v, 1), (v, 2)].filterMap (slotForm τ i place f θ)

/-- The projection to the tangent vector at a vertex. -/
abbrev vertexProj (v : Fin 2) :
    ConfigurationVector 2 2 0 →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The factor at a place of a graph. -/
def slotFactor (τ : Fin 2 → Bool) (i : Fin 2) (place : Fin 4 → Fin 2) (f : Fin 4 → SomeForm P)
    (x : Fin 2 → P.M) (h : Slot) : Option (Factor 2 2 0 4) :=
  match graphCode i place h, slotField (τ h.1) h.2 with
  | Sum.inl g, Sum.inl _ => some
      (⟨2, (show (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)))
          [⋀^Fin 2]→L[ℝ] ℝ from G.eta (x h.1, x g.1)).compContinuousLinearMap
        ((vertexProj h.1).prod (vertexProj g.1))⟩, none)
  | Sum.inl _, Sum.inr _ => none
  | Sum.inr a, _ => some
      (HomForm.comp (V := EuclideanSpace ℝ (Fin (2 + 1))) ⟨(f a).1, (f a).2 (x h.1)⟩
        (vertexProj h.1), some a)

variable {G} {τ : Fin 2 → Bool} {i : Fin 2} {r ra rb : G.Res} {place : Fin 4 → Fin 2}

/-- The factor at an insertion. -/
theorem factor_graphOf (x : Fin 2 → P.M)
    (y : Fin (boundaryCount G (testList G i r ra rb)) → P.N) (h : Slot) :
    HalfEdge.factor (graphOf G τ r ra rb i place) x y (ofSlot h) =
      slotFactor G τ i place (leafForms G r ra rb) x h := by
  have hP : graphOf G τ r ra rb i place (ofSlot h) =
      (graphCode i place h).map ofSlot id := rfl
  have hf : (ofSlot h : Insertion G τ i r ra rb).field = slotField (τ h.1) h.2 := rfl
  unfold HalfEdge.factor slotFactor
  rw [hP, hf]
  rcases graphCode i place h with g | a <;> rcases slotField (τ h.1) h.2 with j | j
  · rfl
  · rfl
  all_goals
    refine congrArg some (Prod.ext ?_ rfl)
    refine sigma_comp_congr (?_ : residualForm (l := testList G i r ra rb) a (x h.1) = _) rfl
    fin_cases a
    all_goals exact congrArg (Sigma.mk _) (one_smul ℝ _)

/-- The factors of a graph. -/
theorem graphFactors_graphOf (x : Fin 2 → P.M)
    (y : Fin (boundaryCount G (testList G i r ra rb)) → P.N) :
    graphFactors (interaction P.M) G τ (testList G i r ra rb) (graphOf G τ r ra rb i place) x y =
      ((List.finRange 2).map fun v => (((⟨0, (show EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin 0]→L[ℝ] ℝ
          from constantForm (n := 2) 1 (x v)).compContinuousLinearMap (vertexProj v)⟩, none) :
          Factor 2 2 0 4))) ++
        allSlots.filterMap (slotFactor G τ i place (leafForms G r ra rb) x) := by
  refine congrArg₂ (· ++ ·) (List.append_nil _) ?_
  show (allSlots.map ofSlot).filterMap _ = _
  rw [List.filterMap_map]
  exact List.filterMap_congr fun h _ => factor_graphOf x y h

/-- The rank of an insertion. -/
theorem rank_graphOf (h : Slot) :
    HalfEdge.rank (graphOf G τ r ra rb i place) (ofSlot h) = slotRank τ i place h := by
  have hpos : ∀ g : Slot, (ofSlot g : Insertion G τ i r ra rb).position = 3 * g.1.1 + g.2.1 := by
    rintro ⟨v, s⟩
    fin_cases v <;> rfl
  have hP : graphOf G τ r ra rb i place (ofSlot h) =
      (graphCode i place h).map ofSlot id := rfl
  have hf : (ofSlot h : Insertion G τ i r ra rb).field = slotField (τ h.1) h.2 := rfl
  unfold HalfEdge.rank slotRank
  rw [hP, hf]
  rcases graphCode i place h with g | a <;> rcases slotField (τ h.1) h.2 with j | j <;>
    simp only [Sum.map_inl, Sum.map_inr, hpos] <;> rfl

/-- The order of the action at the two vertices. -/
theorem actionOrder_graphOf :
    actionOrder (interaction P.M) G τ (testList G i r ra rb)
        (HalfEdge.rank (graphOf G τ r ra rb i place)) =
      (List.finRange 2).flatMap fun v => ((0 : ℤ), v.1) ::
        (List.finRange 3).map fun s => ((1 : ℤ), slotRank τ i place (v, s)) := by
  refine (List.append_nil _).trans (congrArg (List.flatMap · _) (funext fun v => ?_))
  refine congrArg (_ :: ·) ?_
  show ((List.finRange 3).map fun s => (ofSlot (v, s) : Insertion G τ i r ra rb)).map _ = _
  rw [List.map_map]
  exact List.map_congr_left fun s _ => Prod.ext (fieldDegree_eq_one _) (rank_graphOf (v, s))

/-- **The integrand of a graph.** -/
theorem graphIntegrand_graphOf (x : Fin 2 → P.M)
    (y : Fin (boundaryCount G (testList G i r ra rb)) → P.N)
    (w : Fin (2 * (2 + 1) + boundaryCount G (testList G i r ra rb) * 2) →
      ConfigurationVector 2 2 (boundaryCount G (testList G i r ra rb))) :
    graphIntegrand (interaction P.M) G τ (testList G i r ra rb) (graphOf G τ r ra rb i place)
        x y w =
      (((graphSign τ i place (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) : ℤ) : ℂ) *
        (wedgeValue ((allSlots.filterMap
          (slotFactor G τ i place (leafForms G r ra rb) x)).map Prod.fst)
            (show Fin (2 * (2 + 1) + 0 * 2) → ConfigurationVector 2 2 0 from w) : ℂ) := by
  have hsign : parameterSign (graphFactors (interaction P.M) G τ (testList G i r ra rb)
        (graphOf G τ r ra rb i place) x y)
      (2 * (2 + 1) + boundaryCount G (testList G i r ra rb) * 2) =
      signatureSign ![(G.deg r : ℤ) - 2, 1 - (G.deg r : ℤ), 1 - (G.deg ra : ℤ), (G.deg rb : ℤ) - 2]
        ([(0, none), (0, none)] ++ allSlots.filterMap
          (slotSignature τ i place ![2 + 1 - G.deg r, G.deg r, G.deg ra, 2 + 1 - G.deg rb])) 6 := by
    rw [parameterSign_eq_signatureSign, graphFactors_graphOf]
    refine congr (congrArg₂ signatureSign (funext fun a => ?_) ?_) rfl
    · revert a
      show ∀ a : Fin 4, _
      intro a
      fin_cases a <;> rfl
    · show List.map (fun f : Factor 2 2 0 4 => (f.1.1, f.2)) _ = _
      rw [List.map_append, List.map_filterMap]
      refine congrArg₂ (· ++ ·) rfl (List.filterMap_congr fun h _ => ?_)
      unfold slotFactor slotSignature
      rcases graphCode i place h with g | a <;> rcases slotField (τ h.1) h.2 with j | j
      · rfl
      · rfl
      all_goals
        refine congrArg some (Prod.ext ?_ rfl)
        fin_cases a <;> rfl
  rw [graphIntegrand, hsign, actionOrder_graphOf, graphFactors_graphOf, graphSign]
  refine congrArg (_ * ·) (congrArg Complex.ofReal ?_)
  show wedgeValue ((⟨0, _⟩ : HomForm (ConfigurationVector 2 2 0)) ::
    (⟨0, _⟩ : HomForm (ConfigurationVector 2 2 0)) :: _) _ = _
  exact (wedgeValue_cons_scalar _ _ _).trans ((one_mul _).trans
    ((wedgeValue_cons_scalar _ _ _).trans (one_mul _)))

/-- The weights of these graphs without their integrals. -/
def pairConstant : ℂ :=
  Complex.I ^ 2 * ((-1) ^ (2 + 1) * Complex.I)

theorem pairConstant_ne_zero : pairConstant ≠ 0 := by
  simp [pairConstant, Complex.I_ne_zero]

/-- The weight of a graph. -/
theorem graphWeight_graphOf (hv : IsValid τ i place) :
    graphWeight (interaction P.M) G P.orientation P.boundaryOrientation τ (testList G i r ra rb)
        (graphOf G τ r ra rb i place) =
      hbarMonomial (pairConstant * configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand (interaction P.M) G τ (testList G i r ra rb)
          (graphOf G τ r ra rb i place))) (-1) := by
  have : IsEmpty (Fin (boundaryCount G (testList G i r ra rb))) := inferInstanceAs (IsEmpty (Fin 0))
  rw [graphWeight, edgeCount_graphOf hv, pairConstant, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty, mul_one, pow_one]
  rfl

/-- Smooth forms make the integral of a graph converge. -/
theorem isConfigurationIntegrable_graphOf (hincl : G.incl = P.incl)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chiDual r))
    (heta : IsSmoothOnTwoPoints P G.eta) (hv : IsValid τ i place) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand (interaction P.M) G τ (testList G i r ra rb)
        (graphOf G τ r ra rb i place)) := by
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq hchi hdual
    (graphOf G τ r ra rb i place) (isGraph_graphOf hv)
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular hincl heta L hL ς

/-- **The weight is additive in the propagator.** -/
theorem graphWeight_withEta_add (hincl : G.incl = P.incl)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chiDual r))
    {e e' : P.PairForm 2} (he : IsSmoothOnTwoPoints P e) (he' : IsSmoothOnTwoPoints P e')
    (hv : IsValid τ i place) :
    graphWeight (interaction P.M) (withEta G (e + e')) P.orientation P.boundaryOrientation τ
        (testList (withEta G (e + e')) i r ra rb) (graphOf (withEta G (e + e')) τ r ra rb i place) =
      graphWeight (interaction P.M) (withEta G e) P.orientation P.boundaryOrientation τ
          (testList (withEta G e) i r ra rb) (graphOf (withEta G e) τ r ra rb i place) +
        graphWeight (interaction P.M) (withEta G e') P.orientation P.boundaryOrientation τ
          (testList (withEta G e') i r ra rb) (graphOf (withEta G e') τ r ra rb i place) := by
  rw [graphWeight_graphOf hv, graphWeight_graphOf hv, graphWeight_graphOf hv, hbarMonomial,
    hbarMonomial, hbarMonomial, ← add_mul, ← map_add, ← mul_add]
  refine congrArg (fun z => LaurentPolynomial.C (pairConstant * z) * _) ?_
  refine (congrArg _ ?_).trans (configurationIntegral_add
    (isConfigurationIntegrable_graphOf (G := withEta G e) hincl hchi hdual he hv)
    (isConfigurationIntegrable_graphOf (G := withEta G e') hincl hchi hdual he' hv))
  funext x y w
  refine (graphIntegrand_graphOf x y w).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (graphIntegrand_graphOf (G := withEta G e) x y w).symm
    (graphIntegrand_graphOf (G := withEta G e') x y w).symm))
  refine Eq.trans (congrArg (_ * ·) (Eq.trans (congrArg Complex.ofReal ?_)
    (Complex.ofReal_add _ _))) (mul_add _ _ _)
  obtain ⟨h₀, hh₀⟩ := exists_tail_of_isValid τ i place hv
  have hnd : allSlots.Nodup := by decide +kernel
  have hmem : h₀ ∈ allSlots := (by decide +kernel : ∀ h : Slot, h ∈ allSlots) h₀
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.1 hmem
  rw [hl] at hnd ⊢
  obtain ⟨g, j, hg, hj⟩ : ∃ g j, graphCode i place h₀ = Sum.inl g ∧
      slotField (τ h₀.1) h₀.2 = Sum.inl j := by
    obtain ⟨h1, h2⟩ := (hh₀ h₀).2 rfl
    obtain ⟨g, hg⟩ := Sum.isLeft_iff.1 h1
    obtain ⟨j, hj⟩ := Sum.isLeft_iff.1 h2
    exact ⟨g, j, hg, hj⟩
  have hother : ∀ (e₁ e₂ : P.PairForm 2), ∀ h, h ≠ h₀ →
      slotFactor (withEta G e₁) τ i place (leafForms (withEta G e₁) r ra rb) x h =
        slotFactor (withEta G e₂) τ i place (leafForms (withEta G e₂) r ra rb) x h :=
    fun e₁ e₂ h hne => by
    unfold slotFactor
    rcases e1 : graphCode i place h with g' | a
    · rcases e2 : slotField (τ h.1) h.2 with j' | j'
      · exact absurd ((hh₀ h).1 ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩) hne
      · rfl
    · rfl
  have hl₁ : ∀ h ∈ l₁, h ≠ h₀ := fun h hh e0 =>
    (List.nodup_append.1 hnd).2.2 h hh h₀ List.mem_cons_self e0
  have hl₂ : ∀ h ∈ l₂, h ≠ h₀ := fun h hh e0 =>
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (e0 ▸ hh)
  simp only [List.filterMap_append, List.map_append]
  rw [List.filterMap_congr (fun h hh => hother (e + e') e h (hl₁ h hh)),
    List.filterMap_congr (fun h hh => hother e' e h (hl₁ h hh))]
  have hhead : ∀ e₁ : P.PairForm 2,
      ((h₀ :: l₂).filterMap
        (slotFactor (withEta G e₁) τ i place (leafForms (withEta G e₁) r ra rb) x)).map Prod.fst =
      (⟨2, (show (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)))
          [⋀^Fin 2]→L[ℝ] ℝ from e₁ (x h₀.1, x g.1)).compContinuousLinearMap
            ((vertexProj h₀.1).prod (vertexProj g.1))⟩ : HomForm (ConfigurationVector 2 2 0)) ::
        (l₂.filterMap
          (slotFactor (withEta G e) τ i place (leafForms (withEta G e) r ra rb) x)).map
            Prod.fst := fun e₁ => by
    have h1 : slotFactor (withEta G e₁) τ i place (leafForms (withEta G e₁) r ra rb) x h₀ =
        some ((⟨2, (show (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)))
          [⋀^Fin 2]→L[ℝ] ℝ from e₁ (x h₀.1, x g.1)).compContinuousLinearMap
            ((vertexProj h₀.1).prod (vertexProj g.1))⟩, none) : Factor 2 2 0 4) := by
      unfold slotFactor
      rw [hg, hj]
    rw [List.filterMap_cons_some h1, List.map_cons,
      List.filterMap_congr (fun h hh => hother e₁ e h (hl₂ h hh))]
  rw [hhead, hhead, hhead]
  refine Eq.trans ?_ (wedgeValue_add _ _ _ _ _)
  exact congrArg (fun z => wedgeValue (_ ++ (⟨2, z⟩ : HomForm _) :: _) _)
    (ContinuousAlternatingMap.ext fun u => rfl)

/-- **With `θ` at the first point of the edge the weight is a product over the two vertices.** -/
theorem graphWeight_firstPoint (hincl : G.incl = P.incl)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chiDual r))
    {θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡∂ (2 + 1)) θ) (heta : G.eta = firstPoint θ)
    (hsm : IsSmoothOnTwoPoints P G.eta) (hv : IsValid τ i place) :
    graphWeight (interaction P.M) G P.orientation P.boundaryOrientation τ (testList G i r ra rb)
        (graphOf G τ r ra rb i place) =
      hbarMonomial (pairConstant * (pairSign 2 : ℂ) *
        (((((graphSign τ i place (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) : ℤ) : ℝ) *
          (productIntegral (vertexForms τ i place (leafForms G r ra rb) θ 0) *
            productIntegral (vertexForms τ i place (leafForms G r ra rb) θ 1)) : ℝ) : ℂ)) (-1) := by
  rw [graphWeight_graphOf hv]
  refine congrArg (hbarMonomial · _) ?_
  rw [mul_assoc]
  refine congrArg (pairConstant * ·) ?_
  have hsmooth : ∀ v, ∀ f ∈ vertexForms τ i place (leafForms G r ra rb) θ v,
      Manifold.IsSmoothForm (𝓡∂ (2 + 1)) f.2 := fun v f hf => by
    obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hf
    unfold slotForm at hh
    rcases hc : graphCode i place h with g | a <;> rcases hj : slotField (τ h.1) h.2 with j | j <;>
      rw [hc, hj] at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh
    · exact hθ
    all_goals fin_cases a <;> first | exact hdual _ | exact hchi _
  refine (configurationIntegral_pointPair hincl hsm (hsmooth 0) (hsmooth 1)
    (((graphSign τ i place (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) : ℤ) : ℂ) fun x y w => ?_).trans ?_
  · refine (graphIntegrand_graphOf x y w).trans ?_
    refine congrArg (fun L => _ * (wedgeValue L w : ℂ)) ?_
    rw [List.map_filterMap]
    unfold vertexForms formsOnPair
    rw [List.map_filterMap, List.map_filterMap]
    show ([(0, 0), (0, 1), (0, 2)] ++ [(1, 0), (1, 1), (1, 2)] : List Slot).filterMap _ = _
    rw [List.filterMap_append]
    refine congrArg₂ (· ++ ·) (List.filterMap_congr fun h hh => ?_)
      (List.filterMap_congr fun h hh => ?_)
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      unfold slotFactor slotForm
      rcases hh with rfl | rfl | rfl
    all_goals
      split
      · refine congrArg some (congrArg (Sigma.mk 2) ?_)
        rw [heta]
        exact ContinuousAlternatingMap.ext fun u => rfl
      all_goals rfl
  · push_cast
    ring

end QuantisationTheory.BVBFV.TwoVertexThree

end
