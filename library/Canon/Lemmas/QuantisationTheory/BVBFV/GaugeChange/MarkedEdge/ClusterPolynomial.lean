/-
The value of the clusters alone along a polynomial family of propagators.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.Faces
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedClusters
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.FaceLinear

/-!
# The clusters alone along a polynomial family

The value of the clusters alone with the mark sees the propagator only through the forms on the
edges, in which the faces are multilinear.  Along a polynomial family of propagators it is a
polynomial in the parameter.

## Main results

* `QuantisationTheory.BVBFV.stratumFace_polynomial`: the face of any factors along such a family.
* `QuantisationTheory.BVBFV.exists_closedClusterSum_polynomial`: **the value of the clusters alone
  is a polynomial.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n}

section Factors

variable {k m D : ℕ} {e : Fin D → P.PairForm n}

/-- A factor with one of the forms of the family in place of the propagator. -/
def edgeTermFactor (e : Fin D → P.PairForm n) :
    PointFactor n k m P.M P.N → Option (Fin D) → PointFactor n k m P.M P.N
  | .edge p p', o => .pair p p' n (o.elim 0 e)
  | f, _ => f

/-- Whether such a choice occurs: a form on an edge, none elsewhere. -/
def edgeTermWeight : PointFactor n k m P.M P.N → Option (Fin D) → ℝ
  | .edge _ _, o => o.elim 0 fun _ => 1
  | _, o => o.elim 1 fun _ => 0

/-- The power of the parameter of a choice. -/
def edgeTermPower (o : Option (Fin D)) : ℕ :=
  o.elim 0 Fin.val

/-- Off the edges only one choice occurs. -/
theorem sum_weight_none {W : Type*} [AddCommGroup W] [Module ℝ W] (t : ℝ) (X : W) :
    ∑ o : Option (Fin D), ((o.elim 1 fun _ => 0 : ℝ) * t ^ edgeTermPower o) • X = X := by
  simp [Fintype.sum_option, edgeTermPower]

/-- A factor along the family is the combination of its choices. -/
theorem straightValue_polynomial (G : GaugeData n P.M P.N) (x₀ : Fin k → P.M) (y₀ : Fin m → P.N)
    (v : ConfigurationVector n k m) (t : ℝ) (f : PointFactor n k m P.M P.N) :
    ∃ g : Option (Fin D) → ConfigurationVector n k m [⋀^Fin f.degree]→L[ℝ] ℝ,
      straightValue P x₀ y₀ { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } v f =
          ∑ o, (edgeTermWeight f o * t ^ edgeTermPower o) • g o ∧
        ∀ o, (⟨f.degree, g o⟩ : HomForm (ConfigurationVector n k m)) =
          ⟨(edgeTermFactor e f o).degree, straightValue P x₀ y₀ G v (edgeTermFactor e f o)⟩ := by
  rcases f with ⟨p, d, f⟩ | ⟨b, d, f⟩ | ⟨p, p'⟩ | ⟨p, p', d, f⟩
  · exact ⟨fun _ => straightValue P x₀ y₀ G v (.point p d f), (sum_weight_none t _).symm,
      fun _ => rfl⟩
  · exact ⟨fun _ => straightValue P x₀ y₀ G v (.boundary b d f), (sum_weight_none t _).symm,
      fun _ => rfl⟩
  · let Φ : P.PairForm n →ₗ[ℝ] ConfigurationVector n k m [⋀^Fin n]→L[ℝ] ℝ :=
      { toFun := fun α => straightValue P x₀ y₀ G v (.pair p p' n α)
        map_add' := fun _ _ => ContinuousAlternatingMap.ext fun _ => rfl
        map_smul' := fun _ _ => ContinuousAlternatingMap.ext fun _ => rfl }
    refine ⟨fun o => Φ (o.elim 0 e), ?_, fun _ => rfl⟩
    refine (show _ = Φ (∑ i : Fin D, t ^ (i : ℕ) • e i) from rfl).trans ?_
    rw [Fintype.sum_option, map_sum]
    simp [edgeTermWeight, edgeTermPower]
    erw [zero_smul, zero_add]
    rfl
  · exact ⟨fun _ => straightValue P x₀ y₀ G v (.pair p p' d f), (sum_weight_none t _).symm,
      fun _ => rfl⟩

/-- A choice of a regular factor is regular. -/
theorem isRegular_edgeTermFactor (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    {f : PointFactor n k m P.M P.N} (hf : f.IsRegular) (o : Option (Fin D)) :
    (edgeTermFactor e f o).IsRegular := by
  rcases f with ⟨p, d, f⟩ | ⟨b, d, f⟩ | ⟨p, p'⟩ | ⟨p, p', d, f⟩
  · exact hf
  · exact hf
  · refine ⟨hf, ?_⟩
    rcases o with - | i
    · simpa using isSmoothOnTwoPoints_sum (P := P) (∅ : Finset (Fin D)) (fun _ => 0) he
    · exact he i
  · exact hf

/-- **The face of a stratum along a polynomial family of propagators** is a polynomial whose
coefficients are faces of factors without propagator. -/
theorem stratumFace_polynomial {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    {L : List (PointFactor n k m P.M P.N)} (hL : ∀ f ∈ L, f.IsRegular) (T : InteriorStratum k)
    (t : ℝ) :
    stratumFace { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } L (Sum.inr T) (fun _ => 1) =
      ∑ c : Fin L.length → Option (Fin D), (t : ℂ) ^ (∑ i, edgeTermPower (c i)) *
        (((∏ i, edgeTermWeight (L.get i) (c i) : ℝ) : ℂ) *
          stratumFace G (List.ofFn fun i => edgeTermFactor e (L.get i) (c i)) (Sum.inr T)
            fun _ => 1) := by
  refine (stratumFace_eq_sum (fun c : Fin L.length → Option (Fin D) =>
      ∏ i, edgeTermWeight (L.get i) (c i) * t ^ edgeTermPower (c i))
      (M := fun c => List.ofFn fun i => edgeTermFactor e (L.get i) (c i))
      (G' := { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }) hincl heta hincl
      (isSmoothOnTwoPoints_sum _ _ he) hL (fun c f hf => ?_) ?_ T).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact isRegular_edgeTermFactor he (hL _ (L.get_mem i)) _
  · intro x₀ y₀ v N w
    choose g hg hval using straightValue_polynomial (e := e) G x₀ y₀ v t
    simp only [hg]
    refine (wedgeValue_map_sum PointFactor.degree _ g L [] w).trans
      (Finset.sum_congr rfl fun c _ => ?_)
    rw [List.nil_append, List.map_ofFn]
    exact congrArg (fun l => _ * wedgeValue l w) (congrArg List.ofFn (funext fun i => hval _ _))
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    push_cast
    ring

end Factors

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {k : ℕ}
  {τ : Fin k → V.Monomial}

section Graph

variable (η : P.PairForm n) (lam : P.PairForm q)
  {Γ : HalfEdge V G τ ([] : List (G.variables ι).Point) →
    HalfEdge V G τ ([] : List (G.variables ι).Point) ⊕
      Fin ([] : List (G.variables ι).Point).length}

/-- The fields of the insertions of a cluster alone do not see the propagator. -/
theorem clusterField_with_eta :
    (HalfEdge.field (G := { G with eta := η }) :
      HalfEdge V G τ ([] : List (G.variables ι).Point) → ι ⊕ ι) = HalfEdge.field := by
  funext h
  rcases h with h | h
  · rfl
  · exact h.1.elim0

/-- Nor do its graphs. -/
theorem isGraph_with_eta :
    IsGraph V { G with eta := η } τ ([] : List (G.variables ι).Point) Γ ↔
      IsGraph V G τ ([] : List (G.variables ι).Point) Γ := by
  have hc : ∀ h h' : HalfEdge V G τ ([] : List (G.variables ι).Point),
      HalfEdge.CanJoin (G := { G with eta := η }) h h' ↔ h.CanJoin h' := by
    rintro (h | h) (h' | h') <;> exact Iff.rfl
  constructor <;> rintro ⟨h1, -, -⟩ <;>
    refine ⟨fun h h' e => ⟨(h1 h h' e).1, ?_⟩, fun _ a => a.elim0, fun a => a.elim0⟩
  · exact (hc h h').1 (h1 h h' e).2
  · exact (hc h h').2 (h1 h h' e).2

/-- Nor their slots. -/
theorem graphSlots_with_eta :
    graphSlots V { G with eta := η } τ ([] : List (G.variables ι).Point) Γ =
      graphSlots V G τ ([] : List (G.variables ι).Point) Γ := by
  refine congrArg₂ (· ++ ·) rfl (congrArg (List.map Sum.inr) ?_)
  refine List.filter_congr fun h _ => ?_
  rcases h with h | h
  · rfl
  · exact h.1.elim0

/-- Nor the degrees at the slots. -/
theorem slotDegree_with_eta :
    slotDegree (G := { G with eta := η }) Γ = slotDegree Γ := by
  funext s
  rcases s with (v | b) | h
  · rfl
  · exact b.elim0
  · show insertionDegree (G := { G with eta := η }) (Γ h) = insertionDegree (Γ h)
    rcases Γ h with g | a
    · rfl
    · exact a.elim0

/-- Nor the factors at the slots. -/
theorem slotPointFactor_with_eta :
    slotPointFactor (G := { G with eta := η }) Γ = slotPointFactor Γ := by
  funext s
  rcases s with (v | b) | h
  · rfl
  · exact b.elim0
  · rcases h with h | h
    · have key : ∀ z : HalfEdge V G τ ([] : List (G.variables ι).Point) ⊕
          Fin ([] : List (G.variables ι).Point).length,
          insertionPointFactor (G := { G with eta := η }) (Sum.inl h) z =
            insertionPointFactor (Sum.inl h) z := by
        rintro ((g | g) | a)
        · rfl
        · exact g.1.elim0
        · exact a.elim0
      exact key _
    · exact h.1.elim0

/-- Nor the sign. -/
theorem graphSign_with_eta :
    graphSign (G := { G with eta := η }) Γ = graphSign Γ := by
  have hrank : HalfEdge.rank (G := { G with eta := η }) Γ = HalfEdge.rank Γ := by
    funext h
    rcases h with h | h
    · rcases hh : Γ (Sum.inl h) with (g | g) | a
      · unfold HalfEdge.rank
        erw [hh]
        rcases hf : V.field (τ h.1) h.2 with i | i <;> simp only [HalfEdge.field, hf] <;> rfl
      · exact g.1.elim0
      · exact a.elim0
    · exact h.1.elim0
  have hdata : slotData (G := { G with eta := η }) Γ = slotData Γ := by
    funext s
    rcases s with (v | b) | h
    · rfl
    · exact b.elim0
    · unfold slotData
      rw [slotDegree_with_eta]
      refine congrArg (Prod.mk _) ?_
      simp only [slotPosition]
      rcases Γ h with g | a
      · rfl
      · exact a.elim0
  have hact : actionOrder V { G with eta := η } τ ([] : List (G.variables ι).Point)
        (HalfEdge.rank (G := { G with eta := η }) Γ) =
      actionOrder V G τ ([] : List (G.variables ι).Point) (HalfEdge.rank Γ) := by
    rw [hrank]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun v _ => congrArg _
      (List.map_congr_left fun h _ => ?_)) rfl
    rcases h with h | h
    · rfl
    · exact h.1.elim0
  exact congrArg₂ (· * ·) (congrArg sortingSign hact)
    (congrArg (dataSign _) (congrArg₂ List.map hdata (graphSlots_with_eta η)))

open Classical in
/-- The marked faces of a graph alone, with the slots and factors of the propagator `G.eta`. -/
theorem sum_markedFaceValue_with_eta (T : InteriorStratum k) :
    ∑ i ∈ edgeSlotSet (G := { G with eta := η }) Γ,
        markedFaceValue (G := { G with eta := η }) lam Γ i (Sum.inr T) =
      ∑ i ∈ edgeSlotSet Γ, (((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
        (-1) ^ slotDegreeSum Γ ((graphSlots V G τ ([] : List (G.variables ι).Point) Γ).take i) *
        stratumFace { G with eta := η } (markedFactors lam Γ i) (Sum.inr T) fun _ => 1 := by
  -- the sum as a function of the list of slots
  let S : List (GraphSlot V G τ ([] : List (G.variables ι).Point)) → ℤˣ →
      (GraphSlot V G τ ([] : List (G.variables ι).Point) → ℕ) →
      (GraphSlot V G τ ([] : List (G.variables ι).Point) → PointFactor n k
        (boundaryCount G ([] : List (G.variables ι).Point)) P.M P.N) → ℂ := fun L s d f =>
    ∑ i ∈ Finset.univ.filter (fun i => ∃ g g', L.get i = Sum.inr g ∧ Γ g = Sum.inl g'),
      ((s : ℤ) : ℂ) * (-1) ^ ((L.take i.1).map d).sum *
        stratumFace { G with eta := η } ((L.map f).set i.1 (markFactor lam (f (L.get i))))
          (Sum.inr T) fun _ => 1
  show S (graphSlots V { G with eta := η } τ ([] : List (G.variables ι).Point) Γ)
      (graphSign (G := { G with eta := η }) Γ) (slotDegree (G := { G with eta := η }) Γ)
      (slotPointFactor (G := { G with eta := η }) Γ) =
    S (graphSlots V G τ ([] : List (G.variables ι).Point) Γ) (graphSign Γ) (slotDegree Γ)
      (slotPointFactor Γ)
  rw [graphSlots_with_eta, graphSign_with_eta, slotDegree_with_eta, slotPointFactor_with_eta]

end Graph

open Classical in
/-- The clusters alone for another propagator, with the graphs, slots and factors of `G`. -/
theorem closedClusterSum_with_eta (V : Interaction n P.M ι) (G : GaugeData n P.M P.N)
    (η : P.PairForm n) (lam : P.PairForm q) (j : ℕ) :
    closedClusterSum V { G with eta := η } lam j = ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
        hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ, (((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
          (-1) ^ slotDegreeSum Γ ((graphSlots V G τ ([] : List (G.variables ι).Point) Γ).take i) *
          stratumFace { G with eta := η } (markedFactors lam Γ i) (Sum.inr (topStratum j))
            fun _ => 1) (graphExponent Γ) := by
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr (Finset.ext fun Γ => ?_) fun Γ _ => ?_
  · exact (@Finset.mem_filter _ _ (_) _ _).trans
      ((and_congr Iff.rfl (isGraph_with_eta (G := G) η)).trans
        (@Finset.mem_filter _ _ (_) _ _).symm)
  · have hc : graphConstant (G := { G with eta := η }) Γ = graphConstant Γ := by
      unfold graphConstant
      rfl
    have hx : graphExponent (G := { G with eta := η }) Γ = graphExponent Γ := by
      unfold graphExponent
      rfl
    rw [hc, hx]
    exact congrArg (fun z : ℂ => hbarMonomial (graphConstant Γ * z) (graphExponent Γ))
      (sum_markedFaceValue_with_eta (G := G) η lam (topStratum j))

open Classical in
/-- **The value of the clusters alone along a polynomial family of propagators is a polynomial**
in the parameter. -/
theorem exists_closedClusterSum_polynomial (hG : IsStokesGaugeData P G) {lam : P.PairForm q}
    (hlam : IsSmoothOnTwoPoints P lam) {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (V : Interaction n P.M ι) (j : ℕ) :
    ∃ (m : ℕ) (c : ℕ → LaurentPolynomial ℂ), ∀ t : ℝ,
      closedClusterSum V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } lam j =
        ∑ i ∈ Finset.range m, (t : ℂ) ^ i • c i := by
  let p : Polynomial (LaurentPolynomial ℂ) := ∑ τ : Fin (j + 2) → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
      ∑ i ∈ edgeSlotSet Γ, ∑ c : Fin (markedFactors lam Γ i).length → Option (Fin D),
        Polynomial.monomial (∑ l, edgeTermPower (c l))
          (hbarMonomial (graphConstant Γ * ((((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
            (-1) ^ slotDegreeSum Γ ((graphSlots V G τ ([] : List (G.variables ι).Point) Γ).take i) *
            (((∏ l, edgeTermWeight ((markedFactors lam Γ i).get l) (c l) : ℝ) : ℂ) *
              stratumFace G (List.ofFn fun l => edgeTermFactor e ((markedFactors lam Γ i).get l)
                (c l)) (Sum.inr (topStratum j)) fun _ => 1))) (graphExponent Γ))
  refine ⟨p.natDegree + 1, p.coeff, fun t => ?_⟩
  have hp : p.eval (LaurentPolynomial.C (t : ℂ)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (t : ℂ) ^ i • p.coeff i := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← map_pow, mul_comm, LaurentPolynomial.smul_eq_C_mul]
  rw [← hp, closedClusterSum_with_eta]
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ hΓ => ?_
  simp only [hbarMonomial, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [stratumFace_polynomial hG.incl_eq hG.smooth_eta he
    (isRegular_markedFactors hG (Finset.mem_filter.1 hΓ).2 hi hlam)]
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_mul, map_pow]
  ring

end QuantisationTheory.BVBFV
