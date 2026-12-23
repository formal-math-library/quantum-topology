/-
The Feynman state as the exponential of the connected graphs.
-/
import Canon.Lemmas.Supplements.BVBFV.GraphComponents
import Canon.Lemmas.Supplements.BVBFV.SplitWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StateLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PartSums
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion

/-!
# The exponential formula

The graphs on a list of fields are sorted by the component of the first field: a connected graph on
some of the fields and any graph on the others.  Integrals over configurations multiply, so the
derivative of the sum over all graphs in the direction of a field is that of the sum over connected
graphs times the sum over all graphs.  This is the equation of the exponential.

On a boundary of dimension zero the points of different components cannot coincide, and the
integrals do not multiply; so the dimension is at least two here.

## Main definitions

* `Supplements.partSplit`: the division of a list given by a function of its positions.
* `Supplements.classSum`: the sum over the graphs of a class with given monomials.

## Main results

* `Supplements.feynmanState_cons`: the sum over all graphs by the component of a field.
* `Supplements.feynmanState_eq_mul_exp`: **the exponential formula.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

section Parts

variable {W : GradedSpace}

/-- The positions of a part increase. -/
theorem pairwise_partPositions {m : ℕ} (f : Fin m → Bool) (b : Bool) :
    (partPositions f b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- The division of a list given by a function of its positions. -/
def partSplit (l : List W.Point) (f : Fin l.length → Bool) :
    ListSplit (partList l f true) (partList l f false) l where
  inner := VariableEmbedding.ofPositions l _ (pairwise_partPositions f true)
  outer := VariableEmbedding.ofPositions l _ (pairwise_partPositions f false)
  bijective := by
    have h (b : Bool) : (partList l f b).length = (partPositions f b).length := List.length_map _
    refine (congrArg Bijective (funext fun i => ?_)).mpr (((finCongr (h true)).sumCongr
      (finCongr (h false))).trans ((Equiv.sumComm _ _).trans (partBulk f))).bijective
    rcases i with i | i <;> rfl

/-- The degrees and positions of the variables at given positions. -/
theorem partDegrees_ofPositions (l : List W.Point) (P : List (Fin l.length))
    (hP : P.Pairwise (· < ·)) :
    partDegrees (VariableEmbedding.ofPositions l P hP) =
      P.map fun i => (W.degree (l.get i).1, i.1) :=
  List.ext_getElem (by simp [partDegrees]) fun i h h' => by
    simp [partDegrees, VariableEmbedding.ofPositions]

/-- The sign of this division of the list. -/
theorem splittingSign_partSplit (l : List W.Point) (f : Fin l.length → Bool) :
    splittingSign (partSplit l f) =
      (crossParity (partItems l f false) (partItems l f true)).negOnePow :=
  congrArg Int.negOnePow (congrArg₂ crossParity
    (partDegrees_ofPositions l _ (pairwise_partPositions f false))
    (partDegrees_ofPositions l _ (pairwise_partPositions f true)))

end Parts

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N}

open Classical in
/-- The sum of the weights of the graphs of a class with given monomials. -/
def classSum (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop)
    {K : ℕ} (τ : Fin K → V.Monomial) (l : List (G.variables ι).Point) : LaurentPolynomial ℂ :=
  ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
    if C K τ l Γ then graphWeight V G P.orientation P.boundaryOrientation τ l Γ else 0

open Classical in
/-- **The graphs with a given component**: a connected graph on it and a graph on the rest. -/
theorem sum_graphWeight_outsideComponent (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    {K : ℕ} (τ : Fin K → V.Monomial) (l : List (G.variables ι).Point) (g : Fin K → Bool)
    {f : Fin l.length → Bool} {r : Fin l.length} (hr : f r = false) :
    ∑ Γ ∈ (Finset.univ.filter (IsGraph V G τ l)).filter
        (fun Γ => outsideComponent Γ (Sum.inr r) = Sum.elim g f),
        graphWeight V G P.orientation P.boundaryOrientation τ l Γ =
      ((((crossParity (partItems l f false) (partItems l f true)).negOnePow : ℤˣ) : ℤ) :
          LaurentPolynomial ℂ) *
        (classSum (G := G) IsConnectedPairing (τ ∘ (partPositions g false).get)
            (partList l f false) *
          classSum (G := G) (fun _ _ _ _ => True) (τ ∘ (partPositions g true).get)
            (partList l f true)) := by
  set L := partSplit l f
  set e : Fin (partPositions g true).length ⊕ Fin (partPositions g false).length ≃ Fin K :=
    (Equiv.sumComm _ _).trans (partBulk g)
  have hg {m : ℕ} (h : Fin m → Bool) (b : Bool) (i) : h ((partPositions h b).get i) = b :=
    eq_of_beq (List.mem_filter.1 (List.get_mem (partPositions h b) i)).2
  have hjoin : joinPlaces L e (fun _ => true) (fun _ => false) = Sum.elim g f := by
    refine funext ((forall_place L e).2 ⟨fun z => ?_, fun z => ?_⟩)
    · refine (joinPlaces_inner ..).trans ?_
      rcases z with v | i
      exacts [(hg g true v).symm, (hg f true _).symm]
    · refine (joinPlaces_outer ..).trans ?_
      rcases z with v | i
      exacts [(hg g false v).symm, (hg f false _).symm]
  obtain ⟨r', hr'⟩ : ∃ r', L.outer.position r' = r := by
    obtain ⟨i | i, hi⟩ := L.bijective.2 r
    · exact absurd (hr.symm.trans ((congrArg f hi).symm.trans (hg f true _))) Bool.false_ne_true
    · exact ⟨i, hi⟩
  simp only [classSum, if_true]
  rw [← splittingSign_partSplit, ← Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p _ => splitGraph L e p.1 p.2)
    (fun p hp => ?_) (fun p _ p' _ h => ?_) (fun Γ hΓ => ?_) fun p hp => ?_
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isGraph_splitGraph L e p.1 p.2).2 ⟨hp.1.1, hp.2⟩⟩, ?_⟩
    rw [← hjoin, ← hr']
    exact outsideComponent_splitGraph L e hp.1.2 (Sum.inr r')
  · obtain ⟨h₁, h₂⟩ := splitGraph_injective L e h
    exact Prod.ext h₁ h₂
  · obtain ⟨hg, hmax⟩ := Finset.mem_filter.1 hΓ
    have hgr := (Finset.mem_filter.1 hg).2
    rw [← hjoin, ← hr'] at hmax
    obtain ⟨Q₁, Q₂, rfl, hc⟩ :=
      exists_eq_splitGraph_outsideComponent L e (r := Sum.inr r') hgr hmax
    obtain ⟨h₁, h₂⟩ := (isGraph_splitGraph L e Q₁ Q₂).1 hgr
    exact ⟨(Q₁, Q₂), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, h₁⟩, hc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩⟩, rfl⟩
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Eq.trans ?_ (graphWeight_splitGraph L e hdeg (.inl n.succ_ne_zero) hp.1.1 hp.2
      (hint _ _ _ _ hp.1.1) (hint _ _ _ _ hp.2)).symm
    exact congrArg _ (mul_comm _ _)

/-- The graphs on a list by the component of its first variable. -/
theorem classSum_cons (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    {K : ℕ} (τ : Fin K → V.Monomial) (x : (G.variables ι).Point) (l : List (G.variables ι).Point) :
    classSum (G := G) (fun _ _ _ _ => True) τ (x :: l) =
      ∑ f : Fin l.length → Bool,
        ((((crossParity (partItems l f false) (partItems l f true)).negOnePow : ℤˣ) : ℤ) :
            LaurentPolynomial ℂ) * ∑ g : Fin K → Bool,
          classSum (G := G) IsConnectedPairing (τ ∘ (partPositions g false).get)
              (x :: partList l f false) *
            classSum (G := G) (fun _ _ _ _ => True) (τ ∘ (partPositions g true).get)
              (partList l f true) := by
  classical
  let r : Fin (x :: l).length := (0 : Fin (l.length + 1))
  let key (Γ : HalfEdge V G τ (x :: l) → HalfEdge V G τ (x :: l) ⊕ Fin (x :: l).length) :
      (Fin l.length → Bool) × (Fin K → Bool) :=
    (fun i => outsideComponent Γ (Sum.inr r) (Sum.inr i.succ),
      fun v => outsideComponent Γ (Sum.inr r) (Sum.inl v))
  simp only [Finset.mul_sum (Finset.univ : Finset (Fin K → Bool))]
  rw [← Finset.sum_product', Finset.univ_product_univ, classSum, ← Finset.sum_fiberwise _ key]
  refine Finset.sum_congr rfl fun ⟨f, g⟩ _ => ?_
  let f' : Fin (x :: l).length → Bool := (Fin.cons false f : Fin (l.length + 1) → Bool)
  have hs : crossParity (partItems (x :: l) f' false) (partItems (x :: l) f' true) =
      crossParity (partItems l f false) (partItems l f true) := by
    rw [partItems_cons, partItems_cons, if_pos rfl, if_neg Bool.false_ne_true, List.nil_append,
      crossParity_append_left, crossParity_map_succ, crossParity_eq_zero (by simp), zero_add]
  have h := sum_graphWeight_outsideComponent hdeg hint τ (x :: l) g (f := f') (r := r) rfl
  rw [hs, partList_cons, partList_cons, if_pos rfl, if_neg Bool.false_ne_true, List.nil_append,
    List.singleton_append] at h
  simp only [if_true]
  refine Eq.trans (Finset.sum_congr (Finset.filter_congr fun Γ _ => ?_) fun _ _ => rfl) h
  refine Prod.ext_iff.trans ⟨fun hk => funext fun z => ?_, fun hk => ?_⟩
  · rcases z with v | i
    · exact congrFun hk.2 v
    · refine Fin.cases (outsideComponent_self Γ _) (fun i => ?_) i
      exact congrFun hk.1 i
  · exact ⟨funext fun i => congrFun hk (Sum.inr i.succ), funext fun v => congrFun hk (Sum.inl v)⟩

/-- The sum over a class of graphs by the number of vertices. -/
theorem coeff_graphClassState
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop)
    (l : List (G.variables ι).Point) (k : ℕ) :
    PowerSeries.coeff k (graphClassState V G C l) =
      (k.factorial : ℂ)⁻¹ • ∑ τ : Fin k → V.Monomial, classSum C τ l :=
  PowerSeries.coeff_mk ..

/-- The sum over a class of graphs has degree zero. -/
theorem hasDegree_graphClassState (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop) :
    HasDegree 0 (graphClassState V G C) := fun l hl => PowerSeries.ext fun k => by
  classical
  rw [coeff_graphClassState, map_zero]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  rw [graphWeight_eq_zero_of_listDegree_ne hdeg (Finset.mem_filter.1 hΓ).2 hl, ite_self]

/-- **The sum over all graphs by the component of a field.** -/
theorem feynmanState_cons (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    (x : (G.variables ι).Point) (l : List (G.variables ι).Point) :
    feynmanState V G P.orientation P.boundaryOrientation (x :: l) =
      mul (insertion x (graphClassState V G (IsConnectedPairing (G := G))))
        (feynmanState V G P.orientation P.boundaryOrientation) l := by
  rw [← graphClassState_true, mul, sum_splits_eq_sum_parts l fun S R =>
    insertion x (graphClassState V G (IsConnectedPairing (G := G))) S *
      graphClassState V G (fun _ _ _ _ => True) R]
  ext1 K
  rw [coeff_graphClassState, map_sum, Finset.sum_congr rfl fun τ _ => classSum_cons hdeg hint τ x l,
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, ← mul_smul_comm, inv_factorial_smul_sum_parts K fun K₁ K₂ τ₁ τ₂ =>
    classSum (G := G) IsConnectedPairing τ₁ (x :: partList l f false) *
      classSum (G := G) (fun _ _ _ _ => True) τ₂ (partList l f true), ← zsmul_eq_mul,
    ← zsmul_eq_mul, map_zsmul, PowerSeries.coeff_mul]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [insertion, coeff_graphClassState, coeff_graphClassState, smul_mul_smul_comm,
    Finset.sum_mul_sum]

/-- **The exponential formula**: the sum over all graphs is the sum over those without fields times
the exponential of the connected ones. -/
theorem feynmanState_eq_mul_exp (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    (l : List (G.variables ι).Point) :
    feynmanState V G P.orientation P.boundaryOrientation l =
      feynmanState V G P.orientation P.boundaryOrientation [] *
        exp (graphClassState V G IsConnectedPairing) l := by
  have heven (b : ℤ) : twist b (graphClassState V G (IsConnectedPairing (G := G))) =
      graphClassState V G (IsConnectedPairing (G := G)) := by
    rw [twist_of_hasDegree (hasDegree_graphClassState hdeg _), koszulSign_zero_right, one_smul]
  induction hl : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    subst hl
    rcases l with _ | ⟨x, l⟩
    · rw [exp_nil, mul_one]
    · rw [feynmanState_cons hdeg hint, exp_cons heven]
      refine (mul_congr_right _ l fun m hm => ih m.length (by simp; omega) m rfl).trans ?_
      exact congrFun (mul_smul' _ _ _) l

end Supplements
