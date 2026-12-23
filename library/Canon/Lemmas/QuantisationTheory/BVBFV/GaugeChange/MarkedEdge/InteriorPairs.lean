/-
Two collapsing points with a mark on one of their edges.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces

/-!
# Two points with a marked edge

With at most one edge the limit product vanishes by its degree.  With two edges the sums over the
marks cancel: edges in opposite directions when points and edges exchange their roles, edges in
the same direction by the master equation and unimodularity for even `n`, if there are any.

## Main results

* `QuantisationTheory.BVBFV.markedValue_eq_zero_of_lt`: too few degrees on the relative positions.
* `QuantisationTheory.BVBFV.markedClusterTotal_two_eq_zero`: **two points give nothing.**
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n j q d : ℕ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- **With fewer degrees on the relative positions than their dimension the product vanishes.** -/
theorem markedValue_eq_zero_of_lt {A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1))))}
    {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))} {ε : ℝ} {u : ConfigurationVector n j 1}
    (h : degreeSum (L.map (markedItemForm μ α ε u)) < j * (n + 1) + 1 * n)
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : markedValue μ α A L v ε u = 0 := by
  rw [markedValue]
  by_cases hA : d < degreeSum A
  · exact wedgeValue_append_frame_eq_zero A _ hA _ _
  exact wedgeValue_of_degreeSum_ne (by rw [degreeSum_append, degreeSum_map_comp]; omega) _

/-- One edge, which carries the mark, gives nothing. -/
theorem markedTotal_singleton_eq_zero (hq : q + 1 = n)
    (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1))))) (e : Fin (0 + 2) × Fin (0 + 2))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) : markedTotal μ α A [e] v = 0 := by
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  obtain rfl : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp k.2)
  have hz : ∀ ε u, markedValue μ α A (markedList [e] ⟨0, by simp⟩) v ε u = 0 := fun ε u =>
    markedValue_eq_zero_of_lt (by
      show q + 0 < 0 * (n + 1) + 1 * n
      omega) v
  simp only [markedFace, hz, integral_zero, sub_zero]

/-- The sum over the marks is graded symmetric in two coefficients. -/
theorem markedTotal_pair_comm (es : List (Fin (j + 2) × Fin (j + 2)))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (a b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :
    markedTotal μ α [b, a] es v = (-1) ^ (a.1 * b.1) * markedTotal μ α [a, b] es v := by
  have hv : ∀ (L : List (Bool × (Fin (j + 2) × Fin (j + 2)))) ε u, markedValue μ α [b, a] L v ε u =
      (-1) ^ (a.1 * b.1) * markedValue μ α [a, b] L v ε u := fun L ε u => by
    rw [Nat.mul_comm]
    exact wedgeValue_swap (b.comp _) (a.comp _) _ _
  rw [markedTotal, markedTotal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [markedFace, hv, integral_const_mul, degreeSum]
  rw [show b.1 + (a.1 + 0) = a.1 + (b.1 + 0) by omega]
  ring

variable {r : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q} {p : P.M}

section Parallel

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- Parallel pairs with the signs of the coefficients sum to zero in front of any product. -/
theorem pairSum_signed_parallel_eq_zero (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (w : List (ι ⊕ ι)) (x : P.M) {N : ℕ} (B : List (HomForm (InteriorSpace n 0)))
    (z : Fin N → InteriorSpace n 0) :
    pairSum V G w.get x (fun a b => (-1) ^ degreeSum [a, b] * wedgeValue
      ([a, b].map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++ B) z)
      (fun {_} π => HasPattern ![0, 1, 0, 1] π) = 0 := by
  let c : (Σ τ : Fin (0 + 2) → V.Monomial, PairSlot V G τ ≃ Fin (4 + w.length)) → ℝ := fun y =>
    if IsPairNumbering w.get y.2 ∧ HasPattern ![0, 1, 0, 1] y.2 then
      signValue (pairNumberingSign y.2) *
        (-1) ^ degreeSum [V.coeffAt (y.1 0) x, V.coeffAt (y.1 1) x] else 0
  have key := sum_wedgeValue_append_eq_zero (Finset.univ.sigma fun _ => Finset.univ) c
    (fun y => [V.coeffAt (y.1 0) x, V.coeffAt (y.1 1) x].map
      (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1)))) (fun d' v' => ?_) B z
  · rw [Finset.sum_sigma] at key
    refine Eq.trans ?_ key
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
    simp only [c, ite_mul, zero_mul, mul_assoc]
  · refine Eq.trans ?_ ((congrArg (((-1 : ℝ) ^ d') * ·) (pairSum_parallel_eq_zero (G := G) hcme hV
      w x (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1) ∘ v'))).trans (mul_zero _))
    rw [Finset.sum_sigma, pairSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [c, ite_mul, zero_mul, mul_ite, mul_zero, wedgeValue_map_comp]
    refine if_congr Iff.rfl ?_ rfl
    by_cases hd : degreeSum [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] = d'
    · rw [hd]
      ring
    · rw [wedgeValue_of_degreeSum_ne hd]
      ring

open Classical in
/-- Two parallel edges with a mark, in both orders, sum to zero. -/
theorem pairSum_markedTotal_parallel_eq_zero (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam)
    (hμ : IsClusterEdgeLimit lam p μ) (hα : IsClusterEdgeLimit G.eta p α)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (w : List (ι ⊕ ι)) (a : Fin d → Fin (n + 1)) (d₀ : Fin (0 + 2)) :
    pairSum V G w.get p (fun A B => markedTotal μ α [A, B] (patternEdges (d₀, d₀))
        fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b))
      (fun {_} π => HasPattern (facePattern (d₀, d₀)) π) = 0 := by
  set es := patternEdges (d₀, d₀)
  set v : Fin d → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)
  have hloop : ∀ k : Fin es.length, ∀ e ∈ markedList es k, e.2.1 ≠ e.2.2 := fun k e he => by
    have hne : ∀ c : Fin (0 + 2), c ≠ c.rev := by decide
    have h := mem_markedList he
    simp only [es, patternEdges, List.mem_cons, List.not_mem_nil, or_false, or_self] at h
    rw [h]
    exact hne d₀
  have hpoint : ∀ (k : Fin es.length) ε u, pairSum V G w.get p
      (fun A B => (-1) ^ degreeSum [A, B] * markedValue μ α [A, B] (markedList es k) v ε u)
      (fun {_} π => HasPattern (facePattern (d₀, d₀)) π) = 0 := by
    intro k ε u
    set B := (markedList es k).map (markedItemForm μ α ε u)
    have h0 := pairSum_signed_parallel_eq_zero (G := G) hcme hV w p B
      (Fin.append (fun i => ((v i, 0) : InteriorSpace n 0)) fun i => (0, interiorFrame n 0 i))
    obtain rfl | rfl : d₀ = 0 ∨ d₀ = 1 := by fin_cases d₀ <;> simp
    · refine Eq.trans ?_ h0
      simp only [show facePattern (0, 0) = ![0, 1, 0, 1] from funext (by decide), markedValue, B]
    · refine (pairSum_relabel w.get p (fun A B' => ?_)
        (C := fun {_} π => HasPattern ![0, 1, 0, 1] π)
        fun (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + w.length)) _ => by
          rw [hasPattern_relabel, show (fun k => (facePattern (1, 1) (![2, 3, 0, 1] k)).rev) =
            ![0, 1, 0, 1] from funext (by decide)]).trans (neg_eq_zero.2 h0)
      simp only [markedValue, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        degreeSum]
      rw [Nat.mul_comm A.1, wedgeValue_swap (B'.comp _) (A.comp _),
        show B'.1 + (A.1 + 0) = A.1 + (B'.1 + 0) by omega]
      simp only [HomForm.comp]
      ring
  let F : ∀ τ : Fin (0 + 2) → V.Monomial, (PairSlot V G τ ≃ Fin (4 + w.length)) →
      Fin es.length → ℝ → ConfigurationVector n 0 1 → ℝ := fun τ π k ε u =>
    if IsPairNumbering w.get π ∧ HasPattern (facePattern (d₀, d₀)) π then
      signValue (pairNumberingSign π) * ((-1) ^ degreeSum (coeffList V τ p) *
        markedValue μ α (coeffList V τ p) (markedList es k) v ε u)
    else 0
  have hint : ∀ τ π k ε, ε ≠ 0 → Integrable fun u => F τ π k ε u := by
    intro τ π k ε hε
    simp only [F]
    split_ifs
    · refine ((integrableOn_univ.1 ?_).const_mul _).const_mul _
      rw [← interiorDomain_two_eq_univ hε]
      exact integrableOn_markedValue hincl heta hlam hμ hα hp (hloop k) ε a
    · exact integrable_const_iff.2 (Or.inl rfl)
  have hswap : ∀ k, ∀ ε : ℝ, ε ≠ 0 → (∑ τ, ∑ π, ∫ u, F τ π k ε u) = 0 := by
    intro k ε hε
    have h1 : ∀ τ, Integrable fun u => ∑ π, F τ π k ε u := fun τ =>
      integrable_finsetSum Finset.univ fun π _ => hint τ π k ε hε
    calc (∑ τ, ∑ π, ∫ u, F τ π k ε u) = ∑ τ, ∫ u, ∑ π, F τ π k ε u :=
          Finset.sum_congr rfl fun τ _ =>
            (integral_finsetSum Finset.univ fun π _ => hint τ π k ε hε).symm
      _ = ∫ u, ∑ τ, ∑ π, F τ π k ε u := (integral_finsetSum Finset.univ fun τ _ => h1 τ).symm
      _ = ∫ _u : ConfigurationVector n 0 1, (0 : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun u => hpoint k ε u)
      _ = 0 := integral_zero _ _
  rw [pairSum]
  refine Eq.trans ?_ (Finset.sum_eq_zero (s := Finset.univ) fun (k : Fin es.length) _ =>
    mul_eq_zero_of_right ((-1 : ℝ) ^ (k.1 * n))
      (sub_eq_zero.2 ((hswap k 1 one_ne_zero).trans
        (hswap k (-1) (neg_ne_zero.2 one_ne_zero)).symm)))
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [F]
  by_cases h : IsPairNumbering w.get π ∧ HasPattern (facePattern (d₀, d₀)) π
  · simp only [if_pos h, integral_const_mul, ← mul_sub]
    rw [markedTotal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [markedFace, interiorDomain_two_eq_univ one_ne_zero,
      interiorDomain_two_eq_univ (neg_ne_zero.2 (one_ne_zero (α := ℝ))), setIntegral_univ, pow_add]
    show _ * ((_ * _) * ((∫ u, markedValue μ α (coeffList V τ p) _ v 1 u) -
      ∫ u, markedValue μ α (coeffList V τ p) _ v (-1) u)) = _
    rw [show degreeSum (coeffList V τ p) = degreeSum [V.coeffAt (τ 0) p, V.coeffAt (τ 1) p]
      from rfl]
    ring
  · simp only [if_neg h, integral_zero, sub_zero, mul_zero, Finset.sum_const_zero]

end Parallel

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The clusters of two points give nothing**, given that they have at most two edges and that
parallel edges do not occur or `n` is even and the master equation and unimodularity hold. -/
theorem markedClusterTotal_two_eq_zero (hq : q + 1 = n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam)
    (hμ : IsClusterEdgeLimit lam p μ) (hα : IsClusterEdgeLimit G.eta p α)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (w : Fin r → ι ⊕ ι)
    (hle : ∀ (τ : Fin (0 + 2) → V.Monomial)
      (Q : PairSlot V G τ → Option (PairSlot V G τ)),
      IsJoining V G τ ([] : List (G.variables ι).Point) Q →
        ({h // Q h = none} ≃ Fin r) → (clusterEdges Q).length ≤ 2)
    (hpar : (∀ (τ : Fin (0 + 2) → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
        (π : PairSlot V G τ ≃ Fin (4 + r)) (d₀ : Fin (0 + 2)),
        IsPairNumbering w π → ¬HasPattern (facePattern (d₀, d₀)) π) ∨
      (Even n ∧ V.SatisfiesCME ∧ V.IsUnimodular))
    (a : Fin d → Fin (n + 1)) :
    markedClusterTotal V G μ α 0 w p
      (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0 := by
  -- the word as a list
  obtain ⟨L, hlen, hw⟩ : ∃ (L : List (ι ⊕ ι)) (h : L.length = r), w = L.get ∘ Fin.cast h.symm :=
    ⟨List.ofFn w, List.length_ofFn, funext fun i => by simp⟩
  subst hlen
  obtain rfl : w = L.get := hw
  set v : Fin d → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)
  let Φ : List (Fin (0 + 2) × Fin (0 + 2)) → HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ := fun es A B => markedTotal μ α [A, B] es v
  have hswitch : ∀ (τ : Fin (0 + 2) → V.Monomial) (Q : PairSlot V G τ → Option (PairSlot V G τ))
      (f : ({h // Q h = none} → Fin L.length) → LaurentPolynomial ℂ),
      (∑ s : {h // Q h = none} ≃ Fin L.length, f s) =
        ∑ σ : {h // Q h = none} → Fin L.length, if Bijective σ then f σ else 0 := by
    intro τ Q f
    rw [← Finset.sum_filter]
    exact Finset.sum_bij' (fun s _ => ⇑s)
      (fun σ hσ => Equiv.ofBijective σ (Finset.mem_filter.1 hσ).2)
      (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, s.bijective⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun s _ => Equiv.ext fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have hτ : ∀ τ : Fin (0 + 2) → V.Monomial,
      (∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ s : {h // Q h = none} ≃ Fin L.length,
          if ∀ g, L.get (s g) = g.1.field then
            hbarMonomial
              (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
                (((sortingSign (actionOrder V G τ []
                  (collapsedRank V G τ [] Q fun h =>
                    if hh : Q h = none then (s ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (markedTotal μ α (coeffList V τ p) (clusterEdges Q) v : ℂ))
              (internalEdgeCount V G τ [] Q)
          else 0) =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ 2 *
        ((∑ π : PairSlot V G τ ≃ Fin (4 + L.length),
          if IsFaceNumbering L.get π ∧ IsOrdered π then
            signValue (pairNumberingSign π) * Φ [edgeEnds (π.symm (Fin.castAdd _ 0)),
              edgeEnds (π.symm (Fin.castAdd _ 2))] (V.coeffAt (τ 0) p) (V.coeffAt (τ 1) p)
          else 0 : ℝ) : ℂ)) 2 := by
    intro τ
    rw [← Finset.sum_filter_add_sum_filter_not _ fun Q => internalEdgeCount V G τ [] Q = 2,
      Finset.filter_filter, Finset.filter_filter,
      Finset.sum_eq_zero (s := Finset.univ.filter fun Q => IsJoining V G τ
        ([] : List (G.variables ι).Point) Q ∧ ¬internalEdgeCount V G τ [] Q = 2) fun Q hQ => ?_,
      add_zero]
    · refine Eq.trans (Finset.sum_congr rfl fun Q _ => ?_)
        ((sum_doubleEdge_numberings L.get τ fun Q =>
          markedTotal μ α (coeffList V τ p) (clusterEdges Q) v).trans
          (congrArg (fun z : ℝ => hbarMonomial (_ * (z : ℂ)) 2)
            (Finset.sum_congr rfl fun π _ => ?_)))
      · rw [hswitch τ Q fun σ => if ∀ g, L.get (σ g) = g.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
              (((sortingSign (actionOrder V G τ []
                (collapsedRank V G τ [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (markedTotal μ α (coeffList V τ p) (clusterEdges Q) v : ℂ))
            (internalEdgeCount V G τ [] Q) else 0]
        simp only [← ite_and]
      · split_ifs with h
        · refine congrArg (_ * markedTotal μ α _ · v) ?_
          show List.map _ (List.filter _ _) = _
          rw [heads_numberingJoins h.1 h.2]
          simp only [List.map_cons, List.map_nil, numberingJoins_pair, Option.getD_some, edgeEnds]
          exact congrArg₂ (fun x y => [(_, x), (_, y)]) h.1.2.1 h.1.2.2
        · rfl
    · obtain ⟨hJ, hE⟩ := (Finset.mem_filter.1 hQ).2
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs
      swap
      · rfl
      have hlt : (clusterEdges Q).length < 2 := by
        have hcard : internalEdgeCount V G τ [] Q = (clusterEdges Q).length :=
          (internalEdgeCount_eq_countP hJ).trans (List.length_map _).symm
        have := hle τ Q hJ s
        omega
      have h0 : markedTotal μ α (coeffList V τ p) (clusterEdges Q) v = 0 := by
        revert hlt
        generalize clusterEdges Q = es
        intro hlt
        rcases es with _ | ⟨e, _ | ⟨e', es⟩⟩
        · exact Finset.sum_empty
        · exact markedTotal_singleton_eq_zero hq _ e v
        · simp at hlt
      simp [h0, hbarMonomial_zero]
  have hzero : ∀ z, pairSum V G L.get p (Φ (patternEdges z))
      (fun {_} π => HasPattern (facePattern z) π ∧ IsOrdered π) = 0 := by
    rintro ⟨d₀, e₀⟩
    by_cases hde : d₀ = e₀
    · subst hde
      rcases hpar with hno | ⟨hn, hcme, hU⟩
      · exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun π _ =>
          if_neg fun h => hno τ _ _ π d₀ h.1 h.2.1
      · exact pairSum_ordered_parallel_eq_zero hn L.get p d₀
          (pairSum_markedTotal_parallel_eq_zero hincl heta hlam hμ hα hp hcme hU L a d₀)
    · exact pairSum_ordered_antiparallel_eq_zero L.get p
        (fun A B => markedTotal_pair_comm _ v A B) hde
  rw [markedClusterTotal]
  refine Eq.trans (b := ∑ τ : Fin (0 + 2) → V.Monomial, hbarMonomial (
      ((-1) ^ (n + 1) * Complex.I) ^ 2 *
        ((∑ π : PairSlot V G τ ≃ Fin (4 + L.length),
          if IsFaceNumbering L.get π ∧ IsOrdered π then
            signValue (pairNumberingSign π) * Φ [edgeEnds (π.symm (Fin.castAdd _ 0)),
              edgeEnds (π.symm (Fin.castAdd _ 2))] (V.coeffAt (τ 0) p) (V.coeffAt (τ 1) p)
          else 0 : ℝ) : ℂ)) 2) (Finset.sum_congr rfl fun τ _ => ?_) ?_
  · refine Eq.trans ?_ (hτ τ)
    refine Finset.sum_congr (by congr!) fun Q _ => Finset.sum_congr (by congr!) fun s _ => ?_
    congr!
  rw [← hbarMonomial_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_isFaceNumbering_eq L.get p Φ, Finset.sum_eq_zero fun z _ => hzero z, Complex.ofReal_zero,
    mul_zero, hbarMonomial_zero]

end QuantisationTheory.BVBFV
