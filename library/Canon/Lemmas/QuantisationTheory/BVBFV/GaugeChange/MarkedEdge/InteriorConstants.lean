/-
Collapses of at least three points with constant coefficients and a mark on one edge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorMarks
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.MarkedGraph
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise

/-!
# A marked edge among constant coefficients

For even `n` and coefficients of degree zero the limit product with a mark is a constant times the
product with the mark in front.  A cluster of at least three vertices of at most three fields each,
with an external field, has a vertex with at most two edges, so with symmetric forms the markings
add up to zero.

## Main results

* `QuantisationTheory.BVBFV.two_mul_length_clusterEdges_add_le`: edges and external fields.
* `QuantisationTheory.BVBFV.markedValue_constants`: the constants and the mark in front.
* `QuantisationTheory.BVBFV.markedTotal_eq_zero_of_symmetric`: **the markings add up to zero.**
-/

open Set Filter Function Module MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n j q d : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **Each edge takes two fields, each external field one.** -/
theorem two_mul_length_clusterEdges_add_le {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) {r : ℕ}
    (s : {h // Q h = none} ≃ Fin r) {m : ℕ} (hm : ∀ t, V.arity t ≤ m) :
    2 * (clusterEdges Q).length + r ≤ m * (j + 2) := by
  classical
  have h1 : internalEdgeCount V G τ [] Q = (clusterEdges Q).length :=
    (internalEdgeCount_eq_countP hQ).trans (List.length_map _).symm
  have h2 : Fintype.card {h // Q h = none} +
      (Finset.univ.filter fun h => (Q h).isSome).card =
        Fintype.card (HalfEdge V G τ ([] : List (G.variables ι).Point)) := by
    rw [Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun h => Q h = none)]
    simp [Option.ne_none_iff_isSome]
  have h3 : Fintype.card (HalfEdge V G τ ([] : List (G.variables ι).Point)) ≤ m * (j + 2) := by
    have hb : IsEmpty (Σ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
        Fin (blockAt G ([] : List (G.variables ι).Point) b).2.length) := ⟨fun x => x.1.elim0⟩
    rw [Fintype.card_sum, Fintype.card_eq_zero (α := Σ b : Fin (boundaryCount G
        ([] : List (G.variables ι).Point)), Fin (blockAt G ([] : List (G.variables ι).Point)
          b).2.length), Fintype.card_sigma, add_zero]
    simp only [Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul _ _ m fun v _ => hm _).trans_eq ?_
    simp [mul_comm]
  rw [Fintype.card_congr s, Fintype.card_fin] at h2
  rw [internalEdgeCount] at h1
  omega

variable {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- **The constants and the mark come in front.** -/
theorem markedValue_constants (hn : Even n) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (τ : Fin (j + 2) → V.Monomial) (p : P.M) (es : List (Fin (j + 2) × Fin (j + 2)))
    (k : Fin es.length) (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ)
    (u : ConfigurationVector n j 1) :
    markedValue μ α (coeffList V τ p) (markedList es k) v ε u =
      ((List.finRange (j + 2)).map fun i => c (τ i)).prod *
        markedEdgeValue μ α (es.get k) (es.erase (es.get k)) v ε u := by
  set z := Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
    fun i => (0, interiorFrame n j i) with hz
  have hfront : ∀ (pre post : List (Fin (j + 2) × Fin (j + 2))) (a : HomForm (InteriorSpace n j))
      {N : ℕ} (w : Fin N → InteriorSpace n j),
      wedgeValue (edgeList α ε u pre ++ a :: edgeList α ε u post) w =
        wedgeValue (a :: edgeList α ε u (pre ++ post)) w := by
    intro pre post a
    induction pre with
    | nil => intro N w; rfl
    | cons x pre ih =>
      intro N w
      refine (wedgeValue_cons_congr (c := 1) _ ?_ (fun M y => (ih y).trans (one_mul _).symm)
        w).trans ?_
      · simp only [degreeSum_append, degreeSum, edgeList, List.map_append]
        omega
      rw [one_mul, wedgeValue_swap]
      show (-1) ^ (n * a.1) * _ = _
      rw [(hn.mul_right _).neg_one_pow, one_mul]
      rfl
  have hcoeff : (coeffList V τ p).map
      (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) =
      (List.finRange (j + 2)).map fun i => (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
        (InteriorSpace n j) (Fin 0) (c (τ i))⟩ : HomForm (InteriorSpace n j)) := by
    rw [coeffList, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, hc]
    exact Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun _ => rfl))
  have hlist : (markedList es k).map (markedItemForm μ α ε u) =
      edgeList α ε u (es.take k) ++
        ⟨q, edgeTerm μ ε u (es.get k)⟩ :: edgeList α ε u (es.drop (k + 1)) := by
    rw [markedList, List.set_eq_take_append_cons_drop, if_pos (by simp [k.2])]
    simp only [List.map_append, List.map_cons, ← List.map_take, ← List.map_drop, List.map_map]
    rfl
  rw [markedValue, hcoeff, wedgeValue_constants_append, hlist, hfront]
  refine congrArg (_ * ·) ((wedgeValue_cons_congr (c := 1) _ ?_ (fun M y => ?_) z).trans
    (one_mul _))
  · refine degreeSum_perm ((?_ : List.Perm _ _).map _)
    rw [← List.eraseIdx_eq_take_drop_succ]
    exact ((List.getElem_cons_eraseIdx_perm k.2).trans
      (List.perm_cons_erase (es.get_mem k))).cons_inv
  · rw [one_mul]
    refine wedgeValue_edgeList_perm hn ?_ ε u y
    rw [← List.eraseIdx_eq_take_drop_succ]
    exact ((List.getElem_cons_eraseIdx_perm k.2).trans
      (List.perm_cons_erase (es.get_mem k))).cons_inv

variable {lam : P.PairForm q} {p : P.M}

/-- **The markings of a cluster of constant coefficients add up to zero**, if a point has at most
two edges. -/
theorem markedTotal_eq_zero_of_symmetric (hn : Even n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam)
    (hμ : IsClusterEdgeLimit lam p μ) (hα : IsClusterEdgeLimit G.eta p α)
    {δ' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ} (hμ' : IsSymmetricEdgeForm μ δ')
    {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ} (hα' : IsSymmetricEdgeForm α δ)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (hj : 1 ≤ j) (τ : Fin (j + 2) → V.Monomial) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {w : Fin (j + 2)}
    (hw : (es.filter fun e => e.1 = w ∨ e.2 = w).length ≤ 2) (a : Fin d → Fin (n + 1)) :
    markedTotal μ α (coeffList V τ p) es
      (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)) = 0 := by
  set v : Fin d → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (a b)
  set K := ((List.finRange (j + 2)).map fun i => c (τ i)).prod
  have hdeg : degreeSum (coeffList V τ p) = 0 := by
    rw [degreeSum_coeffList]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact congrArg Sigma.fst (hc (τ i) p)
  set I : Fin (j + 2) × Fin (j + 2) → ℝ := fun e =>
    (∫ u in interiorDomain 1, markedEdgeValue μ α e (es.erase e) v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e (es.erase e) v (-1) u with hI
  have htotal : markedTotal μ α (coeffList V τ p) es v = K * (es.map I).sum := by
    rw [← Fin.sum_univ_fun_getElem es I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdeg, Nat.zero_add, (hn.mul_left _).neg_one_pow, one_mul]
    simp only [markedFace, markedValue_constants hn hc, integral_const_mul, ← mul_sub, hI]
    rfl
  rw [htotal]
  rcases eq_or_ne K 0 with hK | hK
  · rw [hK, zero_mul]
  refine mul_eq_zero_of_right _ (sum_integral_markedEdgeValue_eq_zero hn hμ' hα' hj hloop hw v
    fun e he ε _ => ?_)
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 he
  refine IntegrableOn.congr_fun ((integrableOn_markedValue (τ'' := τ) hincl heta hlam hμ hα hp
    (fun f hf => hloop _ (mem_markedList (k := k) hf)) ε a).const_mul K⁻¹) (fun u _ => ?_)
    (isOpen_interiorSliceDomain ε).measurableSet
  rw [markedValue_constants hn hc, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

end QuantisationTheory.BVBFV
