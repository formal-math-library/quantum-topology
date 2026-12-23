/-
The faces of the collapsing graphs and their totals by external fields.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The faces of collapsing graphs

The total of the faces with given external fields is the sum over the graphs that collapse, so it
vanishes once each of these does.  If every integral over a fibre vanishes, as in BF theory for
three and more vertices, every graph gives zero.

* `QuantisationTheory.BVBFV.internalEdgeCount_eq_sum`: a graph has the edges of its matrix.
* `QuantisationTheory.BVBFV.hiddenFaceTotal_succ_eq_zero_of_graphs`: **graph by graph is enough.**
* `QuantisationTheory.BVBFV.FibresVanishBeyondTwo`: the integrals over the fibres vanish.
* `QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral`: vanishing integrals are enough.
* `QuantisationTheory.BVBFV.fibresVanishBeyondTwo_bf`: BF theory has no such faces.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n M ι} {G : GaugeData n M N}

/-- The number of edges from each vertex, where their `A`-ends are, to each other one. -/
abbrev edgeMatrix {k : ℕ} {τ : Fin k → V.Monomial}
    (Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))) (u u' : Fin k) : ℕ :=
  (Finset.univ.filter fun h => collapseVertex V G h = u ∧ h.field.isLeft ∧
    (Q h).map (collapseVertex V G) = some u').card

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] [DecidableEq ι] in
/-- The edges of a collapse are those of its matrix. -/
theorem internalEdgeCount_eq_sum {k : ℕ} {τ : Fin k → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) :
    internalEdgeCount V G τ [] Q = ∑ u, ∑ u', edgeMatrix Q u u' := by
  rw [internalEdgeCount_eq_countP hQ, ← List.toFinset_card_of_nodup (nodup_insertionList.filter _)]
  simp only [edgeMatrix, Finset.card_filter]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm,
    Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h => h ∈ ((insertionList V G τ ([] : List (G.variables ι).Point)).filter
        (isInternalHead Q)).toFinset)]
  refine (add_zero _).symm.trans (congrArg₂ (· + ·) (Finset.sum_congr (by ext; simp) fun h hh => ?_)
    (Finset.sum_eq_zero fun h hh => ?_).symm)
  all_goals
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, mem_insertionList,
      isInternalHead, Bool.and_eq_true, true_and, Finset.mem_univ] at hh
    cases hq : Q h <;> simp_all [ite_and]

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- If the faces of each graph on three or more vertices vanish, so does their total. -/
theorem hiddenFaceTotal_succ_eq_zero_of_graphs (j : ℕ) (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (h : ∀ (E : Fin (j + 3) → Fin (j + 3) → ℕ) (place : Fin w.length → Fin (j + 3)),
      collapsedGraphTotal V G (j + 1) E w place x v = 0) :
    hiddenFaceTotal V G (j + 1) w x v = 0 := by
  let R : Finset (Fin (j + 1 + 2) → Fin (j + 1 + 2) → ℕ) :=
    Finset.univ.biUnion fun τ : Fin (j + 1 + 2) → V.Monomial =>
      (Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point))).image edgeMatrix
  let L : (Fin (j + 1 + 2) → Fin (j + 1 + 2) → ℕ) → ℕ := fun E => ∑ u, ∑ u', E u u'
  have hz : ∑ z ∈ R ×ˢ (Finset.univ : Finset (Fin w.length → Fin (j + 1 + 2))),
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ L z.1 *
        (collapsedGraphTotal V G (j + 1) z.1 w z.2 x v : ℂ)) (L z.1) = 0 :=
    Finset.sum_eq_zero fun z _ => by simp [h z.1 z.2, hbarMonomial]
  refine Eq.trans ?_ hz
  simp only [collapsedGraphTotal, hiddenFaceTotal, Complex.ofReal_sum, Finset.mul_sum,
    hbarMonomial_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q
  swap
  · simp only [hQ, false_and, if_false, Finset.sum_const_zero]
  have hR : edgeMatrix Q ∈ R := Finset.mem_biUnion.2
    ⟨τ, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)⟩
  have hE : ∀ E : Fin (j + 1 + 2) → Fin (j + 1 + 2) → ℕ,
      (∀ u u', edgeMatrix Q u u' = E u u') ↔ edgeMatrix Q = E :=
    fun E => ⟨fun h => funext fun u => funext (h u), fun h u u' => by rw [h]⟩
  rw [if_pos ⟨hQ, Or.inl (Nat.le_add_left 1 j)⟩, Finset.sum_product]
  simp only [edgeMatrix] at hE
  simp only [hQ, true_and, hE]
  rw [Finset.sum_eq_single_of_mem _ hR fun E _ hE' =>
    Finset.sum_eq_zero fun p _ => if_neg fun he => hE' he.symm]
  simp only [if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : Function.Bijective σ ∧ ∀ g, w.get (σ g) = g.1.field
  swap
  · rw [if_neg hσ]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    rw [if_neg fun he => hσ ⟨he.1, he.2.1⟩]
    simp [hbarMonomial]
  rw [if_pos hσ, Finset.sum_eq_single_of_mem
    (fun b => collapseVertex V G ((Equiv.ofBijective σ hσ.1).symm b).1) (Finset.mem_univ _)
    fun p _ hp => by
      rw [if_neg fun he => hp (funext fun b => (congrArg p
        ((Equiv.ofBijective σ hσ.1).apply_symm_apply b).symm).trans (he.2.2 _))]
      simp [hbarMonomial]]
  rw [if_pos ⟨hσ.1, hσ.2, fun g => congrArg (collapseVertex V G ·.1)
      ((Equiv.ofBijective σ hσ.1).symm_apply_apply g)⟩]
  simp only [L, ← internalEdgeCount_eq_sum hQ, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_assoc]

/-- The integral over the fibre of every collapse of three or more vertices vanishes. -/
def FibresVanishBeyondTwo (V : Interaction n M ι) (G : GaugeData n M N) : Prop :=
  ∀ (j : ℕ) (x : M), (𝓡∂ (n + 1)).IsInteriorPoint x → ∀ (τ : Fin (j + 1 + 2) → V.Monomial) Q,
    IsJoining V G τ ([] : List (G.variables ι).Point) Q →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceIntegral V G τ Q x v = 0

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Vanishing integrals over the fibres of three and more vertices leave no graph with a face. -/
theorem hiddenFacesVanishBeyondTwo_of_integral (h : FibresVanishBeyondTwo V G) :
    HiddenFacesVanishBeyondTwo V G := fun j w x hx q v E p =>
  Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ => by
    rw [h j x hx τ Q (Finset.mem_filter.1 hQ).2.1 q v, mul_zero, ite_self]

omit [DecidableEq ι] in
/-- In BF theory the integral over the fibre of each collapse of three or more points is zero. -/
theorem fibresVanishBeyondTwo_bf {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤) :
    FibresVanishBeyondTwo (Interaction.bf n P.M b) c.gaugeData := fun j x hx τ Q hQ q v => by
  obtain ⟨α, hα, hlim⟩ := exists_interiorEdgeLimit P gf.isPropagator.1 hx
  rw [hiddenFaceIntegral_bf (hlim (j + 1)) hQ,
    integral_interiorFaceValue_eq_zero hα (Nat.le_add_left 1 j) one_ne_zero
      (collapseEdges_loopless hQ) (collapseEdges_nodup_snd hQ),
    integral_interiorFaceValue_eq_zero hα (Nat.le_add_left 1 j) (neg_ne_zero.2 one_ne_zero)
      (collapseEdges_loopless hQ) (collapseEdges_nodup_snd hQ), sub_zero, mul_zero]

/-- BF theory has no faces where three or more vertices collapse. -/
theorem hiddenFacesVanishBeyondTwo_bf {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤) :
    HiddenFacesVanishBeyondTwo (Interaction.bf n P.M b) c.gaugeData :=
  hiddenFacesVanishBeyondTwo_of_integral (fibresVanishBeyondTwo_bf c b)

end QuantisationTheory.BVBFV
