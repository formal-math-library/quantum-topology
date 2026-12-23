/-
Smooth changes of the propagator and hidden faces in split Chern-Simons theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.GraphIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Canon.Lemmas.StatementNotions.BVBFV.JoiningCut
import Canon.Lemmas.StatementNotions.BVBFV.SmoothEdges

/-!
# Smooth changes of the propagator and hidden faces

The hidden faces of a propagator are integrals of products of its singular parts.  If a smooth form
is added to a propagator of split Chern-Simons theory, each new term has one edge struck out, so
that the faces of all graphs with two more external fields give the change.  Hence hidden faces
that contribute zero do so after a smooth change.

## Main results

* `StatementNotions.BVBFV.hiddenFacesVanish_add_smooth_of_cut`: the step for any interaction in which
  striking out an edge makes two external fields.
* `StatementNotions.BVBFV.hiddenFacesVanish_splitChernSimons_add_smooth`: split Chern-Simons theory.
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Sum

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {c : V.Monomial → ℝ} {w : List (ι ⊕ ι)}

/-- Only the values of lists without loops matter. -/
theorem joiningSum_congr {F F' : List (Fin (j + 2) × Fin (j + 2)) → ℝ}
    (h : ∀ es, (∀ e ∈ es, e.1 ≠ e.2) → F es = F' es) :
    joiningSum V G c j w F = joiningSum V G c j w F' := by
  classical
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Q hQ =>
    Finset.sum_congr rfl fun σ _ => ?_
  rw [h _ (joinEdges_loopless (Finset.mem_filter.1 hQ).2)]

/-- The sum over joinings is linear in the value. -/
theorem joiningSum_add_sum {T : Type*} [Fintype T] (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ)
    (a : T → ℝ) (F' : T → List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    joiningSum V G c j w (fun es => F es + ∑ t, a t * F' t es) =
      joiningSum V G c j w F + ∑ t, hbarMonomial (a t) 0 * joiningSum V G c j w (F' t) := by
  classical
  simp only [joiningSum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := T)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := T)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := T)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · have hadd : ∀ (a b : ℂ) (e : ℤ), hbarMonomial a e + hbarMonomial b e = hbarMonomial (a + b) e :=
      fun a b e => by simp only [hbarMonomial, map_add, add_mul]
    simp only [hbarMonomial_mul, zero_add, ← hbarMonomial_sum, hadd]
    congr 1
    push_cast
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun t _ => by ring)
  · simp

end Sum

section Smooth

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {c : V.Monomial → ℝ} {τ : Fin (j + 2) → V.Monomial} (η : P.PairForm n)
  (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
  (χ' : (r : G.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)

/-- The places of the insertions do not depend on the forms. -/
theorem collapsedRank_withForms
    (Q : HalfEdge V G τ [] → Option (HalfEdge V G τ [])) (key : HalfEdge V G τ [] → ℕ)
    (h : HalfEdge V G τ []) :
    collapsedRank V (G.withForms η χ χ') τ [] Q key h = collapsedRank V G τ [] Q key h := by
  unfold collapsedRank
  rw [field_withForms η χ χ' h]
  rcases Q h with _ | h' <;> rcases h.field with i | i
  · rfl
  · rfl
  · exact congrArg (fun p => j + 2 + boundaryCount G [] + 2 * p) (position_withForms η χ χ' h)
  · exact congrArg (fun p => j + 2 + boundaryCount G [] + (2 * p + 1))
      (position_withForms η χ χ' h')

/-- The order of the factors does not depend on the forms. -/
theorem actionOrder_withForms (f : HalfEdge V G τ [] → ℕ) :
    actionOrder V (G.withForms η χ χ') τ [] f = actionOrder V G τ [] f :=
  congrArg (fun f : HalfEdge V G τ [] → ℤ × ℕ =>
      ((List.finRange (j + 2)).flatMap fun v => ((V.coeffDegree (τ v) : ℤ), v.1) ::
          (bulkInsertions V G τ [] v).map f) ++
        (List.finRange (boundaryCount G ([] : List (G.variables ι).Point))).flatMap fun b =>
          (compositeDegree n (blockAt G [] b).1 (blockAt G [] b).2.length, (j + 2) + b.1) ::
            (boundaryInsertions V G τ [] b).map f)
      (funext fun h => congrArg (fun g => (fieldDegree n g, f h)) (field_withForms η χ χ' h))

/-- The edges of a joining do not depend on the forms. -/
theorem joinEdges_withForms (Q : HalfEdge V G τ [] → Option (HalfEdge V G τ [])) :
    joinEdges (G := G.withForms η χ χ') τ Q = joinEdges τ Q := by
  unfold joinEdges
  refine congrArg (fun f : HalfEdge V G τ [] → Option (Fin (j + 2) × Fin (j + 2)) =>
    (insertionList V G τ ([] : List (G.variables ι).Point)).filterMap f)
    (funext fun h : HalfEdge V G τ [] => ?_)
  rw [field_withForms η χ χ' h]
  rcases Q h with _ | h' <;> rcases h.field with i | i <;> rfl

/-- Whether insertions are joined does not depend on the forms. -/
theorem isJoining_withForms (Q : HalfEdge V G τ [] → Option (HalfEdge V G τ [])) :
    IsJoining V (G.withForms η χ χ') τ [] Q ↔ IsJoining V G τ [] Q :=
  forall_congr' fun h => forall_congr' fun h' => imp_congr_right fun _ =>
    and_congr Iff.rfl (canJoin_withForms η χ χ' h h')

/-- The sum over the joinings depends on the forms by the value of the edges only. -/
theorem joiningSum_withForms (w : List (ι ⊕ ι)) (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    joiningSum V (G.withForms η χ χ') c j w F = joiningSum V G c j w F := by
  classical
  refine Finset.sum_congr rfl fun τ _ => ?_
  let E : (HalfEdge V (G.withForms η χ χ') τ [] → Option (HalfEdge V (G.withForms η χ χ') τ [])) ≃
      (HalfEdge V G τ [] → Option (HalfEdge V G τ [])) :=
    ⟨fun Q => Q, fun Q => Q, fun _ => rfl, fun _ => rfl⟩
  refine Finset.sum_equiv E (fun Q => ?_) fun Q _ => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (isJoining_withForms η χ χ' Q)
  let E' : ({h : HalfEdge V (G.withForms η χ χ') τ [] // Q h = none} → Fin w.length) ≃
      ({h : HalfEdge V G τ [] // E Q h = none} → Fin w.length) :=
    ⟨fun Q => Q, fun Q => Q, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv E' _ _ fun σ => ?_
  refine if_congr (and_congr Iff.rfl (forall_congr' fun h => Eq.congr rfl
    (field_withForms η χ χ' h.1))) ?_ rfl
  have hkey : ∀ key : HalfEdge V G τ [] → ℕ,
      actionOrder V (G.withForms η χ χ') τ [] (collapsedRank V (G.withForms η χ χ') τ [] Q key) =
        actionOrder V G τ [] (collapsedRank V G τ [] (E Q) key) := fun key =>
    (actionOrder_withForms η χ χ' _).trans (congrArg (actionOrder V G τ [])
      (funext fun h => collapsedRank_withForms η χ χ' Q key h))
  exact congrArg₂ (fun (L : List (ℤ × ℕ)) (es : List (Fin (j + 2) × Fin (j + 2))) =>
    hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] (E Q) *
      (((sortingSign L : ℤˣ) : ℤ) : ℂ) *
        ((((List.finRange (j + 2)).map fun v => c (τ v)).prod * F es : ℝ) : ℂ))
      (internalEdgeCount V G τ [] (E Q))) (hkey _) (joinEdges_withForms η χ χ' Q)

/-- **A smooth change of the propagator keeps the hidden faces zero** if striking out an edge makes
two external fields and the faces of two points vanish. -/
theorem hiddenFacesVanish_add_smooth_of_cut [Fintype ι] [DecidableEq ι] (hn : Even n) (hn0 : n ≠ 0)
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (hcut : ∀ (j : ℕ) (w : List (ι ⊕ ι)) (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ),
      ∃ C : LaurentPolynomial ℂ,
        joiningSum V G c j w (fun es => ∑ k : Fin es.length, F (es.eraseIdx k)) =
          C * ∑ i, joiningSum V G c j (w ++ [Sum.inl i, Sum.inr i]) F)
    (hη : IsSmoothOnTwoPoints P G.eta) (h : HiddenFacesVanish V G) {μ : P.PairForm n}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    {χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ}
    {χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ}
    (htwo : ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        hiddenFaceTotal V (G.withForms (G.eta + μ) χ χ') 0 w x v = 0) :
    HiddenFacesVanish V (G.withForms (G.eta + μ) χ χ') := by
  intro j w x hx q v
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact htwo w x hx q v
  obtain ⟨α, α', d, a, hα, hα', hadd⟩ :=
    exists_edgesValue_add_smooth (j := j) hn hn0 hη hμ hx v
  have htotal : ∀ (w : List (ι ⊕ ι)) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      joiningSum V G c j w (edgesValue α v) = 0 := fun w q v =>
    (hiddenFaceTotal_eq_joiningSum hc hα hj w v).symm.trans (h j w x hx q v)
  refine (hiddenFaceTotal_eq_joiningSum (G := G.withForms (G.eta + μ) χ χ') hc hα' hj w v).trans
    ((joiningSum_withForms _ χ χ' w _).trans ((joiningSum_congr hadd).trans
      ((joiningSum_add_sum _ _ _).trans ?_)))
  refine (congrArg₂ (· + ·) (htotal w v) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero 0)
  obtain ⟨C, hC⟩ := hcut j w (edgesValue α fun b =>
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b))
  refine (congrArg (hbarMonomial (a i) 0 * ·) (hC.trans ?_)).trans (mul_zero _)
  rw [Finset.sum_eq_zero fun i' _ => htotal _ _, mul_zero]

end Smooth

variable {P : PolarisedManifold 2} {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤]
  [LieAlgebra ℝ 𝔤]

/-- **A smooth change of the propagator keeps the hidden faces** of split Chern–Simons theory
zero. -/
theorem hiddenFacesVanish_splitChernSimons_add_smooth (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hV : (Interaction.splitChernSimons P.M B e).IsUnimodular) {G : GaugeData 2 P.M P.N}
    (hincl : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta)
    (h : HiddenFacesVanish (Interaction.splitChernSimons P.M B e) G) {μ : P.PairForm 2}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) μ)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin (2 + 1 - G.deg r)]→L[ℝ] ℝ) :
    HiddenFacesVanish (Interaction.splitChernSimons P.M B e) (G.withForms (G.eta + μ) χ χ') :=
  hiddenFacesVanish_add_smooth_of_cut even_two two_ne_zero (fun _ _ => rfl)
    (fun _ w F => ⟨_, joiningSum_sum_eraseIdx B e hB hU G w F⟩) hη h hμ
    fun w x hx q v => hiddenFaceTotal_zero_eq_zero (G := G.withForms (G.eta + μ) χ χ')
      (by norm_num) hincl
      (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hη).add
        (isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_of_isSmoothForm hμ))))
      (fun _ => ⟨hcme, hV⟩) hx w v

end StatementNotions.BVBFV
