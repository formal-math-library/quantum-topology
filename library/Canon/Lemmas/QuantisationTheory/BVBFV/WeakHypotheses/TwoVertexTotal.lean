/-
All the ways of joining two collapsing points, under the classical master equation.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction

/-!
# The faces of two points with all their joinings

With at most one edge the integral over the fibre is the product of the two coefficients times a
number, so it is determined by its values on the frames of basis vectors, where the master equation
cancels it.  Thus the total over all joinings is that over the joinings by several edges.

* `QuantisationTheory.BVBFV.twoVertexFaceTotal_eq_hiddenFaceTotal`: **the two totals agree.**
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

open Classical in
/-- With at most one edge the integral over the fibre is the product of the two coefficients
times a number. -/
theorem exists_hiddenFaceIntegral_eq_mul {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsEdgeLimit G x α) {τ : Fin (0 + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q)
    (h2 : internalEdgeCount V G τ [] Q < 2) :
    ∃ c : ℝ, ∀ {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      hiddenFaceIntegral V G τ Q x v = wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v * c := by
  have hc := internalEdgeCount_eq_countP hQ
  rcases hh : (insertionList V G τ ([] : List (G.variables ι).Point)).filter (isInternalHead Q)
    with _ | ⟨h, _ | ⟨h', t⟩⟩
  · refine ⟨0, fun v => ?_⟩
    rw [hiddenFaceIntegral_eq_edgeForms hx hα (fun _ => (0, 1))
      (fun g hg => by rw [hh] at hg; simp at hg) v, hh]
    simp
  · have hm : isInternalHead Q h = true :=
      (List.mem_filter.1 (hh ▸ List.mem_singleton_self h :)).2
    simp only [isInternalHead, Bool.and_eq_true] at hm
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hm.1
    rcases h with ⟨d, a⟩ | h
    swap
    · exact h.1.elim0
    rcases g with ⟨d', b⟩ | g
    swap
    · exact g.1.elim0
    have hd : d ≠ d' := (hQ _ _ hg).2.2 _ _ rfl rfl
    refine ⟨edgePiece α (d, d') 1 - edgePiece α (d, d') (-1), fun {q} v => ?_⟩
    rw [hiddenFaceIntegral_eq_edgeForms hx hα (fun _ => (d, d')) (fun g' hg' => by
      rw [hh, List.mem_singleton] at hg'
      subst hg'
      exact ⟨hd, a, b, rfl, hg⟩) v, hh]
    simp only [List.map_singleton]
    have hsplit : ∀ (ε : ℝ) (u : ConfigurationVector n 0 1), wedgeValue
        ([V.coeffAt (τ 0) x, V.coeffAt (τ 1) x].map
            (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n 0 1))) ++
          [interiorEdgeForm α ε u (d, d')])
          (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n 0 i)) =
        wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v *
          wedgeValue [interiorEdgeForm α ε u (d, d')] fun i => (0, interiorFrame n 0 i) :=
      fun ε u => wedgeValue_fst_append _ _ (by simp [degreeSum, interiorEdgeForm]) v _
    simp only [hsplit, integral_const_mul, edgePiece]
    ring
  · rw [hh] at hc
    simp only [List.length_cons] at hc
    omega

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Under the master equation all joinings of two points add up to those by several edges.** -/
theorem twoVertexFaceTotal_eq_hiddenFaceTotal (heta : IsSmoothOnTwoPoints P G.eta)
    (hcme : V.SatisfiesCME) {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (w : List (ι ⊕ ι))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    twoVertexFaceTotal V G w x v = hiddenFaceTotal V G 0 w x v := by
  obtain ⟨α, -, hlim⟩ := exists_interiorEdgeLimit P heta hx
  have hα : IsEdgeLimit G x α := hlim 0
  let T : ∀ (τ : Fin (0 + 2) → V.Monomial), (HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))) → LaurentPolynomial ℂ := fun τ Q =>
    ∑ σ : {h // Q h = none} → Fin w.length,
      if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
        hbarMonomial
          (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
            (((sortingSign (actionOrder V G τ []
              (collapsedRank V G τ [] Q fun h =>
                if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
            (hiddenFaceIntegral V G τ Q x v : ℂ))
          (internalEdgeCount V G τ [] Q)
      else 0
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  obtain ⟨c, hc⟩ := exists_coefficients (q := q) b
    { toFun := fun θ => θ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlow : ∑ τ : Fin (0 + 2) → V.Monomial, ∑ Q ∈ Finset.univ.filter (fun Q =>
      IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        internalEdgeCount V G τ [] Q < 2), T τ Q = 0 := by
    have hz : (∑ i : Fin q → Fin (n + 1), hbarMonomial (c i : ℂ) 0 *
        ∑ τ : Fin (0 + 2) → V.Monomial, ∑ Q ∈ Finset.univ.filter (fun Q =>
          IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
            internalEdgeCount V G τ [] Q < 2),
          ∑ σ : {h // Q h = none} → Fin w.length,
            if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
              clusterTerm V G τ Q σ x i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [sum_singleEdge_eq_zero heta hcme hx i w, mul_zero]
    refine Eq.trans ?_ hz
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (γ := Fin q → Fin (n + 1))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm (γ := Fin q → Fin (n + 1))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.sum_comm (γ := Fin q → Fin (n + 1))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field
    swap
    · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero]
    obtain ⟨K, hK⟩ := exists_hiddenFaceIntegral_eq_mul hx hα (Finset.mem_filter.1 hQ).2.1
      (Finset.mem_filter.1 hQ).2.2
    have hv := hc (wedgeForm q [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x])
    simp only [LinearMap.coe_mk, AddHom.coe_mk, wedgeForm_apply] at hv
    simp only [if_pos hσ, clusterTerm, hbarMonomial_mul, zero_add, ← hbarMonomial_sum, hK]
    rw [hv, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine congrArg₂ hbarMonomial (Finset.sum_congr rfl fun i _ => ?_) rfl
    simp only [Function.comp_def, b, Complex.ofReal_mul]
    ring
  refine (Finset.sum_congr rfl fun τ _ => ?_).trans
    (Finset.sum_add_distrib.trans ((congrArg (· + _) hlow).trans (zero_add _)))
  refine (Finset.sum_filter_add_sum_filter_not _
    (fun Q => internalEdgeCount V G τ [] Q < 2) (T τ)).symm.trans ?_
  rw [Finset.filter_filter, Finset.filter_filter]
  refine congrArg (_ + ·) (Finset.sum_congr (Finset.filter_congr fun Q _ => ?_) fun _ _ => rfl)
  simp [Nat.lt_iff_add_one_le]

/-- So under the master equation the faces of two points cancel exactly if those of several edges
do. -/
theorem twoVertexFacesVanish_iff (heta : IsSmoothOnTwoPoints P G.eta) (hcme : V.SatisfiesCME) :
    TwoVertexFacesVanish V G ↔ ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceTotal V G 0 w x v = 0 :=
  forall_congr' fun w => forall_congr' fun _ => forall_congr' fun hx => forall_congr' fun _ =>
    forall_congr' fun v => by rw [twoVertexFaceTotal_eq_hiddenFaceTotal heta hcme hx w v]

end QuantisationTheory.BVBFV
