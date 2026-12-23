/-
The state sees the propagator off the diagonal only.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes

/-!
# The state sees the propagator off the diagonal only

The integrals of the state are over distinct bulk points and distinct boundary points, and almost
all bulk points are inside: the two ends of an edge are then distinct.

## Main results

* `QuantisationTheory.BVBFV.feynmanState_congr_offDiagonal`
* `QuantisationTheory.BVBFV.feynmanStateConverges_congr_offDiagonal`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n k : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- Joined insertions lie at distinct points, at configurations of distinct points with the bulk
ones inside. -/
theorem point_ne_of_canJoin (hG : G.incl = P.incl) {x : Fin k → P.M}
    {y : Fin (boundaryCount G l) → P.N} (hx : Function.Injective x) (hy : Function.Injective y)
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) {h h' : HalfEdge V G τ l}
    (hj : h.CanJoin h') : h.point x y ≠ h'.point x y := by
  have hb : ∀ (v : Fin k) (b : P.N), x v ≠ P.incl b := fun v b e =>
    ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 (isBoundaryPoint_incl P b)
      (e ▸ hint v)
  rcases h with g | g <;> rcases h' with g' | g' <;>
    simp only [HalfEdge.point, hG] <;> intro e
  · exact hj.2 g g' rfl rfl (hx e)
  · exact hb _ _ e
  · exact hb _ _ e.symm
  · have hgg : g.1 = g'.1 := hy (P.isBoundary.2.1.injective e)
    obtain ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ := hj.1 <;>
      simp only [HalfEdge.field, hgg] at h₁ h₂ <;> split at h₁ <;> simp_all

/-- The factors of a graph see the propagator at the ends of the edges only. -/
theorem graphFactors_withForms_offDiagonal (hG : G.incl = P.incl) (η : P.PairForm n)
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z)
    {Q : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hQ : IsGraph V G τ l Q)
    {x : Fin k → P.M} {y : Fin (boundaryCount G l) → P.N} (hx : Function.Injective x)
    (hy : Function.Injective y) (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    graphFactors V (G.withForms η G.chi G.chiDual) τ l Q x y = graphFactors V G τ l Q x y := by
  have hres : ∀ (a : Fin l.length) (z : P.M),
      residualForm (G := G.withForms η G.chi G.chiDual) a z = residualForm (G := G) a z := by
    intro a z
    unfold residualForm
    rcases l.get a with ⟨⟨_ | _, _, _⟩ | _, _⟩ <;> rfl
  have hbd : ∀ (a : Fin l.length) (z : P.N),
      boundaryForm (G := G.withForms η G.chi G.chiDual) a z = boundaryForm (G := G) a z := by
    intro a z
    unfold boundaryForm
    rcases l.get a with ⟨_ | _, _⟩ <;> rfl
  have hpt : ∀ h : HalfEdge V G τ l,
      HalfEdge.point (G := G.withForms η G.chi G.chiDual) x y h = h.point x y := by
    rintro (g | g) <;> rfl
  have hpd : ∀ h : HalfEdge V G τ l,
      HalfEdge.pointDeriv (G := G.withForms η G.chi G.chiDual) y h = h.pointDeriv y := by
    rintro (g | g) <;> rfl
  have hfac : ∀ h : HalfEdge V G τ l,
      HalfEdge.factor (G := G.withForms η G.chi G.chiDual) Q x y h = HalfEdge.factor Q x y h := by
    intro h
    unfold HalfEdge.factor
    rw [field_withForms]
    rcases hh : Q h with h' | a <;> rcases h.field with i | i
    · have e := hη (h.point x y, h'.point x y)
        (point_ne_of_canJoin hG hx hy hint (hQ.1 h h' hh).2)
      have he := congrArg (fun f : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ => f.compContinuousLinearMap ((h.pointDeriv y).prod (h'.pointDeriv y))) e
      rcases h with g | g <;> rcases h' with g' | g' <;>
        exact congrArg (fun f => some (f, none)) (congrArg (Sigma.mk n) he)
    · rfl
    all_goals
      refine congrArg (fun f => some (f, some a)) ?_
      exact (congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) => (⟨f.1,
          f.2.compContinuousLinearMap
            (HalfEdge.pointDeriv (G := G.withForms η G.chi G.chiDual) y h)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l))))
        ((congrArg (residualForm (G := G.withForms η G.chi G.chiDual) a) (hpt h)).trans
          (hres a (h.point x y)))).trans
        (congrArg (fun L => (⟨(residualForm (G := G) a (h.point x y)).1,
          (residualForm (G := G) a (h.point x y)).2.compContinuousLinearMap L⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l)))) (hpd h))
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun b _ => ?_))
    (List.filterMap_congr fun h _ => hfac h)
  exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin n)) =>
    ((⟨f.1, f.2.compContinuousLinearMap ((ContinuousLinearMap.proj b).comp
      (ContinuousLinearMap.snd ℝ _ _))⟩, some ((boundaryPositions G l).get b)) :
      Factor n k (boundaryCount G l) l.length)) (hbd ((boundaryPositions G l).get b) (y b))

/-- The integrals of a graph for two propagators which agree off the diagonal. -/
theorem configurationIntegral_graphIntegrand_offDiagonal (hG : G.incl = P.incl)
    (η : P.PairForm n) (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z)
    {Q : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hQ : IsGraph V G τ l Q) :
    (IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (graphIntegrand V (G.withForms η G.chi G.chiDual) τ l Q) ↔
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ l Q)) ∧
      configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V (G.withForms η G.chi G.chiDual) τ l Q) =
        configurationIntegral P.orientation P.boundaryOrientation (graphIntegrand V G τ l Q) := by
  refine configurationIntegral_congr fun x y hx hy hint w => ?_
  have horder : actionOrder V (G.withForms η G.chi G.chiDual) τ l
      (HalfEdge.rank (G := G.withForms η G.chi G.chiDual) Q) =
      actionOrder V G τ l (HalfEdge.rank Q) :=
    congrArg (fun f : HalfEdge V G τ l → ℤ × ℕ =>
      ((List.finRange k).flatMap fun v => ((V.coeffDegree (τ v) : ℤ), v.1) ::
          (bulkInsertions V G τ l v).map f) ++
        (List.finRange (boundaryCount G l)).flatMap fun b =>
          (compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length, k + b.1) ::
            (boundaryInsertions V G τ l b).map f)
      (funext fun h => congrArg₂ (fun f r => (fieldDegree n f, r))
        (field_withForms η G.chi G.chiDual h) (rank_withForms η G.chi G.chiDual h))
  exact congrArg₂ (fun o (fs : List (Factor n k (boundaryCount G l) l.length)) =>
    (((sortingSign o * parameterSign fs (k * (n + 1) + boundaryCount G l * n) : ℤˣ) : ℤ) : ℂ) *
      (wedgeValue (fs.map Prod.fst) _ : ℂ)) horder
    (graphFactors_withForms_offDiagonal hG η hη hQ hx hy hint)

open Classical in
/-- **The state sees the propagator off the diagonal only.** -/
theorem feynmanState_congr_offDiagonal (hG : G.incl = P.incl) (η : P.PairForm n)
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z) (l : List (G.variables ι).Point) :
    feynmanState V (G.withForms η G.chi G.chiDual) P.orientation P.boundaryOrientation l =
      feynmanState V G P.orientation P.boundaryOrientation l := by
  refine congrArg PowerSeries.mk (funext fun k => congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr (Finset.ext fun Q => Finset.mem_filter.trans ((and_congr_right fun _ =>
      isGraph_withForms η G.chi G.chiDual).trans
        (Finset.mem_filter (p := IsGraph V G τ l) (a := Q)).symm)) fun Q hQ => ?_))
  have hgraph : IsGraph V G τ l Q := (Finset.mem_filter (p := IsGraph V G τ l) (a := Q)).1 hQ |>.2
  exact congrArg (fun I : ℂ => hbarMonomial
    (Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l Q * I)
    ((edgeCount V G τ l Q : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ)))
    (configurationIntegral_graphIntegrand_offDiagonal hG η hη hgraph).2

/-- The same with other forms on the same variables. -/
theorem feynmanState_withForms_offDiagonal (hG : G.incl = P.incl) (η η' : P.PairForm n)
    (χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = η' z) (l : List (G.variables ι).Point) :
    feynmanState V (G.withForms η χ χd) P.orientation P.boundaryOrientation l =
      feynmanState V (G.withForms η' χ χd) P.orientation P.boundaryOrientation l :=
  feynmanState_congr_offDiagonal (G := G.withForms η' χ χd) hG η hη l

/-- **So does its convergence.** -/
theorem feynmanStateConverges_congr_offDiagonal (hG : G.incl = P.incl) (η : P.PairForm n)
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z)
    (h : FeynmanStateConverges V G P.orientation P.boundaryOrientation) :
    FeynmanStateConverges V (G.withForms η G.chi G.chiDual) P.orientation
      P.boundaryOrientation := fun k τ l Q hQ =>
  have hgraph : IsGraph V G τ l Q := (isGraph_withForms η G.chi G.chiDual).1 hQ
  (configurationIntegral_graphIntegrand_offDiagonal hG η hη hgraph).1.2 (h k τ l Q hgraph)

end QuantisationTheory.BVBFV

end
