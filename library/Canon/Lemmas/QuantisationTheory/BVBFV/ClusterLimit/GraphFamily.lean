/-
The integrand of a graph for gauge data depending on a width.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.GraphWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GlobalLimit

/-!
# Graphs with a width

For propagators and representatives depending on a width, the integrand of a graph at a width is
its sign times the product of a fixed list of factors with a width: a factor at a point, at a
boundary point or at a pair for each slot.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.GaugeWidth`: forms with a width on the variables of gauge
  data, with `GaugeWidth.data`, the gauge data at one width.
* `QuantisationTheory.BVBFV.ClusterLimit.graphSeamFactors`: the factors of a graph.
* `QuantisationTheory.BVBFV.ClusterLimit.seamEnds`: the two bulk points of a factor at such points.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.graphIntegrand_eq_seamIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- Propagators and representatives depending on a width, on the variables of `G`. -/
structure GaugeWidth (G : GaugeData (n + 1) P.M P.N) where
  /-- The propagators. -/
  eta : ℝ → P.PairForm (n + 1)
  /-- The representatives for the `A`-fields. -/
  chi : ℝ → (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ
  /-- The representatives for the `B`-fields. -/
  chiDual : ℝ → (r : G.Res) →
    (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - G.deg r)]→L[ℝ] ℝ

/-- The gauge data at one width. -/
abbrev GaugeWidth.data (D : GaugeWidth G) (h : ℝ) : GaugeData (n + 1) P.M P.N :=
  G.withForms (D.eta h) (D.chi h) (D.chiDual h)

/-- The form of a variable at one width: its coefficient times a representative. -/
def leafForm (D : GaugeWidth G) (h : ℝ) : (p : (G.variables ι).Point) →
    (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (variableFormDegree G p.1)]→L[ℝ] ℝ
  | ⟨Sum.inl (true, _, r), c⟩ => fun x => (show ℝ from c) • D.chi h r x
  | ⟨Sum.inl (false, _, r), c⟩ => fun x => (show ℝ from c) • D.chiDual h r x
  | ⟨Sum.inr _, _⟩ => 0

/-- The factor with a width at a slot. -/
def slotSeamFactor (D : GaugeWidth G) (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    GraphSlot V G τ l → SeamFactor P k (boundaryCount G l)
  | Sum.inl (Sum.inl v) =>
      SeamFactor.point (Sum.inl v) (V.coeffDegree (τ v)) fun _ => V.coeff (τ v)
  | Sum.inl (Sum.inr b) => SeamFactor.boundary b _ (boundaryFieldForm b)
  | Sum.inr g =>
      match Γ g with
      | Sum.inl g' => SeamFactor.pair g.vertex g'.vertex (n + 1) D.eta
      | Sum.inr a => SeamFactor.point g.vertex _ fun h => leafForm D h (l.get a)

/-- The factors of a graph with a width. -/
def graphSeamFactors (D : GaugeWidth G)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    List (SeamFactor P k (boundaryCount G l)) :=
  (graphSlots V G τ l Γ).map (slotSeamFactor D Γ)

/-- The two bulk points of a factor at such a pair; twice `v₀` for the others. -/
def seamEnds {k m : ℕ} (v₀ : Fin k) : SeamFactor P k m → Fin k × Fin k
  | SeamFactor.pair (Sum.inl a) (Sum.inl b) _ _ => (a, b)
  | _ => (v₀, v₀)

/-- The residual form at one width. -/
theorem residualForm_data (D : GaugeWidth G) (h : ℝ) {a : Fin l.length}
    (ha : CompositeIndex.block? (l.get a).1 = none) (x : P.M) :
    residualForm (G := D.data h) a x =
      ⟨variableFormDegree G (l.get a).1, leafForm D h (l.get a) x⟩ := by
  rcases hla : l.get a with ⟨(⟨_ | _, j, r⟩ | c), z⟩
  · exact residualForm_of_false (G := D.data h) hla x
  · exact residualForm_of_true (G := D.data h) hla x
  · rw [hla] at ha
    simp [CompositeIndex.block?] at ha

/-- Boundary forms do not see the width. -/
theorem boundaryForm_data (D : GaugeWidth G) (h : ℝ) (a : Fin l.length) (z : P.N) :
    boundaryForm (G := D.data h) a z = boundaryForm (G := G) a z := by
  unfold boundaryForm
  rcases hla : l.get a with ⟨c | c, v⟩ <;> rfl

/-- **The value of a slot** at one width. -/
theorem hom_slotSeamFactor (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (h : ℝ)
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) (s : GraphSlot V G τ l) :
    (⟨((slotSeamFactor D Γ s).atWidth h).degree, ((slotSeamFactor D Γ s).atWidth h).value G x y⟩ :
        HomForm (ConfigurationVector (n + 1) k (boundaryCount G l))) =
      slotHom (G := D.data h) Γ x y s := by
  rcases s with (v | b) | g
  · rfl
  · refine (mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b) (y b))
      (boundaryProjection (n + 1) b)).trans ?_
    refine Eq.trans ?_ (mk_castDegree_comp _ (boundaryForm_degree (G := D.data h)
      (isSome_block_boundaryPositions (G := D.data h) (l := l) b) (y b))
        (boundaryProjection (n + 1) b)).symm
    refine congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (⟨A.1, A.2.compContinuousLinearMap (boundaryProjection (n + 1) b)⟩ :
        HomForm (ConfigurationVector (n + 1) k (boundaryCount G l)))) ?_
    exact (boundaryForm_data D h _ _).symm
  · show (⟨((slotSeamFactor D Γ (Sum.inr g)).atWidth h).degree,
        ((slotSeamFactor D Γ (Sum.inr g)).atWidth h).value G x y⟩ :
          HomForm (ConfigurationVector (n + 1) k (boundaryCount G l))) =
      (⟨insertionDegree (G := D.data h) (Γ g), insertionFormAt (G := D.data h) x y g (Γ g)⟩ :
        HomForm (ConfigurationVector (n + 1) k (boundaryCount G l)))
    simp only [slotSeamFactor]
    rcases e : Γ g with g' | a
    · rcases g with g | g <;> rcases g' with g' | g' <;> rfl
    · have hb := block_eq_none_of_isGraph hΓ g a e
      have hp : configurationPoint G.incl x y g.vertex = g.point x y := (g.point_eq x y).symm
      refine Eq.trans ?_ ((mk_castDegree_comp _ (residualForm_degree (G := D.data h) hb
        (g.point x y)) (g.pointDeriv y)).symm.trans ?_)
      · rw [residualForm_data D h hb, ← hp]
        exact congrArg (Sigma.mk _) (congrArg
          (fun L => ContinuousAlternatingMap.compContinuousLinearMap _ L)
          (g.pointDeriv_eq y).symm)
      · refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => ?_)
        simp only [insertionFormAt, residualFieldForm, dif_pos hb]
        rcases g with g | g <;> rfl

/-- **The integrand of a graph at one width** is its sign times the product of the factors. -/
theorem graphIntegrand_eq_seamIntegrand (D : GaugeWidth G)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) (h : ℝ)
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N)
    (w : Fin (k * (n + 1 + 1) + boundaryCount G l * (n + 1)) →
      ConfigurationVector (n + 1) k (boundaryCount G l)) :
    graphIntegrand V (D.data h) τ l Γ x y w = ((graphSign Γ : ℤ) : ℂ) *
      (seamIntegrand G (graphSeamFactors D Γ) h x y w : ℂ) := by
  refine (graphIntegrand_eq_graphSign (G := D.data h) Γ ((isGraph_withForms _ _ _).2 hΓ)
    x y w).trans ?_
  rw [seamIntegrand, graphSeamFactors, List.map_map]
  exact congrArg₂
    (fun (σ : ℤˣ) (S : List (HomForm (ConfigurationVector (n + 1) k (boundaryCount G l)))) =>
      ((σ : ℤ) : ℂ) * (wedgeValue S w : ℂ)) (graphSign_withForms _ _ _)
    ((congrArg (List.map (slotHom (G := D.data h) Γ x y)) (graphSlots_withForms _ _ _)).trans
      (List.map_congr_left fun s _ => (hom_slotSeamFactor D hΓ h x y s).symm))

end QuantisationTheory.BVBFV.ClusterLimit

end
