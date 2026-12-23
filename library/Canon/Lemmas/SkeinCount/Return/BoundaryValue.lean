/-
The values of linking forms on the boundaries of curves.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.SkeinCount.CurveBoundaryClass
import Canon.Lemmas.SkeinCount.Return.NearbyClass

/-!
# Linking forms on the boundaries of curves

## Main results

* `SkeinsOnBranes.BraneFamily.LinkingForm.existsUnique_isBoundaryValue`: there is one value.
* `SkeinsOnBranes.BraneFamily.LinkingForm.IsBoundaryValue.eq_sum`: the sum over boundary loops.
* `SkeinsOnBranes.HasCurveTopology.eventually_isBoundaryValue_iff`: the value is locally constant.
-/

open AlgebraicTopology Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

namespace BraneFamily.LinkingForm

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} (κ : B.LinkingForm) {s : P} {u v : NodalMap E X}
  {N : ConnectedComponents M →₀ ℤ}

/-- **The form has exactly one value** on the boundary of a curve off `γ`. -/
theorem existsUnique_isBoundaryValue
    (hu : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun p, s) ∈ B.offReturn) :
    ∃! N, κ.IsBoundaryValue s u N := by
  obtain ⟨A, hA, h⟩ := SkeinCount.existsUnique_hasClass (L := B.offReturn)
    (u.contMDiff_toFun.continuous.prodMk (continuous_const (y := s))) hu
  refine ⟨_, ⟨A, hA, rfl⟩, ?_⟩
  rintro _ ⟨A', hA', rfl⟩
  rw [h A' hA']

variable {κ}

/-- A curve on whose boundary the form has a value has its boundary off `γ`. -/
theorem IsBoundaryValue.mem_offReturn (h : κ.IsBoundaryValue s u N) :
    ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun p, s) ∈ B.offReturn := by
  obtain ⟨A, hA, -⟩ := h
  exact (SkeinCount.hasClass_iff.1 hA).choose_spec.1

/-- The form has at most one value on the boundary of a curve. -/
theorem IsBoundaryValue.unique {N' : ConnectedComponents M →₀ ℤ} (h : κ.IsBoundaryValue s u N)
    (h' : κ.IsBoundaryValue s u N') : N = N' :=
  (κ.existsUnique_isBoundaryValue h.mem_offReturn).unique h h'

/-- The value does not depend on the nodes. -/
theorem isBoundaryValue_normalisation :
    κ.IsBoundaryValue s u.normalisation N ↔ κ.IsBoundaryValue s u N :=
  Iff.rfl

/-- The value is the same for isomorphic maps, whatever their nodes. -/
theorem isBoundaryValue_iff_of_isomorphicWithNodes {n : Finset (Sym2 v.carrier)}
    (h : u.IsomorphicWithNodes v n) : κ.IsBoundaryValue s u N ↔ κ.IsBoundaryValue s v N := by
  obtain ⟨e, he, hev, -⟩ := h
  have h1 : (fun p => (u.toFun p, s)) = (fun p => (v.toFun p, s)) ∘ e :=
    funext fun p => Prod.ext (hev p).symm rfl
  refine exists_congr fun A => and_congr_left' ?_
  rw [h1]
  exact SkeinCount.hasClass_comp_iff he

/-- **The value on the boundary of a curve** is the sum of those on its boundary loops. -/
theorem IsBoundaryValue.eq_sum (h : κ.IsBoundaryValue s u N) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) {c : Fin n → C(Circle, B.offReturn)}
    (hc : ∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × P) = (u.toFun (γ k θ), s)) :
    N = ∑ k, κ.toFun (loopClass (c k)) := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨c', hc', hA'⟩ := hA.boundary_eq_sum
    (fun k => ⟨(hγ.1 k).1, fun θ => ((hγ.1 k).2 θ).1⟩) (fun k θ => ((hγ.1 k).2 θ).2) hγ.2
  obtain rfl : c' = c := funext fun k => ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have e : t = 2 * Real.pi * (t / (2 * Real.pi)) := by field_simp
    rw [e]
    exact Subtype.ext ((hc' _ _).trans (hc _ _).symm)
  exact (congrArg κ.toFun hA').trans (map_sum κ.toFun _ _)

/-- The boundary loops of a curve off `γ`, as closed curves there. -/
theorem exists_loops_offReturn
    (hu : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun p, s) ∈ B.offReturn) {n : ℕ}
    {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ) : ∃ c : Fin n → C(Circle, B.offReturn),
      ∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × P) = (u.toFun (γ k θ), s) := by
  obtain ⟨A, hA, -⟩ := SkeinCount.existsUnique_hasClass (L := B.offReturn)
    (u.contMDiff_toFun.continuous.prodMk (continuous_const (y := s))) hu
  obtain ⟨c, hc, -⟩ := hA.boundary_eq_sum
    (fun k => ⟨(hγ.1 k).1, fun θ => ((hγ.1 k).2 θ).1⟩) (fun k θ => ((hγ.1 k).2 θ).2) hγ.2
  exact ⟨c, hc⟩

end BraneFamily.LinkingForm

section Curves

variable [T2Space X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X}

/-- **The value of a linking form on the boundary is locally constant** off `γ`, also near nodal
curves, and as the time varies. -/
theorem HasCurveTopology.eventually_isBoundaryValue_iff (h : HasCurveTopology curve)
    (κ : B.LinkingForm) {c₀ : Ω} {s₀ : ℝ} (hb : ∀ p ∈ (𝓡∂ 2).boundary (curve c₀).carrier,
      ((curve c₀).toFun p, s₀) ∈ B.offReturn)
    (hn : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ range (B.map s₀) →
      ((curve c₀).toFun p, s₀) ∈ B.offReturn) :
    ∀ᶠ q : ℝ × Ω in 𝓝 (s₀, c₀),
      MapsTo (curve q.2).toFun ((𝓡∂ 2).boundary (curve q.2).carrier) (range (B.map q.1)) →
      (∀ p ∈ (𝓡∂ 2).boundary (curve q.2).carrier, ((curve q.2).toFun p, q.1) ∈ B.offReturn) ∧
      ∀ N, κ.IsBoundaryValue q.1 (curve q.2) N ↔ κ.IsBoundaryValue s₀ (curve c₀) N := by
  filter_upwards [h.eventually_hasClass_offReturn hb hn] with q hq hu
  obtain ⟨h1, h2⟩ := hq hu
  have h3 : ∀ N, κ.IsBoundaryValue q.1 (curve q.2) N → κ.IsBoundaryValue s₀ (curve c₀) N :=
    fun N ⟨A, hA, hN⟩ => ⟨A, h2 A hA, hN⟩
  refine ⟨h1, fun N => ⟨h3 N, fun hN => ?_⟩⟩
  obtain ⟨N', hN', -⟩ := κ.existsUnique_isBoundaryValue h1
  rwa [hN.unique (h3 N' hN')]

end Curves

end SkeinsOnBranes
