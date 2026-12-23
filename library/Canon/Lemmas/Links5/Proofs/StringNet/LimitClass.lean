/-
The class of the piecewise-linear graphs near a topological one.
-/
import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.Links5.Proofs.StringNet.Close
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph

/-!
# The class of the piecewise-linear graphs near a topological one

Graphs with the same combinatorics and colours are near one another when their vertices are and
their edges are uniformly. A function of the piecewise-linear graphs, such as their class in a
string-net space, has a limit at a topological graph when it is constant on the piecewise-linear
graphs near it that coincide with it in a given set.

## Main definitions

* `Links5.StringNet.nearby`: nearby positions that coincide in a set.
* `Links5.StringNet.placed`: graph data with other positions.
* `Links5.StringNet.IsLimit`: the value of a function at the nearby piecewise-linear graphs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)

universe s v u

section Nearby

variable {S : Type s} {ι κ : Type*}

variable [TopologicalSpace S]

/-- The positions of vertices and edges near given ones, for edges uniformly on `[0, 1]`, that
coincide with them in the set `F`. -/
def nearby (F : Set S) (p : (ι → S) × (κ → ℝ → S)) : Filter ((ι → S) × (κ → ℝ → S)) :=
  (𝓝 p.1 ×ˢ Filter.pi fun e => closeOn (p.2 e) (Icc 0 1)) ⊓ 𝓟 {q | SameIn F p q}

theorem sameIn_mem_nearby (F : Set S) (p : (ι → S) × (κ → ℝ → S)) :
    {q | SameIn F p q} ∈ nearby F p :=
  mem_inf_of_right (mem_principal_self _)

/-- Nearby positions that coincide in a set are nearby positions. -/
theorem nearby_le (F : Set S) (p : (ι → S) × (κ → ℝ → S)) : nearby F p ≤ nearby ∅ p :=
  inf_le_inf_left _ (principal_mono.2 fun _ _ =>
    ⟨fun _ h => (or_self_iff.1 h).elim, fun _ _ _ h => (or_self_iff.1 h).elim⟩)

/-- Positions are near themselves. -/
theorem pure_le_nearby (F : Set S) (p : (ι → S) × (κ → ℝ → S)) : pure p ≤ nearby F p := by
  refine le_inf ?_ (pure_le_principal _ |>.2 (SameIn.refl F p))
  rw [← Prod.mk.eta (p := p), ← prod_pure_pure]
  refine prod_mono (pure_le_nhds _) (le_pi.2 fun e => ?_)
  rw [tendsto_pure_left]
  exact fun s hs => pure_le_closeOn _ _ hs

/-- What holds near some positions holds near all positions near them. -/
theorem eventually_eventually_nearby [Finite κ] {F : Set S} {p : (ι → S) × (κ → ℝ → S)}
    {P : (ι → S) × (κ → ℝ → S) → Prop} (h : ∀ᶠ q in nearby F p, P q) :
    ∀ᶠ q in nearby F p, ∀ᶠ r in nearby F q, P r := by
  rw [nearby, eventually_inf_principal] at h ⊢
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 h
  obtain ⟨I, -, t, ht, htb⟩ := mem_pi.1 hb
  have h1 : ∀ᶠ q in 𝓝 p.1 ×ˢ Filter.pi fun e => closeOn (p.2 e) (Icc 0 1), ∀ᶠ x in 𝓝 q.1, x ∈ a :=
    (eventually_eventually_nhds.2 ha).prod_inl _
  have h2 : ∀ᶠ q in 𝓝 p.1 ×ˢ Filter.pi fun e => closeOn (p.2 e) (Icc 0 1),
      ∀ e, ∀ᶠ f in closeOn (q.2 e) (Icc 0 1), f ∈ t e :=
    Eventually.prod_inr (eventually_pi fun e => eventually_eventually_closeOn (ht e)) _
  filter_upwards [h1, h2] with q hq hq' hpq
  rw [nearby, eventually_inf_principal]
  filter_upwards [hq.prod_inl _, (eventually_pi hq').prod_inr _] with r hr hr' hqr
  exact hab ⟨hr, htb fun e _ => hr' e⟩ (hpq.trans hqr)

end Nearby

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Graph data with other positions of the vertices and edges. -/
abbrev placed (D : GraphData C S) (p : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)) :
    GraphData C S :=
  { D with vertex := p.1, edge := p.2 }

variable [TopologicalSpace S]

/-- The data of a piecewise-linear graph are determined by the topological ones. -/
theorem topData_injective : Injective (topData : GraphData C S → _) := by
  rintro ⟨n, m, v, e, s, t, c, h, φ⟩ ⟨n', m', v', e', s', t', c', h', φ'⟩ H
  simp only [topData, Canon.StringNet.GraphData.mk.injEq] at H
  obtain ⟨rfl, rfl, H⟩ := H
  simp only [heq_eq_eq] at H
  obtain ⟨rfl, rfl, rfl, ht, rfl, rfl, hφ⟩ := H
  obtain rfl : t = t' := funext fun i => Sum.inl_injective (congrFun ht i)
  obtain rfl : φ = φ' := funext fun i => by
    have h1 := congrFun (eq_of_heq hφ) i
    rwa [toEnds, cancel_mono] at h1
  rfl

/-- An isotopy relative to a set, in terms of the piecewise-linear kind of data. -/
theorem IsIsotopicRel.exists_placed {o : Canon.SurfaceOrientation S} {U F : Set S}
    {G G' : Canon.StringNet.ColouredGraph o U (∅ : Canon.StringNet.BoundaryValue S C)}
    (h : IsIsotopicRel F G G') {D D' : GraphData C S} (hD : G.toGraphData = topData D)
    (hD' : G'.toGraphData = topData D') :
    ∃ (p : ℝ → Fin D.numVertices → S) (γ : ℝ → Fin D.numEdges → ℝ → S),
      (∀ v, ContinuousOn (fun t => p t v) (Icc 0 1)) ∧
      (∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (p 0, γ 0) = (D.vertex, D.edge) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, SameIn F (D.vertex, D.edge) (p t, γ t) ∧
        ∃ H : Canon.StringNet.ColouredGraph o U ∅,
          H.toGraphData = topData (placed D (p t, γ t))) ∧
      D' = placed D (p 1, γ 1) := by
  unfold IsIsotopicRel at h
  generalize G.toGraphData = E at h hD
  subst hD
  obtain ⟨p, γ, hp, hγ, ⟨h0, h0'⟩, hH, h1⟩ := h
  exact ⟨p, γ, hp, hγ, Prod.ext h0 h0', hH, topData_injective (hD'.symm.trans h1)⟩

/-- At the end of an isotopy relative to a set everything in the set is at its old place. -/
theorem IsIsotopicRel.sameIn {o : Canon.SurfaceOrientation S} {U F : Set S}
    {G G' : Canon.StringNet.ColouredGraph o U (∅ : Canon.StringNet.BoundaryValue S C)}
    (h : IsIsotopicRel F G G') {D : GraphData C S} (hD : G.toGraphData = topData D)
    {p : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)}
    (hD' : G'.toGraphData = topData (placed D p)) : SameIn F (D.vertex, D.edge) p := by
  obtain ⟨q, γ, -, -, -, h, h1⟩ := h.exists_placed hD hD'
  simp only [GraphData.mk.injEq, heq_eq_eq, true_and, and_true] at h1
  rw [show p = (q 1, γ 1) from Prod.ext h1.1 h1.2]
  exact (h 1 (right_mem_Icc.2 zero_le_one)).1

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {X : Type*}

/-- At all piecewise-linear graphs near the graph with data `D` that coincide with it in the set `F`
the function `f` has the value `c`. -/
def IsLimit (F : Set S) (f : ColouredGraph C σ U → X) (D : GraphData C S) (c : X) : Prop :=
  ∀ᶠ p in nearby F (D.vertex, D.edge), ∀ Γ : ColouredGraph C σ U, Γ.toGraphData = placed D p →
    f Γ = c

/-- The limit at a piecewise-linear graph is the value there. -/
theorem IsLimit.eq {F : Set S} {f : ColouredGraph C σ U → X} {Γ : ColouredGraph C σ U} {c : X}
    (h : IsLimit F f Γ.toGraphData c) : f Γ = c :=
  (pure_le_nearby F _ h : _) Γ rfl

end Links5.StringNet
