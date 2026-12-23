/-
The value of a forest from the keys of its legs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerForest

/-!
# The value of a forest from the keys of its legs

In a piece of a disc with at most one vertex and no whole edge the value of a graph on given legs is
every value of the picture of its legs, keyed by the parts of edges at them. Two legs that a part of
an edge joins in the piece have one key, and the leg of a half-edge the key of the half-edge.

## Main results

* `Links5.StringNet.exists_isForest`: the value.
* `Links5.StringNet.stopKey_of_arc`, `stopKey_of_germ`: the keys.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S} {Q : Set ℂ} {sm : ℂ → Stop}
  {L : List (Leg C)}

/-- In a piece with at most one vertex and no whole edge a graph has a value on given legs, and this
is a value of the picture of the keyed legs. -/
theorem exists_isForest [PivotalCategoryB C] [T2Space S] (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) (hs : IsStopMap G.toGraphData h sm)
    (H : HasLegs G.toGraphData h Q L) {nl : List ((C × Bool) × PartKey)}
    {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)}
    (hN : IsNode G.toGraphData h Q nl f) :
    ∃ c : 𝟙_ C ⟶ legsObj L, HasValue G.toGraphData h Q L c ∧ linePairing.IsForest nl f
      (keyed (legStops sm L) (L.map (markLeg sm))) (L.map Leg.colour) c := by
  obtain ⟨L₀, c₀, hv₀⟩ := exists_hasValue G hd hQ (isTransverse_of_hasLegs G hd hQ hi H)
  obtain ⟨c, ht⟩ := exists_turned ((hasLegs_of_hasValue G hd hv₀ hQ).isRotated G hi H) c₀
  exact ⟨c, ht.hasValue hv₀, isForest_of_hasValue G hd hs (ht.hasValue hv₀) hQ hone hwhole hN⟩

/-- The stop of a leg through which a given edge passes. -/
theorem stop_eq (G : ColouredGraph C σ U') (hQ : IsPiece Q) (hs : IsStopMap G.toGraphData h sm)
    (H : HasLegs G.toGraphData h Q L) {x : Leg C} (hx : x ∈ L) {e : Fin G.numEdges} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (he : G.edge e τ = h x.point) :
    sm x.point = ((e : ℕ), τ) ∧ ((e : ℕ), τ) ∈ legStops sm L ∧ τ ∈ Ioo (0 : ℝ) 1 := by
  have hfr := H.mem_frontier x hx
  have hI := mem_Ioo_of_edge_eq G hτ he (H.vertex_ne _ hfr)
  have h1 := hs _ (hQ.subset (hQ.frontier_subset hfr)) e τ hI he
  exact ⟨h1, mem_legStops.2 ⟨x, hx, h1⟩, hI⟩

/-- **Two legs joined by a part of an edge in the piece have one key.** -/
theorem stopKey_of_arc (G : ColouredGraph C σ U') (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h sm) (H : HasLegs G.toGraphData h Q L) {x y : Leg C}
    (hx : x ∈ L) (hy : y ∈ L) {e : Fin G.numEdges} {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1) (hlt : τ₀ < τ₁) (h₀ : G.edge e τ₀ = h x.point)
    (h₁ : G.edge e τ₁ = h y.point) (hsub : G.edge e '' Icc τ₀ τ₁ ⊆ h '' Q) :
    stopKey (legStops sm L) (sm x.point) false = stopKey (legStops sm L) (sm y.point) true := by
  obtain ⟨ex, hxT, -⟩ := stop_eq G hQ hs H hx hτ₀ h₀
  obtain ⟨ey, hyT, -⟩ := stop_eq G hQ hs H hy hτ₁ h₁
  have hgr : IsGreatest (stopsBefore (legStops sm L) ((e : ℕ), τ₁)) τ₀ :=
    ⟨⟨hlt, hxT⟩, fun r hr => not_lt.1 fun hr' =>
      H.notMem_legStops_of_subset hQ hs hsub ⟨hr', hr.1⟩ hr.2⟩
  rw [ex, ey]
  simp only [stopKey]
  rw [if_pos ⟨τ₁, hlt, hyT⟩, if_pos ⟨τ₀, hgr.1⟩, hgr.csSup_eq]

/-- **The leg of a half-edge has its key.** -/
theorem stopKey_of_germ (G : ColouredGraph C σ U') (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h sm) (H : HasLegs G.toGraphData h Q L) {x : Leg C}
    (hx : x ∈ L) {a : Fin G.numEdges × Bool} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ha : G.germ a τ = h x.point) (hsub : G.germ a '' Icc 0 τ ⊆ h '' Q) :
    stopKey (legStops sm L) (sm x.point) a.2 = Sum.inr ((a.1 : ℕ), a.2) := by
  have hTI : ∀ (e : Fin G.numEdges) r, ((e : ℕ), r) ∈ legStops sm L → r ∈ Ioo (0 : ℝ) 1 := by
    intro e r hr
    obtain ⟨y, hy, hys⟩ := mem_legStops.1 hr
    obtain ⟨e', τ', hτ', -, -, hsy, -⟩ := (H.isLegAt y hy).exists_stop hs
      (hQ.subset (hQ.frontier_subset (H.mem_frontier y hy)))
    rw [hsy, Prod.mk.injEq] at hys
    exact hys.2 ▸ hτ'
  obtain ⟨e, b⟩ := a
  cases b
  · obtain ⟨ex, -, hI⟩ := stop_eq G hQ hs H hx (e := e) (τ := 1 - τ)
      ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩ ha
    rw [ex]
    simp only [stopKey]
    rw [if_neg]
    rintro ⟨r, hr, hrT⟩
    refine H.notMem_legStops_of_subset hQ hs (e := e) (τ₀ := 1 - τ) (τ₁ := 1) ?_
      ⟨hr, (hTI e _ hrT).2⟩ hrT
    rintro _ ⟨u, hu, rfl⟩
    exact hsub ⟨1 - u, ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩, by simp [GraphData.germ]⟩
  · obtain ⟨ex, -, hI⟩ := stop_eq G hQ hs H hx (e := e) (τ := τ) hτ ha
    rw [ex]
    simp only [stopKey]
    rw [if_neg]
    rintro ⟨r, hr, hrT⟩
    exact H.notMem_legStops_of_subset hQ hs (e := e) (τ₀ := 0) (τ₁ := τ) hsub
      ⟨(hTI e _ hrT).1, hr⟩ hrT

end Links5.StringNet
