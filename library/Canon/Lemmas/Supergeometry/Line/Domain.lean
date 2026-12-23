import Canon.Lemmas.Supergeometry.DomainProduct
import Canon.Lemmas.Supergeometry.LineCharts

/-!
# Open parts of `S × ℝ^{1|1}`

An open set of `ℝ^{p+1}` over an open set `W` of `ℝ^p`, with an odd coordinate more than the
parameter space `W^{p|q}`, is a family of super Euclidean manifolds of dimension `1|1`.  Its last
coordinates are the time and the odd coordinate of the line.

## Main definitions

* `Supermanifold.LineFamily.ofDomain h`: the family.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- The last coordinates as a chart. -/
def domainChart (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin (p + 1)))) :
    LineChart (superDomain (p + 1) (q + 1) V) :=
  ⟨⊤, evenCoordinate (Fin.last p), oddCoordinate (Fin.last q), parity_evenCoordinate _,
    parity_oddCoordinate _⟩

theorem position_domainChart (h : ∀ x ∈ V, initial x ∈ W) (y : (domainChart q V).domain) :
    (domainChart q V).position (domainProj q h) y =
      (domainProj q h y.1, y.1.1 (Fin.last p)) :=
  Prod.ext rfl (evalAt_evenCoordinate y _)

theorem isOpenEmbedding_domainChart (h : ∀ x ∈ V, initial x ∈ W) :
    (domainChart q V).IsOpenEmbedding (domainProj q h) := by
  refine ⟨(congrArg IsOpenEmbedding (funext (position_domainChart h))).mpr
    ((isOpenEmbedding_domainProj h).comp (⊤ : Opens V).2.isOpenEmbedding_subtypeVal),
    fun T f m hm => ?_⟩
  obtain ⟨g, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_hom_domainProj h f m fun t => by
    obtain ⟨x, hx⟩ := hm t
    rw [position_domainChart] at hx
    exact ⟨x.1, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  exact ⟨g, ⟨fun _ => trivial, h₁, LinePoint.ext (g.onGlobal_eq_iff.1 h₂) (g.onGlobal_eq_iff.1 h₃)⟩,
    fun g' ⟨_, h₁', e⟩ => hu g' ⟨h₁', g'.onGlobal_eq_iff.2 (congrArg LinePoint.time e),
      g'.onGlobal_eq_iff.2 (congrArg LinePoint.odd e)⟩⟩

/-- A chart is isometric to itself. -/
theorem LineChart.isometricAt_self {M S : Supermanifold.{0}} (p : Hom M S) (c : LineChart M)
    {y : M.space} (hy : y ∈ c.domain) : c.IsometricAt p c y :=
  ⟨⊤, 1, c.domain, le_rfl, le_rfl, le_top, hy, ((congrArg (LineIsometry.apply · _)
    (LineIsometry.mapHom _).map_one).trans (LineIsometry.apply_one _)).symm⟩

/-- An open set of `ℝ^{p+1}` over an open set of `ℝ^p`, as a family of super Euclidean manifolds. -/
def LineFamily.ofDomain (q : ℕ) (h : ∀ x ∈ V, initial x ∈ W) : LineFamily (superDomain p q W) where
  total := superDomain (p + 1) (q + 1) V
  proj := domainProj q h
  atlas := {domainChart q V}
  isOpenEmbedding := by
    rintro _ rfl
    exact isOpenEmbedding_domainChart h
  exists_chart _ := ⟨_, rfl, trivial⟩
  isometricAt := by
    rintro _ rfl _ rfl y hy _
    exact (domainChart q V).isometricAt_self _ hy

end Supermanifold

end
