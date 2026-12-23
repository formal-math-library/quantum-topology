import Canon.Lemmas.Topology.Conical.Folds.Cylinders
import Canon.Lemmas.Topology.Conical.Folds.Links
import Canon.Lemmas.Topology.Conical.Folds.PolarCovers
import Canon.Lemmas.Topology.Conical.Folds.RadialDerivatives
import Canon.Lemmas.Topology.Conical.Folds.WallChanges

/-!
# Charts of an open mapping cylinder at a wall

Let `M` be the open mapping cylinder of a map of a manifold with walls to another, and suppose that
its part off the walls of the target has a conically smooth structure.  Every point of these walls
has a parametrisation by a basic whose link is a space of rays.  Off its cone-locus it is a chart of
the given structure, and it has a radial derivative.

## Main results

* `Topology.Fold.IsRays.comp`: the rays of an open part are rays of the whole cylinder.
* `Topology.Fold.IsOpenCylinder.exists_wallBasic`: the parametrisation at a point of a wall.
-/

open Set Filter Topology
open scoped NNReal ContDiff
open Topology.Conical

noncomputable section

namespace Topology.Fold

variable {n : ℕ} {V V' M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace M] {X₀ A₀ : Set V'} {X₁ U A : Set V}
  {p : V → V'} {i₀ : X₀ → M} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → M}

section Rays

variable {T Λ J : Type} [TopologicalSpace T] [TopologicalSpace Λ] {X₀' : Set V'} {s₀ : Set ℤˣ}
  {δ η : ℝ} {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'} {C : J → Chart (EuclideanSpace ℝ (Fin n)) V}
  {Q : J → Set ℤˣ} {S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ} {j₀ : X₀' → T}
  {j₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T} {κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T}
  {lab : ∀ j, labels (C j).sides (Q j) δ → Λ} {ver : s₀ → Λ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- The rays of an open part are rays of the whole open mapping cylinder. -/
theorem IsRays.comp (h : IsRays j₀ j₁ s₀ c₀ C Q S δ η κ lab ver) {ι : T → M}
    (hι : IsOpenEmbedding ι) (h₀ : ∀ x, ∃ h, ι (j₀ x) = i₀ ⟨x, h⟩) (h₁ : ∀ z, ι (j₁ z) = i₁ z) :
    IsRays i₀ i₁ s₀ c₀ C Q S δ η (ι ∘ κ) lab ver where
  isOpenEmbedding := hι.comp h.isOpenEmbedding
  isOpenEmbedding_lab := h.isOpenEmbedding_lab
  union_eq := h.union_eq
  lab_eq j l w := (h.lab_eq j l w).imp fun h' e => (congrArg ι e).trans (h₁ _)
  ver_eq σ w := by
    obtain ⟨h', e⟩ := h.ver_eq σ w
    obtain ⟨h'', e'⟩ := h₀ ⟨_, h'⟩
    exact ⟨h'', (congrArg ι e).trans e'⟩
  mem_nhds := h.mem_nhds

end Rays

/-- **The parametrisation at a point of a wall** of the target.  It is a chart of the structure off
the walls, and it has a radial derivative that takes each value finitely often. -/
theorem IsOpenCylinder.exists_wallBasic [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hp : IsFoldMap n X₀ A₀ X₁ U A p)
    (T : ConicallySmoothStratifiedSpace) {ι : T.carrier → M} (hι : IsOpenEmbedding ι)
    {j₀ : (X₀ \ A₀ : Set V') → T.carrier}
    {j₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T.carrier} (h₀ : ∀ x, ι (j₀ x) = i₀ ⟨x, x.2.1⟩)
    (h₁ : ∀ z, ι (j₁ z) = i₁ z) (hr : ∀ x, i₀ x ∈ range ι → x.1 ∉ A₀)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    (hj₁ : ∀ φ ∈ wallCharts hW, (⟨φ.dim, φ.link, φ.str, j₁ ∘ φ.map⟩ :
      BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts)
    (hj₀ : ∀ (k : ℕ) (ψ : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone (Fin k) → T.carrier),
      IsSheetChart (U ∩ p ⁻¹' (X₀ \ A₀)) A j₀ j₁ ψ →
        (⟨n + 1, finiteStratifiedSpace (Fin k), (finiteSet (Fin k)).str, ψ⟩ :
          BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts)
    {Φ : M → V' × ℝ × V} (hΦ₀ : ∀ x, Φ (i₀ x) = (x.1, 0, 0))
    (hΦ₁ : ∀ z, Φ (i₁ z) = (p z.1.1, z.1.2, z.1.2 • z.1.1)) {b : X₀} (hb : b.1 ∈ A₀) :
    ∃ (Λ : ConicallySmoothStratifiedSpace) (η : ℝ)
      (ψ : EuclideanSpace ℝ (Fin n) × OpenCone Λ.carrier → M)
      (q : Λ.toStratifiedSpace.poset ≃o T.toStratifiedSpace.poset)
      (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × OpenCone Λ.carrier → V' × ℝ × V)
      (c : EuclideanSpace ℝ (Fin n) → V') (v : V' → EuclideanSpace ℝ (Fin n)),
      CompactSpace Λ.carrier ∧ Λ.rank = T.rank ∧ 0 < η ∧ ψ (0, OpenCone.apex) = i₀ b ∧
        IsOpenEmbedding ((basicPart n Λ.carrier η).domRestrict ψ) ∧
        (∀ u (a : ℝ≥0) x, ‖u‖ < η → 0 < a → (a : ℝ) < η → ∃ t, ψ (u, OpenCone.mk a x) = ι t ∧
          WithUpper.ofUpper (T.toStratifiedSpace.strat t) =
            q (WithUpper.ofUpper (Λ.toStratifiedSpace.strat x))) ∧
        (∀ z ∈ basicPart n Λ.carrier η, z.2 ≠ OpenCone.apex → IsChartNear ι Λ.str ψ z) ∧
        HasRadialDeriv (basicPart n Λ.carrier η) (Φ ∘ ψ) D ∧
        (∀ u, ‖u‖ < η → ∀ m, {w | D u w = m}.Finite) ∧
        ContDiffOn ℝ ∞ c (Metric.ball 0 η) ∧ ContDiffOn ℝ ∞ v (c '' Metric.ball 0 η) ∧
        ∀ u, ‖u‖ < η → v (c u) = u ∧ c u ∈ A₀ ∧ ∃ h, ψ (u, OpenCone.apex) = i₀ ⟨c u, h⟩ := by
  obtain ⟨s₀, δ₀, c₀, φ₀, J, C, δ, hc₀, hC⟩ := (hp.isFoldAt b hb).exists_isCover
    hp.contDiffOn.continuousOn hp.proper
  obtain ⟨Q, S, η, hS⟩ := hC.exists_isPolarCover
  obtain ⟨Z, hZ, hA⟩ := hp.exists_isClosed
  have hT := h.of_isOpenEmbedding hp.mapsTo hZ hA hι h₀ h₁ hr
  obtain ⟨Λ, κ, q, lab, ver, hΛ, hrk, hκ, hq, hκc⟩ := hS.exists_isRays hp T hT hW hWA hj₁ hj₀
  have hκ' := hκ.comp (i₀ := i₀) (i₁ := i₁) hι (fun x => ⟨_, h₀ x⟩) h₁
  have hwall {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ < η) : c₀ (u, 0) ∈ A₀ :=
    (hC.mem_wall _ (hS.zero_mem_sideBox hu)).2 rfl
  have hA₀ {y : V'} (hy : y ∈ A₀) : y ∈ X₀ := (hA.ge hy).1
  let γ (u : EuclideanSpace ℝ (Fin n)) : M := open Classical in
    if h : c₀ (u, 0) ∈ X₀ then i₀ ⟨_, h⟩ else i₀ b
  have hγ (u) (hu : ‖u‖ < η) : ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩ := ⟨hA₀ (hwall hu), dif_pos _⟩
  obtain ⟨D, hD, hD'⟩ := hκ'.exists_hasRadialDeriv hS hp.proper hγ hΦ₀ hΦ₁
  refine ⟨Λ, η, wallBasic η γ (ι ∘ κ), q, D, fun u => c₀ (u, 0), fun y => (φ₀ y).1, hΛ, hrk, hS.pos,
    ?_, hκ'.isOpenEmbedding_wallBasic hS hp.mapsTo h hγ, fun u a x hu ha haη => ?_,
    fun z hz hz' => isChartNear_wallBasic hκc hz hz', hD, hD', ?_, ?_, fun u hu => ⟨?_, hwall hu,
      hγ u hu⟩⟩
  · obtain ⟨h', e⟩ := hγ 0 (by simpa using hS.pos)
    exact e.trans (congrArg i₀ (Subtype.ext hc₀))
  · exact ⟨_, wallBasic_mk u ha x, hq _ _⟩
  · exact hC.isBoxChart.contDiffOn.comp (f := fun u : EuclideanSpace ℝ (Fin n) => (u, (0 : ℝ)))
      (by fun_prop) fun u hu => (hS.zero_mem_sideBox (by simpa using hu)).1
  · refine hC.isBoxChart.contDiffOn_inv.fst.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hS.zero_mem_sideBox (by simpa using hu), rfl⟩
  · exact congrArg Prod.fst (hC.isBoxChart.left_inv _ (hS.zero_mem_sideBox hu))

end Topology.Fold
