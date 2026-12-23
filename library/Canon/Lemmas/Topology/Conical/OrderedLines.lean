/-
Two lines in two strata, one below the other.
-/
import Canon.Lemmas.Topology.Conical.DisjointUnion
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.IdentityChart

/-!
# Two lines with two ordered strata

The sum of two lines with the line at `false` in a stratum below that of the line at `true`,
although both are open. Its charts contain those of either line.

## Main definitions

* `Topology.Conical.linesOrdered`.
-/

open Set

noncomputable section

namespace Topology.Conical

open ConicalLevel

/-- The sum of two lines over the poset `Bool`. -/
abbrev stratifiedLines : StratifiedSpace.{0} where
  carrier := Σ _ : Bool, (euclidean 1).carrier
  poset := Bool
  paracompactSpace :=
    ConicallySmoothStratifiedSpace.paracompactSpace_sigma fun _ : Bool => euclidean 1
  strat := ⟨fun z => WithUpper.toUpper z.1,
    continuous_sigma fun _ => continuous_const⟩
  continuous_toUpperSet := continuous_sigma fun _ => continuous_const

/-- The inclusion of the line at `b`. -/
abbrev lineMk (b : Bool) : (euclidean 1).carrier → stratifiedLines.carrier :=
  fun x => ⟨b, x⟩

/-- The stratification of the line read in the stratum at `b`. -/
def lineHom (b : Bool) :
    StratifiedHom (euclidean 1).toStratifiedSpace.strat stratifiedLines.strat :=
  ⟨⟨lineMk b, continuous_sigmaMk (σ := fun _ : Bool => (euclidean 1).carrier) (i := b)⟩,
    ⟨fun _ => WithUpper.toUpper b, continuous_const⟩, fun _ => rfl⟩

theorem isStratifiedOpenEmbedding_lineMk (b : Bool) :
    IsStratifiedOpenEmbedding (euclidean 1).toStratifiedSpace.strat stratifiedLines.strat
      (lineMk b) := by
  refine ⟨IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => (euclidean 1).carrier), lineHom b, rfl, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
  rfl

theorem hasRank_lines : stratifiedLines.HasRank 2 := .of_nat (m := 2) fun n => by
  refine ⟨fun ⟨c, hc⟩ => hc ▸ LTSeries.length_lt_card (α := Bool) c, fun h => ?_⟩
  rcases n with - | - | n
  · exact ⟨RelSeries.singleton _ true, rfl⟩
  · exact ⟨(RelSeries.singleton {(a, b) : Bool × Bool | a < b} false).snoc true
      (show false < true by decide), rfl⟩
  · omega

theorem isCZeroStratified_lines : IsCZeroStratified stratifiedLines :=
  .of_openCover (fun _ : Bool => (euclidean 1).toStratifiedSpace) lineHom
    (fun b => OrderEmbedding.ofMapLEIff (fun _ => b) fun _ _ => iff_of_true le_rfl le_rfl)
    (fun _ => (euclidean 1).str.2.isCZeroStratified)
    (fun _ => IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => (euclidean 1).carrier))
    (fun _ _ => rfl) fun z => ⟨z.1, z.2, rfl⟩

/-- The charts of either line, read in the two ordered strata. -/
def lineCharts : Set (BasicChart (upTo 2).Str stratifiedLines) :=
  {ψ | ∃ (b : Bool) (f : EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier →
      (euclidean 1).carrier),
    (⟨ψ.dim, ψ.link, toStructure 2 ψ.str, f⟩ :
      BasicChart ConicallySmoothStructure (euclidean 1).toStratifiedSpace) ∈ (euclidean 1).charts ∧
    ψ.map = fun z => ⟨b, f z⟩}

theorem isPreAtlas_lineCharts : (upTo 2).IsPreAtlas 2 stratifiedLines lineCharts := by
  refine ⟨?_, fun φ _ => rank_lt_upTo _ _, ?_, ?_, ?_⟩
  · rintro φ ⟨b, f, hf, -⟩
    exact (euclidean 1).str.compactSpace_link hf
  · rintro φ ⟨b, f, hf, h⟩
    rw [h]
    exact (isStratifiedOpenEmbedding_lineMk b).comp
      ((euclidean 1).str.isStratifiedOpenEmbedding_map hf)
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨φ, ⟨b, f, hf, h⟩, rfl⟩
      show IsOpen (range φ.map)
      rw [h]
      exact ((IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => (euclidean 1).carrier)).comp
        ((euclidean 1).str.isOpenEmbedding_map hf)).isOpen_range
    · rintro ⟨b, x⟩ u hxu hu
      obtain ⟨_, ⟨⟨n, L, a, f⟩, hf, rfl⟩, ⟨w, hw⟩, hsub⟩ :=
        (euclidean 1).str.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open
          (show x ∈ Sigma.mk b ⁻¹' u from hxu) (hu.preimage continuous_sigmaMk)
      obtain ⟨a', rfl⟩ := exists_toStructure_eq 2 a
        (((euclidean 1).str.rank_lt_of_mem hf).trans (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ)))
      refine ⟨_, ⟨⟨n, L, a', fun z => ⟨b, f z⟩⟩, ⟨b, f, hf, rfl⟩, rfl⟩,
        ⟨w, congrArg (Sigma.mk b) hw⟩, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hsub ⟨z, rfl⟩
  · rintro φ ⟨b, f, hf, h⟩ ψ ⟨c, k, hk, h'⟩ g hg
    rw [h, h'] at hg
    obtain rfl : c = b := congrArg Sigma.fst (congrFun hg (0, OpenCone.apex))
    exact (isSmoothOpenEmbedding_toStructure _ _ _ _ _ g).1
      ((euclidean 1).str.transition hf hk g (funext fun z =>
        sigma_mk_injective (β := fun _ : Bool => (euclidean 1).carrier) (congrFun hg z)))

theorem exists_linesOrdered :
    ∃ A : (upTo 2).Atlas 2 stratifiedLines, lineCharts ⊆ A.charts :=
  exists_atlas_superset hasRank_lines isCZeroStratified_lines isPreAtlas_lineCharts

/-- Two lines in two strata, that at `false` below that at `true`. -/
def linesOrdered : ConicallySmoothStratifiedSpace :=
  ⟨_, 2, exists_linesOrdered.choose⟩

/-- A chart of the line followed by the inclusion at `b` is a chart of the two ordered lines. -/
theorem push_mem_linesOrdered (b : Bool) {n : ℕ} {L : StratifiedSpace.{0}}
    {a : ConicallySmoothStructure L}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → (euclidean 1).carrier}
    (hf : (⟨n, L, a, f⟩ : BasicChart ConicallySmoothStructure
      (euclidean 1).toStratifiedSpace) ∈ (euclidean 1).charts) :
    (⟨n, L, a, fun z => ⟨b, f z⟩⟩ : BasicChart ConicallySmoothStructure
      linesOrdered.toStratifiedSpace) ∈ linesOrdered.charts := by
  obtain ⟨a', rfl⟩ := exists_toStructure_eq 2 a
    (((euclidean 1).str.rank_lt_of_mem hf).trans (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ)))
  refine ⟨⟨n, L, a', fun z => ⟨b, f z⟩⟩, exists_linesOrdered.choose_spec ?_, rfl⟩
  exact ⟨b, f, hf, rfl⟩

/-- The identity coordinates of the line at `b`, with any link without points of small rank, are
a chart of the two ordered lines. -/
theorem identityChart_mem_linesOrdered (b : Bool) {L : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure L) (hL : IsEmpty L.carrier) (ha : a.1 < 2) :
    (⟨1, L, a, fun z => ⟨b, z.1⟩⟩ : BasicChart ConicallySmoothStructure
      linesOrdered.toStratifiedSpace) ∈ linesOrdered.charts := by
  let τ : BasicChart ConicallySmoothStructure linesOrdered.toStratifiedSpace :=
    ⟨1, L, a, fun z => lineMk b z.1⟩
  have : IsEmpty τ.link.carrier := hL
  have hemb : IsOpenEmbedding τ.map :=
    ((IsOpenEmbedding.sigmaMk (σ := fun _ : Bool => (euclidean 1).carrier) (i := b))).comp
      (Homeomorph.prodUnique _ _).isOpenEmbedding
  refine linesOrdered.str.mem_charts_of_local τ inferInstance ha
    ⟨hemb, ⟨⟨τ.map, hemb.continuous⟩, ⟨fun _ => WithUpper.toUpper b, continuous_const⟩,
      fun _ => rfl⟩, rfl, ?_⟩ fun z => ⟨_, push_mem_linesOrdered b (identityChart_mem_euclidean 1),
        univ, fun w => (w.1, OpenCone.apex), fun w => (w.1, OpenCone.apex), isOpen_univ,
        mem_univ _, ?_, fun w _ => rfl, ?_, fun w _ => rfl⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    exact congrArg (fun c => (StratifiedSpace.basicStrat _ τ.link) (x.1, c))
      (Subsingleton.elim x.2 y.2)
  · exact smoothOn_of_contDiffOn _ _ isOpen_univ contDiff_id.contDiffOn
  · exact (smoothOn_of_contDiffOn _ _ isOpen_univ contDiff_id.contDiffOn).mono (subset_univ _)

end Topology.Conical
