/-
Conically smooth maps over monotone maps of posets.
-/
import Canon.Lemmas.Topology.Conical.Pruned

/-!
# Conically smooth maps over monotone maps of posets

A conically smooth map `Topology.IsConicallySmoothMap` lies over a map of posets that is continuous
for the upper topologies, as Ayala, Francis and Tanaka ask, who give a poset the closed sets
`P_{≤p}`. From a finite poset these are all monotone maps; from an infinite one there may be fewer.
Here are the same notions with monotone maps of posets throughout, that is, with maps which are
continuous for the Alexandrov topologies.

## Main definitions

* `Topology.IsOverMonotone f`: `f` is continuous and lies over a monotone map of the posets.
* `Topology.IsSmoothMapOverMonotone f`, `Topology.IsOpenEmbeddingOverMonotone f`: the conically
  smooth maps and open embeddings over monotone maps.

## Main results

* `Topology.isConicallySmoothMap_iff_overMonotone`,
  `Topology.isConicallySmoothOpenEmbedding_iff_overMonotone`: from a finite poset nothing changes.
* `Topology.isOpenEmbeddingOverMonotone_iff`: the open embeddings are families over a point.
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- A map of stratified spaces whose posets carry their Alexandrov topologies: a continuous map over
a monotone map of the posets. -/
def IsOverMonotone (f : X.carrier → Y.carrier) : Prop :=
  Continuous f ∧ ∃ b : X.toStratifiedSpace.poset →o Y.toStratifiedSpace.poset,
    ∀ x, WithUpper.ofUpper (Y.toStratifiedSpace.strat (f x)) =
      b (WithUpper.ofUpper (X.toStratifiedSpace.strat x))

/-- A conically smooth map over a monotone map of the posets: the condition in charts is that of
`Topology.IsConicallySmoothMap`. -/
def IsSmoothMapOverMonotone (f : X.carrier → Y.carrier) : Prop :=
  IsOverMonotone f ∧ IsConicallySmoothInCharts f

/-- A conically smooth open embedding over a monotone map of the posets: the conditions are those of
`Topology.IsConicallySmoothOpenEmbedding`, with monotone maps of posets throughout. -/
def IsOpenEmbeddingOverMonotone (f : X.carrier → Y.carrier) : Prop :=
  (IsSmoothMapOverMonotone f ∧ IsEmbedding f ∧
    (∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') ∧
    (∀ (W : ConicallySmoothStratifiedSpace) (g : W.carrier → X.carrier), IsOverMonotone g →
      IsSmoothMapOverMonotone (f ∘ g) → IsSmoothMapOverMonotone g) ∧
    IsStratifiedSubspace Y (range f)) ∧ IsOpenMap f

/-- A map over a map of posets that is continuous for the upper topologies lies over a monotone
map. -/
theorem isOverMonotone_of_stratifiedHom
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat) :
    IsOverMonotone F.toContinuousMap :=
  ⟨F.toContinuousMap.continuous, ⟨fun p => WithUpper.ofUpper (F.base (WithUpper.toUpper p)),
    fun _ _ h => monotone_of_continuous_withUpper F.base.continuous h⟩,
      fun x => congrArg WithUpper.ofUpper (F.comm x)⟩

/-- From a finite poset a map over a monotone map lies over one that is continuous for the upper
topologies. -/
theorem IsOverMonotone.exists_stratifiedHom [Finite X.toStratifiedSpace.poset]
    (hf : IsOverMonotone f) :
    ∃ F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
      ⇑F.toContinuousMap = f := by
  obtain ⟨hfc, b, hb⟩ := hf
  exact ⟨⟨⟨f, hfc⟩, ⟨fun p => WithUpper.toUpper (b (WithUpper.ofUpper p)),
    continuous_of_monotone_of_finite fun _ _ h => b.monotone h⟩,
      fun x => WithUpper.ofUpper.injective (hb x)⟩, rfl⟩

/-- From a finite poset the conically smooth maps are those over monotone maps of the posets. -/
theorem isConicallySmoothMap_iff_overMonotone [Finite X.toStratifiedSpace.poset] :
    IsConicallySmoothMap f ↔ IsSmoothMapOverMonotone f :=
  ⟨fun ⟨⟨F, hF⟩, h⟩ => ⟨hF ▸ isOverMonotone_of_stratifiedHom F, h⟩,
    fun ⟨hf, h⟩ => ⟨hf.exists_stratifiedHom, h⟩⟩

/-- An open embedding over a monotone map of the posets is a family of open embeddings, constant in
the parameter. -/
theorem IsOpenEmbeddingOverMonotone.isOpenEmbeddingFamily (hf : IsOpenEmbeddingOverMonotone f)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  obtain ⟨⟨⟨⟨hfc, b, hb⟩, hcharts⟩, hemb, hrefl, huniv, -⟩, hopenMap⟩ := hf
  refine isOpenEmbeddingFamily_of_universal E hcharts (.of_isEmbedding_isOpenMap hemb hopenMap)
    (fun x x' => ⟨hrefl x x', fun h => ?_⟩) fun a ha =>
      (huniv ⟨X.toStratifiedSpace, a⟩ id ⟨continuous_id, OrderHom.id, fun _ => rfl⟩
        ⟨⟨hfc, b, hb⟩, ha⟩).2
  show WithUpper.ofUpper (Y.toStratifiedSpace.strat (f x)) ≤
    WithUpper.ofUpper (Y.toStratifiedSpace.strat (f x'))
  rw [hb, hb]
  exact b.monotone h

/-- The open embeddings over monotone maps of the posets are the families over a point that lie
over such a map and reflect the order of the strata. -/
theorem isOpenEmbeddingOverMonotone_iff : IsOpenEmbeddingOverMonotone f ↔ IsOverMonotone f ∧
    (∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') ∧
    IsOpenEmbeddingFamily (Fin 0 → ℝ) fun z : (Fin 0 → ℝ) × X.carrier => f z.2 := by
  refine ⟨fun hf => ⟨hf.1.1.1, hf.1.2.2.1, hf.isOpenEmbeddingFamily _⟩, fun ⟨hb, hrefl, hf⟩ => ?_⟩
  have hopen : IsOpenEmbedding f := hf.isOpenEmbedding 0
  refine ⟨⟨⟨hb, hf.2.2.1.isConicallySmoothInCharts hopen.continuous⟩, hopen.isEmbedding, hrefl,
    fun W g hg hfg => ⟨hg, ?_⟩, isStratifiedSubspace_of_isOpen hopen.isOpen_range⟩, hopen.isOpenMap⟩
  rcases isEmpty_or_nonempty W.carrier with hW | ⟨⟨w₀⟩⟩
  · exact fun φ _ => (hW.false (φ.map (0, OpenCone.apex))).elim
  obtain ⟨k, hk⟩ := exists_inverse hf.1 fun _ => g w₀
  obtain ⟨c, hc⟩ := hfg.1.2
  have h := (hf.2.2.2 k hk).comp (hfg.2.isConicallySmoothFamilyOn (E := Fin 0 → ℝ) hfg.1.1
    fun x x' h => WithUpper.ofUpper.injective (by rw [hc, hc, h]))
    (hfg.1.1.comp continuous_snd).continuousOn fun z _ => ⟨(z.1, g z.2), rfl⟩
  have h' := h.isConicallySmoothInCharts (hg.1.congr fun w => (hk (0, g w)).symm)
  exact (funext fun w => hk (0, g w) : (fun w => k (0, f (g w))) = g) ▸ h'

/-- A conically smooth open embedding is one over a monotone map of the posets. -/
theorem IsConicallySmoothOpenEmbedding.isOpenEmbeddingOverMonotone
    (hf : IsConicallySmoothOpenEmbedding f) : IsOpenEmbeddingOverMonotone f := by
  obtain ⟨F, hF⟩ := hf.1.1.1
  exact isOpenEmbeddingOverMonotone_iff.2 ⟨hF ▸ isOverMonotone_of_stratifiedHom F, hf.1.2.2.1,
    hf.isOpenEmbeddingFamily _⟩

/-- From a finite poset the conically smooth open embeddings are those over monotone maps of the
posets. -/
theorem isConicallySmoothOpenEmbedding_iff_overMonotone [Finite X.toStratifiedSpace.poset] :
    IsConicallySmoothOpenEmbedding f ↔ IsOpenEmbeddingOverMonotone f := by
  refine ⟨fun hf => hf.isOpenEmbeddingOverMonotone, fun hf => ?_⟩
  obtain ⟨F, hF⟩ := hf.1.1.1.exists_stratifiedHom
  exact (hf.isOpenEmbeddingFamily (Fin 0 → ℝ)).isConicallySmoothOpenEmbedding F (congrFun hF)
    hf.1.2.2.1

end Topology
