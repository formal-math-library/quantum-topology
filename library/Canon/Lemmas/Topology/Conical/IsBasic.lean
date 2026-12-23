/-
Basics, up to isomorphism.
-/
import Canon.Lemmas.Topology.Conical.BasicImage
import Canon.Lemmas.Topology.Conical.BasicSpace
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.Pruned

/-!
# Basics are the spaces `ℝⁿ × C(L)`

A conically smooth stratified space has a chart onto the whole space exactly when a space of the
form `ℝⁿ × C(L)`, for a compact conically smooth stratified space `L`, embeds onto it.

## Main definitions

* `Topology.ConicallySmoothStratifiedSpace.euclideanCone n L`: the space `ℝⁿ × C(L)`.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.isBasic_iff_exists_euclideanCone`
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel

/-- A space keeps its charts when its strata are compared in a larger poset. -/
theorem ConicallySmoothStructure.exists_of_injective_monotone {C P Q : Type} [TopologicalSpace C]
    [T2Space C] [ParacompactSpace C] [PartialOrder P] [PartialOrder Q] [Finite P]
    {s : C(C, WithUpper P)}
    {hs : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (s x))}
    {t : C(C, WithUpper Q)}
    {ht : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (t x))}
    (a : ConicallySmoothStructure ⟨C, P, s, hs⟩) {u : P → Q} (hu : Monotone u)
    (hi : Function.Injective u)
    (hut : ∀ x, t x = WithUpper.toUpper (u (WithUpper.ofUpper (s x))))
    {r : ℕ∞} (hr : StratifiedSpace.HasRank ⟨C, Q, t, ht⟩ r) :
    ∃ c : ConicallySmoothStructure ⟨C, Q, t, ht⟩, ∀ φ ∈ a.charts,
      (⟨φ.dim, φ.link, φ.str, φ.map⟩ : BasicChart ConicallySmoothStructure ⟨C, Q, t, ht⟩) ∈
        c.charts := by
  have hid : IsStratifiedOpenEmbedding s t id := by
    refine ⟨.id, ⟨ContinuousMap.id _, ⟨fun p => WithUpper.toUpper (u (WithUpper.ofUpper p)),
      continuous_of_monotone_of_finite fun _ _ h => hu h⟩, hut⟩, rfl, fun p _ q _ h => ?_⟩
    exact WithUpper.ofUpper.injective (hi (WithUpper.toUpper.injective h))
  have har : a.1 ≤ r := a.2.hasRank.le_of_strictMono hr (hu.strictMono_of_injective hi)
  let A₀ : Set (BasicChart (upTo r).Str ⟨C, Q, t, ht⟩) :=
    {ψ | (⟨ψ.dim, ψ.link, toStructure r ψ.str, ψ.map⟩ :
      BasicChart ConicallySmoothStructure ⟨C, P, s, hs⟩) ∈ a.charts}
  have hmem : ∀ φ ∈ a.charts, ∃ ψ ∈ A₀, BasicChart.mapStr (fun _ => toStructure r) ψ =
      (⟨φ.dim, φ.link, φ.str, φ.map⟩ :
        BasicChart ConicallySmoothStructure ⟨C, Q, t, ht⟩) := by
    rintro ⟨n, L, b, f⟩ hφ
    obtain ⟨b, rfl⟩ := exists_toStructure_eq r b ((a.rank_lt_of_mem hφ).trans_le har)
    exact ⟨⟨n, L, b, f⟩, hφ, rfl⟩
  have hA : (upTo r).IsPreAtlas r ⟨C, Q, t, ht⟩ A₀ := by
    refine ⟨fun ψ hψ => a.compactSpace_link hψ, fun ψ _ => rank_lt_upTo r ψ.str,
      fun ψ hψ => hid.comp (a.isStratifiedOpenEmbedding_map hψ), ?_, fun φ hφ ψ hψ g hg =>
        (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1 (a.transition hφ hψ g hg)⟩
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun z v hz hv => ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact (a.isOpenEmbedding_map hψ).isOpen_range
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ :=
        a.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open hz hv
      obtain ⟨ψ, hψ, h⟩ := hmem φ hφ
      have h' : range ψ.map = range φ.map := congrArg (fun χ => range (BasicChart.map χ)) h
      exact ⟨_, mem_image_of_mem _ hψ, h' ▸ hx, h' ▸ hsub⟩
  choose φ hφ hx using fun x => a.exists_mem_range_map x
  obtain ⟨A, hA₀⟩ := exists_atlas_superset hr (isCZeroStratified_of_basics (M := ⟨C, Q, t, ht⟩)
    (fun x => ⟨(φ x).dim, (φ x).link, (φ x).str, (φ x).map⟩)
    (fun x => a.compactSpace_link (hφ x)) (fun x => a.isOpenEmbedding_map (hφ x)) hx
    fun x z z' => by
      obtain ⟨-, G, hG, hinj⟩ := a.isStratifiedOpenEmbedding_map (hφ x)
      have hc : ∀ z, s ((φ x).map z) = G.base ((φ x).link.openConeStrat z.2) := fun z =>
        hG ▸ G.comm z
      show t ((φ x).map z) = t ((φ x).map z') ↔ _
      rw [hut, hut, hc, hc]
      exact ⟨fun h => hinj ⟨z, rfl⟩ ⟨z', rfl⟩
        (WithUpper.ofUpper.injective (hi (WithUpper.toUpper.injective h))), fun h => by rw [h]⟩) hA
  exact ⟨⟨r, A⟩, fun φ hφ => (hmem φ hφ).imp fun ψ hψ => ⟨hA₀ hψ.1, hψ.2⟩⟩

namespace ConicallySmoothStratifiedSpace

/-- The space `ℝⁿ × C(L)` for a compact conically smooth stratified space `L` of finite rank, with
the conically smooth structure that contains its identity as a chart. -/
def euclideanCone (n : ℕ) (L : ConicallySmoothStratifiedSpace) [CompactSpace L.carrier]
    [hL : Fact (L.rank ≠ ⊤)] : ConicallySmoothStratifiedSpace :=
  ⟨StratifiedSpace.basic n L.toStratifiedSpace, (L.str.exists_basic hL.out n).choose⟩

theorem identityChart_mem_euclideanCone (n : ℕ) (L : ConicallySmoothStratifiedSpace)
    [CompactSpace L.carrier] [hL : Fact (L.rank ≠ ⊤)] :
    (⟨n, L.toStratifiedSpace, L.str, id⟩ :
      BasicChart ConicallySmoothStructure (euclideanCone n L).toStratifiedSpace) ∈
        (euclideanCone n L).charts :=
  (L.str.exists_basic hL.out n).choose_spec

/-- **A basic is a space of the form `ℝⁿ × C(L)`**, for a compact conically smooth stratified space
`L` of finite rank: the basics are the images of these spaces under embeddings onto them, which are
isomorphisms onto their images. -/
theorem isBasic_iff_exists_euclideanCone (X : ConicallySmoothStratifiedSpace) : X.IsBasic ↔
    ∃ (n : ℕ) (L : ConicallySmoothStratifiedSpace) (_ : CompactSpace L.carrier)
      (_ : Fact (L.rank ≠ ⊤)) (f : (euclideanCone n L).carrier → X.carrier),
      IsConicallySmoothOpenEmbedding f ∧ Function.Surjective f := by
  constructor
  · rintro ⟨φ₀, hφ₀, hsurj⟩
    obtain ⟨⟨n, L, b, m⟩, hφ, hs, hrange⟩ := X.str.exists_chart_surjective hφ₀
    have hco : CompactSpace L.carrier := X.str.compactSpace_link hφ
    obtain ⟨he, G, hG, hinj⟩ := X.str.isStratifiedOpenEmbedding_map hφ
    let v : WithBot L.poset → X.toStratifiedSpace.poset := fun q =>
      WithUpper.ofUpper (G.base (WithUpper.toUpper q))
    have hv : Monotone v := fun _ _ h => monotone_of_continuous_withUpper G.base.continuous h
    have hsc : ∀ q : WithUpper (WithBot L.poset),
        q ∈ range (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L) := fun q => by
      obtain ⟨c, hc⟩ := L.surjective_openConeStrat hs q
      exact ⟨(0, c), hc⟩
    have hvi : Function.Injective v := fun p q h =>
      WithUpper.toUpper.injective (hinj (hsc _) (hsc _) (WithUpper.ofUpper.injective h))
    let w : L.poset → X.toStratifiedSpace.poset := fun l => v l
    let u : L.poset → range w := rangeFactorization w
    have hu : Monotone u := fun _ _ h => hv (WithBot.coe_le_coe.2 h)
    have hui : Function.Injective u := fun p q h =>
      WithBot.coe_injective (hvi (congrArg Subtype.val h))
    have hfin : Finite L.poset := Set.finite_univ_iff.1
      ((b.finite_range_strat.image WithUpper.ofUpper).subset fun q _ => by
        obtain ⟨z, hz⟩ := hs (WithUpper.toUpper q)
        exact ⟨_, mem_range_self z, congrArg WithUpper.ofUpper hz⟩)
    have ht : Continuous fun x => WithUpperSet.toUpperSet (u (WithUpper.ofUpper (L.strat x))) :=
      WithUpperSet.continuous_toUpperSet_iff.2 fun x =>
        (L.eventually_strat_le x).mono fun _ h => hu h
    let M : StratifiedSpace := ⟨L.carrier, range w, ⟨_, WithUpperSet.continuous_toUpper ht⟩, ht⟩
    have hfinM : Finite M.poset := inferInstanceAs (Finite (range w))
    obtain ⟨r, hr⟩ := M.exists_hasRank
    obtain ⟨c, hc⟩ := b.exists_of_injective_monotone hu hui (fun _ => rfl) hr
    have hbc := smoothOn_id_of_compatible b c (fun φ hφ χ hχ l U h =>
      smoothOn_transition c (hc φ hφ) hχ l U h) (EuclideanSpace ℝ (Fin n)) univ
    have hcb := smoothOn_id_of_compatible c b (fun φ hφ χ hχ l U h =>
      smoothOn_transition c hφ (hc χ hχ) l U h) (EuclideanSpace ℝ (Fin n)) univ
    -- the strata of the cone on `M` in the poset of `X`
    let v' : WithBot (range w) → X.toStratifiedSpace.poset :=
      WithBot.recBotCoe (v ⊥) Subtype.val
    have hv' : ∀ p q, v' p ≤ v' q ↔ p ≤ q := by
      intro p q
      induction p using WithBot.recBotCoe with
      | bot =>
        refine iff_of_true ?_ bot_le
        induction q using WithBot.recBotCoe with
        | bot => exact le_rfl
        | coe q =>
          obtain ⟨_, l, rfl⟩ := q
          exact hv bot_le
      | coe p =>
        induction q using WithBot.recBotCoe with
        | bot =>
          obtain ⟨_, l, rfl⟩ := p
          exact iff_of_false (fun h => WithBot.coe_ne_bot (hvi (le_antisymm h (hv bot_le))))
            fun h => WithBot.coe_ne_bot (le_bot_iff.1 h)
        | coe q => exact (WithBot.coe_le_coe (a := p) (b := q)).symm
    have hcomm : ∀ z, X.toStratifiedSpace.strat (m z) =
        WithUpper.toUpper (v' (WithUpper.ofUpper (M.openConeStrat z.2))) := fun z => by
      have h : X.toStratifiedSpace.strat (m z) = G.base (L.openConeStrat z.2) :=
        (congrArg X.toStratifiedSpace.strat (congrFun hG z)).symm.trans (G.comm z)
      rw [h]
      rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, x, ht, h⟩ <;> rw [h]
      · rfl
      · rw [L.openConeStrat_mk ht.ne', M.openConeStrat_mk ht.ne']
        rfl
    have hct : Fact ((⟨M, c⟩ : ConicallySmoothStratifiedSpace).rank ≠ ⊤) := ⟨c.2.hasRank.ne_top⟩
    have hfinW : Finite (euclideanCone n ⟨M, c⟩).toStratifiedSpace.poset :=
      inferInstanceAs (Finite (Option (range w)))
    have hmem := identityChart_mem_euclideanCone n ⟨M, c⟩
    refine ⟨n, ⟨M, c⟩, hco, hct, m, isConicallySmoothOpenEmbedding_of_localInverse
      (isConicallySmoothMap_of_cover ⟨⟨m, he.continuous⟩, ⟨fun p => WithUpper.toUpper (v'
        (WithUpper.ofUpper p)), continuous_of_monotone_of_finite fun p q h => (hv' _ _).2 h⟩, hcomm⟩
        rfl fun x => ⟨_, hmem, _, hφ, ⟨x, rfl⟩, id, rfl, hcb⟩) he (fun x x' h => ?_)
      fun x => ⟨_, hmem, _, hφ, univ, id, isOpen_univ, ⟨x, mem_univ x, rfl⟩, fun _ _ => rfl,
        hbc⟩, range_eq_univ.1 (hrange.trans hsurj)⟩
    exact (hv' _ _).1 ((hcomm x).symm.trans_le (h.trans_eq (hcomm x')))
  · rintro ⟨n, L, _, _, f, hf, hs⟩
    exact (hf.isOpenEmbeddingFamily (Fin 0 → ℝ)).isBasic_of_surjective
      ⟨_, identityChart_mem_euclideanCone n L, range_id⟩ hs

end ConicallySmoothStratifiedSpace

end Topology
