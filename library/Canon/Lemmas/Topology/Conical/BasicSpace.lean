/-
Basics as conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic

/-!
# Basics as conically smooth stratified spaces

The basic `ℝⁿ × C(L)` on a compact conically smooth stratified space `L` is a conically smooth
stratified space, and its identity is a chart.

## Main results

* `Topology.ConicallySmoothStructure.exists_basic`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel

/-- The basic `ℝⁿ × C(L)` on a compact stratified space `L` as a stratified space. -/
abbrev StratifiedSpace.basic (n : ℕ) (L : StratifiedSpace.{0}) [CompactSpace L.carrier] :
    StratifiedSpace.{0} where
  carrier := EuclideanSpace ℝ (Fin n) × OpenCone L.carrier
  poset := WithBot L.poset
  paracompactSpace := ConicallySmoothStructure.paracompactSpace_prod_openCone _
  strat := StratifiedSpace.basicStrat _ L
  continuous_toUpperSet := L.continuous_toUpperSet_openConeStrat.comp continuous_snd

/-- The depth of a basic is one more than that of the link. -/
theorem StratifiedSpace.HasRank.basic {L : StratifiedSpace.{0}} [CompactSpace L.carrier] {r : ℕ∞}
    (h : L.HasRank r) (n : ℕ) : (StratifiedSpace.basic n L).HasRank (r + 1) := by
  intro k
  constructor
  · rintro ⟨c, rfl⟩
    rcases Nat.eq_zero_or_pos c.length with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact zero_lt_one.trans_le le_add_self
    have hne : ∀ i : Fin c.length, c i.succ ≠ (⊥ : WithBot L.poset) := fun i =>
      (lt_of_le_of_lt bot_le (c.strictMono i.succ_pos)).ne'
    have := (h (c.length - 1)).1 ⟨LTSeries.mk (c.length - 1)
      (fun i => WithBot.unbot (c (Fin.cast (by omega) i : Fin c.length).succ) (hne _))
      fun i j hij => WithBot.coe_lt_coe.1 <| by
        simpa using c.strictMono (Fin.succ_lt_succ_iff.2 (by simpa using hij)), rfl⟩
    rw [← Nat.sub_add_cancel hpos, Nat.cast_succ]
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).2 this
  · intro hk
    rcases k with _ | k
    · exact ⟨RelSeries.singleton _ (⊥ : WithBot L.poset), rfl⟩
    · rw [Nat.cast_succ] at hk
      obtain ⟨c, rfl⟩ := (h k).2 ((ENat.add_lt_add_iff_right ENat.one_ne_top).1 hk)
      exact ⟨(c.map (WithBot.some : L.poset → WithBot L.poset)
        fun _ _ h => WithBot.coe_lt_coe.2 h).cons ⊥ (WithBot.bot_lt_coe _),
        by simp [RelSeries.cons, LTSeries.map]⟩

/-- Conically smooth open embeddings of basics compose. -/
theorem isSmoothOpenEmbedding_comp {K L M : StratifiedSpace.{0}} {a : ConicallySmoothStructure K}
    {b : ConicallySmoothStructure L} {c : ConicallySmoothStructure M} {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × OpenCone K.carrier → F × OpenCone L.carrier}
    {g : F × OpenCone L.carrier → G × OpenCone M.carrier}
    (hg : conicallySmoothLevel.IsSmoothOpenEmbedding b c F G g)
    (hf : conicallySmoothLevel.IsSmoothOpenEmbedding a b E F f) :
    conicallySmoothLevel.IsSmoothOpenEmbedding a c E G (g ∘ f) := by
  have : Nonempty (E × OpenCone K.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (F × OpenCone L.carrier) := ⟨(0, OpenCone.apex)⟩
  have hf' := Function.leftInverse_invFun hf.1.injective
  have hg' := Function.leftInverse_invFun hg.1.injective
  refine ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1 (mapsTo_univ _ _), fun h hh => ?_⟩
  refine (((hf.2.2 _ hf').comp ((hg.2.2 _ hg').mono (range_comp_subset_range f g)) ?_)).congr ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (hg' (f x)).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact (hh x).trans ((congrArg _ (hg' (f x))).trans (hf' x)).symm

/-- A map of basics over conically smooth open embeddings is one itself. -/
theorem isSmoothOpenEmbedding_of_comp {K L M : StratifiedSpace.{0}} {a : ConicallySmoothStructure K}
    {b : ConicallySmoothStructure L} {c : ConicallySmoothStructure M} {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × OpenCone K.carrier → F × OpenCone L.carrier}
    {g : F × OpenCone L.carrier → G × OpenCone M.carrier}
    (hg : conicallySmoothLevel.IsSmoothOpenEmbedding b c F G g)
    (hf : conicallySmoothLevel.IsSmoothOpenEmbedding a c E G (g ∘ f)) :
    conicallySmoothLevel.IsSmoothOpenEmbedding a b E F f := by
  have : Nonempty (E × OpenCone K.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (F × OpenCone L.carrier) := ⟨(0, OpenCone.apex)⟩
  have hg' := Function.leftInverse_invFun hg.1.injective
  refine ⟨.of_comp f hg.1 hf.1, ?_, fun h hh => ?_⟩
  · exact ((hg.2.2 _ hg').comp hf.2.1 fun x _ => ⟨f x, rfl⟩).congr fun x _ => (hg' (f x)).symm
  · refine ((hf.2.2 (h ∘ Function.invFun g) fun x => ?_).comp (hg.2.1.mono (subset_univ (range f)))
      ?_).congr fun y _ => (congrArg h (hg' y)).symm
    · exact (congrArg h (hg' (f x))).trans (hh x)
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩

namespace ConicallySmoothStructure

variable {L : StratifiedSpace.{0}} [CompactSpace L.carrier] (b : ConicallySmoothStructure L)

/-- Around each point of a basic there are small basics, conically smoothly embedded. -/
theorem exists_isSmoothOpenEmbedding_subset {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier}
    {N : Set (EuclideanSpace ℝ (Fin n) × OpenCone L.carrier)} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ (m : ℕ) (K : StratifiedSpace.{0}) (a : ConicallySmoothStructure K)
      (σ : EuclideanSpace ℝ (Fin m) × OpenCone K.carrier →
        EuclideanSpace ℝ (Fin n) × OpenCone L.carrier),
      CompactSpace K.carrier ∧ a.1 ≤ b.1 ∧
      conicallySmoothLevel.IsSmoothOpenEmbedding a b (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin n)) σ ∧
      IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin m)) K)
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin n)) L) σ ∧
      x ∈ range σ ∧ range σ ⊆ N := by
  obtain ⟨p, c⟩ := x
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, z, ht, rfl⟩
  · obtain ⟨r, ε, hr, hε, hsub⟩ := Conical.exists_ball_shrink_subset p (hN.mem_nhds hx)
    obtain ⟨hσ, hσs⟩ := b.isSmoothOpenEmbedding_ball_shrink p hr hε
    refine ⟨n, L, b, _, ‹_›, le_rfl, hσ, hσs, ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
    · simp only [OpenPartialHomeomorph.univBall_apply_zero, Conical.shrink_apex]
    · rintro _ ⟨w, rfl⟩
      exact hsub w
  · obtain ⟨η, hη, v, rfl⟩ := b.exists_locus_chart z
    have := b.compactSpace_link hη
    let e : EuclideanSpace ℝ (Fin (n + (1 + η.dim))) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨hσ, hσs⟩ := b.isSmoothOpenEmbedding_coneChart_comp hη e
    have hmem : (fun w : EuclideanSpace ℝ (Fin (n + (1 + η.dim))) × OpenCone η.link.carrier =>
        η.coneChart (EuclideanSpace ℝ (Fin n)) (e w.1, w.2))
          (e.symm (p, Real.log t, v), OpenCone.apex) =
        (p, OpenCone.mk t (η.map (v, OpenCone.apex))) := by
      simp only [e.apply_symm_apply, BasicChart.coneChart, Real.exp_log (NNReal.coe_pos.2 ht),
        Real.toNNReal_coe]
    obtain ⟨r, ε, hr, hε, hsub⟩ := Conical.exists_ball_shrink_subset (e.symm (p, Real.log t, v))
      ((hN.preimage hσ.1.continuous).mem_nhds (hmem.symm ▸ hx : _ ∈ N))
    obtain ⟨hτ, hτs⟩ := η.str.isSmoothOpenEmbedding_ball_shrink (e.symm (p, Real.log t, v)) hr hε
    refine ⟨_, η.link, η.str, _, ‹_›, (b.rank_lt_of_mem hη).le, isSmoothOpenEmbedding_comp hσ hτ,
      hσs.comp hτs, ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
    · rw [← hmem]
      simp only [Function.comp_apply, OpenPartialHomeomorph.univBall_apply_zero,
        Conical.shrink_apex]
    · rintro _ ⟨w, rfl⟩
      exact hsub w

/-- **A basic is a conically smooth stratified space**, and its identity is a chart. -/
theorem exists_basic (htop : b.1 ≠ ⊤) (n : ℕ) : ∃ a : ConicallySmoothStructure (StratifiedSpace.basic n L),
    (⟨n, L, b, id⟩ : BasicChart ConicallySmoothStructure (StratifiedSpace.basic n L)) ∈
      a.charts := by
  obtain ⟨r, hr⟩ : ∃ r, r = b.1 + 1 := ⟨_, rfl⟩
  obtain ⟨b, rfl⟩ := exists_toStructure_eq r b (hr ▸ (ENat.lt_add_one_iff htop).2 le_rfl)
  let X := StratifiedSpace.basic n L
  let A₀ : Set (BasicChart (upTo r).Str X) := {φ | CompactSpace φ.link.carrier ∧
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map ∧
    conicallySmoothLevel.IsSmoothOpenEmbedding (toStructure r φ.str) (toStructure r b)
      (EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin n)) φ.map}
  have hpre : (upTo r).IsPreAtlas r X A₀ := by
    refine ⟨fun φ hφ => hφ.1, fun φ _ => rank_lt_upTo _ _, fun φ hφ => hφ.2.1,
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_,
      fun φ hφ ψ hψ g hg => (isSmoothOpenEmbedding_toStructure _ _ _ _ _ g).1
        (isSmoothOpenEmbedding_of_comp hψ.2.2 (hg ▸ hφ.2.2))⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hφ.2.1.1.isOpen_range
    · obtain ⟨m, K, a, σ, hK, ha, hσ, hσs, hxσ, hσu⟩ :=
        (toStructure r b).exists_isSmoothOpenEmbedding_subset hu hx
      obtain ⟨a, rfl⟩ := exists_toStructure_eq r a (hr ▸ (ENat.lt_add_one_iff htop).2 ha)
      exact ⟨_, mem_image_of_mem _ (show (⟨m, K, a, σ⟩ : BasicChart _ X) ∈ A₀ from ⟨hK, hσs, hσ⟩),
        hxσ, hσu⟩
  obtain ⟨A, hA⟩ := exists_atlas_superset (hr ▸ (toStructure r b).2.hasRank.basic n)
    (isCZeroStratified_of_basics (M := X) (fun _ => ⟨n, L, toStructure r b, id⟩) (fun _ => ‹_›)
      (fun _ => .id) (fun x => ⟨x, rfl⟩) fun _ _ _ => Iff.rfl) hpre
  exact ⟨⟨r, A⟩, ⟨n, L, b, id⟩, hA ⟨‹_›,
    ⟨.id, ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl, Function.injective_id.injOn⟩,
    .id, smoothOn_id _ _ univ, fun h hh => (smoothOn_id _ _ _).congr fun x _ => hh x⟩, rfl⟩

end ConicallySmoothStructure

end Topology
