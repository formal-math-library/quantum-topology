/-
Open embeddings take basics to basics.
-/
import Canon.Lemmas.Topology.Conical.Family
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.MetStrata
import Canon.Lemmas.Topology.Conical.OneStratumExamples

/-!
# Open embeddings take basics to basics

A basic is connected, so a family of open embeddings compares all its strata as they are, and a
chart onto the basic whose link meets all its strata composes with it to a chart of the target.

## Main results

* `Topology.IsOpenEmbeddingFamily.strat_le_iff_of_isBasic`
* `Topology.IsOpenEmbeddingFamily.comp_chart_mem`
* `Topology.IsOpenEmbeddingFamily.exists_chart_range_eq`
* `Topology.IsOpenEmbeddingFamily.isBasic_of_surjective`
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- A family compares all strata of a basic as its source does. -/
theorem IsOpenEmbeddingFamily.strat_le_iff_of_isBasic (hX : X.IsBasic) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) (t : E) (x x' : X.carrier) :
    Y.toStratifiedSpace.strat (f (t, x)) ≤ Y.toStratifiedSpace.strat (f (t, x')) ↔
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x' := by
  obtain ⟨φ, hφ, h⟩ := hX
  exact hf.strat_le_iff t ((ConicallySmoothStratifiedSpace.isPreconnected_range_chart
    hφ).subset_connectedComponent (h ▸ mem_univ x) (h ▸ mem_univ x'))

/-- A chart onto the whole space whose link meets all its strata composes with an open embedding
to a chart. -/
theorem IsOpenEmbeddingFamily.comp_chart_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbeddingFamily E f)
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    (hs : Function.Surjective φ.link.strat) (hcov : range φ.map = univ) :
    (⟨φ.dim, φ.link, φ.str, fun z => f (0, φ.map z)⟩ :
      BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts := by
  have hfin : CompactSpace φ.link.carrier := X.str.compactSpace_link hφ
  obtain ⟨he, F, hF, hFi⟩ := X.str.isStratifiedOpenEmbedding_map hφ
  have hFx : ∀ z, X.toStratifiedSpace.strat (φ.map z) = F.base (φ.link.openConeStrat z.2) :=
    fun z => hF ▸ F.comm z
  have hsc := φ.link.surjective_openConeStrat hs
  choose c hc using hsc
  let ψ : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier → Y.carrier :=
    fun z => f (0, φ.map z)
  have hψ : IsOpenEmbedding ψ := (hf.isOpenEmbedding 0).comp he
  have hle : ∀ z z', Y.toStratifiedSpace.strat (ψ z) ≤ Y.toStratifiedSpace.strat (ψ z') ↔
      F.base (φ.link.openConeStrat z.2) ≤ F.base (φ.link.openConeStrat z'.2) := fun z z' => by
    rw [← hFx, ← hFx]
    exact hf.strat_le_iff_of_isBasic ⟨φ, hφ, hcov⟩ 0 _ _
  let v : WithUpper (WithBot φ.link.poset) → WithUpper Y.toStratifiedSpace.poset :=
    fun w => Y.toStratifiedSpace.strat (ψ (0, c w))
  have hv : Monotone v := fun u w h => (hle _ _).2 (by
    rw [hc, hc]
    exact monotone_of_continuous_withUpper F.base.continuous h)
  have hvi : Function.Injective v := fun u w h => by
    have h₁ := (hle (0, c u) (0, c w)).1 h.le
    have h₂ := (hle (0, c w) (0, c u)).1 h.ge
    rw [hc, hc] at h₁ h₂
    exact hFi ⟨(0, c u), hc u⟩ ⟨(0, c w), hc w⟩ (le_antisymm h₁ h₂)
  have : Finite φ.link.poset := Set.finite_univ_iff.1
    ((φ.str.finite_range_strat.image WithUpper.ofUpper).subset fun q _ => by
      obtain ⟨z, hz⟩ := hs (WithUpper.toUpper q)
      exact ⟨_, mem_range_self z, congrArg WithUpper.ofUpper hz⟩)
  have : Finite (WithBot φ.link.poset) := inferInstanceAs (Finite (Option φ.link.poset))
  have hrank : φ.str.1 < Y.str.1 := φ.str.rank_lt_of_strictMono φ.str.2.hasRank.ne_top Y.str.2.hasRank
    (Monotone.strictMono_of_injective
      (f := fun w => WithUpper.ofUpper (v (WithUpper.toUpper w))) (fun _ _ h => hv h)
      fun u w h => WithUpper.toUpper.injective (hvi (WithUpper.ofUpper.injective h)))
  refine Y.str.mem_charts_of_local ⟨φ.dim, φ.link, φ.str, ψ⟩ hfin hrank
    ⟨hψ, ⟨⟨ψ, hψ.continuous⟩, ⟨v, continuous_of_monotone_of_finite hv⟩, fun z => ?_⟩, rfl,
      hvi.injOn⟩ fun z => ?_
  · show Y.toStratifiedSpace.strat (ψ z) = v (φ.link.openConeStrat z.2)
    refine le_antisymm ((hle _ _).2 ?_) ((hle _ _).2 ?_) <;> rw [hc]
  · obtain ⟨β, hβ, hzβ⟩ := Y.str.exists_mem_range_map (ψ z)
    obtain ⟨k, hk⟩ := exists_inverse hf.1 fun _ => φ.map z
    have : Nonempty (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have := Y.str.compactSpace_link hβ
    obtain ⟨-, -, hfs, hfk⟩ := hf
    refine ⟨β, hβ, ψ ⁻¹' range β.map, fun w => Function.invFun β.map (ψ w),
      fun w => Function.invFun φ.map (k (0, β.map w)),
      (Y.str.isOpenEmbedding_map hβ).isOpen_range.preimage hψ.continuous, hzβ, ?_,
      fun w hw => Function.invFun_eq hw, ?_, ?_⟩
    · have h0 : ∀ w, φ.prodMap E w = (0, φ.map (w.1.2, w.2)) := fun w =>
        Prod.ext (Subsingleton.elim _ _) rfl
      refine ((hfs φ hφ β hβ (fun w => Function.invFun β.map (ψ (w.1.2, w.2))) fun w hw => ?_).comp
        (Conical.smoothOn_base φ.str (U := ψ ⁻¹' range β.map)
          (u := fun p : EuclideanSpace ℝ (Fin φ.dim) => ((0 : E), p))
          isOpen_univ (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _))
        fun w hw => ⟨mem_univ _, hw⟩).congr fun w _ => rfl
      rw [Function.comp_apply, Function.comp_apply, h0]
      refine Function.invFun_eq ?_
      show f (0, φ.map (w.1.2, w.2)) ∈ range β.map
      rw [← h0]
      exact hw.2
    · have h0 : ∀ w, β.prodMap E w = (0, β.map (w.1.2, w.2)) := fun w =>
        Prod.ext (Subsingleton.elim _ _) rfl
      refine ((hfk k hk β hβ φ hφ (fun w => Function.invFun φ.map (k (β.prodMap E w)))
        fun w hw => Function.invFun_eq hw.2).comp
        (Conical.smoothOn_base β.str (U := β.map ⁻¹' (ψ '' (ψ ⁻¹' range β.map)))
          (u := fun p : EuclideanSpace ℝ (Fin β.dim) => ((0 : E), p))
          isOpen_univ (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _))
        fun w hw => ?_).congr fun w _ => ?_
      · obtain ⟨u, -, hu⟩ := hw
        refine ⟨⟨(0, φ.map u), Prod.ext rfl hu⟩, u, ?_⟩
        rw [h0]
        show φ.map u = k (0, β.map w)
        rw [← show f (0, φ.map u) = β.map w from hu, hk (0, φ.map u)]
      · show Function.invFun φ.map (k (0, β.map w)) =
          Function.invFun φ.map (k (β.prodMap E ((0, w.1), w.2)))
        rw [h0]
    · rintro w ⟨u, -, hu⟩
      show f (0, φ.map (Function.invFun φ.map (k (0, β.map w)))) = β.map w
      rw [← show f (0, φ.map u) = β.map w from hu, hk (0, φ.map u),
        Function.invFun_eq (f := φ.map) ⟨u, rfl⟩]

/-- The image of a basic under an open embedding is the range of a chart. -/
theorem IsOpenEmbeddingFamily.exists_chart_range_eq (hX : X.IsBasic) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) :
    ∃ ψ ∈ Y.charts, range ψ.map = range fun x => f (0, x) := by
  obtain ⟨φ₀, hφ₀, hsurj⟩ := hX
  obtain ⟨φ, hφ, hs, hrange⟩ := X.str.exists_chart_surjective hφ₀
  refine ⟨_, hf.comp_chart_mem hφ hs (hrange.trans hsurj), ?_⟩
  show range ((fun x => f (0, x)) ∘ φ.map) = _
  rw [range_comp, hrange.trans hsurj, image_univ]

/-- A space onto which a basic is openly embedded is a basic. -/
theorem IsOpenEmbeddingFamily.isBasic_of_surjective (hX : X.IsBasic) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) (h : Function.Surjective fun x => f (0, x)) : Y.IsBasic := by
  obtain ⟨ψ, hψ, hr⟩ := hf.exists_chart_range_eq hX
  exact ⟨ψ, hψ, hr.trans h.range_eq⟩

end Topology
