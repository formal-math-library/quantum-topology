/-
Open embeddings of singular manifolds and families of open embeddings.
-/
import Canon.Lemmas.Topology.Conical.BasicImage
import Canon.Lemmas.Topology.Conical.ConstantFamily
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Topology.Stratified.Conical.Basics

/-!
# Open embeddings and their images

A conically smooth open embedding is a family of open embeddings constant in the parameter: on
the image of a chart its inverse is a stratified map out of an open subspace over the strata it
meets, so it is conically smooth.  In the other direction the image of a basic under a family over
a point is the image of a morphism of singular manifolds out of a basic.

## Main results

* `Topology.IsConicallySmoothOpenEmbedding.isOpenEmbeddingFamily`
* `Topology.IsOpenEmbeddingFamily.exists_hom_range_eq`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- An open subset homeomorphic to a basic is paracompact. -/
theorem ConicallySmoothStructure.paracompactSpace_range {L : StratifiedSpace.{0}}
    [CompactSpace L.carrier] {Z : Type} [TopologicalSpace Z] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) × OpenCone L.carrier → Z} (hf : IsOpenEmbedding f) :
    ParacompactSpace (range f) :=
  have := paracompactSpace_prod_openCone (L := L) (EuclideanSpace ℝ (Fin d))
  hf.isEmbedding.toHomeomorph.symm.isClosedEmbedding.paracompactSpace

/-- A conically smooth open embedding is a family of open embeddings constant in the parameter. -/
theorem IsConicallySmoothOpenEmbedding.isOpenEmbeddingFamily {f : X.carrier → Y.carrier}
    (hf : IsConicallySmoothOpenEmbedding f) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  classical
  obtain ⟨⟨hsm, hemb, hle, hinv, -⟩, hopen⟩ := hf
  have hfo : IsOpenEmbedding f := .of_isEmbedding_isOpenMap hemb hopen
  obtain ⟨F, hF⟩ := hsm.1
  have hFmono := monotone_of_continuous_withUpper F.base.continuous
  refine isOpenEmbeddingFamily_const E hsm hfo hle fun χ hχ φ hφ l hl => ?_
  refine ConicalLevel.SmoothOn.of_local fun y hy => ?_
  obtain ⟨x, hxφ, hxy⟩ := hy
  obtain ⟨_, ⟨β₀, hβ₀, rfl⟩, hxβ₀, hβ₀φ⟩ :=
    X.str.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open hxφ
      (X.str.isOpenEmbedding_map hφ).isOpen_range
  have := X.str.compactSpace_link hβ₀
  have hf₀ : IsOpenEmbedding (f ∘ β₀.map) := hfo.comp (X.str.isOpenEmbedding_map hβ₀)
  have := ConicallySmoothStructure.paracompactSpace_range hf₀
  let O := Y.openSubspace hf₀.isOpen_range
  have hpt : ∀ w : range (f ∘ β₀.map), ∃ v, f (β₀.map v) = w.1 := fun w => w.2
  choose v hv using hpt
  have : Finite O.toStratifiedSpace.metSet := by
    suffices h : O.toStratifiedSpace.metSet ⊆ WithUpper.ofUpper ''
        (F.base '' (X.toStratifiedSpace.strat '' range β₀.map)) ∧
        (X.toStratifiedSpace.strat '' range β₀.map).Finite from
      (((h.2.image _).image _).subset h.1).to_subtype
    refine ⟨?_, ?_⟩
    rotate_left
    · have hfin : (X.toStratifiedSpace.strat '' range β₀.map).Finite := by
        obtain ⟨-, G, hG, -⟩ := X.str.isStratifiedOpenEmbedding_map hβ₀
        refine (((β₀.str.finite_range_strat.image fun q => WithUpper.toUpper
          ((WithUpper.ofUpper q : β₀.link.poset) : WithBot β₀.link.poset)).insert
            (WithUpper.toUpper ⊥)).image G.base).subset ?_
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨β₀.link.openConeStrat z.2, ?_, ?_⟩
        · rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, p, ht, h⟩ <;> rw [h]
          · exact .inl rfl
          · exact .inr ⟨_, mem_range_self p, (β₀.link.openConeStrat_mk ht.ne' p).symm⟩
        · rw [← hG]
          exact (G.comm z).symm
      exact hfin
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨β₀.map (v w), mem_range_self _, rfl⟩, ?_⟩, rfl⟩
      show F.base (X.toStratifiedSpace.strat (β₀.map (v w))) = Y.toStratifiedSpace.strat w.1
      rw [← F.comm, hF]
      exact congrArg Y.toStratifiedSpace.strat (hv w)
  obtain ⟨b, -, hcommon⟩ := O.str.exists_metStrata_structure fun η hη =>
    O.str.exists_chart_surjective hη
  let W : ConicallySmoothStratifiedSpace := ⟨O.toStratifiedSpace.metStrata, b⟩
  let g : W.carrier → X.carrier := fun w => β₀.map (v w)
  have hgc : Continuous g := by
    refine hfo.isEmbedding.continuous_iff.2 ?_
    exact continuous_subtype_val.congr fun w => (hv w).symm
  have hmet : ∀ q : W.toStratifiedSpace.poset, ∃ w : W.carrier,
      Y.toStratifiedSpace.strat (f (g w)) = WithUpper.toUpper q.1 := fun q => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := q.2
    exact ⟨w, (congrArg Y.toStratifiedSpace.strat (hv w)).trans (congrArg WithUpper.toUpper hw)⟩
  choose pt hp using hmet
  have hG : ∃ G : StratifiedHom W.toStratifiedSpace.strat X.toStratifiedSpace.strat,
      ⇑G.toContinuousMap = g := by
    refine ⟨⟨⟨g, hgc⟩, ⟨fun q => X.toStratifiedSpace.strat (g (pt (WithUpper.ofUpper q))),
      continuous_of_monotone_of_finite fun q q' h => hle _ _ ?_⟩, fun w => ?_⟩, rfl⟩
    · rw [hp, hp]
      exact h
    · show X.toStratifiedSpace.strat (g w) = _
      have h := (congrArg Y.toStratifiedSpace.strat (hv w)).trans
        (hp (WithUpper.ofUpper (W.toStratifiedSpace.strat w))).symm
      exact le_antisymm (hle _ _ h.le) (hle _ _ h.ge)
  have hfg : IsConicallySmoothMap (f ∘ g) := by
    refine isConicallySmoothMap_of_cover (X := W)
      ⟨⟨f ∘ g, hfo.continuous.comp hgc⟩,
        ⟨fun q => WithUpper.toUpper (WithUpper.ofUpper q : O.toStratifiedSpace.metSet).1,
          continuous_of_monotone_of_finite fun _ _ h => h⟩,
        fun w => congrArg Y.toStratifiedSpace.strat (hv w)⟩ rfl fun w => ?_
    obtain ⟨η, hη, hwη, -, hη'⟩ := hcommon w univ isOpen_univ trivial
    refine ⟨η, hη, _, Y.val_mem_charts hf₀.isOpen_range hη', hwη, id,
      funext fun z => (hv (η.map z)).symm, smoothOn_id η.str _ univ⟩
  have hgs := hinv W g hG hfg
  obtain ⟨v₀, hv₀⟩ := hxβ₀
  let y' : W.carrier := ⟨χ.map y, v₀, by rw [Function.comp_apply, hv₀, hxy]⟩
  obtain ⟨η, hη, hyη, -, hη'⟩ := hcommon y' univ isOpen_univ trivial
  have hηY := Y.val_mem_charts hf₀.isOpen_range hη'
  have hφi := (X.str.isOpenEmbedding_map hφ).injective
  have : Nonempty (EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let ηY : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier → Y.carrier :=
    fun z => (η.map z).1
  have hYo : IsOpenEmbedding ηY := Y.str.isOpenEmbedding_map hηY
  refine ⟨χ.map ⁻¹' range ηY, hYo.isOpen_range.preimage
    (Y.str.isOpenEmbedding_map hχ).continuous, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hyη
    exact ⟨z, congrArg Subtype.val hz⟩
  · have h₁ := hgs.smoothOn hη hφ (g := Function.invFun φ.map ∘ g ∘ η.map)
      fun z hz => Function.invFun_eq hz
    have h₂ := smoothOn_transition Y.str hχ hηY (Function.invFun ηY ∘ χ.map)
      (χ.map ⁻¹' range ηY) fun z hz => Function.invFun_eq hz
    have key : ∀ z ∈ χ.map ⁻¹' (f '' range φ.map) ∩ χ.map ⁻¹' range ηY,
        g (η.map (Function.invFun ηY (χ.map z))) = φ.map (l z) := fun z hz => by
      refine hfo.injective ((hv _).trans ?_)
      rw [show f (φ.map (l z)) = χ.map z from hl hz.1]
      exact Function.invFun_eq hz.2
    refine (h₁.comp (h₂.mono inter_subset_right) fun z hz => ⟨l z, (key z hz).symm⟩).congr
      fun z hz => hφi ((key z hz).symm.trans (Function.invFun_eq ⟨l z, (key z hz).symm⟩).symm)

/-- The image of a basic under a family over a point is the image of a morphism of singular
manifolds out of a basic. -/
theorem IsOpenEmbeddingFamily.exists_hom_range_eq (hX : X.IsBasic) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) :
    ∃ (U : Snglr) (g : U ⟶ Snglr.of Y), U.toSpace.IsBasic ∧
      range g.1 = range fun x => f (0, x) := by
  obtain ⟨ψ, hψ, hr⟩ := hf.exists_chart_range_eq hX
  have := Y.str.compactSpace_link hψ
  have hψe := Y.str.isOpenEmbedding_map hψ
  have := ConicallySmoothStructure.paracompactSpace_range hψe
  let ψ' : BasicChart ConicallySmoothStructure (Y.restrictStratified (range ψ.map)) :=
    ⟨ψ.dim, ψ.link, ψ.str, fun z => ⟨ψ.map z, mem_range_self z⟩⟩
  refine ⟨Snglr.of (Y.openSubspace hψe.isOpen_range), ⟨Subtype.val, ?_⟩,
    ⟨ψ', Y.mem_charts_openSubspace hψe.isOpen_range (φ := ψ') hψ, ?_⟩, ?_⟩
  · exact (isOpenEmbeddingFamily_of_charts (X := Y.openSubspace hψe.isOpen_range) (Y := Y)
      (Fin 0 → ℝ) ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
      hψe.isOpen_range.isOpenEmbedding_subtypeVal (fun _ _ h => h) fun x => by
        obtain ⟨φ, hφ, hx, -, hY⟩ :=
          Y.exists_chart_openSubspace hψe.isOpen_range x isOpen_univ trivial
        exact ⟨φ, hφ, hx, hY⟩).isConicallySmoothOpenEmbedding
      ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ (fun _ => rfl)
      fun _ _ h => h
  · refine eq_univ_of_forall fun ⟨y, z, hz⟩ => ⟨z, Subtype.ext hz⟩
  · exact Subtype.range_coe.trans hr

end Topology
