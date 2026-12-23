/-
Maps into a stratified subspace.
-/
import Canon.Lemmas.Topology.Conical.Subspace.Basic
import Canon.Lemmas.Topology.Conical.Subspace.SmoothInclusion

/-!
# Maps into a stratified subspace

The inclusion of a stratified subspace is conically smooth, its image is straight in charts, and a
stratified map into the subspace is conically smooth as soon as it is so as a map to the whole
space.

## Main results

* `Topology.IsStratifiedInclusion.isConicallySmoothMap`
* `Topology.IsStratifiedInclusion.of_comp`
* `Topology.IsStratifiedInclusion.isStratifiedSubspace`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace} {i : X.carrier → Y.carrier}

/-- The inclusion of a stratified subspace is conically smooth. -/
theorem IsStratifiedInclusion.isConicallySmoothMap {X Y : ConicallySmoothStratifiedSpace}
    {i : X.carrier → Y.carrier} (h : IsStratifiedInclusion X Y i) : IsConicallySmoothMap i := by
  rw [IsStratifiedInclusion] at h
  obtain ⟨⟨F, hF⟩, -, -, hs⟩ := h
  refine isConicallySmoothMap_of_cover F hF fun x => ?_
  obtain ⟨φ, hφ, ψ, hψ, l, j, hφx, -, -, hi, -, hj⟩ := hs x
  have := Y.str.compactSpace_link hψ
  exact ⟨φ, hφ, ψ, hψ, ⟨_, hφx⟩, Prod.map l (OpenCone.map j), hi.symm,
    hj.isConicallySmoothMap.smoothOn_inclusion l univ⟩
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ hψ

/-- The image of a stratified subspace is straight in charts. -/
theorem IsStratifiedInclusion.isStratifiedSubspace {X Y : ConicallySmoothStratifiedSpace}
    {i : X.carrier → Y.carrier} (h : IsStratifiedInclusion X Y i) :
    IsStratifiedSubspace Y (range i) := by
  rw [IsStratifiedInclusion] at h
  rw [IsStratifiedSubspace]
  rintro _ ⟨x, rfl⟩
  obtain ⟨φ, hφ, ψ, hψ, l, j, -, hψx, -, -, hr, hj⟩ := h.2.2.2 x
  have := X.str.compactSpace_link hφ
  have hc := hj
  rw [IsStratifiedInclusion] at hc
  refine ⟨ψ, hψ, LinearMap.range l.toLinearMap, range j, hψx,
    (isCompact_range hc.2.1.continuous).isClosed, ?_, hj.isStratifiedSubspace⟩
  rw [hr, range_prodMap, OpenCone.range_map]
  rfl
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ hψ

/-- A map of basics into a standard inclusion is conically smooth as soon as it is so as a map to
the whole basic. -/
theorem IsStratifiedInclusion.smoothOn_of_comp {X Y : ConicallySmoothStratifiedSpace}
    {i : X.carrier → Y.carrier} (h : IsStratifiedInclusion X Y i) [CompactSpace X.carrier]
    {W : StratifiedSpace.{0}} {a : ConicallySmoothStructure W} [CompactSpace W.carrier]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : E →L[ℝ] F} (hl : Function.Injective l) {U : Set (G × OpenCone W.carrier)} (hU : IsOpen U)
    {g : G × OpenCone W.carrier → E × OpenCone X.carrier}
    (hg : conicallySmoothLevel.SmoothOn a Y.str G F U (Prod.map l (OpenCone.map i) ∘ g)) :
    conicallySmoothLevel.SmoothOn a X.str G E U g := by
  induction hm : a.height + Y.str.height using WellFoundedLT.induction generalizing W a X Y E F G with
  | _ m ih =>
  have h' := h
  rw [IsStratifiedInclusion] at h'
  obtain ⟨-, he, -, hs⟩ := h'
  have hi : IsClosedEmbedding i := ⟨he, (isCompact_range he.continuous).isClosed⟩
  have hlc : IsClosedEmbedding l :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hl)
  have hg' := hg
  rw [ConicalLevel.SmoothOn.eq_1] at hg' ⊢
  obtain ⟨hc, hlo, hso, -⟩ := hg'
  have hgc : ContinuousOn g U :=
    (hlc.prodMap (OpenCone.isClosedEmbedding_map hi)).isEmbedding.continuousOn_iff.2 hc
  refine ⟨hgc, fun p hp hpe => ?_, fun η hη => ?_, fun χ' hχ' k hk => ?_⟩
  · obtain ⟨A, hA, hpA, hA'⟩ := hlo p hp ((OpenCone.map_eq_apex_iff i).2 hpe)
    exact ⟨A, hA, hpA, fun k => .of_inclusion_comp hi l hlc (hU.inter hA) (hA' k)⟩
  · have := a.compactSpace_link hη
    exact ih _ (hm ▸ Height.add_lt_left (a.height_lt_of_mem hη) _) h hl
      (hU.preimage (isOpenEmbedding_coneChart η (a.isOpenEmbedding_map hη) G).continuous) (hso η hη)
      rfl
  · refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
    rcases OpenCone.eq_apex_or_eq_mk (g x).2 with h0 | ⟨t, z, ht, hz⟩
    · exact absurd (show ((g x).1, OpenCone.apex) ∈ range (χ'.coneChart E) from h0 ▸ hx.2)
        (χ'.apex_notMem_range_coneChart _)
    obtain ⟨φ, hφ, χ, hχ, l₀, j, rfl, -, hl₀, hj, -, hij⟩ := hs z
    have := X.str.compactSpace_link hφ
    have hφe := isOpenEmbedding_coneChart φ (X.str.isOpenEmbedding_map hφ) E
    have hV := hgc.isOpen_inter_preimage hU hφe.isOpen_range
    have hk₀ := eqOn_coneCoordinates φ g
    have hL : Function.Injective (l.prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap l₀)) :=
      hl.prodMap (Function.injective_id.prodMap hl₀)
    have hcone : ∀ y, Prod.map l (OpenCone.map i) (φ.coneChart E y) = χ.coneChart F
        (Prod.map (l.prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap l₀)) (OpenCone.map j) y) :=
      fun y => Prod.ext rfl (congrArg (OpenCone.mk _) (congrFun hj (y.1.2.2, y.2)))
    have heq : ∀ y ∈ U ∩ g ⁻¹' range (φ.coneChart E), χ.coneChart F (Prod.map _ (OpenCone.map j)
        (coneCoordinates φ g y)) = Prod.map l (OpenCone.map i) (g y) := fun y hy =>
      (hcone _).symm.trans (congrArg _ (hk₀ hy.2))
    have h₁ := hg.mono (inter_subset_left (t := g ⁻¹' range (φ.coneChart E)))
    rw [ConicalLevel.SmoothOn.eq_1] at h₁
    have h₂ := ih _ (hm ▸ Height.add_lt_right (Y.str.height_lt_of_mem hχ) _) hij hL hV
      ((h₁.2.2.2 χ hχ _ fun y hy => heq y hy.1).mono fun y hy => ⟨hy, _, heq y hy⟩) rfl
    refine ⟨_, hV, ⟨hx.1, ?_⟩, ?_⟩
    · rw [mem_preimage, ← Prod.mk.eta (p := g x), hz]
      exact (mem_range_coneChart φ ht).2 (mem_range_self _)
    · have hmem : ∀ y ∈ (U ∩ g ⁻¹' range (χ'.coneChart E)) ∩ (U ∩ g ⁻¹' range (φ.coneChart E)),
          φ.coneChart E (coneCoordinates φ g y) ∈ range (χ'.coneChart E) := fun y hy =>
        (congrArg (· ∈ range (χ'.coneChart E)) (hk₀ hy.2.2)).mpr hy.1.2
      exact ((smoothOn_coneCoordinates X.str hφ hχ' E _ _ (eqOn_coneCoordinates χ' _)).comp
        (h₂.mono inter_subset_right) hmem).congr fun y hy =>
          (isOpenEmbedding_coneChart χ' (X.str.isOpenEmbedding_map hχ') E).injective
            ((hk hy.1).trans ((hk₀ hy.2.2).symm.trans (eqOn_coneCoordinates χ' _ (hmem y hy)).symm))

/-- A stratified map into a stratified subspace is conically smooth when it is so as a map to the
whole space. -/
theorem IsStratifiedInclusion.of_comp (h : IsStratifiedInclusion X Y i)
    {W : ConicallySmoothStratifiedSpace} {g : W.carrier → X.carrier}
    (hg : ∃ G : StratifiedHom W.toStratifiedSpace.strat X.toStratifiedSpace.strat,
      ⇑G.toContinuousMap = g) (hig : IsConicallySmoothMap (i ∘ g)) : IsConicallySmoothMap g := by
  obtain ⟨G, hG⟩ := hg
  have hgc : Continuous g := hG ▸ G.toContinuousMap.continuous
  rw [IsStratifiedInclusion] at h
  refine isConicallySmoothMap_of_cover G hG fun w => ?_
  obtain ⟨φ, hφ, ψ, hψ, l, j, hφw, -, hl, hi, -, hj⟩ := h.2.2.2 (g w)
  obtain ⟨τ₀, hτ₀, p, rfl⟩ := W.str.exists_locus_chart w
  obtain ⟨τ, hτ, hτp, hτs⟩ := W.str.exists_chart_subset hτ₀ p
    ((X.str.isOpenEmbedding_map hφ).isOpen_range.preimage hgc) ⟨_, hφw⟩
  choose k hk using fun z => hτs (mem_range_self z)
  refine ⟨τ, hτ, φ, hφ, ⟨_, hτp⟩, k, funext hk, ?_⟩
  have := X.str.compactSpace_link hφ
  have := W.str.compactSpace_link hτ
  have heq : ∀ z, ψ.map (Prod.map l (OpenCone.map j) (k z)) = i (g (τ.map z)) := fun z =>
    (congrFun hi (k z)).symm.trans (congrArg i (hk z))
  exact hj.smoothOn_of_comp hl isOpen_univ
    ((hig.smoothOn hτ hψ fun z _ => heq z).mono fun z _ => ⟨_, heq z⟩)

end Topology
