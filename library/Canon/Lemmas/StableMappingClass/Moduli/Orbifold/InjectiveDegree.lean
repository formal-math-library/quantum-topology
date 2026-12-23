/-
The local degree of an injective map to an orbifold chart.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle

/-!
# The local degree of an injective map

An injective continuous map between manifolds of the same dimension is open.  So it carries a chain
which represents an orientation at a point to one which represents, up to the sign, the orientation
at the image.  A cocycle at the centre of an orbifold chart reads this sign off.

## Main results

* `AlgebraicTopology.IsOrientation.exists_homologousRel_push`: the local degree is `1` or `-1`.
* `StableMappingClass.Moduli.OrbifoldChart.exists_norm_eq_one`: the value of a cocycle at the centre
  of a chart on the image of an orientation.
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace AlgebraicTopology

variable {P M M' : Type} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace M'] [T2Space M]
  [T2Space M'] {n : ℕ} {O : singularChain M n → M → Prop} {O' : singularChain M' n → M' → Prop}

/-- The boundary of a chain which represents the orientation at a point misses this point. -/
theorem IsOrientation.singularChainBoundary_mem (hO : IsOrientation O) {z : singularChain M n}
    {x : M} (hz : O z x) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  obtain ⟨b, hb⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := x))
  exact StableMappingClass.Moduli.boundary_mem_of_homologousRel hb.1
    (hO.homologousRel (hb.2 _ rfl) hz)

/-- **The local degree of an injective map is `1` or `-1`.**  Let `P` be an open part of an oriented
manifold `M` and `j` an injective continuous map from `P` to an oriented manifold `M'` of the same
dimension.  It carries a chain which represents the orientation of `M` at a point to one which
represents that of `M'`, up to the sign. -/
theorem IsOrientation.exists_homologousRel_push (hn : n ≠ 0) (hO : IsOrientation O)
    (hO' : IsOrientation O') {i : C(P, M)} (hi : IsOpenEmbedding i) {j : C(P, M')}
    (hj : Function.Injective j) {p : P} {g : singularChain P n}
    (hg : O (singularChainPush n i g) (i p)) {z : singularChain M' n} (hz : O' z (j p)) :
    ∃ k : ℤ, IsUnit k ∧ HomologousRel {j p}ᶜ (singularChainPush n j g) (k • z) := by
  have : Nonempty P := ⟨p⟩
  have hjo : IsOpenEmbedding j := .of_continuous_injective_isOpenMap j.continuous hj <|
    Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
      (fun q => by
        obtain ⟨e, he, -⟩ := hO (i q)
        exact ⟨(hi.toOpenPartialHomeomorph i).trans e, by simpa using he⟩)
      (fun q => (hO' q).imp fun e he => he.1) j.continuous hj
  have hgp : singularChainBoundary P n g ∈ singularChainsIn P {p}ᶜ (n - 1) := by
    have h1 := hO.singularChainBoundary_mem hg
    rw [singularChainBoundary_singularChainPush] at h1
    refine mem_singularChainsIn_of_singularChainPush_mem hi.injective (singularChainsIn_mono ?_ _
      (mem_singularChainsIn_inter (singularChainPush_mem_singularChainsIn_of_forall _ i
        (T := range i) mem_range_self _) h1))
    rintro _ ⟨⟨y, rfl⟩, h⟩
    exact ⟨y, fun hy => h (congrArg i hy), rfl⟩
  have hpush {M : Type} [TopologicalSpace M] {f : C(P, M)} (hf : Function.Injective f)
      {c : singularChain P n} (hc : singularChainBoundary P n c ∈ singularChainsIn P {p}ᶜ (n - 1)) :
      singularChainBoundary M n (singularChainPush n f c) ∈ singularChainsIn M {f p}ᶜ (n - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ f (S := {p}ᶜ) (T := {f p}ᶜ)
      (fun _ hy h => hy (hf h)) hc
  obtain ⟨k, hk⟩ := hO'.exists_homologousRel_zsmul hn hz _ (hpush hj hgp)
  obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hjo (K := {p})
    (by rw [image_singleton]; exact isClosed_singleton) z
    (by rw [image_singleton]; exact hO'.singularChainBoundary_mem hz)
  obtain ⟨m, hm⟩ := hO.exists_homologousRel_zsmul hn hg _ (hpush hi.injective hc)
  have hcm : HomologousRel {p}ᶜ (m • g - c) 0 := by
    refine homologousRel_compl_of_singularChainPush hi (K := {p})
      (by rw [image_singleton]; exact isClosed_singleton) ?_
    rw [image_singleton, map_sub, map_zsmul]
    exact hm.sub_zero
  have h := (HomologousRel.of_sub hcm).singularChainPush_compl hj
  rw [image_singleton] at h hzc
  have h1 := hzc.trans (h.trans (by rw [map_zsmul]; exact hk.zsmul m))
  rw [smul_smul, ← one_smul ℤ z, smul_smul, mul_one] at h1
  exact ⟨k, .of_mul_eq_one_right m (hO'.eq_of_homologousRel_zsmul hn hz h1).symm, hk⟩

end AlgebraicTopology

namespace StableMappingClass.Moduli.OrbifoldChart

/-- **A cocycle at the centre of a chart counts an injective map with a sign.**  Let the chart `e`
be injective near its centre, and let the cocycle `ω` vanish off the centre and have the value one
on the orientation there.  On the image of the orientation of another chart `c` under an injective
map to the centre it has a value of absolute value one, which is the same for all chains that
represent the orientation. -/
theorem exists_norm_eq_one {n : ℕ} (hn : n ≠ 0) {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (c : OrbifoldChart n Y) (e : OrbifoldChart n X) {N : Set c.source}
    (hN : IsOpen N) {q : c.source} (hq : q ∈ N) {f : C(N, X)} (hf : Function.Injective f)
    (hfq : f ⟨q, hq⟩ = e.map e.centre) (he : ∃ V ∈ 𝓝 e.centre, InjOn e.map V)
    {ω : singularCochain X ℂ (2 * n)} (hω : singularCoboundary ℂ X ℂ (2 * n) ω = 0)
    (hω0 : IsVanishingOn ω {e.map e.centre}ᶜ) (hω1 : ∀ g, e.orientation g e.centre →
      Finsupp.linearCombination ℤ ω (singularChainPush (2 * n) e.map g) = 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ g : singularChain N (2 * n),
      c.orientation (singularChainPush _ (⟨Subtype.val, continuous_subtype_val⟩ : C(N, c.source)) g)
        q → Finsupp.linearCombination ℤ ω (singularChainPush (2 * n) f g) = a := by
  have hO := c.isOrientation_orientation
  have hO' := e.isOrientation_orientation
  obtain ⟨V, hVe, hVo, hV0⟩ : ∃ V, InjOn e.map V ∧ IsOpen V ∧ e.centre ∈ V := by
    obtain ⟨V, hV, h⟩ := he
    exact ⟨interior V, h.mono interior_subset, isOpen_interior, mem_interior_iff_mem_nhds.2 hV⟩
  -- the chart is an open embedding near its centre
  let E : C(V, X) := e.map.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hE : IsOpenEmbedding E := .of_continuous_injective_isOpenMap E.continuous
    (injOn_iff_injective.1 hVe) (e.isOpenMap_map.comp hVo.isOpenMap_subtype_val)
  -- the map read in the chart
  let P : Set N := f ⁻¹' range E
  have hP : IsOpen P := hE.isOpen_range.preimage f.continuous
  let k : C(P, N) := ⟨Subtype.val, continuous_subtype_val⟩
  let l : C(N, c.source) := ⟨Subtype.val, continuous_subtype_val⟩
  have hl : IsOpenEmbedding l := hN.isOpenEmbedding_subtypeVal
  have hlk : IsOpenEmbedding (l.comp k) := hl.comp hP.isOpenEmbedding_subtypeVal
  let j : C(P, e.source) := ⟨fun y => hE.isEmbedding.toHomeomorph.symm ⟨f y, y.2⟩, by fun_prop⟩
  have hj (y : P) : e.map (j y) = f y :=
    congrArg Subtype.val (hE.isEmbedding.toHomeomorph.apply_symm_apply ⟨f y, y.2⟩)
  have hji : Function.Injective j := fun y y' h =>
    Subtype.ext (hf ((hj y).symm.trans ((congrArg e.map h).trans (hj y'))))
  let p : P := ⟨⟨q, hq⟩, ⟨e.centre, hV0⟩, hfq.symm⟩
  have hjp : j p = e.centre := e.eq_centre ((hj p).trans hfq)
  -- the orientation at the point, represented near the point
  obtain ⟨B, hB, z, -, hz⟩ := hO.exists_nhds q
  obtain ⟨g₀, -, hg₀⟩ := exists_homologousRel_singularChainPush hlk (K := {p})
    (by rw [image_singleton]; exact isClosed_singleton) z
    (by rw [image_singleton]; exact hO.singularChainBoundary_mem (hz q (mem_of_mem_nhds hB)))
  rw [image_singleton] at hg₀
  replace hg₀ := hO.of_homologousRel (hz q (mem_of_mem_nhds hB)) hg₀
  -- its image is the orientation at the centre, up to the sign
  obtain ⟨B', hB', z', -, hz'⟩ := hO'.exists_nhds e.centre
  replace hz' := hz' _ (mem_of_mem_nhds hB')
  obtain ⟨m, hm, hmz⟩ := hO.exists_homologousRel_push (by omega) hO' hlk hji (p := p) hg₀
    (hjp.symm ▸ hz')
  replace hmz := homologousRel_push e.map (S := {j p}ᶜ) (T := {e.map e.centre}ᶜ)
    (fun _ hy h => hy ((e.eq_centre h).trans hjp.symm)) hmz
  refine ⟨m, ?_, fun g hg => ?_⟩
  · rcases Int.isUnit_iff.1 hm with rfl | rfl <;> simp
  · have h := (hO.homologousRel hg hg₀).sub_zero
    rw [singularChainPush_comp, ← map_sub] at h
    have h1 := (HomologousRel.of_sub (homologousRel_compl_of_singularChainPush hl (K := {⟨q, hq⟩})
      (by rw [image_singleton]; exact isClosed_singleton)
      (by rw [image_singleton]; exact h))).singularChainPush_compl hf
    rw [image_singleton, hfq, ← singularChainPush_comp,
      show f.comp k = e.map.comp j from ContinuousMap.ext fun y => (hj y).symm,
      singularChainPush_comp] at h1
    rw [(h1.trans hmz).linearCombination_eq hω0 hω, map_zsmul, map_zsmul, hω1 z' hz', zsmul_one]

end StableMappingClass.Moduli.OrbifoldChart
