/-
Lemmas only: an adequate scheme along a path.
-/
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.Path.Weight
import Canon.Lemmas.SkeinCount.WeightedScheme

/-!
# An adequate scheme along a path

A path of parameters of a perturbation scheme, with almost complex structures for which its maps are
holomorphic along their boundary, gives a weighted scheme.  If the path has codimension one
transversality, then it is generic for this weighted scheme.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ}

/-- Each parameter has a tame almost complex structure `J`, compatible with the brane of its time,
and its maps are `J`-holomorphic along the boundary. -/
structure IsHolomorphic (S : PerturbationScheme B A)
    (J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  isAlmostComplex : ∀ l, IsAlmostComplexStructure (J l)
  isTamed : ∀ l, (σ (S.time l)).IsTamed (J l)
  isCompatible : ∀ l, B.IsCompatible (S.time l) (J l)
  isHolomorphicAlongBoundary :
    ∀ l, ∀ c ∈ S.moduli l, (S.curve c).IsHolomorphicOn (J l) ((𝓡∂ 2).boundary _)

/-- Two points which name isomorphic maps are equal. -/
theorem curve_injective {c c' : S.Point} (h : (S.curve c).Isomorphic (S.curve c')) : c = c' := by
  obtain ⟨s, hs⟩ := S.isCurveAt c'
  exact (S.existsUnique _ s hs).unique h (.refl _)

/-- The maps of a parameter go to the brane of its time. -/
theorem isMapTo {l : S.Param} {c : S.Point} (hc : c ∈ S.moduli l) :
    (S.curve c).IsMapTo B (S.time l) := by
  obtain ⟨⟨v, hv⟩, -⟩ := S.isCurveAt_time l c hc
  rw [← hv]
  exact ⟨v.mapsTo_boundary, v.mapsTo_elliptic⟩

variable {a b : S.Param} {γ : Path a b}
  {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The weighted scheme of the maps over a path, whose parameters are the times of the path. -/
abbrev alongPath (w : S.Param → S.Point → ℤ) (γ : Path a b) (hJ : S.IsHolomorphic J) :
    WeightedScheme B where
  Param := ℝ
  time t := S.time (γ.extend t)
  continuous_time := S.continuous_time.comp γ.continuous_extend
  almostComplex t := J (γ.extend t)
  isAlmostComplex _ := hJ.isAlmostComplex _
  isTamed _ := hJ.isTamed _
  isCompatible _ := hJ.isCompatible _
  Point := S.Point
  curve := S.curve
  curve_injective _ _ := curve_injective
  hasCurveTopology := S.hasCurveTopology
  moduli t := S.moduli (γ.extend t)
  isMapTo _ _ := isMapTo
  isHolomorphicAlongBoundary _ := hJ.isHolomorphicAlongBoundary _
  weight t c := S.weightAt w γ.extend t c

variable (hJ : S.IsHolomorphic J)

/-- A standard degeneration over the path is one of the weighted scheme. -/
theorem isStandardDegeneration_alongPath {t₀ : ℝ} {c₀ : S.Point}
    {node : Sym2 (S.curve c₀).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {g : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hd : IsStandardDegeneration B S.time S.curve S.moduli w γ.extend t₀ c₀ node D f D' g) :
    IsStandardDegeneration B (S.alongPath w γ hJ).time S.curve (S.alongPath w γ hJ).moduli
      (S.alongPath w γ hJ).weight id t₀ c₀ node D f D' g := by
  obtain ⟨p, q, O, ρ, T, W, e, τ, U, Φ, hp0, hq0, hpc, hqc, hO, hρ, hτ, hΦ, hnode, hall⟩ := hd
  refine ⟨p, q, O, ρ, T, W, e, τ, U, Φ, hp0, hq0, hpc, hqc, hO, hρ, hτ, hΦ, hnode,
    fun t ht => ⟨(hall t ht).1, (hall t ht).2.1, (hall t ht).2.2.1, fun htt => ?_, fun htt => ⟨?_,
      ((hall t ht).2.2.2.2 htt).2⟩⟩⟩
  · have hm : p t ∈ O false ∩ S.moduli (γ.extend t) := (hall t ht).1 ▸ rfl
    refine (dif_pos hm.2).trans (limitWeight_eq_of_eventually ?_)
    have hV : IsOpen {q : S.over γ.extend | q.1.1 ∈ T ∩ {t₀}ᶜ ∧ q.1.2 ∈ O false} :=
      ((hτ.1.inter isOpen_compl_singleton).prod (hO false)).preimage continuous_subtype_val
    filter_upwards [hV.mem_nhds ⟨⟨ht, htt⟩, hm.1⟩] with q hq
    have := (hall _ hq.1.1).1.subset ⟨hq.2, q.2⟩
    rw [mem_singleton_iff.1 this]
    exact (hall _ hq.1.1).2.2.2.1 hq.1.2
  · have hm : q t ∈ O true ∩ S.moduli (γ.extend t) := (hall t ht).2.1 ▸ ⟨rfl, htt.le⟩
    refine (dif_pos hm.2).trans (limitWeight_eq_of_eventually ?_)
    have hV : IsOpen {q : S.over γ.extend |
        q.1.1 ∈ T ∩ (fun t => e • τ t) ⁻¹' Ioi 0 ∧ q.1.2 ∈ O true} :=
      (((hτ.2.2.1.const_smul e).isOpen_inter_preimage hτ.1 isOpen_Ioi).prod (hO true)).preimage
        continuous_subtype_val
    filter_upwards [hV.mem_nhds ⟨⟨ht, htt⟩, hm.1⟩] with r hr
    have := (hall _ hr.1.1).2.1.subset ⟨hr.2, r.2⟩
    rw [this.1]
    exact ((hall _ hr.1.1).2.2.2.2 hr.1.2).1

/-- A crossing over the path is one of the weighted scheme. -/
theorem isCrossing_alongPath {t : ℝ} {c : S.Point}
    (hc : IsHyperbolicCrossing B S.time S.curve S.moduli w γ.extend t c ∨
      IsEllipticCrossing B S.time S.curve S.moduli w γ.extend t c ∨
      IsFramingChange B S.time S.curve S.moduli γ.extend t c ∨
      IsReturnCrossing B S.time S.curve γ.extend t c) :
    (S.alongPath w γ hJ).IsCrossing id t c := by
  obtain ⟨h₁, h₂, h₃, p, q, h₄, h₅, h₆, h₇, h₈, h₉⟩ | ⟨h₁, p, h₂, h₃, h₄, h₅, h₆⟩ | hc := hc
  · exact Or.inl ⟨h₁, h₂, h₃, p, q, h₄, h₅, h₆, h₇, h₈, isStandardDegeneration_alongPath hJ h₉⟩
  · exact Or.inr (Or.inl ⟨h₁, p, h₂, h₃, h₄, h₅, isStandardDegeneration_alongPath hJ h₆⟩)
  · exact Or.inr (Or.inr hc)

theorem IsWeightedArc.hasLocalWeight {q₀ : S.over γ.extend}
    (harc : S.IsWeightedArc w γ.extend q₀) :
    ∃ v, (S.alongPath w γ hJ).HasLocalWeight id (Icc 0 1 \ {q₀.1.1}) q₀.1.1 q₀.1.2 v ∧
      (IsLocalHomeomorphOn (fun q : S.over γ.extend => q.1.1) {q₀} →
        (S.alongPath w γ hJ).HasLocalWeight id (Icc 0 1) q₀.1.1 q₀.1.2
          (S.weightAt w γ.extend q₀.1.1 q₀.1.2)) := by
  obtain ⟨v, hv, hv'⟩ := harc.exists_sum
  refine ⟨v, fun V hV => ?_, fun hloc V hV => ?_⟩
  · obtain ⟨U, hU, hcU, hUV, hUc, hev⟩ := hv V hV
    exact ⟨U, hU, hcU, hUV, hUc, nhdsWithin_mono _ (fun z hz => hz.2) hev⟩
  · obtain ⟨U, hU, hcU, hUV, hUc, hev⟩ := hv V hV
    refine ⟨U, hU, hcU, hUV, hUc, ?_⟩
    rw [weightAt_eq q₀, limitWeight_eq (hv' hloc).1 (hv' hloc).2]
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz
    by_cases hzt : z = q₀.1.1
    · subst hzt
      have heq : U ∩ S.moduli (γ.extend q₀.1.1) = {q₀.1.2} :=
        hUc.antisymm (singleton_subset_iff.2 ⟨hcU, q₀.2⟩)
      show (U ∩ S.moduli (γ.extend q₀.1.1)).Finite ∧
        ∑ᶠ c ∈ U ∩ S.moduli (γ.extend q₀.1.1), S.weightAt w γ.extend q₀.1.1 c = v
      rw [heq, finsum_mem_singleton, weightAt_eq q₀, limitWeight_eq (hv' hloc).1 (hv' hloc).2]
      exact ⟨finite_singleton _, rfl⟩
    · exact hz hzt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- If finitely many topological types have Euler characteristic `n` or more, then the maps with
that Euler characteristic form a compact set. -/
theorem IsCompactByType.isCompact {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    {curve : Y → NodalMap E X} (h : IsCompactByType Z curve) {n : ℤ}
    (hn : ((fun q => (curve q).topologicalType) '' {q ∈ Z | n ≤ (curve q).smoothedEuler}).Finite) :
    IsCompact {q ∈ Z | (curve q).smoothedEuler = n} := by
  have hn' :
    ((fun q => (curve q).topologicalType) '' {q ∈ Z | (curve q).smoothedEuler = n}).Finite :=
    hn.subset (image_mono fun q hq => ⟨hq.1, hq.2.ge⟩)
  convert hn'.isCompact_biUnion fun p _ => h p using 1
  refine Set.ext fun q => ⟨fun hq => mem_biUnion (mem_image_of_mem _ hq) ⟨hq.1, rfl⟩, fun hq => ?_⟩
  obtain ⟨_, ⟨q', hq', rfl⟩, hq''⟩ := mem_iUnion₂.1 hq
  exact ⟨hq''.1, (congrArg Prod.fst hq''.2).trans hq'.2⟩

/-- At the ends of a path between regular parameters no map is critical, and its weight over the
path is its own. -/
theorem IsAdequate.weightAt_eq {P : Set S.Param} (hS : S.IsAdequate P w) (ha : a ∈ P) (hb : b ∈ P)
    (hγ : S.IsGenericPath w γ) {t : ℝ} (ht : t = 0 ∨ t = 1) {c : S.Point}
    (hc : c ∈ S.moduli (γ.extend t)) :
    IsLocalHomeomorphOn (fun q : S.over γ.extend => q.1.1) {⟨(t, c), hc⟩} ∧
      S.weightAt w γ.extend t c = w (γ.extend t) c := by
  have hl : γ.extend t ∈ P ∧ ∃ᶠ z in 𝓝[≠] t, γ.extend z = γ.extend t := by
    rcases ht with rfl | rfl
    · refine ⟨by rwa [γ.extend_zero], ?_⟩
      have : ∃ᶠ z in 𝓝[<] (0 : ℝ), γ.extend z = γ.extend 0 :=
        (eventually_nhdsWithin_of_forall fun z hz => by
          rw [γ.extend_of_le_zero (le_of_lt hz), γ.extend_zero]).frequently
      exact this.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz)
    · refine ⟨by rwa [γ.extend_one], ?_⟩
      have : ∃ᶠ z in 𝓝[>] (1 : ℝ), γ.extend z = γ.extend 1 :=
        (eventually_nhdsWithin_of_forall fun z hz => by
          rw [γ.extend_of_one_le (le_of_lt hz), γ.extend_one]).frequently
      exact this.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  exact (hγ.isWeightedArc ⟨(t, c), hc⟩ (hS.isEmbedded _ hl.1 c hc).1.1).weightAt_eq_self
    (hS.isDiscrete _ hl.1) hl.2

/-- **A path with codimension one transversality is generic for the weighted scheme over it**, if
its maps have finitely many topological types with Euler characteristic above any given number. -/
theorem IsAdequate.isGenericPath {P : Set S.Param} (hS : S.IsAdequate P w) (ha : a ∈ P) (hb : b ∈ P)
    (hγ : S.IsGenericPath w γ)
    (hfin : ∀ n, ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite) :
    (S.alongPath w γ hJ).IsGenericPath id := by
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 → γ.extend t ∈ P := by
    rintro t (rfl | rfl)
    exacts [by rwa [γ.extend_zero], by rwa [γ.extend_one]]
  have hreg : ∀ q : S.over γ.extend, (S.curve q.1.2).nodes = ∅ →
      q ∉ S.criticalPoints γ.extend → q ∉ S.crossings γ.extend →
      (S.alongPath w γ hJ).IsRegularPoint id q.1.1 q.1.2 := fun q hn h₁ h₂ => by
    have h₂' := not_not.1 fun h => h₂ ⟨hn, h⟩
    obtain ⟨v, -, hv⟩ := (hγ.isWeightedArc q hn).hasLocalWeight hJ
    exact ⟨h₂'.1, h₂'.2, hv (not_not.1 fun h => h₁ ⟨hn, h⟩)⟩
  refine ⟨fun n => ?_, ?_, fun t _ c hc => ?_, fun t ht c hc => ?_, fun t _ c hc hn => ?_, fun n =>
    ?_, fun t ht c hc hn hcr => ?_⟩
  · convert (hγ.isCompact.isCompact (hfin n)).image
      (continuous_subtype_val.prodMap continuous_id) using 1
    refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
    · refine ⟨(⟨q.1, hq.1⟩, q.2), ⟨?_, hq.2.2⟩, rfl⟩
      show q.2 ∈ S.moduli (γ ⟨q.1, hq.1⟩)
      rw [← γ.extend_apply hq.1]
      exact hq.2.1
    · rintro ⟨⟨t, c⟩, ⟨ht, hn⟩, rfl⟩
      refine ⟨t.2, ?_, hn⟩
      show c ∈ S.moduli (γ.extend t)
      rw [γ.extend_apply t.2]
      exact ht
  · obtain ⟨N, hN⟩ := ((hfin 0).image Prod.fst).bddAbove
    refine ⟨max N 0, fun t ht c hc => ?_⟩
    by_cases h : 0 ≤ (S.curve c).smoothedEuler
    · refine (hN ⟨_, ⟨(⟨t, ht⟩, c), ⟨?_, h⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)
      show c ∈ S.moduli (γ ⟨t, ht⟩)
      rw [← γ.extend_apply ht]
      exact hc
    · exact (not_le.1 h).le.trans (le_max_right _ _)
  · exact (hS.coherence _ c (S.isCurveAt_time _ c hc)).1 hc
  · have he := hS.isEmbedded _ (hend t ht) c hc
    exact hreg ⟨(t, c), hc⟩ he.1.1 (fun h => h.2 (hS.weightAt_eq ha hb hγ ht hc).1) fun h => h.2 he
  · obtain ⟨v, hv, -⟩ := (hγ.isWeightedArc ⟨(t, c), hc⟩ hn).hasLocalWeight hJ
    exact ⟨v, hv⟩
  · refine ((hfin n).biUnion fun p _ => hγ.finite p).subset ?_
    rintro t ⟨ht, c, hc, hn, hcn, hr⟩
    refine mem_biUnion (x := (S.curve c).topologicalType)
      ⟨(⟨t, ht⟩, c), ⟨?_, hcn.ge⟩, rfl⟩ ⟨⟨(t, c), hc⟩, ⟨?_, rfl⟩, rfl⟩
    · show c ∈ S.moduli (γ ⟨t, ht⟩)
      rw [← γ.extend_apply ht]
      exact hc
    · by_contra hcon
      rw [mem_union, not_or] at hcon
      exact hr (hreg ⟨(t, c), hc⟩ hn hcon.1 hcon.2)
  · exact isCrossing_alongPath hJ (hγ.crossing ⟨(t, c), hc⟩ ⟨hn, hcr⟩)

end SkeinsOnBranes.PerturbationScheme
