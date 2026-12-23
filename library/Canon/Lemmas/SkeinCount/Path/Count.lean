/-
Lemmas only: the count of an adequate scheme on a family of solid tori.
-/
import Canon.Lemmas.SkeinCount.Invariance.SolidTorus
import Canon.Lemmas.SkeinCount.Path.Scheme
import Canon.Lemmas.SkeinCount.Walls

/-!
# The count of an adequate scheme

An adequate scheme for branes on `Circle × ℂ` in a six-manifold has a count at each regular
parameter at which the Euler characteristics are bounded.  If along paths finitely many topological
types have an Euler characteristic above any given number, then all these counts have one class in
the completed skein.
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

section Connected

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space X] {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ}

/-- On a connected radial brane the contributions to the count have one framing variable. -/
theorem single_linkingNumber {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
    {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {l : S.Param} {c : S.Point}
    (h : (S.curve c).LeavesChain B.toBraneFamily (S.time l)) :
    (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (w l c) : FramingRing M) =
      w l c • framing M ((S.curve c).chainNumber B.toBraneFamily (S.time l)) := by
  rw [h.linkingNumber_eq_single ((Classical.arbitrary M : M) : ConnectedComponents M),
    single_single_eq_framing]

variable {P : Set S.Param} {a b : S.Param} {γ : Path a b}
  {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The weighted scheme of all maps of a perturbation scheme. -/
abbrev toWeighted (w : S.Param → S.Point → ℤ) (hJ : S.IsHolomorphic J) : WeightedScheme B where
  Param := S.Param
  time := S.time
  continuous_time := S.continuous_time
  almostComplex := J
  isAlmostComplex := hJ.isAlmostComplex
  isTamed := hJ.isTamed
  isCompatible := hJ.isCompatible
  Point := S.Point
  curve := S.curve
  curve_injective _ _ := curve_injective
  hasCurveTopology := S.hasCurveTopology
  moduli := S.moduli
  isMapTo _ _ := isMapTo
  isHolomorphicAlongBoundary := hJ.isHolomorphicAlongBoundary
  weight := w

omit [ConnectedSpace M] [T2Space X] in
/-- Exponents for all parameters give exponents along a path. -/
theorem isExponent_alongPath {k : S.Param → S.Point → ℤ} (hJ : S.IsHolomorphic J)
    (hk : (S.toWeighted w hJ).IsExponent k) :
    (S.alongPath w γ hJ).IsExponent fun t c => k (γ.extend t) c :=
  ⟨fun t c hc hn h =>
    let ⟨K, hK⟩ := hk.near (γ.extend t) c hc hn h
    ⟨K, fun c' hc' => (hK c' hc').mono fun _ hx t' => hx (γ.extend t')⟩,
  fun t c hc h =>
    let ⟨K, hK⟩ := hk.crossing (γ.extend t) c hc h
    ⟨K, hK.mono fun _ hx t' => hx (γ.extend t')⟩⟩

omit [T2Space X] in
/-- A count at the end of a path is one of the weighted scheme over the path. -/
theorem IsAdequate.isCountWith_alongPath (hS : S.IsAdequate P w) (ha : a ∈ P) (hb : b ∈ P)
    (hγ : S.IsGenericPath w γ) (hJ : S.IsHolomorphic J) {t : ℝ} (ht : t = 0 ∨ t = 1)
    {k : S.Param → S.Point → ℤ} {f : SeriesSpace IM M}
    (hf : (S.toWeighted w hJ).IsCountWith k (γ.extend t) f) :
    (S.alongPath w γ hJ).IsCountWith (fun t c => k (γ.extend t) c) t f := by
  obtain ⟨link, hlink, hf⟩ := hf
  refine ⟨link, hlink, fun n => (hf n).trans (finsum_mem_congr rfl fun c hc => ?_)⟩
  exact congrArg (fun v : ℤ => Finsupp.single (link c) (v • framing M (k (γ.extend t) c)))
    (hS.weightAt_eq ha hb hγ ht hc.1).2.symm

end Connected

section SolidTorus

variable [T2Space X] {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {A : B.RelativeClass} {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {P : Set S.Param}
  {a b : S.Param} {γ : Path a b}

/-- **A path with codimension one transversality does not change the count**, for any exponents of
the framing variable, if over the path finitely many topological types have an Euler characteristic
above any given number. -/
theorem IsGenericPath.mk_eq_mk_with (hγ : S.IsGenericPath w γ) (hS : S.IsAdequate P w)
    (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) (ha : a ∈ P) (hb : b ∈ P)
    (hfin : ∀ n : ℤ, ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {k : S.Param → S.Point → ℤ} (hk : (S.toWeighted w hJ).IsExponent k)
    {f g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (hf : (S.toWeighted w hJ).IsCountWith k a f) (hg : (S.toWeighted w hJ).IsCountWith k b g) :
    CompletedSkein.mk B.orientation f = CompletedSkein.mk B.orientation g := by
  rw [← γ.extend_zero] at hf
  rw [← γ.extend_one] at hg
  have hγ' := hS.isGenericPath hJ ha hb hγ hfin
  exact hγ'.mk_eq_mk_of_walls hdim continuous_id (isExponent_alongPath hJ hk)
    (fun t ht c hc h => WeightedScheme.exists_hasLocalTermWith_of_isCrossing hdim continuous_id
      (isExponent_alongPath hJ hk) ht hc h fun hn => hγ'.exists_hasLocalWeight t ht c hc hn)
    (hS.isCountWith_alongPath ha hb hγ hJ (Or.inl rfl) hf)
    (hS.isCountWith_alongPath ha hb hγ hJ (Or.inr rfl) hg)

end SolidTorus

variable [T2Space X] {B : RadialBraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {A : B.RelativeClass} {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {P : Set S.Param}
  {a b : S.Param} {γ : Path a b}

/-- The count of a regular parameter on radial branes, with the numbers of points on the chain for
its exponents. -/
theorem IsAdequate.isCountWith (hS : S.IsAdequate P w)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {l : S.Param} (hl : l ∈ P)
    {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf : S.IsCount w l f) :
    (S.toWeighted w hJ).IsCountWith (fun l c => (S.curve c).chainNumber B.toBraneFamily (S.time l))
    l f := by
  obtain ⟨link, hlink, hf⟩ := hf
  refine ⟨link, hlink, fun n => (hf n).trans (finsum_mem_congr rfl fun c hc => ?_)⟩
  rw [single_linkingNumber ((hS.isEmbedded _ hl c hc.1).2.leavesChain
    (hJ.isCompatible _) (hJ.isHolomorphicAlongBoundary _ c hc.1))]

/-- An adequate scheme has a count at each regular parameter at which the Euler characteristics are
bounded. -/
theorem IsAdequate.exists_isCount (hS : S.IsAdequate P w) {l : S.Param} (hl : l ∈ P)
    (hχ : BddAbove ((fun c => (S.curve c).smoothedEuler) '' S.moduli l)) :
    ∃ f, S.IsCount w l f := by
  have : Nonempty (OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :=
    ⟨.mk (fun i => i.elim0) (.of_fin_zero _)⟩
  have hreg : ∀ c ∈ S.moduli l, ∃ L, (S.curve c).HasLink B.toBraneFamily (S.time l) L := fun c hc =>
    (S.curve c).exists_hasLink (hS.isEmbedded l hl c hc).1 (hS.isEmbedded l hl c hc).2
  choose! link hlink using hreg
  obtain ⟨N, hN⟩ := hχ
  let f : ℤ → OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) →₀ FramingRing (Circle × ℂ) :=
    fun n => ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n}, Finsupp.single (link c)
      (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (w l c))
  have hf : f ∈ seriesSubgroup ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
    ⟨-N, fun n hn => finsum_mem_eq_zero_of_forall_eq_zero fun c hc => by
      have := hN (mem_image_of_mem _ hc.1)
      simp only [hc.2] at this
      omega⟩
  exact ⟨(⟨f, hf⟩ : seriesSubgroup _ _), link, hlink, fun n => rfl⟩

/-- **A path with codimension one transversality does not change the count.**  Counts at its two
ends, if these are regular, have one class in the completed skein, if over the path finitely many
topological types have an Euler characteristic above any given number. -/
theorem IsGenericPath.mk_eq_mk (hγ : S.IsGenericPath w γ) (hS : S.IsAdequate P w)
    (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) (ha : a ∈ P) (hb : b ∈ P)
    (hfin : ∀ n : ℤ, ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {f g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf : S.IsCount w a f)
    (hg : S.IsCount w b g) :
    CompletedSkein.mk B.orientation f = CompletedSkein.mk B.orientation g :=
  hγ.mk_eq_mk_with hS hdim hJ ha hb hfin
    (WeightedScheme.isExponent_chainNumber fun _ _ _ => B.not_isReturnCrossing)
    (hS.isCountWith hJ ha hf) (hS.isCountWith hJ hb hg)

/-- **Invariance of the count.**  Counts at two regular parameters have one class in the completed
skein, if along paths finitely many topological types have an Euler characteristic above any given
number. -/
theorem IsAdequate.mk_eq_mk (hS : S.IsAdequate P w) (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {a b : S.Param} (ha : a ∈ P) (hb : b ∈ P)
    (hfin : ∀ (γ : Path a b) (n : ℤ), ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {f g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf : S.IsCount w a f)
    (hg : S.IsCount w b g) :
    CompletedSkein.mk B.orientation f = CompletedSkein.mk B.orientation g := by
  obtain ⟨γ, hγ⟩ := hS.exists_path a ha b hb
  exact hγ.mk_eq_mk hS hdim hJ ha hb (hfin γ) hf hg

/-- **The skein-valued count does not depend on the regular parameter**, if along paths finitely
many topological types have an Euler characteristic above any given number. -/
theorem IsSkeinCount.eq_of_isHolomorphic (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J)
    (hfin : ∀ (γ : Path a b) (n : ℤ), ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {x y : CompletedSkein B.orientation} (hx : S.IsSkeinCount P w a x)
    (hy : S.IsSkeinCount P w b y) : x = y := by
  obtain ⟨hS, ha, -, f, hf, rfl⟩ := hx
  obtain ⟨-, hb, -, g, hg, rfl⟩ := hy
  exact hS.mk_eq_mk hdim hJ ha hb hfin hf hg

end SkeinsOnBranes.PerturbationScheme
