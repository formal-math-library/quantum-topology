/-
Lemmas only: the count of an adequate scheme on branes whose chains come back to the Lagrangians.
-/
import Canon.Lemmas.SkeinCount.Path.Count
import Canon.Lemmas.SkeinCount.Return.BoundaryValue
import Canon.Lemmas.SkeinCount.Return.Crossing

/-!
# The count of an adequate scheme, with a linking form

The linking number of a curve with a brane whose four-chain comes back to the Lagrangian is the
number of its points on the chain and the value of a linking form on its boundary.

## Main results

* `SkeinsOnBranes.BraneFamily.LinkingForm.isExponent`: these numbers are exponents of the framing
  variable in the sense of `SkeinsOnBranes.WeightedScheme.IsExponent`.
* `SkeinsOnBranes.PerturbationScheme.IsAdequate.mk_eq_mk_linked`: the invariance of the count.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily.LinkingForm

section Connected

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {B : BraneFamily σ IM M} (κ : B.LinkingForm)

open Classical in
/-- The value of the linking form on the boundary of a curve, for a connected brane. -/
def boundaryNumber (s : ℝ) (u : NodalMap E X) : ℤ :=
  (if h : ∃ N, κ.IsBoundaryValue s u N then h.choose else 0).degree

/-- The linking number with a connected brane. -/
theorem linkingNumber_eq_single [T2Space X] {s : ℝ} {u : NodalMap E X} (h : u.LeavesChain B s)
    (j : ConnectedComponents M) :
    κ.linkingNumber s u = .single j (u.chainNumber B s + κ.boundaryNumber s u) := by
  have h1 (N : ConnectedComponents M →₀ ℤ) : N = .single j N.degree := by
    have h2 : N = .single j (N j) := Finsupp.ext fun i => by
      rw [Subsingleton.elim i j, Finsupp.single_eq_same]
    rw [h2, Finsupp.degree_single]
  rw [Finsupp.single_add]
  exact congrArg₂ (· + ·) (h.shiftNumber_eq_single κ.chainComponent j) (h1 _)

end Connected

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (κ : B.LinkingForm)

open Classical in
/-- The value of the form on the boundary is determined by its values in the sense of
`IsBoundaryValue`. -/
theorem boundaryNumber_congr {s s' : ℝ} {u v : NodalMap E X}
    (h : ∀ N, κ.IsBoundaryValue s u N ↔ κ.IsBoundaryValue s' v N) :
    κ.boundaryNumber s u = κ.boundaryNumber s' v := by
  have h' : κ.IsBoundaryValue s u = κ.IsBoundaryValue s' v := funext fun N => propext (h N)
  exact congrArg (fun Q : (ConnectedComponents (Circle × ℂ) →₀ ℤ) → Prop =>
    Finsupp.degree (if h : ∃ N, Q N then h.choose else 0)) h'

/-- **The linking numbers are exponents of the framing variable.** -/
theorem isExponent [T2Space X] (hdim : finrank ℝ E = 6) (S : WeightedScheme B) :
    S.IsExponent fun l c =>
      (S.curve c).chainNumber B (S.time l) + κ.boundaryNumber (S.time l) (S.curve c) := by
  refine ⟨fun l c hc hn h => ⟨κ.boundaryNumber (S.time l) (S.curve c), fun c' hc' => ?_⟩,
    fun l c hc h => ?_⟩
  · -- the curve `c'` has the values of the smooth curve `c`
    have hv : ∀ N, κ.IsBoundaryValue (S.time l) (S.curve c') N ↔
        κ.IsBoundaryValue (S.time l) (S.curve c) N := fun N => by
      rcases hc' with rfl | hc'
      · rfl
      · exact (isBoundaryValue_iff_of_isomorphicWithNodes hc'.2.2).symm
    have hL : ∀ p, (S.curve c').toFun p ∈ range (B.map (S.time l)) →
        ((S.curve c').toFun p, S.time l) ∈ B.offReturn := fun p hp => by
      rcases hc' with rfl | hc'
      · exact h p hp
      · obtain ⟨e, -, he, -⟩ := hc'.2.2
        obtain ⟨q, rfl⟩ := e.surjective p
        have hq : (S.curve c').toFun (e q) = (S.curve c).toFun q := he q
        exact Eq.mpr (congrArg (fun x => (x, S.time l) ∈ B.offReturn) hq)
          (h q (Eq.mp (congrArg (fun x => x ∈ range (B.map (S.time l))) hq) hp))
    have hm : c' ∈ S.moduli l := hc'.elim (fun h => h ▸ hc) fun h => h.1
    filter_upwards [S.hasCurveTopology.eventually_isBoundaryValue_iff κ
      (fun p hp => hL p ((S.isMapTo l c' hm).1 hp)) fun p _ _ hp => hL p hp] with x hx l' hl' hxl _
      _
    have h1 := (hx (hl' ▸ (S.isMapTo l' x.2 hxl).1)).2
    simp only [hl']
    rw [κ.boundaryNumber_congr fun N => (h1 N).trans (hv N)]
  · obtain ⟨K, hK⟩ := h.exists_eventually_chainNumber_add_degree S.hasCurveTopology hdim κ
      (S.isHolomorphicAlongBoundary l c hc) (S.isTamed l) (S.isCompatible l)
    refine ⟨K, hK.mono fun ⟨s, c'⟩ hx l' hl' _ _ htr => ?_⟩
    obtain rfl : S.time l' = s := hl'
    have hoff : ∀ p ∈ (𝓡∂ 2).boundary (S.curve c').carrier,
        ((S.curve c').toFun p, (S.time l')) ∈ B.offReturn := fun p hp => by
      obtain ⟨m, hm⟩ := htr.1 hp
      obtain ⟨⟨-, -, hw⟩, hli⟩ := htr.2.1 p ⟨hp, notMem_empty p⟩
      refine ⟨m, hm, fun h0 => (hli m hm).ne_zero 1 ?_, hw⟩
      show (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map (S.time l')) m) (B.vectorField (S.time l') m)
        = 0
      rw [h0]
      exact map_zero _
    have hex := (κ.existsUnique_isBoundaryValue hoff).exists
    have h1 := hx _ hex.choose_spec
    rwa [← dif_pos (c := ∃ N, κ.IsBoundaryValue (S.time l') (S.curve c') N)
      (t := fun h => h.choose) (e := fun _ => 0) hex] at h1

end BraneFamily.LinkingForm

namespace PerturbationScheme

variable [T2Space X] {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {κ : B.LinkingForm}
  {A : B.RelativeClass} {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {P : Set S.Param}

/-- The count of a regular parameter, with one framing variable. -/
theorem IsAdequate.isCountWith_linked (hS : S.IsAdequate P w)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {l : S.Param} (hl : l ∈ P)
    {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (hf : S.HasCoefficientsWith (fun c => κ.linkingNumber (S.time l) (S.curve c)) w l f.coeff) :
    (S.toWeighted w hJ).IsCountWith (fun l c => (S.curve c).chainNumber B (S.time l) +
      κ.boundaryNumber (S.time l) (S.curve c)) l f := by
  obtain ⟨link, hlink, hf⟩ := hf
  refine ⟨link, hlink, fun n => (hf n).trans (finsum_mem_congr rfl fun c hc => ?_)⟩
  have h := κ.linkingNumber_eq_single ((hS.isEmbedded _ hl c hc.1).2.leavesChain
    (hJ.isCompatible _) (hJ.isHolomorphicAlongBoundary _ c hc.1))
    ((Classical.arbitrary (Circle × ℂ) : Circle × ℂ) : ConnectedComponents (Circle × ℂ))
  exact congrArg (Finsupp.single (link c)) ((congrArg
    (fun x => (AddMonoidAlgebra.single x (w l c) : FramingRing (Circle × ℂ))) h).trans
      (single_single_eq_framing _ _ _))

/-- An adequate scheme has a count at each regular parameter at which the Euler characteristics are
bounded. -/
theorem IsAdequate.exists_hasCoefficientsWith (hS : S.IsAdequate P w) {l : S.Param} (hl : l ∈ P)
    (k : S.Point → ConnectedComponents (Circle × ℂ) →₀ ℤ)
    (hχ : BddAbove ((fun c => (S.curve c).smoothedEuler) '' S.moduli l)) :
    ∃ f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ), S.HasCoefficientsWith k w l f.coeff := by
  have : Nonempty (OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :=
    ⟨.mk (fun i => i.elim0) (.of_fin_zero _)⟩
  have hreg : ∀ c ∈ S.moduli l, ∃ L, (S.curve c).HasLink B (S.time l) L := fun c hc =>
    (S.curve c).exists_hasLink (hS.isEmbedded l hl c hc).1 (hS.isEmbedded l hl c hc).2
  choose! link hlink using hreg
  obtain ⟨N, hN⟩ := hχ
  let f : ℤ → OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) →₀ FramingRing (Circle × ℂ) :=
    fun n => ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n}, Finsupp.single (link c)
      (AddMonoidAlgebra.single (k c) (w l c))
  have hf : f ∈ seriesSubgroup ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
    ⟨-N, fun n hn => finsum_mem_eq_zero_of_forall_eq_zero fun c hc => by
      have := hN (mem_image_of_mem _ hc.1)
      simp only [hc.2] at this
      omega⟩
  exact ⟨(⟨f, hf⟩ : seriesSubgroup _ _), link, hlink, fun n => rfl⟩

/-- **Invariance of the count, with a linking form.**  Counts at two regular parameters have one
class in the completed skein, if along paths finitely many topological types have an Euler
characteristic above any given number. -/
theorem IsAdequate.mk_eq_mk_linked (hS : S.IsAdequate P w) (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {a b : S.Param} (ha : a ∈ P) (hb : b ∈ P)
    (hfin : ∀ (γ : Path a b) (n : ℤ), ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {f g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (hf : S.HasCoefficientsWith (fun c => κ.linkingNumber (S.time a) (S.curve c)) w a f.coeff)
    (hg : S.HasCoefficientsWith (fun c => κ.linkingNumber (S.time b) (S.curve c)) w b g.coeff) :
    CompletedSkein.mk B.orientation f = CompletedSkein.mk B.orientation g := by
  obtain ⟨γ, hγ⟩ := hS.exists_path a ha b hb
  exact hγ.mk_eq_mk_with hS hdim hJ ha hb (hfin γ) (κ.isExponent hdim (S.toWeighted w hJ))
    (hS.isCountWith_linked hJ ha hf) (hS.isCountWith_linked hJ hb hg)

end PerturbationScheme

end SkeinsOnBranes

end
