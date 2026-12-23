/-
The basis of the relative skein module from a diagram map and a spanning family of framings.
-/
import Canon.Lemmas.Skein.Relative.Span.Bookkeeping
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve
import Canon.Lemmas.Skein.Relative.Directed

/-!
# The basis from a diagram map and a spanning family

Let `s : F → W` map a surface with boundary into an oriented three-manifold and let `ξ` be
framed points of `W` whose centres lie in the image of `s`, over the set `P` of points of `F`.
The basis theorem for the relative skein module of `W` has two halves: a linear map `Φ` to the
module of link diagrams of `F`, marked by the boundary points outside `P`, which sends the class
of every framing of `s '' C`, `C` a smooth relative multicurve, to a unit multiple of the class of
a diagram without crossings on `C`; and a family of framings of such curve systems whose classes
span, two of them with isotopic multicurves having classes which differ by a unit.  This file
puts the two halves together: the classes of any framings of representatives of the isotopy
classes which have a framing form a basis.

## Main results

* `Skein.RelFibred.linearIndependent_and_span_of_linearMap`: linear independence and spanning of
  the classes of framings of representatives, from the diagram map and the spanning family.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- **The basis from a diagram map and a spanning family.**  Let `Φ` be a linear map from the
relative skein module to the module of link diagrams of the surface which sends the class of
every framing of `s '' C`, `C` a smooth relative multicurve with end points under the centres of
the framed points, to a power of `-A³` times the class of any diagram without crossings on `C`.
Let `Q` be a property of pairs of a multicurve `C` and a framing `L` of `s '' C` such that the
classes of the links `L` with `Q C L` span the relative skein module and such that two of them
with isotopic multicurves have classes which differ by a unit.  Let `cls` be an injective family
of isotopy classes containing the class of every multicurve `C` for which `s '' C` has a framing,
and let `L i` be a framing of `s '' C` for a member `C` of `cls i`.  Then the classes of the
links `L i` are linearly independent and span the relative skein module. -/
theorem linearIndependent_and_span_of_linearMap
    (Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R]
      LoopSkein Surface.BoundsSmoothDisk R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}))
    (hΦ : ∀ (C : Set F) (L : Set W),
      Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
      Directed.IsRelFramingOf I univ ξ L (s '' C) →
      ∀ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
        D.carrier = C → D.crossings = ∅ →
        ∃ m : ℤ, Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
          (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk Surface.BoundsSmoothDisk R A D)
    {Q : Set F → Set W → Prop}
    (hQ : ∀ C L, Q C L → Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C ∧
      Directed.IsRelFramingOf I univ ξ L (s '' C))
    (hU : ∀ C L C' L', Q C L → Q C' L' → Surface.SmoothIsotopicRelBoundary C C' →
      ∃ u : Rˣ, Directed.RelSkeinModule.mk o univ ξ R A L' =
        u • Directed.RelSkeinModule.mk o univ ξ R A L)
    (hspan :
      Submodule.span R {x | ∃ C L, Q C L ∧ x = Directed.RelSkeinModule.mk o univ ξ R A L} = ⊤)
    {ι : Type*} (cls : ι → Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0})
    (L : ι → Set W) (hinj : Function.Injective cls)
    (hL : ∀ i, ∃ C ∈ cls i, Directed.IsRelFramingOf I univ ξ (L i) (s '' C))
    (hsurj : ∀ (C : Set F) (L' : Set W),
      Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
      Directed.IsRelFramingOf I univ ξ L' (s '' C) → ∃ i, C ∈ cls i) :
    LinearIndependent R (fun i => Directed.RelSkeinModule.mk o univ ξ R A (L i)) ∧
      Submodule.span R (range fun i => Directed.RelSkeinModule.mk o univ ξ R A (L i)) = ⊤ := by
  obtain ⟨v, hv, hvD⟩ := exists_linearIndependent_loopSkein_smoothRelMulticurveClass
    {x : F | ∃ i, s x = ξ i 0} R A
  -- the value of `Φ` on a framing of `s '' C` is a unit multiple of the vector of the class
  have key : ∀ (C : Set F) (L' : Set W)
      (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C),
      Directed.IsRelFramingOf I univ ξ L' (s '' C) →
      ∃ u : Rˣ, Φ (Directed.RelSkeinModule.mk o univ ξ R A L') =
        u • v (Surface.SmoothRelMulticurveClass.mk C hC) := by
    intro C L' hC hfr
    obtain ⟨D, rfl, h0⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC
    obtain ⟨m, hm⟩ := hΦ _ L' hC hfr D rfl h0
    exact ⟨(-(A ^ 3)) ^ m, by rw [hm, hvD D hC h0, Units.smul_def]⟩
  have hv' : LinearIndependent R (v ∘ cls) := hv.comp cls hinj
  have hx : ∀ i, ∃ u : Rˣ, Φ (Directed.RelSkeinModule.mk o univ ξ R A (L i)) = u • (v ∘ cls) i := by
    intro i
    obtain ⟨C, ⟨hC, hcls⟩, hfr⟩ := hL i
    obtain ⟨u, hu⟩ := key C (L i) hC hfr
    exact ⟨u, by rw [hu, hcls, Function.comp_apply]⟩
  constructor
  · -- independence: the images under `Φ` are unit multiples of independent vectors
    choose u hu using hx
    have hcomp : (Φ ∘ fun i => Directed.RelSkeinModule.mk o univ ξ R A (L i)) = u • (v ∘ cls) :=
      funext fun i => by simp [hu i]
    refine LinearIndependent.of_comp Φ ?_
    rw [hcomp]
    exact hv'.units_smul u
  · -- spanning: the spanning family, with the class of each of its multicurves
    have hc : ∀ q : {q : Set F × Set W // Q q.1 q.2}, ∃ i, q.1.1 ∈ cls i := fun q =>
      hsurj q.1.1 q.1.2 (hQ _ _ q.2).1 (hQ _ _ q.2).2
    choose c hcmem using hc
    refine LinearMap.span_range_eq_top_of_units_smul_of_fibres Φ hv'
      (y := fun q : {q : Set F × Set W // Q q.1 q.2} =>
        Directed.RelSkeinModule.mk o univ ξ R A q.1.2)
      (c := c) hx (fun q => ?_) (fun q q' hqq => ?_) ?_
    · obtain ⟨u, hu⟩ := key q.1.1 q.1.2 (hQ _ _ q.2).1 (hQ _ _ q.2).2
      obtain ⟨hC, hcls⟩ := hcmem q
      exact ⟨u, by rw [hu, Function.comp_apply, ← hcls]⟩
    · obtain ⟨hC, hcls⟩ := hcmem q
      obtain ⟨hC', hcls'⟩ := hcmem q'
      refine hU _ _ _ _ q.2 q'.2 ((Surface.SmoothRelMulticurveClass.mk_eq_mk_iff hC hC').1 ?_)
      rw [hcls, hcls', hqq]
    · rw [← hspan]
      congr 1
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q.1.1, q.1.2, q.2, rfl⟩
      · rintro ⟨C, L', hq, rfl⟩
        exact ⟨⟨(C, L'), hq⟩, rfl⟩

end Skein.RelFibred
