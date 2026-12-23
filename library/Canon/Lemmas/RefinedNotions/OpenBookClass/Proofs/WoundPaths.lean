/-
The map of a wound triple at the homogeneous generator, for generic paths.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundLens
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundMap
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundValue
import Canon.Lemmas.RefinedNotions.OpenBookClass.TripleImage

/-!
# The map of a wound triple, for generic paths

Let the lower circles, the wound family and the cores of a winding frame be placed at a side of a
surgered manifold, over a rational homology sphere.  For generic paths near the complex structure
the two-handle turned around has a triple that carries the homogeneous classes over a generator of
the plus group of a structure to the class of the generator in the least tuple, over the integers up
to sign and modulo two.

## Main results

* `RefinedNotions.OpenBookClass.exists_nhds_ncard_first`: the disc of the first lens.
* `RefinedNotions.OpenBookClass.exists_nhds_hasTripleImage`: **the value**.
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open FloerAnalysis.Orientation
open FurtherProofs.OpenBook FurtherProofs.ContactClass
open FarFloer.ContactIndependence FloerTheory.ContactClass
open SingularHomology (integralH1)

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The first lens of the wound triple has one disc, for every path near the complex structure. -/
theorem exists_nhds_ncard_first {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ} {c : Fin d → Circle}
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core} (Δ : MultiAnalyticData (F.bumpTriple n hw))
    (hmark : F.bumpPoint n 0 ∈ Δ.marked) (hn : 0 < n)
    (hc : IsCrossingTuple (range ∘ F.lower) F.core c) {p₀ : Gen F.lower (F.wound (bumpShift n))}
    (hp₀ : p₀.1 = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (F.fallTuple n c 0 j)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ J ∈ O,
      (Δ.pairData 0 1 (by decide)).IsPath J → ∀ q₀ : Gen F.lower (F.wound (bumpShift n)),
        (q₀.1 = SymmetricProductSpace.mk fun j =>
          F.wound (bumpShift n) j (F.returnTuple n c 0 j)) →
        (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) p₀ q₀)
          (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ
            (lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0))),
            Orbits F.lower (F.wound (bumpShift n)) J ψ).ncard = 1 := by
  let q : Gen F.lower (F.wound (bumpShift n)) :=
    ⟨SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n c 0 j),
      mk_mem_torus_iff.2 (F.isCrossingTuple_wound_iff.2 (.inl ⟨c, 0, hc, hn, .inr rfl⟩)),
        fun j => F.wound (bumpShift n) j (F.returnTuple n c 0 j), fun j => mem_range_self _, rfl⟩
  obtain ⟨O, hO, h⟩ := exists_nhds_ncard_lens Δ hmark hc hn (x := p₀) (y := q) hp₀ rfl
  refine ⟨O, hO, fun J hJ hP q₀ hq₀ => ?_⟩
  obtain rfl : q₀ = q := Subtype.ext hq₀
  exact h J hJ hP

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {W : BasedCobordism X X₀} {Z : X.carrier × unitInterval → W.bordism.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d} {A₀ : C(S, Circle)} {c : Fin d → Circle}
  {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  {U : Set X₀.carrier} {e : S → X₀.carrier}
  (hD : IsTurnedTriple E (F.bumpTriple n hw) U e)
  (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
  (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
  (hY : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))

/-- **The value at the homogeneous generator**, for generic paths near the complex structure. -/
theorem exists_nhds_hasTripleImage (hn : 3 ≤ n) (hdn : d < n) (hfar : F.HasFarData)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) (hA₀ : IsFrameAngle F i₀ A₀)
    (hc : IsLeastTuple F A₀ c)
    (hH : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.wound (bumpShift n)))
      {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0) {s : ℤ}
    (hs : 3 ≤ s) (hs' : Even s)
    (hθ : IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) (F.bumpPoint n 1)
      ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    (hX₁ : Finite (integralH1 X.carrier)) (h : W.IsTwoHandle T Z)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = Z (E.toBase y, 1))
    (hsub : HasSubordinatePosition F.core (F.wound (bumpShift n)) (F.bumpPoint n 1) 1)
    (hK : IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ F.core i) (range (K 0)))
    -- the class of the first generator
    {k : X₀.SpinClass} {p₀ : Gen F.lower (F.wound (bumpShift n))}
    (hp₀ : p₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hk : p₀ ∈ (surgeredDiagram hD hU hY Δ).spinGenerators k)
    (hloop : ∀ x : Gen F.lower (F.wound (bumpShift n)),
      x ∈ (surgeredDiagram hD hU hY Δ).spinGenerators k →
        HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s) x.1)
    (hcyc : (surgeredDiagram hD hU hY Δ).HoldsForGenericPath fun J₀ =>
      ∀ o₀ : (surgeredDiagram hD hU hY Δ).Orientations,
        Nonempty ((surgeredDiagram hD hU hY Δ).integralHomology o₀ J₀ Flavour.plus
          ((surgeredDiagram hD hU hY Δ).spinGenerators k) ≃+ ℤ))
    {hz : ∀ i, F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).lower i) ∧
      F.bumpPoint n 0 ∉ range ((surgeredDiagram hD hU hY Δ).upper i)}
    {hmark : F.bumpPoint n 0 ∈ Δ.marked} {k' : X₀.SpinClass}
    (hk' : p₀ ∈ (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).spinGenerators k')
    (hvan : (rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz hmark).HoldsForGenericPath
      fun J₀ => ∀ o₀, Subsingleton ((rebased (surgeredDiagram hD hU hY Δ) (F.bumpPoint n 0) hz
        hmark).integralHomology o₀ J₀ Flavour.hat ((rebased (surgeredDiagram hD hU hY Δ)
          (F.bumpPoint n 0) hz hmark).spinGenerators k')))
    (hspread : (baseDiagram hD hX hY Δ).HoldsForGenericPath fun J =>
      ∀ (o : (baseDiagram hD hX hY Δ).Orientations) (t : X.SpinClass)
        (M : (baseDiagram hD hX hY Δ).Generator → ℤ),
        (baseDiagram hD hX hY Δ).IsRelativeGrading ((baseDiagram hD hX hY Δ).spinGenerators t) M →
        ∀ (v v' : (baseDiagram hD hX hY Δ).spinGenerators t × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
          IsEssentialCycle (X := reversed X) o J M v e →
          IsEssentialCycle (X := reversed X) o J M v' e' → |e - e'| < s) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      (surgeredDiagram hD hU hY Δ).HoldsForGenericPath fun J₀ => J₀ ∈ O →
        (baseDiagram hD hX hY Δ).HoldsForGenericPath fun J => J ∈ O →
          ∃ σ : TurnedTwoHandleTriple h (surgeredDiagram hD hU hY Δ) J₀ (baseDiagram hD hX hY Δ) J,
            ∀ v₀ : (univ : Set (baseDiagram hD hX hY Δ).Generator),
              v₀.1.1 = SymmetricProductSpace.mk (fun j => F.core j (c j)) →
                HasTripleImage σ k v₀ := by
  have hd0 : 0 < d := F.μ.pos
  refine (exists_nhds_isTriangleCount_of_isMap hD hU hX hY Δ hn hadm h hE hsub hK).elim
    fun O₂ h₂ => ?_
  refine (exists_nhds_ncard_first Δ hmark (by omega) hc.isCrossingTuple hp₀).elim
    fun O₁ h₁ => ⟨O₁ ∩ O₂, Filter.inter_mem h₁.1 h₂.1, ?_⟩
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular (surgeredDiagram hD hU hY Δ) hd0)
      (AnalyticDiagram.holdsForGenericPath_and hcyc hvan)) fun J₀ h₀ hO₀ => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular (baseDiagram hD hX hY Δ) hd0) hspread)
      fun J hJ hO => ?_
  have hclosed := isClassClosed_spinGenerators (D := surgeredDiagram hD hU hY Δ) hd0 k
  have hmap := exists_isMap_turned (turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hsub) hK
    h₀.1.1 hJ.1.1) (hd := hd0) (hd' := hd0) h₀.1 hJ.1 hclosed
  exact ⟨turnedTwoHandleTriple hD hU hX hY Δ h hE (fun _ => hsub) hK h₀.1.1 hJ.1.1,
    fun v₀ hv₀ => hasTripleImage_of_forall
      (countsReduce_of_isRegular (D := baseDiagram hD hX hY Δ) (hd := hd0) hJ.1
        (hasDomainAntichain hadm univ)) (hmap.imp fun _ h => h.1) fun o₁ m₂ hm₂ =>
      (h₂.2 J₀ J h₀.1 hJ.1 hO₀.2 hO.2 o₁ k m₂ hm₂).imp fun o₀ => Exists.imp fun o =>
        Exists.imp fun m => Exists.imp fun φ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2,
          fun a ha ι hι => exists_isGeneratorClass_wound hD hU hX hY Δ hn hdn hfar hadm hA₀ hc hH hP
            hne hs hs' hθ hX₁ hp₀ hk hloop h₀.1 (h₁.2 J₀ hO₀.1 h₀.1.1) (h₀.2.1 o₀) hk' (h₀.2.2 o₀)
              (hJ.2 o) h.2.2.2.1 h.2.2.1 hv₀ ha hι⟩⟩

end RefinedNotions.OpenBookClass

end
