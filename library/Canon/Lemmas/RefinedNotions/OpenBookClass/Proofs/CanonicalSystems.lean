/-
Canonical systems of orientations on rational homology spheres.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.RegularPath
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedQuotient
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.PositiveGenus
import Canon.Lemmas.RefinedNotions.OpenBookClass.LevelLaurent
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.Towers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.FrameLaws

/-!
# Canonical systems of orientations on rational homology spheres

A diagram of a rational homology sphere has no periodic domains, so its totally twisted complex
`CF^∞` is the untwisted one.  The homology of the untwisted complex over the integers is
`ℤ[U, U⁻¹]`, so every system of orientations of the diagram is canonical.

## Main results

* `RefinedNotions.isCanonicalOrientation_of_infinityHomology`
* `RefinedNotions.isCanonicalOrientation`
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FurtherProofs.DInvariant.FloerTheory.InfinityLarge (hasInfinityTowers_of_signedTriangles)
open FurtherProofs.DInvariant.FloerTheory.InfinityPrime (hasSignedTriangles)

noncomputable section

namespace RefinedNotions

/-- When the normalised domains of classes are differences of functions `P` of the generators, the
complex of all levels is part of the twisted complex. -/
theorem mapDomain_levelDifferential {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {z : S}
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {w : ∀ x y : Gen α β, Cls α β x y →
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ}
    [Finite (Gen α β)] {G : Set (Gen α β)} (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))
    (hJ : ∀ (x y : Gen α β) (τ : Disc α β J x y), 0 ≤ classMultiplicity τ.1.1 z)
    {c : G → G → ℤ → ℤ} (hc : ∀ x y n, c x y n =
      ∑ᶠ τ : {τ : Disc α β J x.1 y.1 // classMultiplicity τ.1.1 z = n}, w x.1 y.1 τ.1.1.1 τ.1.2.1)
    {P : G → S → ℤ} (hP : ∀ (x y : G) (φ : Cls α β x.1 y.1), P y = P x + (classShift z φ).2)
    (v : G × Flavour.infinity.levels →₀ ℤ) :
    Finsupp.mapDomain (fun p : G × Flavour.infinity.levels => (p.1.1, p.2.1, P p.1))
        (levelDifferential c Flavour.infinity.levels v) =
      twistedDifferential α β z J w G
        (Finsupp.mapDomain (fun p : G × Flavour.infinity.levels => (p.1.1, p.2.1, P p.1)) v) := by
  set ι : G × Flavour.infinity.levels → Gen α β × ℤ × (S → ℤ) := fun p => (p.1.1, p.2.1, P p.1)
  suffices h : Finsupp.lmapDomain ℤ ℤ ι ∘ₗ levelDifferential c Flavour.infinity.levels =
      twistedDifferential α β z J w G ∘ₗ Finsupp.lmapDomain ℤ ℤ ι from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext fun ⟨x, i, _⟩ r => ?_
  have := fun y : G => hfin x.1 x.2 y.1 y.2
  have h0 : Finsupp.lmapDomain ℤ ℤ ι (Finsupp.single (x, ⟨i, trivial⟩) r) =
      Finsupp.single (x.1, i, P x) r := Finsupp.mapDomain_single
  have h1 := twistedDifferential_single hα hβ hαβ hz hJ w (hfin x.1 x.2) (i, P x) r
  have h2 := AddMonoidHom.map_finsum (Finsupp.lmapDomain ℤ ℤ ι).toAddMonoidHom
    (f := fun τ : Σ y : G, Disc α β J x.1 y.1 => Finsupp.single
      ((τ.1, ⟨i - classMultiplicity τ.2.1.1 z, trivial⟩) : G × Flavour.infinity.levels)
      (r * w x.1 τ.1.1 τ.2.1.1 τ.2.2.1)) (toFinite _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelDifferential_single hfin hc x i r]
  refine h2.trans (Eq.trans (finsum_congr fun τ => ?_)
    ((congrArg (twistedDifferential α β z J w G) h0).trans h1).symm)
  have h3 : ι (τ.1, ⟨i - classMultiplicity τ.2.1.1 z, trivial⟩) =
      (τ.1.1, (i, P x) + classShift z τ.2.1.1) :=
    Prod.ext rfl (Prod.ext (sub_eq_add_neg _ _) (hP x τ.1 τ.2.1.1))
  exact h3 ▸ Finsupp.mapDomain_single (f := ι)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- On a rational homology sphere a system of orientations is canonical when its `HF^∞` over the
integers is `ℤ[U, U⁻¹]`. -/
theorem isCanonicalOrientation_of_infinityHomology
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (hg : 0 < D.genus) {or : D.Orientations}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (h : D.HoldsForGenericPath fun J =>
      Nonempty (infinityHomology or J (D.spinGenerators s) ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) :
    D.IsCanonicalOrientation or s := by
  have hd : 0 < D.genus + 1 - 1 := hg
  have hs := RationalGrading.isAdmissibleFor hM D .infinity s
  refine ⟨hs, SpinClass.spinGenerators_nonempty D hM hg s, AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticDiagram.holdsForGenericPath_and h
        (AnalyticBridge.holdsForGenericPath_isRegular D hd)) fun J ⟨hJ, hr⟩ x₀ hx₀ => ?_⟩
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz := RationalGrading.basepoint_mem_offCurves D
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hloop (ψ : Cls D.lower D.upper x₀ x₀) : (classShift D.basepoint ψ).2 = 0 := by
    have hper := Orientation.isPeriodicDomain_domain D (isDomain_classMultiplicity ψ)
    rw [← show range (AnalyticBridge.pointed D hd).w = {D.basepoint} from range_const] at hper
    funext p
    simp only [classShift, Pi.zero_apply]
    split_ifs with hp
    · exact RationalGrading.periodic_null hM D hd _ hper p
        fun h => hp (by simpa [curveUnion, Manifold3.circleSet] using h)
    · rfl
  have hjux {x y v : D.Generator} (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v) :
      (classShift D.basepoint (juxtapose φ ψ : Cls D.lower D.upper x v)).2 =
        (classShift D.basepoint φ).2 + (classShift D.basepoint ψ).2 := by
    rw [classShift_juxtapose hz, Prod.snd_add]
  have huniq {y : D.Generator} (φ φ' : Cls D.lower D.upper x₀ y) :
      (classShift D.basepoint φ).2 = (classShift D.basepoint φ').2 := by
    obtain ⟨η, hη⟩ := exists_classShift_eq_neg ha hb hab hz φ'
    have := (hjux φ η).symm.trans (hloop _)
    rwa [hη, Prod.snd_neg, ← sub_eq_add_neg, sub_eq_zero] at this
  have ψ (y : D.spinGenerators s) := (SpinClass.mem_spinGenerators_iff_joined D hx₀).1 y.2
  have hfin (x : D.Generator) (hx : x ∈ D.spinGenerators s) (y : D.Generator)
      (hy : y ∈ D.spinGenerators s) : Finite (Disc D.lower D.upper J x y) :=
    finite_disc_of_isAdmissibleFor hr hs hx hy
  have hnn := classMultiplicity_nonneg hr
  have hc (x y : D.spinGenerators s) (n : ℤ) :
      integralCoefficients or J (D.spinGenerators s) x y n =
        ∑ᶠ τ : {τ : Disc D.lower D.upper J x.1 y.1 // classMultiplicity τ.1.1 D.basepoint = n},
          CoherentOrientation.diskSign or (x := x.1) (y := y.1) J τ.1.1.1 τ.1.2.1 := by
    have := hfin x.1 x.2 y.1 y.2
    exact integralCount_eq ha hb hab hz hnn
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) n
  let w : ∀ x y : D.Generator, Cls D.lower D.upper x y →
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1)) → ℤ :=
    fun _ _ φ O => CoherentOrientation.diskSign or J φ O
  let ι (p : D.spinGenerators s × Flavour.infinity.levels) : D.Generator × ℤ × (D.Surface → ℤ) :=
    (p.1, p.2, (classShift D.basepoint (ψ p.1).some).2)
  refine hasLaurentHomology_of_levelHomology (finite_of_count (w := w) hfin hc)
    (fun x y n hn => if_pos hn) hJ (ι := ι) (fun p q hpq => ?_) (Set.ext fun t => ?_)
    (fun v => ?_) ?_
  · exact Prod.ext (Subtype.ext (congrArg (·.1) hpq)) (Subtype.ext (congrArg (·.2.1) hpq))
  · refine Iff.trans ⟨?_, ?_⟩ (mem_twistedBasis_iff hz).symm
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.2, _, rfl⟩
    · obtain ⟨y, i, P⟩ := t
      rintro ⟨hy, φ, hφ⟩
      exact ⟨(⟨y, hy⟩, ⟨i, trivial⟩), Prod.ext rfl (Prod.ext rfl ((huniq _ φ).trans hφ))⟩
  · exact mapDomain_levelDifferential ha hb hab hz hfin hnn hc (fun x y φ =>
      (huniq _ (juxtapose (ψ x).some φ)).trans (hjux _ _)) v
  · rintro t k (⟨rfl, rfl⟩ | ⟨ψ, n, P, hP, hk, rfl⟩) x i
    · rfl
    · have h1 := RationalGrading.shiftedIndex_eq hM D hg (x := x₀) (y := x₀) hk
        ((isMaslovIndex_juxtapose ha hb hab x₀.2 x₀.2 x₀.2 hk hk _).2 rfl) hP.1
        (isClassMultiplicity_juxtapose hz x₀.2 x₀.2 x₀.2 hP.1 hP.1)
      obtain ⟨-, hP⟩ := (hasNormalizedDomain_iff hz ψ n P).1 hP
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change i - n = i - k
        linarith
      · rw [hP]
        exact (congrArg _ (hloop ψ)).trans (add_zero _)

/-- **On a rational homology sphere every system of orientations is canonical.** -/
theorem isCanonicalOrientation [ConnectedSpace M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (hg : 0 < D.genus) (or : D.Orientations)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : D.IsCanonicalOrientation or s :=
  isCanonicalOrientation_of_infinityHomology hM hg
    (hasInfinityTowers_of_signedTriangles (M := { carrier := M, orientation := o })
      (fun _ hq _ {_} _ _ _ _ _ {_} F => hasSignedTriangles F hq) hM s D hg or)

end RefinedNotions
