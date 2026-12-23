/-
The Floer groups at the diagram of the annulus open book of `S² × S¹`.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.FurtherProofs.ContactClass.ContactPage
import Canon.Lemmas.StatementNotions.SignedContactElement.TwoGenerators
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleDiagram
import Canon.Models.FurtherNotions.AnnulusBook.Diagram

/-!
# The Heegaard pair of the annulus book

The diagram of the annulus book has two generators, which belong to one `Spin^c` structure.  Two
bigons go from the one to the other, and for a generic path they cancel, so the hat group is the
span of both generators.  The distinguished generator of a contact diagram has no disc out of it
that avoids the basepoint, so only the end of the bigons can be one.

## Main definitions

* `HeegaardFloer.AnnulusBook.vertex`: the diagram with a generic path for which the bigons cancel.

## Main results

* `HeegaardFloer.AnnulusBook.exists_equiv`: the hat group, spanned by the two generators.
* `HeegaardFloer.AnnulusBook.eq_finishGenerator`: the one distinguished generator.
-/

open scoped Manifold ContDiff Real
open Set Metric FloerAnalysis

noncomputable section

namespace HeegaardFloer.AnnulusBook

open FloerTheory.SphereCircleVertex (torusDiagram)
open SphereCircleModel (Space)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The diagram with a generic path for which the two bigons cancel. -/
def vertex (s : based.SpinClass) :
    FloerVertex (reversedBased based.orientation based.basepoint) .hat s where
  diagram := diagram
  path := (FloerTheory.SphereCircleVertex.evenVertex s).path
  inclusion_basepoint := (FloerTheory.SphereCircleVertex.evenVertex s).inclusion_basepoint
  isAdmissible := by
    have h := (FloerTheory.SphereCircleVertex.evenVertex s).isAdmissible
    have key : ∀ o : Manifold.Orientation (𝓡 3) Space, o = SphereCircleModel.orientation →
        ∀ h : _, AnalyticDiagram.IsAdmissibleFor (o := o)
          { torusDiagram with isDiagram := h } .hat s := by
      rintro _ rfl _
      exact h
    exact key _ (Manifold.Orientation.neg_neg _) _
  mem_generic := (FloerTheory.SphereCircleVertex.evenVertex s).mem_generic

/-- Both generators belong to one `Spin^c` structure. -/
theorem exists_spinGenerators_eq_univ :
    ∃ s : based.SpinClass, diagram.spinGenerators s = univ :=
  FurtherTheory.OrientationSystems.SphereCircle.exists_spinGenerators_eq_univ
    SphereCircleFinger.inclusion_torusBasepoint_mem

/-- All counts of discs of the diagram with this path vanish. -/
theorem levelCount_eq_zero (s : based.SpinClass) (x y : (vertex s).diagram.spinGenerators s)
    (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ (vertex s).diagram.lower)
      (range ∘ (vertex s).diagram.upper) (vertex s).diagram.basepoint (vertex s).path x.1.1 y.1.1
        n = 0 :=
  FloerTheory.SphereCircleVertex.exists_genericPath_levelCount_eq_zero.choose_spec.2 x.1 y.1 n

/-- The generators of the diagram are the two ends of the bigons. -/
theorem eq_or_eq (x : diagram.Generator) :
    x.1 = SineBigon.startGenerator.1 ∨ x.1 = SineBigon.finishGenerator.1 := by
  have hcurves := FurtherTheory.OrientationSystems.SphereCircle.range_curves
  have hmem : x.1 ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1) := by
    rw [← hcurves.1, ← hcurves.2]
    exact x.2
  exact (SineBigon.eq_upperGen_or_eq_lowerGen ⟨x.1, hmem⟩).imp
    (congrArg fun g : SineBigon.Gen => g.1) (congrArg fun g : SineBigon.Gen => g.1)

/-- The ends of the bigons are generators of the diagram, and different. -/
theorem mem_generators : (∃ x : diagram.Generator, x.1 = SineBigon.startGenerator.1) ∧
    (∃ x : diagram.Generator, x.1 = SineBigon.finishGenerator.1) ∧
      SineBigon.startGenerator.1 ≠ SineBigon.finishGenerator.1 := by
  have hcurves := FurtherTheory.OrientationSystems.SphereCircle.range_curves
  have key : ∀ g : SineBigon.Gen, ∃ x : diagram.Generator, x.1 = g.1 := fun g => ⟨⟨g.1, by
    show g.1 ∈ torus (range ∘ SphereCircleFinger.lowerCurve) ∩
      torus (range ∘ SphereCircleFinger.upperCurve)
    rw [hcurves.1, hcurves.2]
    exact g.2⟩, rfl⟩
  exact ⟨key SineBigon.upperGen, key SineBigon.lowerGen,
    fun h => SineBigon.upperGen_ne_lowerGen (Subtype.ext h)⟩

/-- The start of the bigons is not the middle of a strip of a page with the outer basepoint. -/
theorem mk_ne_startGenerator {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1) {Q : Set AngleTorus}
    {G : Fin 1 → ℂ → AngleTorus}
    (h : FurtherProofs.ContactClass.IsPage a b SphereCircleFinger.torusBasepoint univ Q G) :
    SymmetricProductSpace.mk (fun i => G i (1 / 2)) ≠ SineBigon.startGenerator.1 := by
  classical
  intro hG
  subst ha hb
  obtain ⟨f, hf, hv⟩ := FloerTheory.SphereCircleVertex.exists_domain_upper
  have hz : SphereCircleFinger.torusBasepoint ∈
      offCurves (range ∘ TorusSlopes.flat) (range ∘ SineBigon.wave 1) := by
    have h1 : SphereCircleFinger.half ≠ 1 := fun h => by
      have h := congrArg (fun u : Circle => (u : ℂ).re) h
      norm_num [SphereCircleFinger.coe_half] at h
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact h1 (SineBigon.mem_range_flat.1 hk)
    · refine h1 ((SineBigon.mem_range_wave.1 hk).trans ?_)
      show Circle.exp (SphereCircleFinger.half : ℂ).im = 1
      simp
  have hcount := h.count_le (x := SineBigon.startGenerator.1)
    (y := SineBigon.finishGenerator.1)
    (fun q hq q' hq' => hf.eq_of_mem_connectedComponentIn
      (fun k => (FloerTheory.SphereCircleVertex.isClosed_curves k).1)
      (fun k => (FloerTheory.SphereCircleVertex.isClosed_curves k).2) hq hq')
    (hf.hasCorners SineBigon.diagram.isCurveFamily_lower SineBigon.diagram.isCurveFamily_upper
      SineBigon.diagram.crosses)
    (fun q hq => by
      by_cases hu : q ∈ FloerTheory.SphereCircleVertex.upperRegion
      · exact ((hv q hq).1 hu).ge.trans' zero_le_one
      · exact ((hv q hq).2 hu).ge)
    ((hv _ hz).2 FloerTheory.SphereCircleVertex.torusBasepoint_notMem.1) (mem_univ 0)
  rw [← hG] at hcount
  have hmem := Multiset.count_pos.1 (hcount.trans_lt' (Multiset.count_pos.2
    (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)))
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hmem
  refine SineBigon.upperGen_ne_lowerGen (Subtype.ext (hG.symm.trans ?_))
  exact congrArg SymmetricProductSpace.mk (funext fun i => (Subsingleton.elim i 0 ▸ hk.symm))

/-- **Only the end of the bigons is distinguished**, whatever the contact structure. -/
theorem eq_finishGenerator {α : (x : Space) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {x : diagram.Generator} (hx : IsContactDiagram (-SphereCircleModel.orientation) α diagram x) :
    x.1 = SineBigon.finishGenerator.1 := by
  obtain ⟨n, L, p, F, -, -, -, -, hpage, -, hG⟩ := FurtherProofs.ContactClass.exists_isPage hx
  have hcurves := FurtherTheory.OrientationSystems.SphereCircle.range_curves
  exact (eq_or_eq x).resolve_left fun h =>
    mk_ne_startGenerator hcurves.1 hcurves.2 hpage (hG.trans h)

/-- **The hat group** of the diagram is spanned by the classes of its two generators. -/
theorem exists_equiv : ∃ (s : based.SpinClass) (x y : (vertex s).diagram.spinGenerators s)
    (e : (vertex s).floerGroup ≃+ ZMod 2 × ZMod 2),
      x.1.1 = SineBigon.startGenerator.1 ∧ y.1.1 = SineBigon.finishGenerator.1 ∧
        (∀ z, z = x ∨ z = y) ∧
          ∀ h, (IsGeneratorClass x h ↔ e h = (1, 0)) ∧ (IsGeneratorClass y h ↔ e h = (0, 1)) := by
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := mem_generators
  have hmem : ∀ x : diagram.Generator, x ∈ (vertex s).diagram.spinGenerators s := fun x => by
    show x ∈ diagram.spinGenerators s
    rw [hs]
    trivial
  have hG : ∀ z : (vertex s).diagram.spinGenerators s, z = ⟨a, hmem a⟩ ∨ z = ⟨b, hmem b⟩ :=
    fun z => (eq_or_eq z.1).imp (fun h => Subtype.ext (Subtype.ext (h.trans ha.symm)))
      fun h => Subtype.ext (Subtype.ext (h.trans hb.symm))
  obtain ⟨e, -, h1, h2⟩ := StatementNotions.exists_equiv_prod (levelCount_eq_zero s)
    (x := ⟨a, hmem a⟩) (y := ⟨b, hmem b⟩)
    (fun h => hab (ha.symm.trans ((congrArg (fun x => x.1.1) h).trans hb))) hG
  exact ⟨s, ⟨a, hmem a⟩, ⟨b, hmem b⟩, e, ha, hb, hG, fun h => ⟨h1 h, h2 h⟩⟩

end HeegaardFloer.AnnulusBook

end
