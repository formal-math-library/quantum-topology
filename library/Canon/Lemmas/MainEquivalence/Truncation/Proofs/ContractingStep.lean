import Canon.Lemmas.MainEquivalence.Truncation.Proofs.BundleSteps
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.ChartTriangles
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.ContractingTriangle
import Canon.Lemmas.MainEquivalence.Truncation.RestrictedChart

/-!
# The truncation at a contracting step

Let an open part of a prestack be the union of another one and of zero sections of contracting
charts. The crystals on it that vanish over the smaller part are those of degrees at least `n` of a
t-structure, for all `n`.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_of_contractingCharts`: prestacks with charts.
* `SatakeTheory.MainEquivalence.exists_tStructure_of_isContractingStep`: the stack of bundles.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated
open AlgebraicGeometry ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback underlyingPullback_id
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

open scoped ZeroObject

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- On a chart in an open part only zero vanishes on this part. -/
theorem isZero_of_vanishingOn {U : ObjectProperty X.obj} {w : X.obj} (hw : U w)
    {M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w)))}
    (hM : vanishingOn U w M) : IsZero M := by
  have := (isMultiplicative_smoothPointMaps X).1
  have h : ClassicalPrestack.pointMap (𝟙 w) = 𝟙 _ := by
    rw [ClassicalPrestack.pointMap, X.p.map_id, op_id, CategoryTheory.Functor.map_id]
    exact ReductionPoint.schemeDeRhamPrestackMap_id _
  have h' := hM w (𝟙 w) ((smoothPointMaps X).id_mem w) hw
  rw [pointPullback, h, underlyingPullback_id] at h'
  exact h'

/-- **The crystals that vanish on an open part belong to a t-structure** if smooth charts in this
part and contracting charts with zero section outside reach every point. -/
theorem exists_tStructure_of_contractingCharts {P : ObjectProperty X.obj}
    (hP : ∀ w, P w → Algebra.Smooth k (X.p.obj w))
    (hX : ∀ w, P w → ∀ b : X.obj, Algebra.Smooth k (X.p.obj b) →
        ∃ (c : X.obj) (m : w ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
          smoothPointMaps X n ∧
          ∀ {y : X.obj} (f : w ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (h : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
      ∃ (w b : X.obj) (m : x ⟶ b) (_ : w ⟶ b), (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        P w ∧ (U w ∨ ∃ (c : X.ContractingChart) (d : ℕ),
          Nonempty (CoordinateSystem k c.base (Fin d)) ∧ c.point = w ∧
            ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U a} F := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  let Λ := {w : X.obj // P w ∧ (U w ∨ ∃ (c : X.ContractingChart) (d : ℕ),
      Nonempty (CoordinateSystem k c.base (Fin d)) ∧ c.point = w ∧
        ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)}
  have (w : Λ) : Algebra.Smooth k (X.p.obj w.1) := hP w.1 w.2.1
  refine exists_tStructure_of_chart_triangles (fun w : Λ => w.1) (fun x _ p => ?_)
    (fun w => hX w.1 w.2.1) hU ?_
  · obtain ⟨w, b, m, n, hm, hp, hw⟩ := h x p
    exact ⟨⟨w, hw⟩, b, m, ⟨n⟩, hm, hp⟩
  · rintro ⟨w, -, hw | ⟨c, d, ⟨hd⟩, rfl, hc⟩⟩ F
    · refine ⟨_, 0, 𝟙 _, 0, 0, contractible_distinguished _, ?_, fun Z f hZ =>
        (isZero_of_vanishingOn hw hZ).eq_of_tgt _ _⟩
      intro c f _ _
      obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
        (hD := isStableCategory_qcoh _)
        (preservesSmallColimits_underlyingPullback_field (ClassicalPrestack.pointMap f))
      exact (pointPullback f).map_isZero (isZero_zero _)
    · exact exists_triangle_contractingChart c hd hc F

/-- **The truncation at a contracting step** of the gerbe of square roots of a line on the stack of
bundles. -/
theorem exists_tStructure_of_isContractingStep [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k)))))
    (hG : HopfAlgebra.IsReductive k H)
    {U U' : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hU' : (squareRootGerbe L).IsOpenPart U')
    (h : (squareRootGerbe L).IsContractingStep U U') :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh
        (restrictPoints (squareRootGerbe L) U' hU'.of_hom).deRham)),
      ∀ n F, t.ge n F ↔ ZeroOver {a | U ((restrictPointsι _ _ hU'.of_hom).obj a)} F := by
  let Y := restrictPoints (squareRootGerbe L) U' hU'.of_hom
  let ι := restrictPointsι (squareRootGerbe L) U' hU'.of_hom
  refine exists_tStructure_of_contractingCharts (X := Y) (U := fun a => U (ι.obj a))
    (P := fun a => Algebra.Smooth k (Y.p.obj a) ∧
      (squareRootGerbe L).HasInfinitesimalLifting (ι.obj a))
    (fun w hw => hw.1) (fun w ⟨hw₀, hw⟩ b hb => ?_)
    ⟨fun f => hU.of_hom (ι.map f), fun x hx => ?_⟩ fun x p => ?_
  · have : Algebra.Smooth k ((squareRootGerbe L).p.obj b.obj) := hb
    have : Algebra.Smooth k ((squareRootGerbe L).p.obj (ι.obj w)) := hw₀
    obtain ⟨c, m, n, hc, hn, hc'⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L hw b.obj
    refine ⟨⟨c, hU'.of_hom m w.property⟩, U'.homMk m, U'.homMk n, hc', hn, fun {y} f g => ?_⟩
    obtain ⟨t, ht, htu⟩ := hc f.hom g.hom
    exact ⟨U'.homMk t, ⟨U'.hom_ext ht.1, U'.hom_ext ht.2⟩, fun s hs => U'.hom_ext
      (htu s.hom ⟨congrArg (·.hom) hs.1, congrArg (·.hom) hs.2⟩)⟩
  · obtain ⟨I, hI⟩ := @hU.exists_ideal x.obj hx
    exact ⟨I, fun y f => hI y.obj f.hom⟩
  · obtain ⟨w, b, m, n, hm, hp, hw, hl, hw', hc⟩ :=
      exists_chart_of_isContractingStep L hG hU hU' h x.obj x.property p
    refine ⟨⟨w, hw'⟩, ⟨b, hU'.of_hom m x.property⟩, U'.homMk m, U'.homMk n, hm, hp, ⟨hw, hl⟩, ?_⟩
    obtain hc | ⟨c, d, hd, rfl, hc⟩ := hc
    · exact .inl hc
    · exact .inr ⟨c.restrict hw', d, hd, rfl, fun y f => hc y.obj f.hom⟩

end SatakeTheory.MainEquivalence
