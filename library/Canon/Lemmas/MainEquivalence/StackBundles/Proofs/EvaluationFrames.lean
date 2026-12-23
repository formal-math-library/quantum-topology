import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Exists
import Canon.Lemmas.MainEquivalence.Covectors.PointCharts
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.FewFrames
import Canon.Lemmas.MainEquivalence.StackBundles.SectionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.MainEquivalence.SectionBundle

/-!
# Compact crystals on the frames of the evaluation bundle

On the square roots of a line at bundles without first cohomology, the sections of a twist lie
inside their values on a large closed subscheme of the chart at infinity, and their frames are
covered by retracts of one smooth chart.  So a crystal is compact on the frames of the bundle of
values and of the root if it is compact on smooth charts.

## Main results

* `LanglandsStatement.injective_sectionEvaluation`: sections are determined by their values.
* `LanglandsStatement.factorsFiniteSums_evaluationFrames`: compact crystals on the frames.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory.CoarseFunctor.Joint (IsFrameLength chartRestriction exists_isUnit_of_span_eq_top)
open SatakeTheory.MainEquivalence
open LanglandsSpectral (FrameScheme exists_frameScheme)

noncomputable section

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

/-- The members of a frame of sections span the sections. -/
theorem IsFrame.span_range_eq_top {k H R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : Picard.TwoChartCurve k} {n a : ℕ}
    {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {m : ℤ}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v)
    {w : Fin a → LinearMap.ker (T.cechBase c m)} (hw : ∀ i, (w i).1 = v i) :
    Submodule.span R (Set.range w) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨r, hr, -⟩ := hv.existsUnique x.1 ((T.cechBase_apply ..).symm.trans x.2)
  have h : x = ∑ i, r i • w i := Subtype.ext (hr.symm.trans (by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (T.baseSMul c (r i)) (hw i).symm))
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ClassicalLanglands.BunG.TwoChartTorsor

namespace LanglandsStatement

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {n a : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) {m : ℤ}
  (ha : IsFrameLength C.toTwoChartCurve c m a)

variable {C hc L ha} in
/-- The frames of the bundle of sections are frames of the families. -/
theorem isFrame_sectionBundle {x : (vanishingGerbe C hc L m).obj}
    (v : (sectionBundle C hc L ha).frames.obj x) :
    (restriction C (SquareRootPoint.point x.obj)).family.IsFrame c m fun i => (v.1 i).1 := by
  let T := (restriction C (SquareRootPoint.point x.obj)).family
  let b : Module.Basis (Fin a) (BunPoint.algebra (SquareRootPoint.point x.obj))
      (LinearMap.ker (T.cechBase c m)) := (sectionBundle C hc L ha).basis v
  have h := T.isFrame_of_basis b
  have e : ∀ i, b i = v.1 i := (sectionBundle C hc L ha).basis_apply v
  have e' : (fun i => (b i).1) = fun i => (v.1 i).1 := funext fun i => congrArg Subtype.val (e i)
  exact e' ▸ h

variable {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)

include hσ in
/-- Over a field, sections are determined by their values on a large closed subscheme. -/
theorem injective_sectionEvaluation {d : ℕ} (hd : 2 * m < d)
    [Module.Finite k (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s ^ d})]
    (x : (vanishingGerbe C hc L m).obj) (hx : IsField ((vanishingGerbe C hc L m).p.obj x)) :
    Function.Injective (sectionEvaluation C hc L ha (Ideal.span {C.toTwoChartCurve.s ^ d}) x) := by
  let T := (restriction C (SquareRootPoint.point x.obj)).family
  obtain ⟨s, hs, hfr⟩ := ha T x.property
  have hl : IsLocalRing ((vanishingGerbe C hc L m).p.obj x) := by
    let := hx.toField
    infer_instance
  have : IsLocalRing (BunPoint.algebra (SquareRootPoint.point x.obj)) := hl
  obtain ⟨g, hg, hu⟩ := exists_isUnit_of_span_eq_top hs
  obtain ⟨v, hv⟩ := hfr g hg (TwoChartTorsor.Hom.id T) hu
  refine (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext ?_
  exact TwoChartTorsor.eq_zero_of_mk_snd_eq_zero hσ hc x.property hv hd
    ((T.cechBase_apply ..).symm.trans w.2) hw

section Frames

variable [CharZero k] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hc ha hμ hσ htop

/-- **Compact crystals on the frames of the evaluation bundle** with a generator of the root: a
crystal that is compact on smooth charts is compact there. -/
theorem factorsFiniteSums_evaluationFrames {d : ℕ} (hd : 2 * m < d)
    [Module.Finite k (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s ^ d})]
    {M : StableHomotopy (isStableCategory_qcoh (vanishingGerbe C hc L m).deRham)}
    (hM : ∀ z : (vanishingGerbe C hc L m).obj,
      Algebra.Smooth k ((vanishingGerbe C hc L m).p.obj z) →
        (squareRootGerbe L).HasInfinitesimalLifting z.obj →
          factorsFiniteSums.{u} _ ((chartRestriction z).obj M)) :
    factorsFiniteSums.{u} _ ((pullbackCrystals (elementsProj (vanishingGerbe C hc L m)
      ((vanishingPart C L m c).ι ⋙ FunctorToTypes.prod
        ((evaluationBundle C hc (Ideal.span {C.toTwoChartCurve.s ^ d})).onGerbe L).frames
          (rootBundle L).frames))).obj M) := by
  obtain ⟨Q⟩ := exists_frameScheme hσ hc hμ htop m a
  let Y := vanishingGerbe C hc L m
  let K := sectionBundle C hc L ha
  let D := (rootBundle L).restrict (vanishingPart C L m c) (vanishingPart_of_hom C hc L m)
  have hz := fun (x : Y.obj) (v : K.frames.obj x) =>
    Q.existsUnique_point x.property (isFrame_sectionBundle v)
  choose z hz hz' using hz
  obtain ⟨p, P, v₀, t, δ, h, hp, hp'⟩ := exists_isGerbeChart L hc hμ Q
  let q := P.hom (restriction C p.point) (𝟙 _)
  have hT := TwoChartTorsor.surjective_cech_mono h.surjective_cech (sub_one_lt m).le
  let p₀ : Y.obj := ⟨p, q.surjective_cech hc h.surjective_cech⟩
  have hq := q.isFrame hc hT h.isFrame
  let w₀ : K.frames.obj p₀ := ⟨fun i => ⟨q.mapPair (v₀ i),
    (TwoChartTorsor.cechBase_apply ..).trans (hq.mem i)⟩, hq.span_range_eq_top fun _ => rfl⟩
  have he (x : Y.obj) (e : D.frames.obj x) :
      Submodule.span (Y.p.obj x) {e.1 0} = ⊤ :=
    (congrArg (Submodule.span _) (Set.range_unique (f := e.1))).symm.trans e.2
  have key := fun (i : Fin (Nat.card Q.ι)) (x : Y.obj) (v : K.frames.obj x)
      (e : D.frames.obj x) (hu : IsUnit (z x v (partFunctions Q i))) =>
    h.existsUnique_hom (restriction C (SquareRootPoint.point x.obj)) x.property
      (isFrame_sectionBundle v) (hz x v) (Pi.single i 1) (by simpa [Pi.single_apply] using hu)
      (ε := e.1 0) (he x e)
  choose g hg hg' using key
  refine StackBundle.factorsFiniteSums_frames K
    (((evaluationBundle C hc _).onGerbe L).restrict (vanishingPart C L m c)
        (vanishingPart_of_hom C hc L m)) (G := D.frames) (StackBundle.hasSmoothElements_frames _)
    (E := sectionEvaluation C hc L ha _) (fun f v => ?_)
    (injective_sectionEvaluation C hc L ha hσ hd)
    (f := fun i x v _ => z x v (partFunctions Q i)) (fun i {x y} f v e => ?_)
    (fun x hx v e => ?_) (p := p₀) (w := w₀) (fun i x v e hu => ObjectProperty.homMk (g i x v e hu))
    (fun i {x y} f v e hx hy => ?_) (fun i x v e hu => ?_) (fun {x} f hf => ?_)
  · rfl
  · exact DFunLike.congr_fun (hz' y (K.frames.map f v) _ (Q.map ((restriction C
      (SquareRootPoint.point x.obj)).hom (restriction C (SquareRootPoint.point y.obj))
        (SquareRootPoint.Hom.point f.hom)) (hz x v))).symm (partFunctions Q i)
  · have h₁ := Q.span_eq_top x.property (isFrame_sectionBundle v) (hz x v)
    by_contra! h₀
    rw [← range_comp_partFunctions, Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h₀ i)] at h₁
    have := hx.nontrivial
    exact bot_ne_top (α := Ideal (Y.p.obj x)) h₁
  · refine ObjectProperty.hom_ext _ (hg' i y _ _ hy (g i x v e hx ≫ f.hom) ⟨?_, fun j => ?_, ?_⟩)
    · exact (P.mapPair_hom_comp (restriction C (SquareRootPoint.point x.obj)) _ _ _ _).trans
        (congrArg (_ ∘ ·) (hg i x v e hx).1)
    · refine (congrArg f.hom.point.map.hom ((hg i x v e hx).2.1 j)).trans ?_
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · exact congrArg f.hom.root (hg i x v e hx).2.2
  · refine Subtype.ext (funext fun j => Subtype.ext ?_)
    refine ((congrFun (P.mapPair_hom_comp (restriction C p.point)
      (restriction C (SquareRootPoint.point x.obj)) (𝟙 _) (g i x v e hu).point v₀) j).symm.trans
        ?_).trans (congrFun (hg i x v e hu).1 j)
    exact congrArg (fun f => (P.hom _ f).mapPair (v₀ j)) (Category.id_comp (g i x v e hu).point)
  · refine hM x (RingHom.smooth_algebraMap.1 ?_) (hasInfinitesimalLifting_of_smooth hp f.hom hf)
    exact (Y.p.map f).hom.comp_algebraMap ▸
      (RingHom.smooth_algebraMap.2 hp').comp hf

end Frames

end LanglandsStatement

end
