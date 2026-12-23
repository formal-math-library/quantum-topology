import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.SatakeTheory.Tori.Fibres.GerbeProduct
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.HeckeLift
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ChainEnds

/-!
# Chains that shift the degrees

Let one Hecke colour act at one point on bundles of a torus. The chains whose last bundle has the
degrees of the first one, shifted by a given tuple of integers, are determined by the last bundle
and the tuple of points: they have the same D-modules.

## Main definitions and results

* `SatakeTheory.Tori.lastPair`: the last bundle of a chain and its tuple of points.
* `SatakeTheory.Tori.ShiftsDegrees`, `SatakeTheory.Tori.shiftInclusion`: the chains that shift the
  degrees.
* `SatakeTheory.Tori.isEquivalence_dmodPullback_lastPair`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {r : ℕ}
  (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] [Unique I] {ρ : ModuleOperation.{u + 1}}
  {l : I → Fin ρ.tgt.size} (h : IsStep l)

variable (H X ρ) in
/-- The last bundle of a chain and its tuple of points. -/
abbrev lastPair : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
    ((bunStack X (hopfGroup k H)).prod
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  ClassicalPrestack.prodLift (cutFunctor (finish ρ)) (tupleFunctor X (hopfGroup k H) ρ)

omit [Unique I] in
include h in
/-- The last bundle and the tuple determine morphisms of chains. -/
theorem injective_lastPair_map (a b : (curveFibre X (hopfGroup k H) ρ).obj) :
    Function.Injective ((lastPair H X ρ).map : (a ⟶ b) → _) := fun φ ψ e => by
  have e' : (cutFunctor (finish ρ)).map φ = (cutFunctor (finish ρ)).map ψ :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
  exact stepFunctor_map_injective h (injective_heckeModified_map _ _ e')

include h in
/-- **Over a reduced algebra morphisms of the last bundles and the tuples come from chains** whose
first bundles have the same degrees. -/
theorem exists_lastPair_map_eq {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    (hr : _root_.IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj b)) {d : Fin r → ℤ}
    (ha : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start ρ)).obj a))
    (hb : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start ρ)).obj b))
    (μ : (lastPair H X ρ).obj a ⟶ (lastPair H X ρ).obj b) :
    ∃ φ : a ⟶ b, (lastPair H X ρ).map φ = μ := by
  have hv : μ.fst.map = μ.snd.val := by
    have hw := μ.w
    exact (Category.comp_id _).symm.trans (hw.trans (Category.id_comp _))
  obtain ⟨m, hm⟩ := exists_heckeModified_map_eq f (A := (stepFunctor X H h).obj a)
    (C := (stepFunctor X H h).obj b) hr ha hb μ.fst fun i =>
      (congrFun μ.snd.2 ⟨l i⟩).symm.trans (by rw [hv]; rfl)
  have hmv : HeckePoint.Hom.map m = μ.snd.val := (congrArg BunPoint.Hom.map hm).trans hv
  obtain ⟨φ, rfl⟩ := exists_map_stepFunctor h m μ.snd hmv
  exact ⟨φ, ClassicalPrestack.FiberProductPoint.Hom.ext hm (CategoryOfElements.ext _ _ _ hmv)⟩

variable (H X ρ) in
/-- The chains whose last bundle has the degrees of the first one shifted by `n`. -/
def ShiftsDegrees (n : Fin r → ℤ) : ObjectProperty (curveFibre X (hopfGroup k H) ρ).obj := fun a =>
  ∃ d, HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start ρ)).obj a) ∧
    HasDegrees (coordinate f) (d + n) ((cutFunctor (finish ρ)).obj a)

omit [IsAlgClosed k] in
theorem ShiftsDegrees.of_hom {n : Fin r → ℤ} {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    (φ : a ⟶ b) : ShiftsDegrees H f X ρ n a → ShiftsDegrees H f X ρ n b := fun ⟨d, h, h'⟩ =>
  ⟨d, h.of_hom ((cutFunctor (GlobalCut.start ρ)).map φ), h'.of_hom ((cutFunctor (finish ρ)).map φ)⟩

variable (H X ρ) in
/-- The inclusion of the chains that shift the degrees by `n`. -/
abbrev shiftInclusion (n : Fin r → ℤ) :
    (ClassicalPrestack.restrictPoints (curveFibre X (hopfGroup k H) ρ) (ShiftsDegrees H f X ρ n)
      (ShiftsDegrees.of_hom f)).toBasedCategory ⥤ᵇ
        (curveFibre X (hopfGroup k H) ρ).toBasedCategory :=
  ClassicalPrestack.restrictPointsι _ _ _

include h in
/-- Morphisms of chains that shift the degrees are those of their last bundles and tuples, over a
reduced algebra. -/
theorem bijective_lastPair_map (n : Fin r → ℤ) {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    (ha : ShiftsDegrees H f X ρ n a) (hb : ShiftsDegrees H f X ρ n b)
    (hr : _root_.IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj b))
    (hn : Nontrivial ((curveFibre X (hopfGroup k H) ρ).p.obj b)) :
    Function.Bijective ((lastPair H X ρ).map : (a ⟶ b) → _) := by
  refine ⟨injective_lastPair_map h a b, fun μ => ?_⟩
  obtain ⟨d, h₁, h₂⟩ := ha
  obtain ⟨d', h₁', h₂'⟩ := hb
  obtain rfl : d = d' := add_right_cancel (HasDegrees.eq hn (h₂.of_hom μ.fst) h₂')
  exact exists_lastPair_map_eq f h hr h₁ h₁' μ

include h in
/-- Every bundle of given degrees with a tuple of points is the last one of a chain that shifts the
degrees by `n`. -/
theorem exists_lastPair_hom (n d : Fin r → ℤ)
    {y : ((bunStack X (hopfGroup k H)).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj}
    (hy : HasDegrees (coordinate f) d y.fst) :
    ∃ a, ShiftsDegrees H f X ρ n a ∧ Nonempty ((lastPair H X ρ).obj a ⟶ y) := by
  let t := StackLine.Iso.refl (StackLine.trivial (bunStack X (hopfGroup k H)))
  obtain ⟨-, b, ⟨i⟩, hb⟩ := exists_chain_ends f t default h (y := (prodSection _ t).obj y) hy
    (d - n)
  refine ⟨(forgetCurveRoots _ ρ).obj b, ⟨d - n, hb, ?_⟩, ?_⟩
  · rw [sub_add_cancel]
    exact hy.of_hom (SquareRootPoint.Hom.point i.hom.fst)
  · exact ⟨{ fst := SquareRootPoint.Hom.point i.inv.fst, snd := i.inv.snd, w := i.inv.w }⟩

include h in
/-- **Chains that shift the degrees are their last bundles and tuples**, on D-modules. -/
theorem isEquivalence_dmodPullback_lastPair [Algebra ℚ k] (n : Fin r → ℤ) :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
      ((shiftInclusion H f X ρ n).comp (lastPair H X ρ))) := by
  refine ClassicalPrestack.isEquivalence_dmodPullback_of_clopen _ (fun z z' hr hn => ?_)
    fun y _ => ?_
  · exact (bijective_lastPair_map f h n z.property z'.property hr hn).comp
      ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun m => ⟨ObjectProperty.homMk m, rfl⟩⟩
  · obtain ⟨m, e, he, hd⟩ := exists_degrees_cover (coordinate f) y.fst
    refine ⟨m, e, he, fun i b φ _ h' => ?_⟩
    obtain ⟨d, hd⟩ := hd i b.fst φ.fst h'
    obtain ⟨a, ha, ⟨g⟩⟩ := exists_lastPair_hom f h n d hd
    exact ⟨⟨a, ha⟩, ⟨g⟩⟩

end SatakeTheory.Tori

end
