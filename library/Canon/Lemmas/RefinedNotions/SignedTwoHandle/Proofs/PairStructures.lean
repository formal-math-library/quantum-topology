/-
Pairs of handlebodies that belong to no structure have no object over the integers.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CircleReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.NaturalReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureMorphisms
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairStructures

/-!
# The structures of a pair of handlebodies, over the integers

The generators of a diagram with the label of a pair of its handlebodies belong to `Spin^c`
structures with this pair.  So in a theory of surfaces the object of the pair is zero when the Floer
homology of all its structures vanishes.

## Main definition

* `RefinedNotions.SignedNaturality.SurfaceTheory.IsDetectedByParts`: paths made up of zero objects are
  zero.

## Main result

* `RefinedNotions.SignedNaturality.exists_isDiagramPair_or_isZero`: pairs with objects that are not
  zero.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap pairModel
open BasedSurface StatementNotions
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Paths made up of zero objects**: the object of a path is zero if each generator comes from one
of a path with the object zero that is carried to it. -/
def SurfaceTheory.IsDetectedByParts {f : Flavour} (T : SurfaceTheory f SignedGroup.{0}) : Prop :=
  ∀ ⦃P Q : PointedDiagram⦄ (m : Fin P.k) (m' : Fin Q.k) ⦃κ : H1 P.Surface⦄ ⦃κ' : H1 Q.Surface⦄
    ⦃Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface⦄ ⦃a b : CircleFamily P⦄
    ⦃ha : IsDiagramFamily P a⦄ ⦃hb : IsDiagramFamily P b⦄ ⦃hx : CurveFamily.Crosses a b⦄
    ⦃S' : TupleSystem Q⦄ ⦃a' b' : CircleFamily Q⦄ ⦃ha' : IsDiagramFamily Q a'⦄
    ⦃hb' : IsDiagramFamily Q b'⦄ ⦃hx' : CurveFamily.Crosses a' b'⦄ ⦃Z' : MarkedSurface Q.Surface⦄
    ⦃r' : CirclePath S' ha' hb' hx' Z'⦄, AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ' →
      (∀ y : (withCircles ha' hb' hx').Generator, y.1 ∈ S' a' b' →
        ∃ (S : TupleSystem P) (Z : MarkedSurface P.Surface) (r : CirclePath S ha hb hx Z),
          IsCarried Φ r r' ∧ (∃ x : (withCircles ha hb hx).Generator, x.1 ∈ S a b ∧
            Carries Φ x.1 y.1) ∧ Limits.IsZero ((T.on P m κ).obj r)) →
        Limits.IsZero ((T.on Q m' κ').obj r')

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A structure with a diagram without generators has no Floer homology in any diagram. -/
theorem isZero_officialGroup_of {n' : FloerVertex X .hat s}
    (hn : ¬(n'.diagram.spinGenerators s).Nonempty) (o : n.diagram.Orientations) :
    Limits.IsZero (officialGroup n o) :=
  SignedGroup.isZero_iff_subsingleton.2 <| subsingleton_of_forall_eq (α := integralGroup n o) 0
    fun _ => by_contra fun hx => hn (nonempty_of_ne_zero hx n')

variable {T : SurfaceTheory .hat SignedGroup.{0}} (hT : T.IsDetectedByParts) (B : SurfaceNecks T)
  (G : ∀ t : X.SpinClass, OwnGroups T t) {F : BasedSurface}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {Q : BodyPair F}
include hT G

/-- **Each pair with an object that is not zero is that of a structure.**  On a diagram that is
admissible for all structures, a pair of the two handlebodies is the pair of a structure whose
diagrams have generators, or its object is zero. -/
theorem exists_isDiagramPair_or_isZero (hn : n.diagram.IsAdmissible)
    (hd : F.IsReadOn n.diagram.basepoint d) (hl : Q.lower.IsReadBy d n.diagram.lower)
    (hu : Q.upper.IsReadBy d n.diagram.upper) :
    (∃ t, (∀ k : FloerVertex X .hat t, (k.diagram.spinGenerators t).Nonempty) ∧
      IsDiagramPair t n.diagram d Q) ∨
    Limits.IsZero (B.pairModel.toBendTheory.obj (.ofBodyPair Q)) := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  have hg : 0 < n.diagram.genus + 1 - 1 := by
    obtain ⟨a, ha, -⟩ := hl
    exact ha.pos
  set E := AnalyticBridge.pointed n.diagram hg
  have he : F.IsReadOn (E.w (0 : Fin 1)) d := hd
  obtain ⟨w, hw, hJ⟩ := exists_pairVertex (E := E) rfl he hn hd hl hu
  have hκ : SignedPair.IsSignClass (D := E) (.ofBodyPair Q) d 0 := isSignClass_zero rfl
  have := B.isIso_circleHom (E := E) rfl he hκ w
  refine Limits.IsZero.of_iso ?_ (asIso (B.circleHom (E := E) rfl he hκ w)).symm
  refine hT (P := E) (Q := E) (0 : Fin 1) (0 : Fin 1) (κ := 0) (Φ := (d.trans d.symm).symm)
    (ha := FloerAnalysis.Isotopy.isDiagramFamily_lower _)
    (hb := FloerAnalysis.Isotopy.isDiagramFamily_upper _) (hx := E.crosses)
    (fun l _ => by rw [map_zero, map_zero, map_zero]) fun y hy => ?_
  obtain ⟨κ, hκ, hy⟩ := hy
  obtain ⟨g, hg'⟩ := hw.exists_generatorEquiv
  have hx : Carries (d.trans d.symm) y.1 (g.symm y).1 := (hg' _ _).2 (g.apply_symm_apply y).symm
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram (g.symm y)
  have h₀ : IsDiagramPair t n.diagram d Q := isDiagramPair_of_hasLabel hd hl hu hκ ht
    ((hasLabel_iff (E := E) rfl hw hx _).2 hy)
  let n₀ := withClass n (isAdmissibleFor_hat hn t)
  have hw₀ : IsReadVertex n₀ (d.trans d.symm) w :=
    isReadVertex_of_marking (n := n₀) (E := E) rfl h₀ hw hJ
  obtain ⟨k, hk⟩ := not_forall.1 fun h => h0 ⟨t, h, h₀⟩
  exact ⟨_, _, ownPath n₀ hg, isCarried_ownPath (n := n₀) hg rfl hw₀, ⟨g.symm y, ht,
    Carries.symm (h := (d.trans d.symm).toHomeomorph) hx⟩, (isZero_officialGroup_of hk _).of_iso
      ((G t).iso (n := n₀) (isAbsoluteFor_absoluteSystem t) hg).symm⟩

end RefinedNotions.SignedNaturality
