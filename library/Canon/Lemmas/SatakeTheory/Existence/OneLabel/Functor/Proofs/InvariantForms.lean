import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ChartIsometries
import Canon.Lemmas.SatakeTheory.Existence.Spinor.OuterStages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SectionTwist

/-!
# Half-twisted crystals do not depend on the invariant form

Two invariant forms on the Lie algebra differ by a self-adjoint automorphism.  It acts on the
sections of a chain off its point, keeps the sections of the bundles and takes determinants of
spinors to such determinants.  So it compares the canonical square roots of the relative
determinants for the two forms.

## Main definitions and results

* `SatakeTheory.formIsometries`: the isometries between the forms of charts.
* `SatakeTheory.nonempty_rootedCrystals_form_iso`: the half-twisted crystals agree.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDiscHom)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F F' : AdjointForm k H} {φ : adjointComodule k H ≅ adjointComodule k H}

section Range

variable {B : ChainPoint.{u, w} X (hopfGroup k H)} {hB : (colour B.operation).isHecke = true}
  {i j : 𝒜.Chart} {L : Set (Label B.operation)} (hL : L = Set.univ)
include hL

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- An automorphism of the Lie algebra and a change of charts keep the sections of a bundle around
the point. -/
theorem map_twist_scale_range (m : ChainNode B.operation) :
    (LinearMap.range (outerMap hB hL m)).map
        ((outerTwist φ hB).toLinearMap ∘ₗ outerScale (𝒜 := 𝒜) i j) =
      LinearMap.range (outerMap hB hL m) :=
  (Submodule.map_comp _ _ _).trans ((congrArg _ (map_range_eq_of_smul (j₀ := outerMap hB hL m)
    fun x => (outerScale_nodeRestrict i j hL _ x).symm)).trans (map_outerTwist_range φ _))

/-- On these sections both are linear over the functions around the point. -/
theorem nodeRestrict_twist_scale {m : ChainNode B.operation} (hm : m.around L ≤ topNode hB)
    (x : B.SectionsOn L m) :
    nodeRestrict hm (((𝒜.change i j (B.discOn L) : functionsFunctor.obj (B.discOn L)) •
      (sectionTwist φ).toLinearMap) x) =
        ((outerTwist φ hB).toLinearMap ∘ₗ outerScale i j) (nodeRestrict hm x) :=
  (congrArg (nodeRestrict hm) ((sectionTwist φ).map_smul _ x).symm).trans
    ((outerTwist_nodeRestrict φ hm _).symm.trans (congrArg (outerTwist φ hB)
      (outerScale_nodeRestrict i j hL hm x).symm))

end Range

/-- **An automorphism of the Lie algebra compares the canonical roots** of two invariant forms, over
morphisms of chains and for all charts. -/
theorem IsFormIso.isSpinorMap (h : IsFormIso φ F F') {A B : ChainPoint.{u, w} X (hopfGroup k H)}
    {i j : 𝒜.Chart} (hA : IsSpinorChart 𝒜 F A i) (hB : IsSpinorChart 𝒜 F' B j)
    (f : ChainPoint.Hom A B) [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]
    (ht : topNode hA.isHecke ≤ (topNode hB.isHecke).lift f.operation) :
    IsSpinorMap (hA.toSpinorSpace hH) (hB.toSpinorSpace hH) f
      ((outerTwist φ hB.isHecke).toLinearMap.comp (chartPush f ht i j)) where
  form_map x := (h.chartForm_outerTwist _).trans
    (outerForm_chartPush f ht F.basis F.invariant hA.card_points hB.card_points hA.mem hB.mem x)
  map_mem {D E} h' _ hx := (map_outerTwist_range φ _).le (Submodule.mem_map_of_mem
    (hx.elim fun x hx => hx ▸ chartPush_outerMap_mem f ht D.labels_eq_univ E.labels_eq_univ
      (n := D.before) (m := E.before) h'.before_le_lift x))
  exists_isPushedBy {D E} h' :=
    have hi := 𝒜.mem_of_hom (wholeDiscHom f) hA.mem
    exists_isRunPushed hH (Q := chartForm 𝒜 F B hB.isHecke i)
      (fun hL n _ h => isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det
        hB.card_points hi hL h _ _ (hL ▸ hB.exists_frame n))
      (outerForm_nodePush F.basis F.invariant hA.card_points hB.card_points hA.mem f ht)
      (v := (outerTwist φ hB.isHecke).toLinearMap ∘ₗ outerScale i j)
      (fun x => (h.chartForm_outerTwist _).trans
        (outerForm_outerScale F.basis F.invariant hB.card_points hi hB.mem x))
      (fun _ y => (h.polar_outerTwist _ _).trans ((polar_outerScale i j F.basis F.invariant
        F.isSymm _ _).trans (congrArg _ (outerScale_outerTwist φ y))))
      (fun x => congrArg (outerTwist φ hB.isHecke) (outerScale_nodePush f ht i j x)) _
      (isPushOf_outerPush f ht h' D.labels_eq_univ E.labels_eq_univ)
      (map_twist_scale_range E.labels_eq_univ E.before)
      (map_twist_scale_range E.labels_eq_univ E.after)
      (keepsStages_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hB.card_points hi
        E.labels_eq_univ E.agreesOff_before_after _
        (E.labels_eq_univ ▸ le_topNode hB.isHecke E.after ∅)
        (E.labels_eq_univ ▸ hB.exists_frame E.before)
        (nodeRestrict_twist_scale E.labels_eq_univ _) (nodeRestrict_twist_scale E.labels_eq_univ _))

variable (𝒜) in
/-- **The isometries between the forms of charts** of an automorphism of the Lie algebra. -/
def formIsometries (h : IsFormIso φ F F') : ChartIsometries hH 𝒜 𝒜 F F' where
  toSpinorMap _ _ _ _ _ _ hA hB f :=
    ⟨_, h.isSpinorMap hH hA hB f (topNode_le_lift_of_subsingleton _)⟩
  map_map_left _ _ _ _ _ _ _ _ _ hA hB hC f g x := congrArg (outerTwist φ hC.isHecke)
    (chartPush_chartPush f _ g _ _ (𝒜.mem_of_hom (wholeDiscHom f) hA.mem) hB.mem hC.mem x)
  map_map_right _ _ _ _ _ _ _ _ _ hA hB hC f g x := (chartPush_outerTwist φ g _ _).trans
    (congrArg (outerTwist φ hC.isHecke) (chartPush_chartPush f _ g _ _
      (𝒜.mem_of_hom (wholeDiscHom f) hA.mem) hB.mem hC.mem x))

variable (𝒜 F F') in
/-- **Half-twisted crystals do not depend on the invariant form.** -/
theorem nonempty_rootedCrystals_form_iso {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {I : Type} [Nonempty I]
    (c : I → ChainNode ρ) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ≅ rootedCrystals hH 𝒜 F' hρ hL c) :=
  (exists_isFormIso F F').elim fun _ h =>
    (formIsometries hH 𝒜 h).nonempty_rootedCrystals_iso hρ hL c

end SatakeTheory
