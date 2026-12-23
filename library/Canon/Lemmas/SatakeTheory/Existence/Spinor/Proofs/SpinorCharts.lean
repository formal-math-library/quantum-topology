import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorChartsLocally

/-!
# Images of charts with spinors

A chart with spinors of a chain at one point is one of every chain that comes from it.

## Main results

* `SatakeTheory.IsSpinorChart.map`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory
open LanglandsTheory.Hecke (le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label labelMap)
open SatakeTheory.OneLabel (HasFrame card_points_of_subsingleton wholeDisc wholeDiscHom)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {i : 𝒜.Chart}

include hH in
/-- **Charts with spinors are kept** by morphisms of chains. -/
theorem IsSpinorChart.map (h : IsSpinorChart 𝒜 F A i) (f : ChainPoint.Hom A B)
    [Subsingleton (Label B.operation)] (hB : (colour B.operation).isHecke = true) :
    IsSpinorChart 𝒜 F B i := by
  have := h.subsingleton
  have hi := 𝒜.mem_of_hom (wholeDiscHom f) h.mem
  have hframe (m : ChainNode B.operation) : HasFrame B (m.around Set.univ) :=
    HasFrame.map f (around_lift_le f.operation m) (h.exists_frame (m.lift f.operation))
  refine ⟨inferInstance, hB, hi, hframe, fun m m' => ?_⟩
  obtain ⟨c, hc, ρ, ν, ε, hs, hρ⟩ := h.exists_spinor (m.lift f.operation) (m'.lift f.operation)
  let _ := f.map.hom.toRingHom.toAlgebra
  let _ := (isUnit_two (wholeDisc A)).invertible
  let _ := (isUnit_two (wholeDisc B)).invertible
  have hone := card_points_of_subsingleton A
  have hone' := card_points_of_subsingleton B
  have hL : (Set.univ : Set (Label A.operation)) = labelMap f.operation '' Set.univ :=
    (Set.eq_univ_of_forall (s := labelMap f.operation '' Set.univ)
      fun _ => ⟨0, trivial, Subsingleton.elim _ _⟩).symm
  have hm := around_lift_le f.operation m
  have hm' := around_lift_le f.operation m'
  have ht := topNode_le_lift_of_subsingleton (hA := h.isHecke) (hB := hB) f.operation
  have ha := agreesOff_of_eq_univ rfl (m.lift f.operation) (m'.lift f.operation)
  have ha' := agreesOff_of_eq_univ rfl m m'
  obtain ⟨c', hc', -, ρ', ν', ε', hs', hρ'⟩ := exists_spinor_map
    (isParamChange_pushSections hH f hL ha ha' hm hm')
    (isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone h.mem rfl ha
      (le_topNode h.isHecke _ ∅) (le_topNode h.isHecke _ ∅) (h.exists_frame _))
    (isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone' hi rfl ha'
      (le_topNode hB _ ∅) (le_topNode hB _ ∅) (hframe m))
    (isLagrangian_range_nodeRestrict F.basis F.invariant hH F.isSymm F.isUnit_det hone' hi rfl
      (le_topNode hB _ ∅) (hframe m')).isotropic
    (exists_imageStage_le hH f hL ha ha' hm hm') (g := nodePush f ht) (a := 1)
    (outerForm_nodePush F.basis F.invariant hone hone' h.mem f ht)
    (fun x => by
      rw [Units.val_one, one_smul, pushSections_eq_nodePush]
      exact nodePush_nodeRestrict f _ _ hm ht x)
    (fun x => by
      rw [Units.val_one, one_smul, pushSections_eq_nodePush]
      exact nodePush_nodeRestrict f _ _ hm' ht x) hc hs hρ
  exact ⟨c', hc', ρ', ν', ε', hs', hρ'⟩

end SatakeTheory
