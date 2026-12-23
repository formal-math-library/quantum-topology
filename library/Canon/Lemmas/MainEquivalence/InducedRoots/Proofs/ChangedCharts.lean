import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicSpinors
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# Other charts with spinors

## Main definitions

* `SatakeTheory.IsSpinorChart.rootChange`: canonical roots for two charts.

## Main results

* `SatakeTheory.IsSpinorChart.of_mem`: every chart around the point of a chain with a chart with
  spinors is such a chart.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel (card_points_of_subsingleton wholeDisc wholeDiscHom)

namespace SatakeTheory

attribute [local instance] SatakeTheory.invertibleTwo

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {hA : (colour A.operation).isHecke = true}
  {i j : 𝒜.Chart}

/-- Changes of the chart keep the sections of a bundle. -/
theorem map_outerScale (hi : 𝒜.mem i (wholeDisc A)) (hj : 𝒜.mem j (wholeDisc A))
    (n : ChainNode A.operation) : (outerRange hA n).map (outerScale i j) = outerRange hA n := by
  have h (i j : 𝒜.Chart) {s : OuterSections A hA} (hs : s ∈ outerRange hA n) :
      outerScale i j s ∈ outerRange hA n := by
    obtain ⟨s, rfl⟩ := hs
    exact ⟨_, (outerScale_nodeRestrict i j rfl (le_topNode hA n ∅) s).symm⟩
  refine le_antisymm ?_ fun s hs => ⟨_, h j i hs, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h i j hs
  · rw [outerScale_apply, outerScale_apply, smul_smul, outerChange, outerChange, ← map_mul,
      ← Units.val_mul, 𝒜.change_mul hi hj hi, 𝒜.change_self hi, Units.val_one, map_one, one_smul]

/-- **Other charts around the point** have spinors, too. -/
theorem IsSpinorChart.of_mem [CharZero k] [IsAlgClosed k] {F : AdjointForm k H}
    (h : IsSpinorChart 𝒜 F A i) (hj : 𝒜.mem j (wholeDisc A)) : IsSpinorChart 𝒜 F A j where
  subsingleton := h.subsingleton
  isHecke := h.isHecke
  mem := hj
  exists_frame := h.exists_frame
  exists_spinor n n' := by
    have := h.subsingleton
    obtain ⟨c, hc, ρ, ν, ε, hs, hρ⟩ := h.exists_spinor n n'
    obtain ⟨c', hc', ρ', ν', ε', hs', -, hρ'⟩ := exists_isSpinor_map_sup (outerScale i j)
      (outerForm_outerScale F.basis F.invariant (card_points_of_subsingleton A) h.mem hj) (K := ⊥)
      (fun x y hy => by simp [(Submodule.mem_bot _).1 hy]) hc hs hρ
    rw [sup_bot_eq, sup_bot_eq, map_outerScale h.mem hj, map_outerScale h.mem hj] at hρ'
    exact ⟨c', hc', ρ', ν', ε', hs', hρ'⟩

section Change

variable {B : ChainPoint.{u, w} X (hopfGroup k H)} {hB : (colour B.operation).isHecke = true}
  (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation) {l : 𝒜.Chart}

/-- A change of the chart before a morphism of chains. -/
theorem chartPush_chartPush_id (h₀ : topNode hA ≤ (topNode hA).lift (ChainPoint.Hom.id A).operation)
    (hi : 𝒜.mem i (wholeDisc A)) (hj : 𝒜.mem j (wholeDisc A)) (hl : 𝒜.mem l (wholeDisc B))
    (s : OuterSections A hA) :
    chartPush f h j l (chartPush (ChainPoint.Hom.id A) h₀ i j s) = chartPush f h i l s := by
  have e : ChainPoint.Hom.comp (ChainPoint.Hom.id A) f = f := Category.id_comp (X := A) (Y := B) f
  have h' : topNode hA ≤ (topNode hB).lift
      (ChainPoint.Hom.comp (ChainPoint.Hom.id A) f).operation := e.symm ▸ h
  rw [chartPush_chartPush (ChainPoint.Hom.id A) h₀ f h h' hi hj hl, chartPush_apply,
    chartPush_apply, ← nodePush_nodePush (ChainPoint.Hom.id A) f h₀ h h', nodePush_id]

/-- A change of the chart after a morphism of chains. -/
theorem chartPush_id_chartPush (h₀ : topNode hB ≤ (topNode hB).lift (ChainPoint.Hom.id B).operation)
    (hi : 𝒜.mem i (wholeDisc B)) (hj : 𝒜.mem j (wholeDisc B)) (hl : 𝒜.mem l (wholeDisc B))
    (s : OuterSections A hA) :
    chartPush (ChainPoint.Hom.id B) h₀ j l (chartPush f h i j s) = chartPush f h i l s := by
  have e : ChainPoint.Hom.comp f (ChainPoint.Hom.id B) = f := Category.comp_id (X := A) (Y := B) f
  have h' : topNode hA ≤ (topNode hB).lift
      (ChainPoint.Hom.comp f (ChainPoint.Hom.id B)).operation := e.symm ▸ h
  rw [chartPush_chartPush f h (ChainPoint.Hom.id B) h₀ h' hi hj hl, chartPush_apply,
    chartPush_apply, ← nodePush_nodePush f (ChainPoint.Hom.id B) h h₀ h', nodePush_id]

end Change

section Roots

set_option linter.unusedSectionVars false -- slow on relative determinants

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {F : AdjointForm k H} {B : ChainPoint.{u, w} X (hopfGroup k H)} {l m : 𝒜.Chart}
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]

namespace IsSpinorChart

variable (h : IsSpinorChart 𝒜 F A i) (h' : IsSpinorChart 𝒜 F A j) (g : IsSpinorChart 𝒜 F B l)
  (g' : IsSpinorChart 𝒜 F B m) (f : ChainPoint.Hom A B) {D : RootSet A.operation}
  {D' : RootSet B.operation} (hD : RootSet.IsComap f.operation D D')

theorem lineMap_lineMap_id (t : (h.toSpinorSpace hH).line D) :
    (h'.toSpinorMap hH g f).lineMap hD ((h.toSpinorMap hH h' (ChainPoint.Hom.id A)).lineMap
      (RootSet.isComap_id_iff.2 rfl) t) = (h.toSpinorMap hH g f).lineMap hD t :=
  Subtype.ext (fockMap_fockMap (h.toSpinorMap hH h' (ChainPoint.Hom.id A)).map
    (h.toSpinorMap hH h' (ChainPoint.Hom.id A)).form_map
    ((h.toSpinorMap hH h' (ChainPoint.Hom.id A)).map_mem (RootSet.isComap_id_iff.2 rfl))
    (fun _ => rfl) (chartPush_chartPush_id f _ _ h.mem h'.mem g.mem)
    ((h'.toSpinorMap hH g f).map_mem hD) ((h.toSpinorMap hH g f).map_mem hD) t.1)

theorem lineMap_id_id (t : (h.toSpinorSpace hH).line D) :
    (h'.toSpinorMap hH h (ChainPoint.Hom.id A)).lineMap (RootSet.isComap_id_iff.2 rfl)
      ((h.toSpinorMap hH h' (ChainPoint.Hom.id A)).lineMap (RootSet.isComap_id_iff.2 rfl) t) = t :=
  (h.lineMap_lineMap_id hH h' h _ _ t).trans
    (SpinorMap.lineMap_id (fun x => chartPush_id h.mem _ x) _ t)

variable (D) in
/-- **The change of the chart of the canonical root.** -/
noncomputable def rootChange :
    (h.toSpinorSpace hH).line D ≃ₗ[A.algebra] (h'.toSpinorSpace hH).line D where
  toFun := (h.toSpinorMap hH h' (ChainPoint.Hom.id A)).lineMap (RootSet.isComap_id_iff.2 rfl)
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  invFun := (h'.toSpinorMap hH h (ChainPoint.Hom.id A)).lineMap (RootSet.isComap_id_iff.2 rfl)
  left_inv := h.lineMap_id_id hH h'
  right_inv := h'.lineMap_id_id hH h

/-- A change of the chart after a morphism of chains, for the roots. -/
theorem rootChange_lineMap (t : (h.toSpinorSpace hH).line D) :
    g.rootChange hH g' D' ((h.toSpinorMap hH g f).lineMap hD t) =
      (h.toSpinorMap hH g' f).lineMap hD t :=
  Subtype.ext (fockMap_fockMap (h.toSpinorMap hH g f).map (h.toSpinorMap hH g f).form_map
    ((h.toSpinorMap hH g f).map_mem hD) (fun _ => rfl)
    (chartPush_id_chartPush f _ _ (𝒜.mem_of_hom (wholeDiscHom f) h.mem) g.mem g'.mem)
    ((g.toSpinorMap hH g' (ChainPoint.Hom.id B)).map_mem (RootSet.isComap_id_iff.2 rfl))
    ((h.toSpinorMap hH g' f).map_mem hD) t.1)

/-- **Changes of the charts commute with morphisms of chains.** -/
theorem lineMap_rootChange (t : (h.toSpinorSpace hH).line D) :
    (h'.toSpinorMap hH g' f).lineMap hD (h.rootChange hH h' D t) =
      g.rootChange hH g' D' ((h.toSpinorMap hH g f).lineMap hD t) :=
  (h.lineMap_lineMap_id hH h' g' f hD t).trans (h.rootChange_lineMap hH g g' f hD t).symm

end IsSpinorChart

end Roots

end SatakeTheory
