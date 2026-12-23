/-
Well-definedness of the 3D index and its sum over classes.
-/
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.SummandTransport

/-!
# Well-definedness and summability

With torus cusps the index is well defined with one quad choice and set of basic edges exactly
when it is with every other, and exactly when the sum over classes of edge weights exists.  The
sum over the weights on basic edges is then the sum over the classes.

## Main results

* `TuraevViro.GluedTetrahedra.IsTorusCusped.isWellDefinedAt_zero_iff`: independence of the choices.
* `TuraevViro.GluedTetrahedra.IsTorusCusped.isWellDefinedAt_zero_iff_exists_isIndexSum`: well
  defined at the row zero means summable at every row.
* `TuraevViro.GluedTetrahedra.IsIndexSum.exists_family_basic`: the index as a sum over weights on
  basic edges.
-/

noncomputable section

open Finset HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Well-definedness at the row zero does not depend on the quad choice and the basic edges. -/
theorem IsTorusCusped.isWellDefinedAt_zero_iff (hT : T.IsTorusCusped) {Q Q' : T.Tet → Fin 3}
    {B B' : Finset T.Edge} (hB : T.IsBasicEdges Q B) (hB' : T.IsBasicEdges Q' B') :
    T.IsWellDefinedAt Q B 0 ↔ T.IsWellDefinedAt Q' B' 0 :=
  ⟨fun h => hT.isWellDefinedAt (hT.isOneEfficient_of_isWellDefinedAt hB h) hB' 0,
    fun h => hT.isWellDefinedAt (hT.isOneEfficient_of_isWellDefinedAt hB' h) hB 0⟩

/-- An index sum at the row zero rules out an obstruction. -/
theorem IsTorusCusped.not_hasObstruction_of_isIndexSum (hT : T.IsTorusCusped)
    {I : LaurentSeries ℤ} (h : T.IsIndexSum 0 I) : ¬HasObstruction T.incidence := by
  intro hobs
  obtain ⟨B, hB⟩ := hT.exists_isBasicEdges fun _ => 0
  obtain ⟨X, hX, hcard, hinj⟩ := hT.isBasicEdges_compl hB
  obtain ⟨s, hs, -⟩ := h.exists_family (hT.indexSummand_add_of_mem_cuspLattice 0)
  obtain ⟨m, hm⟩ : BddBelow (⋃ x, (s x).support) := by
    rcases (⋃ x, (s x).support).eq_empty_or_nonempty with hU | hU
    · rw [hU]; exact bddBelow_empty
    · exact ⟨_, fun d hd => Set.IsWF.min_le s.isPWO_iUnion_support.isWF hU hd⟩
  refine T.infinite_basic_of_hasObstruction hT.hasFlatLinks hobs hcard hinj
    (Set.Finite.of_finite_image (f := fun k =>
      (QuotientAddGroup.mk k : (T.Edge → ℤ) ⧸ T.cuspLattice)) ?_ fun k hk l hl hkl => ?_)
  · refine ((Set.finite_Icc m 0).biUnion fun d _ => s.finite_co_support d).subset ?_
    rintro _ ⟨k, ⟨-, d, hd, hne⟩, rfl⟩
    rw [← hs k] at hne
    exact Set.mem_biUnion ⟨hm (Set.mem_iUnion.2 ⟨_, hne⟩), hd⟩ hne
  · have := hinj _ (cuspLattice_eq_redundantWeights T ▸ QuotientAddGroup.eq.1 hkl) fun e he => by
      simp [hk.1 e he, hl.1 e he]
    exact neg_add_eq_zero.1 this

/-- The index is well defined at the row zero exactly when at every row the sum over classes of
edge weights exists. -/
theorem IsTorusCusped.isWellDefinedAt_zero_iff_exists_isIndexSum (hT : T.IsTorusCusped)
    {Q : T.Tet → Fin 3} {B : Finset T.Edge} (hB : T.IsBasicEdges Q B) :
    T.IsWellDefinedAt Q B 0 ↔ ∀ ω, ∃ I, T.IsIndexSum ω I := by
  refine ⟨fun h ω => hT.exists_isIndexSum
      (hT.isOneEfficient_iff.1 (hT.isOneEfficient_of_isWellDefinedAt hB h)) ω, fun h => ?_⟩
  obtain ⟨I, hI⟩ := h 0
  exact hT.isWellDefinedAt
    (hT.isOneEfficient_iff.2 (hT.not_hasObstruction_of_isIndexSum hI)) hB 0

open Classical in
/-- The weights on basic edges meet every class once, so the index is the sum of the summands of
the quad choice over them. -/
theorem IsIndexSum.exists_family_basic {ω : T.Tet → Fin 3 → ℤ} {I : LaurentSeries ℤ}
    (h : T.IsIndexSum ω I) (hT : T.IsTorusCusped) {Q : T.Tet → Fin 3} {B : Finset T.Edge}
    (hB : T.IsBasicEdges Q B) :
    ∃ s : SummableFamily ℤ ℤ ({e // e ∈ B} → ℤ),
      (∀ k, s k = T.quadSummand Q ω (T.extendWeights B k)) ∧ s.hsum = I := by
  obtain ⟨s, hs, rfl⟩ := h.exists_family (hT.indexSummand_add_of_mem_cuspLattice ω)
  obtain ⟨X, hX, -, hinj⟩ := hT.isBasicEdges_compl hB
  let f : ({e // e ∈ B} → ℤ) → (T.Edge → ℤ) ⧸ T.cuspLattice := fun k =>
    QuotientAddGroup.mk (T.extendWeights B k)
  have hf : Function.Bijective f := by
    refine ⟨fun k l hkl => ?_, fun x => ?_⟩
    · have := hinj _ (cuspLattice_eq_redundantWeights T ▸ QuotientAddGroup.eq.1 hkl) fun e he => by
        simp [extendWeights, (hX e).1 he]
      funext i
      simpa [extendWeights, i.2] using congrFun (neg_add_eq_zero.1 this) i.1
    · obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ (k e) (hB.2.2 e) :
          ∑ e, k e • T.edgeEquationRow Q e ∈
            Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1))
      refine ⟨g, QuotientAddGroup.eq.2 ?_⟩
      rw [cuspLattice_eq_redundantWeights, ← T.sum_smul_edgeEquationRow_eq_zero_iff Q]
      simp only [Pi.add_apply, Pi.neg_apply, add_smul, neg_smul, sum_add_distrib,
        sum_neg_distrib, T.sum_extendWeights_smul Q B g, hg, neg_add_cancel]
  refine ⟨SummableFamily.Equiv (Equiv.ofBijective f hf).symm s, fun k => ?_,
    SummableFamily.hsum_equiv _ _⟩
  rw [SummableFamily.Equiv_toFun, quadSummand_eq_indexSummand]
  exact hs _

end TuraevViro.GluedTetrahedra

end
