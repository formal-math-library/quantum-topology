/-
The parts of the elements of the total hat group in the structures.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.Summands

/-!
# Parts of the total hat group

The signed hat complex of all generators is the sum of those of the `Spin^c` structures.  So an
element of the total group has a part in each structure, and it is determined by them.

## Main definition

* `RefinedNotions.OpenBookClass.summandPart`: the part in a structure.

## Main results

* `RefinedNotions.OpenBookClass.eq_of_summandPart_eq`: elements with the same parts are equal.
* `RefinedNotions.OpenBookClass.isInSummand_summandPart`: elements with only one part.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis StatementNotions Finsupp
open FarFloer.ContactIndependence
open FurtherProofs.ContactClass hiding integralGroup
open ContactCurves.CobordismReduction (lowerLevel_hat_eq_zero)
open scoped Polynomial

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s t : X.SpinClass}

/-- The part of an element of the total group in the generators of a structure. -/
theorem exists_inducesOnHomology_part (D : AnalyticDiagram X.orientation) (o : D.Orientations)
    (J : D.StructurePath) (s : X.SpinClass) :
    ∃ π : D.integralHomology o J .hat univ →ₗ[ℤ[X]]
        D.integralHomology o J .hat (D.spinGenerators s),
      InducesOnHomology (Finsupp.lcomapDomain _
        (injective_inclusion_spinGenerators (D := D))) π := by
  refine exists_inducesOnHomology (f := Finsupp.lcomapDomain _ (injective_inclusion_spinGenerators
    (D := D) (s := s))) (LinearMap.ext fun v => (levelDifferential_comapDomain v).symm) ?_
  rw [lowerLevel_hat_eq_zero, lowerLevel_hat_eq_zero]
  exact (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm

/-- **The part in a structure** of an element of the total hat group. -/
def summandPart (D : AnalyticDiagram X.orientation) (o : D.Orientations)
    (J : D.StructurePath) (s : X.SpinClass) :
    D.integralHomology o J .hat univ →ₗ[ℤ[X]] D.integralHomology o J .hat (D.spinGenerators s) :=
  (exists_inducesOnHomology_part D o J s).choose

section

variable {D : AnalyticDiagram X.orientation} {o : D.Orientations} {J : D.StructurePath}
  {b b' : D.integralHomology o J .hat univ}

/-- The part in a structure on cycles. -/
theorem hasClass_summandPart {v : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ}
    (hv : HasClass v b) : HasClass (v.comapDomain _ injective_inclusion_spinGenerators.injOn)
      (summandPart D o J s b) := by
  obtain ⟨hv, rfl⟩ := hv
  obtain ⟨hfv, e⟩ := (exists_inducesOnHomology_part D o J s).choose_spec.2.2 v hv
  exact ⟨hfv, e.symm⟩

/-- **Elements with the same parts** are equal. -/
theorem eq_of_summandPart_eq (h : ∀ s, summandPart D o J s b = summandPart D o J s b') :
    b = b' := by
  obtain ⟨v, hv⟩ := exists_hasClass_of b
  obtain ⟨v', hv'⟩ := exists_hasClass_of b'
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite Flavour.hat.levels := finite_singleton (0 : ℤ)
  have h1 : ∀ s, ∃ u, levelDifferential (signedCoefficients o J (D.spinGenerators s))
      Flavour.hat.levels u = v'.comapDomain _ (injective_inclusion_spinGenerators (s := s)).injOn -
        v.comapDomain _ (injective_inclusion_spinGenerators (s := s)).injOn := fun s => by
    have h2 := hasClass_summandPart (s := s) hv
    have h3 := hasClass_summandPart (s := s) hv'
    exact (h2.iff_of_cycle h3.cycle).1 ((h s).symm ▸ h3)
  choose u hu using h1
  choose c hc using fun x => (SpinClass.existsUnique_mem_spinGenerators D x).exists
  let w : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ := Finsupp.equivFunOnFinite.symm
    fun y => u (c y.1.1) (⟨y.1.1, hc y.1.1⟩, y.2)
  have hw : ∀ s, w.comapDomain _ (injective_inclusion_spinGenerators (s := s)).injOn = u s :=
    fun s => Finsupp.ext fun y => by
      obtain ⟨⟨y, hy⟩, r⟩ := y
      obtain rfl : c y = s := (SpinClass.existsUnique_mem_spinGenerators D y).unique (hc y) hy
      rfl
  refine ((hv.iff_of_cycle hv'.cycle).2 ⟨w, Finsupp.ext fun y => ?_⟩).unique hv'
  have h2 := DFunLike.congr_fun ((levelDifferential_comapDomain w).symm.trans
    ((congrArg _ (hw (c y.1.1))).trans (hu _))) (⟨y.1.1, hc y.1.1⟩, y.2)
  exact h2

end

variable {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
  {b : n.diagram.integralHomology o n.path .hat univ}

/-- The part of an element of a summand. -/
theorem summandPart_eq {h : integralGroup n o} (hb : IsOpenBookClass.IsInSummand n o h b) :
    summandPart n.diagram o n.path s b = h := by
  obtain ⟨v, hv⟩ := exists_hasClass_of h
  have h1 := hasClass_summandPart (s := s) (hasClass_mapDomain_of_isInSummand hb hv)
  exact ((congrArg (HasClass · _) (comapDomain_mapDomain _ injective_inclusion_spinGenerators v)).mp
    h1).unique hv

/-- Elements of a summand have no part in other structures. -/
theorem summandPart_eq_zero (hst : s ≠ t) {h : integralGroup n o}
    (hb : IsOpenBookClass.IsInSummand n o h b) : summandPart n.diagram o n.path t b = 0 := by
  obtain ⟨v, hv⟩ := exists_hasClass_of h
  have h1 := hasClass_summandPart (s := t) (hasClass_mapDomain_of_isInSummand hb hv)
  refine ((congrArg (HasClass · _) (Finsupp.ext fun y => ?_)).mp h1).unique hasClass_zero
  refine mapDomain_of_notMem_range v _ fun ⟨x, hx⟩ => hst ?_
  exact (SpinClass.existsUnique_mem_spinGenerators n.diagram y.1.1).unique
    (congrArg (fun q => q.1.1) hx ▸ x.1.2) y.1.2

/-- **An element without parts in other structures** is in the summand. -/
theorem isInSummand_summandPart (hb : ∀ t ≠ s, summandPart n.diagram o n.path t b = 0) :
    IsOpenBookClass.IsInSummand n o (summandPart n.diagram o n.path s b) b := by
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o n.path s
  have h : IsOpenBookClass.IsInSummand n o (summandPart n.diagram o n.path s b) (ι _) :=
    ⟨ι, hι, rfl⟩
  refine ⟨ι, hι, eq_of_summandPart_eq fun t => ?_⟩
  obtain rfl | ht := eq_or_ne t s
  · exact summandPart_eq h
  · exact (summandPart_eq_zero ht.symm h).trans (hb t ht).symm

end RefinedNotions.OpenBookClass

end
