/-
The hat group of a structure is a part of the total hat group.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValues
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.EmptyWindows

/-!
# Summands of the total hat group

The generators of a `Spin^c` structure span a part of the signed hat complex of all generators.  So
an element of the total group comes from at most one element of the group of the structure, and the
class of a generator comes from the class of this generator in its structure.

## Main results

* `RefinedNotions.OpenBookClass.eq_of_isInSummand`: the element is unique.
* `RefinedNotions.OpenBookClass.exists_isInSummand_of_isGeneratorClass`: the class of a generator.
-/

open Set Function HeegaardFloer FloerAnalysis StatementNotions Finsupp
open FarFloer.ContactIndependence
open FurtherProofs.ContactClass hiding integralGroup

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The generators of a structure are different ones among all generators. -/
theorem injective_inclusion_spinGenerators {D : AnalyticDiagram X.orientation} :
    Injective (Prod.map (inclusion (subset_univ (D.spinGenerators s))) (@id Flavour.hat.levels)) :=
  (inclusion_injective _).prodMap injective_id

/-- **The boundary in the generators of a structure** is that of the part there. -/
theorem levelDifferential_comapDomain {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {o : D.Orientations} (w : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ) :
    levelDifferential (signedCoefficients o J (D.spinGenerators s)) Flavour.hat.levels
        (w.comapDomain _ injective_inclusion_spinGenerators.injOn) =
      (levelDifferential (signedCoefficients o J univ) Flavour.hat.levels w).comapDomain _
        injective_inclusion_spinGenerators.injOn := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite Flavour.hat.levels := finite_singleton (0 : ℤ)
  let i : D.spinGenerators s × Flavour.hat.levels →
    ↥(univ : Set D.Generator) × Flavour.hat.levels := Prod.map (inclusion (subset_univ _)) id
  have hi : Injective i := injective_inclusion_spinGenerators
  ext y
  have h1 : levelDifferential (signedCoefficients o J univ) Flavour.hat.levels
      (w - (w.comapDomain i hi.injOn).mapDomain i) (i y) = 0 := by
    refine apply_eq_zero fun x hx => ?_
    by_contra hne
    obtain ⟨φ, -⟩ := exists_class_of_signedCoefficients_ne_zero
      ((levelMap_hat_single _ x (i y)).symm.trans_ne hne)
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x.1.1
    obtain rfl := SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D ht y.1.2 φ
    refine hx ?_
    obtain ⟨x, rfl⟩ : ∃ x', i x' = x := ⟨(⟨x.1.1, ht⟩, x.2), rfl⟩
    rw [Finsupp.sub_apply, mapDomain_apply hi, comapDomain_apply, sub_self]
  rw [map_sub, Finsupp.sub_apply, ← mapDomain_signed_hat, mapDomain_apply hi, sub_eq_zero] at h1
  exact h1.symm

/-- The part of a boundary in the generators of a structure is a boundary there. -/
theorem exists_signed_hat_eq_of_apply {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {o : D.Orientations} {w : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ}
    {v : D.spinGenerators s × Flavour.hat.levels →₀ ℤ}
    (h : ∀ y, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels w
      (Prod.map (inclusion (subset_univ _)) id y) = v y) :
    ∃ u, levelDifferential (signedCoefficients o J (D.spinGenerators s)) Flavour.hat.levels u =
      v :=
  ⟨_, (levelDifferential_comapDomain w).trans (Finsupp.ext h)⟩

variable {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
  {b : n.diagram.integralHomology o n.path .hat univ}

open Classical in
/-- The inclusion of the group of a structure on cycles. -/
theorem hasClass_mapDomain_of_isInSummand {h : integralGroup n o}
    (hb : IsOpenBookClass.IsInSummand n o h b)
    {v : n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ} (hv : HasClass v h) :
    HasClass (v.mapDomain (Prod.map (inclusion (subset_univ _)) id)) b := by
  obtain ⟨ι, hι, rfl⟩ := hb
  have hι : InducesOnHomology (levelMap (fun (x : n.diagram.spinGenerators s)
    (y : (univ : Set n.diagram.Generator)) (k : ℤ) => if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0)
      Flavour.hat.levels) ι := hι
  rw [FurtherProofs.OpenBook.levelMap_inclusion (subset_univ _)] at hι
  obtain ⟨hv, rfl⟩ := hv
  obtain ⟨hfv, e⟩ := hι.2.2 v hv
  exact ⟨hfv, e.symm⟩

/-- **The part in a summand** is unique. -/
theorem eq_of_isInSummand {h h' : integralGroup n o} (hb : IsOpenBookClass.IsInSummand n o h b)
    (hb' : IsOpenBookClass.IsInSummand n o h' b) : h = h' := by
  obtain ⟨v, hv⟩ := exists_hasClass_of h
  obtain ⟨v', hv'⟩ := exists_hasClass_of h'
  have h1 := hasClass_mapDomain_of_isInSummand hb hv
  have h2 := hasClass_mapDomain_of_isInSummand hb' hv'
  obtain ⟨w, hw⟩ := (h1.iff_of_cycle h2.cycle).1 h2
  have hi := (inclusion_injective (subset_univ (n.diagram.spinGenerators s))).prodMap
    (injective_id (α := Flavour.hat.levels))
  obtain ⟨u, hu⟩ := exists_signed_hat_eq_of_apply (s := s) (v := v' - v) fun y =>
    (DFunLike.congr_fun hw _).trans (congrArg₂ (· - ·) (mapDomain_apply hi v' y)
      (mapDomain_apply hi v y))
  exact ((hv.iff_of_cycle hv'.cycle).2 ⟨u, hu⟩).unique hv'

/-- **The class of a generator** comes from its class in the structure. -/
theorem exists_isInSummand_of_isGeneratorClass {x : n.diagram.Generator}
    (hx : x ∈ n.diagram.spinGenerators s) (hb : IsGeneratorClass ⟨x, mem_univ _⟩ b) :
    ∃ h : integralGroup n o, IsGeneratorClass ⟨x, hx⟩ h ∧ IsOpenBookClass.IsInSummand n o h b := by
  have hm : mapDomain (Prod.map (inclusion (subset_univ (n.diagram.spinGenerators s))) id)
      (single ((⟨x, hx⟩, ⟨0, rfl⟩) : n.diagram.spinGenerators s × Flavour.hat.levels) (1 : ℤ)) =
      single (⟨x, mem_univ _⟩, ⟨0, rfl⟩) 1 := mapDomain_single
  obtain ⟨h, hh⟩ := exists_hasClass (c := signedCoefficients o n.path (n.diagram.spinGenerators s))
    (v := single (⟨x, hx⟩, ⟨0, rfl⟩) 1) (mapDomain_injective
      ((inclusion_injective (subset_univ _)).prodMap injective_id)
      ((mapDomain_signed_hat s _).trans ((congrArg _ hm).trans ((HasClass.cycle hb).trans
        mapDomain_zero.symm))))
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o n.path s
  exact ⟨h, hh, ι, hι, (hasClass_mapDomain_of_isInSummand ⟨ι, hι, rfl⟩ hh).unique (hm ▸ hb)⟩

end RefinedNotions.OpenBookClass

end
