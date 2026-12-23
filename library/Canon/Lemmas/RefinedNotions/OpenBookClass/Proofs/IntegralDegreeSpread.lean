/-
Lemmas only: the degrees of classes over the integers are spread alike on all diagrams.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedMarks
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SignedSteps
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The spread of the degrees over the integers

In a rational homology sphere the homology over the integers of the hat complexes has a relative
grading, and moves between diagrams carry classes of one degree to classes of one degree.  All
diagrams are joined by moves.  So the degrees of two classes that are not zero differ by no more
than those of two generators on one chosen diagram, and one number bounds these differences on all
diagrams, for all structures and paths.

## Main definitions

* `RefinedNotions.OpenBookClass.IsEssentialCycle`: homogeneous cycles that are no boundaries.

## Main results

* `RefinedNotions.OpenBookClass.exists_abs_sub_le_of_hasTorsionChernClass`: one structure.
* `RefinedNotions.OpenBookClass.exists_abs_sub_le_of_finite_homology`: **all structures.**
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis StatementNotions FurtherProofs.OpenBook SingularHomology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The chain `v` over the integers is a cycle of degree `e` and no boundary. -/
def IsEssentialCycle {D : AnalyticDiagram X.orientation} (o : D.Orientations) (J : D.StructurePath)
    {G : Set D.Generator} (M : D.Generator → ℤ) (v : G × Flavour.hat.levels →₀ ℤ) (e : ℤ) : Prop :=
  let δ := AnalyticDiagram.integralHomology.differential SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint J (fun _ _ φ O => CoherentOrientation.diskSign o J φ O)
    Flavour.hat.levels G
  δ v = 0 ∧ (∀ y, v y ≠ 0 → M y.1 = e) ∧ ∀ b, δ b ≠ v

/-- The class of such a cycle is not zero. -/
theorem IsEssentialCycle.hatClass_ne_zero {D : AnalyticDiagram X.orientation} {o : D.Orientations}
    {J : D.StructurePath} {G : Set D.Generator} {M : D.Generator → ℤ}
    {v : G × Flavour.hat.levels →₀ ℤ} {e : ℤ} (h : IsEssentialCycle o J M v e) :
    hatClass (diskCoefficient o J G) v h.1 ≠ 0 := fun h0 =>
  let ⟨b, hb⟩ := (PolynomialHomology.cycleClass_eq_zero _).1 h0
  h.2.2 b hb

variable (ht : HasTorsionChernClass X.orientation s) {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
include ht

/-- Where there are cycles of degree `e` that are no boundaries, there is a generator of degree
`e + k` at the other end of an isomorphism that shifts degrees. -/
theorem exists_generator_of_shiftsDegrees {F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (hF : ShiftsDegrees 0 F.toLinearMap) {M : n.diagram.Generator → ℤ}
    {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M') :
    ∃ k : ℤ, ∀ (v : n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) (e : ℤ),
      IsEssentialCycle o n.path M v e → ∃ x, M' x = e + k := by
  have hc := lowersByOne_diskCoefficient ht o n.path hM 0
  have hc' := lowersByOne_diskCoefficient ht o' n'.path hM' 0
  obtain ⟨k, hk⟩ := hF M M' hM hM' hc hc'
  refine ⟨k, fun v e h => ?_⟩
  set a := hatClass (diskCoefficient o n.path (n.diagram.spinGenerators s)) v h.1
  have ha : homologyPart hc e a = a := (homologyPart_hatClass hc e v h.1).trans
    (hatClass_congr ((Finsupp.filter_eq_self_iff _ _).2 fun p hp => by
      have hp2 : (p.2 : ℤ) = 0 := p.2.2
      rw [levelDegree, hp2, h.2.1 p hp, mul_zero, add_zero]))
  obtain ⟨w, hw, hFw⟩ := exists_hatClass_eq
    (c := diskCoefficient o' n'.path (n'.diagram.spinGenerators s)) (F a)
  have h1 : F a = homologyPart hc' (e + k) (F a) := (congrArg F ha.symm).trans (hk e a)
  rw [← hFw, homologyPart_hatClass] at h1
  have h2 : chainPart (L := Flavour.hat.levels)
      (fun x : n'.diagram.spinGenerators s => M' x) 0 (e + k) w ≠ 0 := fun h0 =>
    h.hatClass_ne_zero (F.map_eq_zero_iff.1 (hFw.symm.trans (h1.trans
      ((hatClass_congr (hw := map_zero _) h0).trans
        ((PolynomialHomology.cycleClass_eq_zero _).2 ⟨0, map_zero _⟩)))))
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h2
  have h3 := (Finset.mem_filter.1 (Finsupp.mem_support_iff.2 hp)).2
  have hp2 : (p.2 : ℤ) = 0 := p.2.2
  rw [levelDegree, hp2, mul_zero, add_zero, Nat.cast_zero, Int.modEq_zero_iff] at h3
  exact ⟨p.1, h3⟩

/-- **The bound for one structure**: on all diagrams, for all paths, the degrees of cycles over the
integers that are no boundaries differ by no more than one number. -/
theorem exists_abs_sub_le_of_hasTorsionChernClass : ∃ w : ℕ, ∀ (n : FloerVertex X .hat s)
    (o : n.diagram.Orientations), n.diagram.IsCanonicalOrientation o s →
      ∀ M : n.diagram.Generator → ℤ, n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M →
      ∀ (v v' : n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
        IsEssentialCycle o n.path M v e → IsEssentialCycle o n.path M v' e' → |e - e'| ≤ w := by
  rcases isEmpty_or_nonempty (FloerVertex X .hat s) with h0 | ⟨⟨n'⟩⟩
  · exact ⟨0, fun n => h0.elim n⟩
  obtain ⟨M', hM'⟩ := GaugeAnalysis.exists_isRelativeGrading n'.diagram s
  have := AnalyticBridge.finite_generator n'.diagram
  obtain ⟨w, hw⟩ := (Set.finite_range fun p : n'.diagram.Generator × n'.diagram.Generator =>
    |M' p.1 - M' p.2|.toNat).bddAbove
  refine ⟨w, fun n o ho M hM v v' e e' h h' => ?_⟩
  obtain ⟨o', E, hE, -⟩ := (FurtherProofs.ContactClass.joinsWindows_of_isEmpty (κ := Empty)
    (fun _ => ∅) (fun _ => ∅) n n').1 o
  obtain ⟨F, hF, -⟩ | ⟨h0, -⟩ := SignedFloerLimit.exists_or_of_eq
    (q := fun _ _ F => ShiftsDegrees 0 F.toLinearMap)
    ⟨fun _ => .refl ht _ _, fun hF => hF.symm, fun hF hG => hG.comp ht hF⟩
    (fun hF => shiftsDegrees_of_isSignedStepMap ht hF)
    (hE.of_eq (hatClass (diskCoefficient o n.path (n.diagram.spinGenerators s)) v h.1)).symm
  · obtain ⟨k, hk⟩ := exists_generator_of_shiftsDegrees ht hF hM hM'
    obtain ⟨x, hx⟩ := hk v e h
    obtain ⟨y, hy⟩ := hk v' e' h'
    have := Int.toNat_le.1 (hw ⟨(x, y), rfl⟩)
    rwa [hx, hy, add_sub_add_right_eq_sub] at this
  · exact absurd (h0 (SignedFloerLimit.isInCanonicalClass ho)) h.hatClass_ne_zero

omit ht in
/-- **The bound for a rational homology sphere**: one number for all structures. -/
theorem exists_abs_sub_le_of_finite_homology (hX : Finite (integralH1 X.carrier)) :
    ∃ w : ℕ, ∀ (s : X.SpinClass) (n : FloerVertex X .hat s) (o : n.diagram.Orientations),
      n.diagram.IsCanonicalOrientation o s → ∀ M : n.diagram.Generator → ℤ,
      n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M →
      ∀ (v v' : n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
        IsEssentialCycle o n.path M v e → IsEssentialCycle o n.path M v' e' → |e - e'| ≤ w := by
  have hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
  have : Finite X.SpinClass :=
    (FloerTheory.NegativeDefinite.finite_and_natCard_vectorFieldClass X.orientation hY).1
  have := Fintype.ofFinite X.SpinClass
  choose w hw using fun s : X.SpinClass => exists_abs_sub_le_of_hasTorsionChernClass
    (hasTorsionChernClass_of_isRationalHomologySphere X.orientation hY s)
  exact ⟨Finset.univ.sup w, fun s n o ho M hM v v' e e' h h' =>
    (hw s n o ho M hM v v' e e' h h').trans
      (by exact_mod_cast Finset.le_sup (f := w) (Finset.mem_univ s))⟩

end RefinedNotions.OpenBookClass

end
