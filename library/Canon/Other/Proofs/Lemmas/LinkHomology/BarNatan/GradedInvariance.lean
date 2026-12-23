import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedLift
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedKob

/-!
# The brackets of dotted cobordisms are invariants

Without its shifts the graded bracket is the bracket read among dotted cobordisms. The
equivalences of the moves have the degree of the change of the sum of the signs, which is the
change of the shifts, so they are equivalences of graded brackets.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory GradedDottedCob

variable (k : Type*) [CommRing k] {b : ℕ}

variable {k} in
/-- Reading among dotted cobordisms keeps the degree. -/
theorem UndottedCob.toDotted_mem_homogeneous {n : ℕ} {d : ℤ} {X Y : UndottedCob k n} {x : X ⟶ Y}
    (hx : x ∈ UndottedCob.homDegree k d X Y) :
    (UndottedCob.toDotted k n).map x ∈ DottedCob.homogeneous k d _ _ := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨f, hf, rfl, rfl⟩
    rw [UndottedCob.toDotted_map_ofCobordism]
    exact DottedCob.ofCobordism_mem_homogeneous (X := ⟨X.smoothing⟩) (Y := ⟨Y.smoothing⟩) f
  · rw [Functor.map_zero]; exact zero_mem _
  · rw [Functor.map_add]; exact add_mem ha hb
  · rw [Functor.map_smul]; exact Submodule.smul_mem _ c ha

/-- Without shifts the graded bracket is the bracket read among dotted cobordisms. -/
def forgetGradedBracketIso (D : VirtualTangleDiagram b) (hD : D.IsPlanar) :
    (forgetComplex k b).obj (D.gradedBracket k hD) ≅
      (toDottedComplex k b).obj (D.bracket k hD) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j (h : i + 1 = j) => by
    subst h
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    simp only [Functor.mapHomologicalComplex_obj_d, VirtualTangleDiagram.gradedBracket,
      VirtualTangleDiagram.bracket, VirtualTangleDiagram.bracketAlong, CochainComplex.of_d]
    erw [CochainComplex.of_d]
    rfl

/-- The entries of the map between graded brackets that a map of brackets gives. -/
theorem forgetGradedBracketIso_conj {D D' : VirtualTangleDiagram b} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (φ : D.bracket k hD ⟶ D'.bracket k hD') (r : ℤ) :
    ((forgetGradedBracketIso k D hD).hom ≫ (toDottedComplex k b).map φ ≫
      (forgetGradedBracketIso k D' hD').inv).f r =
      (UndottedCob.toDotted k b).mapMat_.map (φ.f r) := by
  simp only [forgetGradedBracketIso, HomologicalComplex.comp_f]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Diagrams of one tangle have homotopy equivalent dotted and graded brackets. -/
theorem isHomotopyEquivalent_of_moveEquiv {D D' : VirtualTangleDiagram b} (h : D.MoveEquiv D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (dottedKobBracket k D hD).IsHomotopyEquivalent (dottedKobBracket k D' hD') ∧
      (gradedKobBracket k D hD).IsHomotopyEquivalent (gradedKobBracket k D' hD') := by
  obtain ⟨e, he, he'⟩ := (h.bracketEquivalentBySigns (k := k)).2 hD hD'
  let E := (UndottedCob.toDotted k b).mapMat_.mapHomotopyEquiv e
  refine ⟨⟨E⟩, ⟨homotopyEquivOfForget
    (((HomotopyEquiv.ofIso (forgetGradedBracketIso k D hD)).trans E).trans
      (HomotopyEquiv.ofIso (forgetGradedBracketIso k D' hD').symm)) ?_ ?_⟩⟩
  · intro r i j
    have hf : (((HomotopyEquiv.ofIso (forgetGradedBracketIso k D hD)).trans E).trans
        (HomotopyEquiv.ofIso (forgetGradedBracketIso k D' hD').symm)).hom.f r i j =
        (UndottedCob.toDotted k b).map (e.hom.f r i j) :=
      congrFun (congrFun ((HomologicalComplex.congr_hom (Category.assoc _ _ _) r).trans
        (forgetGradedBracketIso_conj k hD hD' e.hom r)) i) j
    refine (congrArg (fun z => z ∈ DottedCob.homogeneous k _ _ _) hf).mpr ?_
    refine Eq.mpr (congrArg (fun t => _ ∈ DottedCob.homogeneous k t _ _) ?_)
      (UndottedCob.toDotted_mem_homogeneous (he r i j))
    show r + (D.numPositive : ℤ) - D.numNegative - (r + D'.numPositive - D'.numNegative) = _
    simp only [VirtualTangleDiagram.signSum]
    ring
  · intro r i j
    have hf : (((HomotopyEquiv.ofIso (forgetGradedBracketIso k D hD)).trans E).trans
        (HomotopyEquiv.ofIso (forgetGradedBracketIso k D' hD').symm)).inv.f r i j =
        (UndottedCob.toDotted k b).map (e.inv.f r i j) :=
      congrFun (congrFun (forgetGradedBracketIso_conj k hD' hD e.inv r) i) j
    refine (congrArg (fun z => z ∈ DottedCob.homogeneous k _ _ _) hf).mpr ?_
    refine Eq.mpr (congrArg (fun t => _ ∈ DottedCob.homogeneous k t _ _) ?_)
      (UndottedCob.toDotted_mem_homogeneous (he' r i j))
    show r + (D'.numPositive : ℤ) - D'.numNegative - (r + D.numPositive - D.numNegative) = _
    simp only [VirtualTangleDiagram.signSum]
    ring

end Canon.BarNatan

end
