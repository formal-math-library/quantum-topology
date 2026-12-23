import Canon.Other.Proofs.Lemmas.Knot.Tangle.AttachStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Cancellation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves

/-!
# Generators along attached strips

Attaching one strip of a single crossing to both codes of a pair with a generator keeps it, as
attaching a crossing is fully faithful and commutes with the shifts; so does a list of such strips.

## Main results

* `HasGenerator.attachCrossing`, `HasGenerator.stripStep`, `HasGenerator.stripChain`.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization KhovanovRozansky.Gluing VirtualTangleDiagram ArcCode Marking

variable {m n : ℕ} {χ : ℤ} {D D' E E' : VirtualTangleDiagram m}

/-- One crossing attached to both codes at the same ends keeps a generator. -/
theorem HasGenerator.attachCrossing (hn : 0 < n) (hg : HasGenerator n D D' χ) {e : Fin 2 ↪ Fin m}
    {r : Fin 4} {p : Bool} (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c))
    (h' : ∀ c, D'.isInward (e c) = slotLeaves p (innerSlot r c)) :
    HasGenerator n (D.attachCrossing e r p h) (D'.attachCrossing e r p h') χ := by
  obtain ⟨hD, H⟩ := hg
  have hE : (D'.attachCrossing e r p h').isInward = (D.attachCrossing e r p h).isInward := by
    show attachDirs D' e r p = attachDirs D e r p
    funext i
    unfold attachDirs
    rw [hD]
  refine ⟨hE, fun ν ν' => ?_⟩
  set ε' := (D.attachCrossing e r p h).isInward
  have ha : IsAttached e D.isInward (stripCrossing r p).isInward ε' :=
    isAttached_attachCrossing D e r p h
  have hP : (χ : ZMod 2) + (D.attachCrossing e r p h).numCrossings +
      (D'.attachCrossing e r p h').numCrossings =
        (χ : ZMod 2) + D.numCrossings + D'.numCrossings := by
    show (χ : ZMod 2) + ((D.numCrossings + 1 : ℕ) : ZMod 2) +
      ((D'.numCrossings + 1 : ℕ) : ZMod 2) = _
    push_cast
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  set P := (χ : ZMod 2) + D.numCrossings + D'.numCrossings
  let μ := Marking.oneOnEach D
  let μ' := Marking.oneOnEach D'
  obtain ⟨hsmall, hlarge⟩ := H μ μ'
  have key : ∀ s : ℤ, Nonempty ((ν.tangleComplex n rfl ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + (D.attachCrossing e r p h).numCrossings +
        (D'.attachCrossing e r p h').numCrossings) s).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj (ν'.tangleComplex n hE)) ≃+
      (μ.tangleComplex n rfl ⟶ ((shiftFunctor n _ P s).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hD))) := fun s => by
    let I := (finiteCohomology n (boundaryPotential n ε')).ι.mapHomotopyCategory
      (ComplexShape.up ℤ)
    let J := (finiteCohomology n (boundaryPotential n D.isInward)).ι.mapHomotopyCategory
      (ComplexShape.up ℤ)
    let F := attachFunctor ha n
    let Q := (quotientShift n (boundaryPotential n ε') P s).mapHomotopyCategory
      (ComplexShape.up ℤ)
    obtain ⟨i⟩ := nonempty_attachFunctor_obj h ha n rfl rfl μ ν
    obtain ⟨j⟩ := nonempty_attachFunctor_obj h' ha n hD hE μ' ν'
    obtain ⟨c⟩ := nonempty_attachFunctor_shift ha n P s (J.obj (μ'.tangleComplex n hD))
    let t : I.obj (((shiftFunctor n _ ((χ : ZMod 2) + (D.attachCrossing e r p h).numCrossings +
          (D'.attachCrossing e r p h').numCrossings) s).mapHomotopyCategory _).obj
            (ν'.tangleComplex n hE)) ≅
        F.obj (J.obj (((shiftFunctor n _ P s).mapHomotopyCategory _).obj
          (μ'.tangleComplex n hD))) :=
      I.mapIso (shiftComplexesCongr n _ _ hP rfl (ν'.tangleComplex n hE)) ≪≫
        (HomotopyCategory.quotient _ _).mapIso
          (shiftInclusionIso P s (ν'.cubeComplex n hE)) ≪≫
        Q.mapIso j.symm ≪≫ c.symm ≪≫ F.mapIso ((HomotopyCategory.quotient _ _).mapIso
          (shiftInclusionIso P s (μ'.cubeComplex n hD))).symm
    let a₁ := AddEquiv.mk' ((Functor.FullyFaithful.ofFullyFaithful I).homEquiv
      (X := ν.tangleComplex n rfl) (Y := ((shiftFunctor n _ ((χ : ZMod 2) +
        (D.attachCrossing e r p h).numCrossings + (D'.attachCrossing e r p h').numCrossings)
          s).mapHomotopyCategory _).obj (ν'.tangleComplex n hE))) fun _ _ => I.map_add
    let a₂ := AddEquiv.mk' ((Iso.homCongr (X := I.obj (ν.tangleComplex n rfl)) i.symm) t)
      fun f g => (congrArg (i.symm.inv ≫ ·) (Preadditive.add_comp _ _ _ f g t.hom)).trans
        (Preadditive.comp_add _ _ _ _ _ _)
    let a₃ := AddEquiv.mk' ((fullyFaithfulAttachFunctor hn ha).homEquiv
      (X := J.obj (μ.tangleComplex n rfl))
      (Y := J.obj (((shiftFunctor n _ P s).mapHomotopyCategory _).obj (μ'.tangleComplex n hD))))
        fun _ _ => F.map_add
    let a₄ := AddEquiv.mk' ((Functor.FullyFaithful.ofFullyFaithful J).homEquiv
      (X := μ.tangleComplex n rfl) (Y := ((shiftFunctor n _ P s).mapHomotopyCategory _).obj
        (μ'.tangleComplex n hD))) fun _ _ => J.map_add
    exact ⟨(a₁.trans a₂).trans (a₃.symm.trans a₄.symm)⟩
  exact ⟨(key _).elim fun a => hsmall.map a.trans,
    fun s hs => (key s).elim fun a => haveI := hlarge s hs; a.toEquiv.subsingleton⟩

/-- One strip with a crossing attached to both codes keeps a generator. -/
theorem HasGenerator.stripStep (hn : 0 < n) {B : VirtualTangleDiagram (m + m)}
    (hg : HasGenerator n D D' χ) (hB : B.IsBlockStrip) (hE : E.IsStripStep D B)
    (hE' : E'.IsStripStep D' B) : HasGenerator n E E' χ := by
  obtain ⟨a, ha, r, p, u, hb, rfl⟩ := hB
  obtain ⟨h, e⟩ := hE.exists_isIso_attachCrossing
  obtain ⟨h', e'⟩ := hE'.exists_isIso_attachCrossing
  exact (hg.attachCrossing hn h h').of_isIso e e'

/-- One list of strips with a crossing each attached to both codes keeps a generator. -/
theorem HasGenerator.stripChain (hn : 0 < n) {Bs : List (VirtualTangleDiagram (m + m))}
    (hg : HasGenerator n D D' χ) (hBs : ∀ B ∈ Bs, B.IsBlockStrip)
    (hE : IsStripChain D Bs E) (hE' : IsStripChain D' Bs E') : HasGenerator n E E' χ := by
  induction hE generalizing D' with
  | nil e => cases hE' with | nil e' => exact hg.of_isIso e e'
  | cons hs _ _ ih =>
    cases hE' with
    | cons hs' _ hc' =>
      exact ih (hg.stripStep hn (hBs _ List.mem_cons_self) hs hs')
        (fun B hB => hBs B (List.mem_cons_of_mem _ hB)) hc'

end Canon.LinkHomology.KhovanovRozansky
