import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluedCube
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingShift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingIndependence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SpliceInvariance

/-!
# Gluing keeps shifted complexes

The complex of a glued marking is the total complex of gluing on those of the two, and gluing
commutes with `⟨1⟩` in both arguments. So a shift isomorphism of the complexes of either part
gives one of the whole, and splicing keeps shifted complexes.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization KhovanovRozansky.Gluing

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {p : ZMod 2}
  {K K' : CochainComplex (HMF n w) ℤ}

/-- The shift of a complex over `hmf_w`, seen in all factorizations up to homotopy. -/
def shiftInclusionIso (p : ZMod 2) (q : ℤ) (K : CochainComplex (HMF n w) ℤ) :
    ((finiteCohomology n w).ι.mapHomologicalComplex _).obj
        (((shiftFunctor n w p q).mapHomologicalComplex _).obj K) ≅
      ((quotientShift n w p q).mapHomologicalComplex _).obj
        (((finiteCohomology n w).ι.mapHomologicalComplex _).obj K) :=
  (Functor.mapHomologicalComplexCompIso (shiftFunctorCompι n w p q) _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl
      ((finiteCohomology n w).ι ⋙ quotientShift n w p q)) _).symm).app K

lemma nonempty_iso_inclusion
    (h : Nonempty ((HomotopyCategory.quotient _ _).obj K ≅
      ((shiftFunctor n w p 0).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ _).obj K'))) :
    Nonempty ((HomotopyCategory.quotient _ _).obj
        (((finiteCohomology n w).ι.mapHomologicalComplex _).obj K) ≅
      (HomotopyCategory.quotient _ _).obj (((quotientShift n w p 0).mapHomologicalComplex _).obj
        (((finiteCohomology n w).ι.mapHomologicalComplex _).obj K'))) :=
  h.map fun i => ((finiteCohomology n w).ι.mapHomotopyCategory _).mapIso i ≪≫
    (HomotopyCategory.quotient _ _).mapIso (shiftInclusionIso p 0 K')

lemma nonempty_iso_of_inclusion
    (h : Nonempty ((HomotopyCategory.quotient _ _).obj
        (((finiteCohomology n w).ι.mapHomologicalComplex _).obj K) ≅
      (HomotopyCategory.quotient _ _).obj (((quotientShift n w p 0).mapHomologicalComplex _).obj
        (((finiteCohomology n w).ι.mapHomologicalComplex _).obj K')))) :
    Nonempty ((HomotopyCategory.quotient _ _).obj K ≅
      ((shiftFunctor n w p 0).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ _).obj K')) :=
  h.map fun i => ((finiteCohomology n w).ι.mapHomotopyCategory _).preimageIso
    (i ≪≫ ((HomotopyCategory.quotient _ _).mapIso (shiftInclusionIso p 0 K')).symm)

end MatrixFactorization

namespace Gluing

variable {n : ℕ} {σ₁ σ₂ ι σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) (p : ZMod 2) (q : ℤ)

/-- Gluing on a factorization commutes with the shift. -/
def shiftRightAt (X : CategoryTheory.Quotient (homotopic n w₁)) :
    (glueFunctor Φ).obj X ⋙ quotientShift n w p q ≅
      quotientShift n w₂ p q ⋙ (glueFunctor Φ).obj X :=
  ((glueFunctorShiftRight Φ p q).app X).symm

lemma shiftRightAt_naturality {X X' : CategoryTheory.Quotient (homotopic n w₁)} (a : X ⟶ X')
    (Y : CategoryTheory.Quotient (homotopic n w₂)) :
    (quotientShift n w p q).map (((glueFunctor Φ).map a).app Y) ≫
        (shiftRightAt Φ p q X').hom.app Y =
      (shiftRightAt Φ p q X).hom.app Y ≫
        ((glueFunctor Φ).map a).app ((quotientShift n w₂ p q).obj Y) :=
  congrArg (fun f => NatTrans.app f Y) ((glueFunctorShiftRight Φ p q).inv.naturality a)

/-- Gluing with a factorization commutes with the shift. -/
def shiftLeftAt (Y : CategoryTheory.Quotient (homotopic n w₂)) :
    (glueFunctor Φ).flip.obj Y ⋙ quotientShift n w p q ≅
      quotientShift n w₁ p q ⋙ (glueFunctor Φ).flip.obj Y :=
  NatIso.ofComponents (fun X => (((glueFunctorShiftLeft Φ p q).app X).app Y).symm) fun f =>
    congrArg (fun g => NatTrans.app g Y) ((glueFunctorShiftLeft Φ p q).inv.naturality f)

lemma shiftLeftAt_naturality {Y Y' : CategoryTheory.Quotient (homotopic n w₂)} (a : Y ⟶ Y')
    (X : CategoryTheory.Quotient (homotopic n w₁)) :
    (quotientShift n w p q).map (((glueFunctor Φ).flip.map a).app X) ≫
        (shiftLeftAt Φ p q Y').hom.app X =
      (shiftLeftAt Φ p q Y).hom.app X ≫
        ((glueFunctor Φ).flip.map a).app ((quotientShift n w₁ p q).obj X) :=
  ((glueFunctorShiftLeft Φ p q).app X).inv.naturality a

end Gluing

variable {b : ℕ}

/-- Complexes that are shifted for one marking of each diagram are so for all. -/
lemma IsShiftedComplex.of_marking {n : ℕ} {D D' : VirtualTangleDiagram b} (μ : Marking D)
    (μ' : Marking D') (hD : D'.isInward = D.isInward)
    (h : ∀ (ε : Fin b → Bool) (hε : D.isInward = ε), Nonempty (μ.tangleComplex n hε ≅
      ((shiftFunctor n (boundaryPotential n ε) (D.numCrossings + D'.numCrossings : ZMod 2)
        0).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n (hD.trans hε)))) :
    IsShiftedComplex n D D' := fun ε hε => ⟨hD.trans hε, fun ν ν' => by
  obtain ⟨a⟩ := Marking.nonempty_tangleComplex_iso_marking n hε ν μ
  obtain ⟨b⟩ := Marking.nonempty_tangleComplex_iso_marking n (hD.trans hε) μ' ν'
  obtain ⟨i⟩ := h ε hε
  exact ⟨a ≪≫ i ≪≫ ((shiftFunctor n _ _ 0).mapHomotopyCategory _).mapIso b⟩⟩

/-- Gluing keeps shifted complexes in the second argument. -/
theorem keepsShiftRight (n : ℕ) : KeepsShiftRight n := by
  intro b₁ b₂ b ι _ D₁ D₂ D₂' D D' μ₁ μ₂ μ₂' μ μ' G G' hl hr hD h
  refine IsShiftedComplex.of_marking μ μ' hD fun ε hε => ?_
  obtain ⟨hε₂', H⟩ := h _ rfl
  have hΦ : G'.data n rfl hε₂' (hD.trans hε) = G.data n rfl rfl hε := by
    simp only [GluedMarking.data, hl, hr]
  have e' : Nonempty (BoundedTotal.total (glueFunctor (G.data n rfl rfl hε))
      (μ₁.homotopyCube n rfl) (GluedMarking.heights D₁) (μ₂'.homotopyCube n hε₂') ≅
        μ'.homotopyCube n (hD.trans hε)) := hΦ ▸ ⟨G'.cubeIso n rfl hε₂' (hD.trans hε)⟩
  obtain ⟨e'⟩ := e'
  have hk : ((D.numCrossings : ZMod 2) + D'.numCrossings) =
      D₂.numCrossings + D₂'.numCrossings := by
    rw [← G.numCrossings_eq, ← G'.numCrossings_eq, Nat.cast_add, Nat.cast_add]
    linear_combination (CharTwo.add_self_eq_zero (D₁.numCrossings : ZMod 2))
  rw [hk]
  exact nonempty_iso_of_inclusion
    (BoundedTotal.nonempty_iso_map _ (quotientShift n _ _ 0) (quotientShift n _ _ 0)
      (shiftRightAt (G.data n rfl rfl hε) _ 0)
      (shiftRightAt_naturality (G.data n rfl rfl hε) _ 0)
      (nonempty_iso_inclusion (H μ₂ μ₂')) (G.cubeIso n rfl rfl hε) e')

/-- Gluing keeps shifted complexes in the first argument. -/
theorem keepsShiftLeft (n : ℕ) : KeepsShiftLeft n := by
  intro b₁ b₂ b ι _ D₁ D₁' D₂ D D' μ₁ μ₁' μ₂ μ μ' G G' hl hr hD h
  refine IsShiftedComplex.of_marking μ μ' hD fun ε hε => ?_
  obtain ⟨hε₁', H⟩ := h _ rfl
  have hΦ : G'.data n hε₁' rfl (hD.trans hε) = G.data n rfl rfl hε := by
    simp only [GluedMarking.data, hl, hr]
  have e' : Nonempty (BoundedTotal.total (glueFunctor (G.data n rfl rfl hε)).flip
      (μ₂.homotopyCube n rfl) (GluedMarking.heights D₂) (μ₁'.homotopyCube n hε₁') ≅
        μ'.homotopyCube n (hD.trans hε)) := hΦ ▸ ⟨G'.cubeIsoFlip n hε₁' rfl (hD.trans hε)⟩
  obtain ⟨e'⟩ := e'
  have hk : ((D.numCrossings : ZMod 2) + D'.numCrossings) =
      D₁.numCrossings + D₁'.numCrossings := by
    rw [← G.numCrossings_eq, ← G'.numCrossings_eq, Nat.cast_add, Nat.cast_add]
    linear_combination (CharTwo.add_self_eq_zero (D₂.numCrossings : ZMod 2))
  rw [hk]
  exact nonempty_iso_of_inclusion
    (BoundedTotal.nonempty_iso_map _ (quotientShift n _ _ 0) (quotientShift n _ _ 0)
      (shiftLeftAt (G.data n rfl rfl hε) _ 0)
      (shiftLeftAt_naturality (G.data n rfl rfl hε) _ 0)
      (nonempty_iso_inclusion (H μ₁ μ₁')) (G.cubeIsoFlip n rfl rfl hε) e')

/-- Splicing keeps shifted complexes. -/
theorem isShiftedComplex_splice (n : ℕ) {b m : ℕ} (O : VirtualTangleDiagram (b + m))
    {L L' : VirtualTangleDiagram m} (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)
    (h' : ∀ j, O.isInward (Fin.natAdd b j) ≠ L'.isInward j) (hL : IsShiftedComplex n L L') :
    IsShiftedComplex n (VirtualTangleDiagram.splice O L h)
      (VirtualTangleDiagram.splice O L' h') :=
  hL.splice (keepsShiftLeft n) (keepsShiftRight n) O h h'

end Canon.LinkHomology.KhovanovRozansky

end
