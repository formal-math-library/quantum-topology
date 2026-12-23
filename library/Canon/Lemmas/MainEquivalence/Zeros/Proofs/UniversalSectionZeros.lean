import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosChart
import Canon.Lemmas.MainEquivalence.Zeros.PuncturedZeros
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros
import Canon.MainEquivalence.OrderedZeros

/-!
# Sheaves on the stack of lines and the universal section

Let symmetric sheaves on tuples of points have universal invariant arrows to a sheaf on the stack of
lines. Let a line have a universal section. Over the open part where this section is not zero, the
invariants of the symmetric sheaf at its ordered zeros have a universal arrow to the sheaf at the
line.

## Main result

* `MainEquivalence.exists_isUniversalArrowTo_zeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh)
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- The zeros of a section after two changes of the base. -/
theorem SectionOfLine.hasZeros_pullback_comp {k : Type u} [CommRing k]
    {X Q T S : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
    {s : SectionOfLine L} {b : T ⟶ S} {p : Q ⟶ T} {ι : Type*} [Fintype ι] {y : ι → (Q ⟶ X)} :
    ((s.pullback (X ◁ b)).pullback (X ◁ p)).HasZeros y ↔ (s.pullback (X ◁ (p ≫ b))).HasZeros y :=
  have h := (MonoidalCategory.whiskerLeft_comp X p b).symm
  let e := (MapOver.ofPullback (L.pullback (X ◁ b)) (X ◁ p)).comp (.ofPullback L _)
  ⟨fun hy => hy.of_mapOver h e (.ofPullback _ _) (Category.assoc _ _ _) rfl,
    fun hy => hy.of_mapOver (s := s) h.symm (.ofPullback _ _) e rfl (Category.assoc _ _ _)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The universal arrow at the zeros of the universal section.** -/
theorem exists_isUniversalArrowTo_zeros [CharZero k] {I : Type*} {ι : I → Type u}
    [∀ j, Fintype (ι j)] {M : ∀ j, TupleSheaf X (ι j)}
    {Q : sheafColours (bunStack X (lineUnits k)).deRham}
    {t : ∀ j, (M j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q}
    (ht : IsUniversalInvariant (fun j => (M j).onArrows fun σ =>
      colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) t)
    {Q' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)}
    (β : (toSheafColours _).obj Q' ≅ Q) {ℓ v : BunPoint X (lineUnits k)}
    [Algebra.Smooth k ℓ.algebra]
    (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ) {j : I}
    (hj : ∀ j', Fintype.card (ι j') = Fintype.card (ι j) → j' = j)
    (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
      (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) (Fintype.card (ι j)))
    {m : ℓ ⟶ v} {s : SectionOfLine v.torsor} (hs : IsUniversalSection m s) {n : ℕ}
    {x : Fin n → v.algebra} (hx : IsSectionCoordinates m s x) :
    ∃ (T : Over (Spec (CommRingCat.of k)))
      (p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) (y : ι j → (T ⟶ X))
      (a : Equiv.Perm (ι j) → (T ⟶ T))
      (h : (s.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a)
      (β' : (colourPullback (tupleMap y)).obj ((colourPullback (divisorOfTuple X (ι j))).obj Q) ≅
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj
            ((restrictToLine ℓ).obj Q'))), Smooth T.hom ∧
        ∀ {K : SchemeCrystals _} {e : ((M j).restrict h.comp_mul h.comp_zero).obj ⟶
            (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj K},
          IsUniversalInvariant
              (fun _ : Unit => quotientArrows h.comp_proj ((M j).restrict h.comp_mul h.comp_zero))
              (fun _ => e) →
            ∃ u : K ⟶ (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj
                ((restrictToLine ℓ).obj Q'),
              (schemeInverse (unimodularMap x ≫
                (algSpec (.of k)).map m.map.op)).IsUniversalArrowTo u ∧
              e ≫ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).map u =
                (colourPullback (tupleMap y)).map (t j) ≫ β'.hom := by
  have h := (s.pullback (X ◁ unimodularMap x)).exists_orderedZeros (ι := ι j) fun K _ _ _ z =>
    (exists_hasZeros_unimodularMap hd hx rfl z).imp fun _ => SectionOfLine.hasZeros_pullback_comp.2
  obtain ⟨T, p, y, a, hp, hy, hT, ha, hap, hay, hK⟩ := h
  have ho := SectionOfLine.IsOrderedZeros.mk hp hy hT ha hap hay hK
  rw [SectionOfLine.hasZeros_pullback_comp] at hy
  simp only [SectionOfLine.hasZeros_pullback_comp] at hT
  have h := exists_zerosMap hs hx hy hT
  obtain ⟨κ, h₁, h₂, h₃, h₄⟩ := h
  have h := exists_isUniversalArrowTo_chart h₂ ht β hℓ hj hd h₁ h₄ ha hap hay
    fun w => (deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap (h₃ w (a w) (hay w) (hap w)))
  obtain ⟨β', hβ⟩ := h
  exact ⟨T, p, y, a, ho, β', hs.smooth_orderedZeros hx hℓ hy hT, hβ⟩

end MainEquivalence

end
