import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableGenerators
import Canon.Lemmas.DerivedGeometry.PerfectStacks.RepresentationPullback
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientRegular
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.RegularRepresentation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.RepresentationEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.TorsorSections

/-!
# The representations of the group on a quotient stack

Sheaves on the classifying stack are representations, and the pushforward of the structure sheaf
to a quotient stack `X/G` is pulled back from the regular representation.  So in the monoidal
homotopy category of sheaves on `X/G` the unit lies in the thick envelope of the `W ⊗ q_* 𝟙`, and
`q_* 𝟙` in the localising closure of a small family of objects with duals, closed under shifts.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.IsQuotientStack.exists_quotient_inputs`: the two facts.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X Z : Prestack k} {q : X ⟶ Z}
  [HasShift (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)))]
  [∀ n : ℤ, (shiftFunctor
    (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [∀ n : ℤ, (shiftFunctor
    (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [CategoryTheory.IsTriangulated
    (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))]
  [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)),
    (tensorLeft M).CommShift ℤ]
  [∀ M : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)),
    (MonoidalCategory.tensorRight M).CommShift ℤ]
  (L : hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z)) ⥤
    Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
  [L.CommShift ℤ] [L.IsTriangulated] (hL : L = underlyingToColours (Prestack.qcohMonoidal hm Z))
  (φ : SuspensionIso (underlyingSSet (Prestack.qcohMonoidal hm Z))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))) (1 : ℤ)))
  (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (Prestack.qcohMonoidal hm Z))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hL hd in
/-- **The inputs from representations**: on a quotient stack the unit lies in the thick envelope
of the `W ⊗ q_* 𝟙`, and `q_* 𝟙` in the localising closure of a small shift-stable family of
objects with duals. -/
theorem IsQuotientStack.exists_quotient_inputs (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)))
    {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
    (adj : Prestack.pullbackColourMap hm q ⊣ Γ) :
    ObjectProperty.triangEnvelope (fun I => ∃ W, Nonempty (I ≅ W ⊗ Γ.obj (𝟙_ _)))
        (𝟙_ (Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))) ∧
      ∃ (ι : Type u)
        (V Vd : ι → Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z)))
        (_ : ∀ a, ExactPairing (Vd a) (V a)),
        (∀ a (n : ℤ), ∃ b, Nonempty ((V a)⟦n⟧ ≅ V b)) ∧
          ObjectProperty.localizingClosure.{u} (fun I => ∃ a, Nonempty (I ≅ V a))
            (Γ.obj (𝟙_ _)) := by
  obtain ⟨BG, η, π, f, hη, hπ, hiso⟩ := hq.exists_iso_pushforward_unit hm hBG adj
  obtain ⟨s, hs, G, hsη, hG, hGe, hGR⟩ := exists_sectionsEquivalence hm hη
  obtain ⟨ΓP, adjP, -⟩ := Prestack.exists_iso_tensorRight_of_affine hm
    (Prestack.pointSlice.toBase BG (η.left.app _ (trivialTorsor k H)))
    (Prestack.pointSlice.leftFibrations_points BG _) (hBG BG η hη)
  obtain ⟨iA⟩ := hiso adjP
  -- the monoidal homotopy category of sheaves on the classifying stack
  let DB := Prestack.qcohMonoidal hm BG
  have hstB : IsStableCategory (underlyingSSet DB) := Prestack.isStableCategory_qcoh BG
  have := hstB.quasicategory
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  have hcoB : SSet.IsCocomplete.{u} (underlyingSSet DB) := Prestack.isCocomplete_qcoh BG
  obtain ⟨_, _, _, _, _, φB, -, hdB⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet DB) hstB
  obtain ⟨_, _, _, _, _, _, _, LB, _, hLB, hLBt, -, hcop, hJ, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoB
      (fun _ hT => Prestack.preservesColimitsInEachVariable_qcoh_of_field hm BG hT)
      hstB.exists_zero φB hdB
  have := hLBt
  have := hcop
  have := hJ
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap (C := DB)
    (D := Prestack.qcohMonoidal hm Z) LB hLB L hL (Prestack.isSymMonFunctor_pullback hm f)
    φB hdB φ hd hstB.exists_zero (Prestack.isStableCategory_qcoh Z).exists_zero hcoB
    (Prestack.preservesSmallColimits_underlyingPullback_field f)
  -- representations as sheaves on the classifying stack
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  obtain ⟨Ψ₀, hΨ, htri, hsum, hdual, ⟨V₁, ⟨i₁⟩⟩, A₀, ⟨r⟩, hcofree⟩ :=
    exists_representationFunctor (D := DB) hG i exists_isPresentable_moduleCategory LB hGe hstB
      φB hdB hLB
  obtain ⟨r'⟩ := exists_iso_pushforward_regular hm hπ hs hsη hG hGe hGR adjP
  have hA : Nonempty ((Prestack.pullbackColourMap hm f).obj A₀ ≅ Γ.obj (𝟙_ _)) := by
    refine ⟨(Prestack.pullbackColourMap hm f).mapIso (r.symm ≪≫ eqToIso ?_ ≪≫ r') ≪≫ iA⟩
    rw [hΨ, hLB]
  exact exists_quotient_inputs_of_pullback (Prestack.pullbackColourMap hm f) Ψ₀ htri hdual i₁
    hcofree ⟨r⟩ (exists_exactPairing_shift_unit) hA

end SatakeTheory.RankOne.DerivedGeometry

end
