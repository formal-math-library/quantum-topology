/-
Stacked Kirby tangles present composites.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedTubes
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugUnique
import Canon.Lemmas.StatementNotions.Tubes.StackedFilling
import Canon.Lemmas.StatementNotions.Tubes.Straight

/-!
# Stacking

A Kirby tangle on top of another one presents the composite of the cobordisms that the two present.

Route: up to isotopy the tubes run straight at the ends, so the tubes of two stacked tangles fill
the tangle from which the composite is dug.

## Main results

* `StatementNotions.DugClass.comp`
* `StatementNotions.PresentsCobordism.comp`
-/

open CategoryTheory TangleB FiniteTypeFoundations Kirby

namespace StatementNotions

variable {g f : ℕ} {u v w : FT}

/-- A class with a member with standard ends has one with straight tubes, and a cobordism dug
from it. -/
theorem exists_straight {F : v ⟶ w} {k : ℕ} {S : FramedTangleB (g + f) k} (hF : FT.IsMember F S)
    (hS : HasStandardEnds S) :
    ∃ (S' : FramedTangleB (g + f) k) (B : BottomTopTangle g f) (M : Cobordism g f)
      (j : C(M.carrier, B.carrier)), FT.IsMember F S' ∧ S'.height = 2 ∧
        IsStraightPresentation S' B (fun _ => 1) ∧ Tubes.IsEvidentDig B M j := by
  obtain ⟨S₁, B, h₁, hS₁⟩ := Tubes.exists_isStraightPresentation hS
  obtain ⟨S₂, h₂, hh, hS₂⟩ := Tubes.exists_respeed hS₁ (H := 2) (α := 1) (β := 1) two_pos one_pos
    one_pos
  obtain ⟨M, j, hj⟩ := Tubes.exists_isEvidentDig B
  refine ⟨S₂, B, M, j, hF.of_freeEndIsotopic (h₂.trans h₁).symm, hh, ?_, hj⟩
  simpa using hS₂

/-- **Stacking composes**: what is dug from the second of two classes stays on top. -/
theorem DugClass.comp {h : ℕ} {F : u ⟶ v} {G : v ⟶ w} {x : CobordismClass h f}
    {y : CobordismClass g h} (hx : DugClass F x) (hy : DugClass G y) :
    DugClass (F ≫ G) (CobordismClass.comp y x) := by
  have hx' := hx
  have hy' := hy
  obtain ⟨k, S, B, M, hF, hS, -⟩ := hx
  obtain ⟨l, T, C, N, hG, hT, -⟩ := hy
  obtain ⟨S, B, M, j, hF, hSh, hS, hM⟩ := exists_straight hF hS.hasStandardEnds
  obtain ⟨T, C, N, i, hG, hTh, hT, hN⟩ := exists_straight hG hT.hasStandardEnds
  obtain rfl := hx'.unique
    ⟨k, S, B, M, hF, hS.isSurgeryPresentation, isDugFrom_iff_isEvidentDig.2 ⟨j, hM⟩, rfl⟩
  obtain rfl := hy'.unique
    ⟨l, T, C, N, hG, hT.isSurgeryPresentation, isDugFrom_iff_isEvidentDig.2 ⟨i, hN⟩, rfl⟩
  obtain ⟨hwS, hcS, KS, JS, δS, hδS, hTS, hKS, hfS, hFS⟩ := hS
  obtain ⟨hwT, hcT, KT, JT, δT, hδT, hTT, hKT, hfT, hFT⟩ := hT
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  obtain ⟨n, e, U, K, J, δ, hprod, -, -, -, hK, -, -, hst⟩ :=
    exists_stackedTubes T S KT JT KS JS _ _ δT δS hwT hwS (hTh.trans hSh.symm) hδT hδS hcT hcS
      (fun _ => rfl) hTT hTS hKT hKS hfT hfS
  obtain ⟨A, m, hA, hAF⟩ := Tubes.exists_filling hst hTT hTS hFT hFS hN hM hP
  have hU : U.HasEnds u w := hprod.hasEnds hF.1 hG.1
  have hm : FT.IsMember (F ≫ G) U := by
    refine ⟨hU, ?_⟩
    exact ((FramedHom.isComp_iff F G _).1
      ⟨_, _, _, _, _, _, S, T, U, hF, hG, FramedHom.isClassOf_mk U hU, hprod⟩).symm
  exact ⟨n, U, A, P, hm, ⟨K, J, hK, hAF⟩, isDugFrom_iff_isEvidentDig.2 ⟨m, hA⟩,
    (CobordismClass.comp_mk hP).symm⟩

/-- **Stacked diagrams present the composite of the cobordisms.** -/
theorem PresentsCobordism.comp {r s t : ℕ} {D : KirbyDiagram (2 * r) (2 * s)}
    {E : KirbyDiagram (2 * s) (2 * t)} {x : CobordismClass s r} {y : CobordismClass t s}
    (hx : PresentsCobordism D x) (hy : PresentsCobordism E y) :
    PresentsCobordism (D.comp E) (CobordismClass.comp y x) := by
  obtain ⟨u, v, F, hF, hx⟩ := presentsCobordism_iff.1 hx
  obtain ⟨v', w, G, hG, hy⟩ := presentsCobordism_iff.1 hy
  obtain rfl := hx.signs_eq.2.trans hy.signs_eq.1.symm
  exact presentsCobordism_iff.2 ⟨u, w, F ≫ G, hF.comp hG, hx.comp hy⟩

end StatementNotions
