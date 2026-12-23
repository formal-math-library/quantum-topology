/-
Diagrams side by side present the sum of the cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugSum
import Canon.Lemmas.StatementNotions.RelativeCobordism.PlacedClass

/-!
# Juxtaposed Kirby tangles

A Kirby tangle beside another one presents the boundary connected sum of the cobordisms that the
two present.

## Main results

* `StatementNotions.exists_isDugFrom_tensor`, `StatementNotions.PresentsCobordism.tensor`.
-/

open CategoryTheory MonoidalCategory TangleB FiniteTypeFoundations Kirby

namespace StatementNotions

/-- Equal diagrams draw the same classes. -/
theorem DrawsClass.of_heq {a b a' b' : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram a' b'} {v w : FT}
    {F : v ⟶ w} (h : DrawsClass D F) (ha : a = a') (hb : b = b') (e : D ≍ E) : DrawsClass E F := by
  subst ha hb
  exact eq_of_heq e ▸ h

/-- **The sum of dug cobordisms is dug from a member of the tensor product** of the two classes. -/
theorem exists_isDugFrom_tensor {s t s' t' k k' : ℕ} {v w v' w' : FT} {F : v ⟶ w} {F' : v' ⟶ w'}
    {S : FramedTangleB (t + s) k} {S' : FramedTangleB (t' + s') k'} {B : BottomTopTangle t s}
    {B' : BottomTopTangle t' s'} {M : Cobordism t s} {M' : Cobordism t' s'} (hF : FT.IsMember F S)
    (hB : IsSurgeryOn S B) (hM : IsDugFrom M B) (hF' : FT.IsMember F' S') (hB' : IsSurgeryOn S' B')
    (hM' : IsDugFrom M' B') :
    ∃ (T : FramedTangleB ((t + t') + (s + s')) (k + k')) (R : BottomTopTangle (t + t') (s + s'))
      (N : Cobordism (t + t') (s + s')), FT.IsMember (F ⊗ₘ F') T ∧ IsSurgeryOn T R ∧
        IsDugFrom N R ∧ CobordismClass.mk N =
          CobordismClass.tensor (CobordismClass.mk M) (CobordismClass.mk M') := by
  obtain ⟨R, ι, κ, H⟩ := BottomTopTangle.exists_isJuxtaposition B B'
  obtain ⟨T, φ, φ', hR, P⟩ := H.exists_isSurgeryPresentation hB hB'
  obtain ⟨N, hN⟩ := Cobordism.exists_isTensor M M'
  exact ⟨T, R, N, RelativeCobordism.isClassOf_tensor_of_isPlacedBeside P hF hF', hR,
    RelativeCobordism.isDugFrom_of_isJuxtaposition H hM hM' hN, (CobordismClass.tensor_mk hN).symm⟩

/-- **Diagrams side by side present the sum of the cobordisms.** -/
theorem PresentsCobordism.tensor {s t s' t' : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {D' : KirbyDiagram (2 * s') (2 * t')} {x : CobordismClass t s} {x' : CobordismClass t' s'}
    (h : PresentsCobordism D x) (h' : PresentsCobordism D' x')
    {E : KirbyDiagram (2 * (s + s')) (2 * (t + t'))} (e : D.tensor D' ≍ E) :
    PresentsCobordism E (CobordismClass.tensor x x') := by
  obtain ⟨v, w, F, hF, k, S, B, M, hS, hB, hM, rfl⟩ := presentsCobordism_iff.1 h
  obtain ⟨v', w', F', hF', k', S', B', M', hS', hB', hM', rfl⟩ := presentsCobordism_iff.1 h'
  obtain ⟨T, R, N, hN⟩ := exists_isDugFrom_tensor hS hB hM hS' hB' hM'
  exact presentsCobordism_iff.2 ⟨_, _, F ⊗ₘ F',
    (hF.tensor hF').of_heq (mul_add 2 s s').symm (mul_add 2 t t').symm e, _, T, R, N, hN⟩

end StatementNotions
