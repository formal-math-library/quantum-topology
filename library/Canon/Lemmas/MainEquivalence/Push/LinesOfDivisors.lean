import Canon.Lemmas.MainEquivalence.Push.SectionsOfLargeDegree
import Canon.Lemmas.MainEquivalence.Zeros.PuncturedZeros

/-!
# Lines of large degree are those of divisors

A line of large degree on a smooth projective curve over an algebraically closed field has a section
that is not zero. So it is the line of a divisor: the zeros of this section.

## Main result

* `MainEquivalence.SectionOfLine.exists_hasZeros_of_hasFibreDegree`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (specOver)
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

/-- **A line of large degree `d` has a section with `d` zeros.** -/
theorem SectionOfLine.exists_hasZeros_of_hasFibreDegree {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : SchemeTorsor (lineUnits k) (X ⊗ specOver k k)} {d : ℕ}
    (hL : HasFibreDegree L.characterLine d) (hd : 2 * curveGenus X < d + 2) :
    ∃ (s : SectionOfLine L) (x : Fin d → (specOver k k ⟶ X)), s.HasZeros x := by
  have hL' : L.characterLine.HasLineDegree (snd X (specOver k k)).left d := by
    have h := hL k _ (𝟙 (specOver k k))
    rw [MonoidalCategory.whiskerLeft_id] at h
    exact h.of_iso ((Scheme.Modules.pullbackId _).app _)
  let ℓ : BunPoint X (lineUnits k) := ⟨.of k k, L⟩
  obtain ⟨f, hf, n, hn, h⟩ := exists_forall_isUniversalSection (𝟙 ℓ) hL' hd
  obtain ⟨w, m, s, x, -, -, -, hx, -, -⟩ := h (𝟙 ℓ) (isUnit_iff_ne_zero.2 hf)
  obtain ⟨g₀, ⟨h₁, h₂⟩, -⟩ := hx.isFreeExtension ℓ.algebra (𝟙 _) 1
  obtain ⟨g, ⟨rfl, -⟩, -⟩ := existsUnique_hom_comp m (n := 𝟙 ℓ) h₁
  let t : SectionOfLine L := s.comap g.torsor.act_hom
  exact ⟨t, exists_hasZeros_of_hasLineDegree hL' t fun h₀ => one_ne_zero
    ((h₂ ⟨0, by omega⟩).symm.trans (hx.map_eq_zero (g := g) (t := t) rfl h₀ ⟨0, by omega⟩))⟩

end MainEquivalence

end
