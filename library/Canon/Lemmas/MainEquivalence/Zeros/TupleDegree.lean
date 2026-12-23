import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.MainEquivalence.DeepBundles.NegativeDegree
import Canon.Lemmas.MainEquivalence.Zeros.DivisorDegree

/-!
# The line of a tuple of closed points

The line of the divisor of `m` closed points of a smooth projective curve has degree `m`.

## Main result

* `MainEquivalence.hasLineDegree_divisorLine`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]

/-- **The line of the divisor of `m` closed points has degree `m`.** -/
theorem hasLineDegree_divisorLine (x : ι → ((algSpec (.of k)).obj (op (.of k k)) ⟶ X)) :
    ((divisorLine x).associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
      (snd X ((algSpec (.of k)).obj (op (.of k k)))).left (Fintype.card ι) := by
  let T := (algSpec (.of k)).obj (op (.of k k))
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ev, hev, -⟩ := exists_hasLineDegree_iff (X := X) C T.hom
  have := (divisorLine x).flat
  have := (divisorLine x).surjective
  let L : (X ⊗ T).left.LineBundle :=
    ⟨(divisorLine x).characterLine, Scheme.Modules.isInvertible_of_isGenerator fun y =>
      let ⟨U, e, hy, he, _⟩ := (divisorLine x).exists_isUnit_lineFun y
      ⟨U, hy, e, he⟩⟩
  have hL : L.obj.HasLineDegree (snd X T).left (ev L) := (hev L _).2 rfl
  have : IsIntegral T.left := inferInstanceAs (IsIntegral (Spec (.of k)))
  have : IsIntegral (X ⊗ T).left := hL.choose
  have e := graphsIdeal_comp_equiv (Fintype.equivFin ι).symm x
  have h := hasZeros_divisorSection x
  have h₀ : (lineZero k).comap (divisorSection x).toFun.left ≠ ⊥ := h.symm.trans_ne fun h₀ ↦
    graphsIdeal_ne_bot _ (e.trans (le_bot_iff.1
      (Scheme.IdealSheafData.le_of_comap_le _ (h₀.trans_le bot_le))))
  obtain ⟨σ, hσ⟩ := (divisorSection x).exists_lineFun_eq
  have hσ₀ : σ ≠ 0 := by
    rintro rfl
    have h' : coordinateOfMap (divisorSection x).toFun = 0 := hσ.symm.trans (map_zero _)
    exact h₀ (Scheme.IdealSheafData.ext (funext fun U => by simp [ideal_comap_lineZero, h']))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ev L = m := by
    obtain ⟨_, _, -, hd⟩ := hL
    exact Int.eq_ofNat_of_zero_le (hd ⊤ σ hσ₀ ▸ L.obj.sectionDegree_nonneg (snd X T).left σ)
  rw [hm] at hL
  obtain ⟨x', hx'⟩ := SectionOfLine.exists_hasZeros_of_hasLineDegree hL _ h₀
  have h' := e.trans (Scheme.IdealSheafData.eq_of_comap_eq _ (h.trans hx'.symm))
  rwa [← (length_le_of_graphsIdeal_eq h').antisymm (length_le_of_graphsIdeal_eq h'.symm)] at hL

end MainEquivalence

end
