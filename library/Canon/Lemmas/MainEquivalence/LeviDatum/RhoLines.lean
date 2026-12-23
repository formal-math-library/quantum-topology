import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.Swap
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.MainEquivalence.VacuumCharacter.RhoDegrees

/-!
# The lines of `ρ(ω)` for a Levi subgroup

The lines of the torus bundle `ρ(ω)` are powers of a line `θ`, and their exponents are the values of
the sum of the positive coroots. This sum is the one for a standard Levi subgroup plus the sum of
the coroots of the radical of the parabolic subgroup.

## Main results

* `MainEquivalence.lineClassAlong_of_isRhoTorsor`: the lines.
* `MainEquivalence.finsum_positiveCoroots_eq_add`: the sums of coroots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open SatakeTheory.Parabolic
open AlgebraicGeometry.Scheme (LineClass)
open SatakeTheory.Tori (lineClassAlong)

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The line of a character for the push-out of a line along the sum of the positive coroots. -/
theorem lineClassAlong_of_isRhoTorsor {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
    {θ : X.left.Modules} (hθ : θ.IsInvertible) {F : SchemeTorsor P.torusGroup X}
    (hF : IsRhoTorsor P θ F) (χ : Λ) :
    lineClassAlong (characterMap k χ) F = LineClass.mk θ hθ ^ ∑ᶠ c ∈ P.positiveCoroots, c χ := by
  obtain ⟨h, e⟩ := exists_mk_integralPower_eq hθ (∑ᶠ c ∈ P.positiveCoroots, c χ)
  exact (LineClass.mk_eq_mk_iff.2 ⟨(nonempty_characterLine_iso F χ).some ≪≫ (hF χ).some⟩).trans e

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {P : Pinning k H Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)

include hH in
/-- A cocharacter is the coroot of one positive root at most. -/
theorem eq_of_isCoroot {α β : Λ} {c : Λ →+ ℤ} (hα : P.IsCoroot α c) (hβ : P.IsCoroot β c) :
    α = β := by
  obtain ⟨ι, _, R, b, -, -, -, -, hR, -⟩ := exists_decomposition hH P
  obtain ⟨i, rfl⟩ := hR.range_root.superset hα.1
  obtain ⟨j, rfl⟩ := hR.range_root.superset hβ.1
  have h := ((hR.isCoroot i).unique P.toBorelTorus hα).trans
    ((hR.isCoroot j).unique P.toBorelTorus hβ).symm
  exact congrArg _ (R.coroot.injective (R.isPerfPair_toLinearMap.bijective_right.1
    (LinearMap.toAddMonoidHom_injective h)))

/-- The positive coroots are those of a Levi subgroup and those of its radical. -/
theorem finsum_positiveCoroots_eq_add (χ : Λ) : ∑ᶠ c ∈ P.positiveCoroots, c χ =
    ∑ᶠ c ∈ (leviPinning hH P hl).positiveCoroots, c χ + P.radicalCoroots l χ := by
  let C : Set (Λ →+ ℤ) := {c | ∃ α ∈ P.positiveRoots, 0 < l α ∧ P.IsCoroot α c}
  have h₁ (c : Λ →+ ℤ) : c ∈ (leviPinning hH P hl).positiveCoroots ↔
      ∃ α ∈ P.positiveRoots, l α = 0 ∧ P.IsCoroot α c := by
    have hs := positiveRoots_leviBorelTorus hH P.toBorelTorus l
    constructor
    · rintro ⟨α, hα, hc⟩
      obtain ⟨h, h₀⟩ := hs.le hα
      obtain ⟨c', hc', hc''⟩ := exists_isCoroot_leviPinning hH hl (P.positiveRoots_subset h) h₀
      exact ⟨α, h, h₀, hc.unique _ hc'' ▸ hc'⟩
    · rintro ⟨α, hα, h₀, hc⟩
      exact ⟨α, hs.ge ⟨hα, h₀⟩, isCoroot_leviPinning hH hl h₀ hc⟩
  have h₂ : P.positiveCoroots = (leviPinning hH P hl).positiveCoroots ∪ C := by
    ext c
    refine Iff.trans ⟨?_, ?_⟩ (or_congr (h₁ c).symm Iff.rfl)
    · rintro ⟨α, hα, hc⟩
      exact (hl α hα).eq_or_lt.imp (fun h => ⟨α, hα, h.symm, hc⟩) fun h => ⟨α, hα, h, hc⟩
    · rintro (⟨α, hα, -, hc⟩ | ⟨α, hα, -, hc⟩) <;> exact ⟨α, hα, hc⟩
  have hf := finite_positiveCoroots P.toBorelTorus
  rw [h₂] at hf
  have hd : Disjoint (leviPinning hH P hl).positiveCoroots C :=
    Set.disjoint_left.2 fun c hc ⟨β, _, hβ, hc'⟩ => by
      obtain ⟨α, -, hα, hc⟩ := (h₁ c).1 hc
      exact hβ.ne' (eq_of_isCoroot hH hc' hc ▸ hα)
  rw [h₂, finsum_mem_union hd (hf.subset Set.subset_union_left)
    (hf.subset Set.subset_union_right)]
  exact congrArg (_ + ·) ((AddMonoidHom.eval χ).map_finsum_mem (fun c => c)
    (hf.subset Set.subset_union_right)).symm

end MainEquivalence

end
