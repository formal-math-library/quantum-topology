/-
The torus that two commuting points of a reductive group fix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant

/-!
# Fixed subtori

A regular point `τ` of a maximal torus `T` and a point `n` of its normaliser fix a torus: the
subtorus of `T` on which `n` acts trivially.

## Main result

* `StatementNotions.GenusOne.isFixedTorus_mapDomain`
-/

noncomputable section

open AddMonoidAlgebra AffineGroup SatakeCategory StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {Λ X Y ι : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι Λ Y}
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **The torus that a regular point and a point of the normaliser fix.**  The point `n` acts on the
characters of the maximal torus by `v`, and `a` is the quotient of the characters on which `v` is
trivial. -/
theorem isFixedTorus_mapDomain (F : RootDecomposition φ₀ R)
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hτ : ∀ i, characterValue (R.root i) τ ≠ 1)
    {n : Points ℂ H ℂ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : ∀ l : Λ →+ ℂ, PointDerivation.adjoint n.hom (torusLie φ₀ l) =
      torusLie φ₀ (l.comp (v : Λ →+ Λ))) {a : Λ →+ X} (ha : Function.Surjective a)
    (hav : ∀ x, a (v x) = a x)
    (hc : ∀ c : Λ →+ ℂ, (∀ x, c (v x) = c x) → ∃ s : X →+ ℂ, c = s.comp a) :
    IsFixedTorus (torusPoints φ₀ τ) n ((mapDomainBialgHom ℂ a).comp φ₀) := by
  have h (l : X →+ ℂ) : PointDerivation.map ((mapDomainBialgHom ℂ a).comp φ₀)
      (torusVector ℂ X l) = torusLie φ₀ (l.comp a) := by
    rw [map_torusVector]
    refine PointDerivation.ext fun f => ?_
    rw [toForm_torusLie, toForm_torusLie]
    change characterForm l (mapDomainBialgHom ℂ a (φ₀ f)) = _
    induction φ₀ f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single x c => simp [characterForm_single]
  have ha' : Function.Surjective (mapDomainBialgHom ℂ a) := fun f =>
    let ⟨g, hg⟩ := Finsupp.mapDomain_surjective ha f.coeff
    ⟨.ofCoeff g, coeff_injective hg⟩
  refine ⟨ha'.comp F.surjective, fun x => ?_, fun ξ hξ _ => ?_⟩
  · obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [h]
    refine ⟨?_, (hv _).trans (congrArg _ (AddMonoidHom.ext fun x => congrArg l (hav x)))⟩
    rw [← map_torusVector]
    exact adjoint_comp_map_eq_self τ.hom _
  · obtain ⟨x, rfl⟩ := mem_range_of_adjoint_eq F hτ hξ.1
    obtain ⟨c, rfl⟩ := exists_torusVector_eq x
    have h1 : PointDerivation.adjoint n.hom (torusLie φ₀ c) = torusLie φ₀ c :=
      map_torusVector φ₀ c ▸ hξ.2
    obtain ⟨s, rfl⟩ := hc c fun x => DFunLike.congr_fun (torusLieHom_injective φ₀ F.surjective
      ((hv c).symm.trans h1)) x
    exact ⟨torusVector ℂ X s, (h s).trans (map_torusVector φ₀ _).symm⟩

end StatementNotions.GenusOne

end
