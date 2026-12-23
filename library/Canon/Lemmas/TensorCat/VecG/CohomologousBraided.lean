/-
Graded vector spaces in the matrix model: cohomologous abelian cocycles give braided
equivalent categories.
-/
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.TensorCat.VecG.Braided
import Canon.TensorCat.BraidedEquivalence

/-!
# Cohomologous abelian cocycles give braided equivalent categories `Vec_G^(ω,c)`

Let `(ω, c)` and `(ω', c')` be abelian 3-cocycles on a commutative group `G` that differ by
the coboundary of a 2-cochain `ψ`: the associators as in
`TensorCat.VecG.isTensorEquivalent_of_cohomologous`, and the braiding scalars by
`ψ a b * c a b = c' a b * ψ b a`. The relabelling functor `TensorCat.VecG.relabel` with the
scalars `ψ g h` as tensorator is then braided
(`TensorCat.VecG.isBraidedEquivalent_of_cohomologous`), and it fixes the one-dimensional objects
(`TensorCat.VecG.exists_isBraidedEquivalence_of_cohomologous`).
-/

namespace TensorCat

namespace VecG

universe u v

open CategoryTheory MonoidalCategory groupCohomology

/-- For cohomologous abelian 3-cocycles the relabelling functor is a braided equivalence
`Vec_G^(ω,c) ⥤ Vec_G^(ω',c')`; it takes `δ_g` to `δ_g`. -/
theorem exists_isBraidedEquivalence_of_cohomologous {k : Type u} [Field k] {G : Type v}
    [CommGroup G] {ζ ζ' : mulAbelianCocycles₃ G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c)
    (hc : ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a) :
    ∃ (F : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ'))
      (_ : F.Braided), IsBraidedEquivalence k F ∧
        ∀ g, Nonempty (F.obj (single k (mulAbelianCocycles₃.toCocycle ζ) g) ≅
          single k (mulAbelianCocycles₃.toCocycle ζ') g) := by
  let hM : (relabel (ω := mulAbelianCocycles₃.toCocycle ζ)
      (mulAbelianCocycles₃.toCocycle ζ')).Monoidal :=
    relabelMonoidal (ω := mulAbelianCocycles₃.toCocycle ζ)
      (ω' := mulAbelianCocycles₃.toCocycle ζ') ψ h
  let hB : (relabel (ω := mulAbelianCocycles₃.toCocycle ζ)
      (mulAbelianCocycles₃.toCocycle ζ')).Braided :=
    { hM with
      braided := fun X Y => by
        change (tensorator (ω' := mulAbelianCocycles₃.toCocycle ζ') ψ X Y).hom ≫
            relabelMap (mulAbelianCocycles₃.toCocycle ζ') (braidingIso ζ.1.2 X Y).hom =
          (braidingIso ζ'.1.2 (relabelObj (mulAbelianCocycles₃.toCocycle ζ') X)
            (relabelObj (mulAbelianCocycles₃.toCocycle ζ') Y)).hom ≫
            (tensorator (ω' := mulAbelianCocycles₃.toCocycle ζ') ψ Y X).hom
        rw [tensorator_hom, tensorator_hom, braidingIso_hom, braidingIso_hom, relabelMap_mono,
          mono_comp_mono, mono_comp_mono]
        refine mono_congr ?_ ?_
        · rintro ⟨x, y⟩
          rfl
        · rintro ⟨x, y⟩
          change (ψ (X.deg x) (Y.deg y) : k) * (ζ.1.2 (X.deg x) (Y.deg y) : k) =
            (ζ'.1.2 (X.deg x) (Y.deg y) : k) * (ψ (Y.deg y) (X.deg x) : k)
          rw [← Units.val_mul, ← Units.val_mul, hc] }
  exact ⟨relabel (mulAbelianCocycles₃.toCocycle ζ'), hB,
    ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩, fun _ => ⟨Iso.refl _⟩⟩

/-- Cohomologous abelian 3-cocycles give braided equivalent categories: over a field `k`, if
the abelian 3-cocycles `(ω, c)` and `(ω', c')` differ by the coboundary of a 2-cochain `ψ`,
then `Vec_G^(ω,c)` and `Vec_G^(ω',c')` are braided equivalent. -/
theorem isBraidedEquivalent_of_cohomologous {k : Type u} [Field k] {G : Type v} [CommGroup G]
    {ζ ζ' : mulAbelianCocycles₃ G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c)
    (hc : ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG k (mulAbelianCocycles₃.toCocycle ζ')) := by
  obtain ⟨F, hB, hF, -⟩ := exists_isBraidedEquivalence_of_cohomologous ψ h hc
  exact ⟨F, hB, hF⟩

end VecG

end TensorCat
