import Canon.Lemmas.Soergel.ConeHomology
import Canon.Published3.Soergel.HochschildComplex
import Canon.Published3.Soergel.Parity

/-!
# The complexes behind Hochschild cohomology and triply graded homology

## Main results

* `Published3.Links.HochschildComplexes.koszulComplex_eq`, `hochschildComplex_eq`,
  `hochschildComplexMap_eq`: the Koszul complexes of a complex of graded bimodules, the complexes of
  its Hochschild cohomology groups and the maps that chain maps induce between them, are the
  official ones.
* `Published3.Links.HochschildComplexes.isEvenFree_iff`: the homology of a complex is even and free
  exactly when the complex is parity, of even parity, and its homology groups are free of finite
  rank.
-/

namespace Published3.Links.HochschildComplexes

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The Koszul complexes agree. -/
theorem koszulComplex_eq (a b : ℤ) : M.koszulComplex a b = Published3.koszulComplex M a b := rfl

/-- The complexes of Hochschild cohomology groups agree. -/
theorem hochschildComplex_eq (a j : ℤ) :
    M.hochschildComplex a j = Published3.hochschildComplex M a j := rfl

/-- The maps that a chain map induces between the complexes of Hochschild cohomology groups
agree. -/
theorem hochschildComplexMap_eq {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N 0 f) (hd : f ∘ₗ M.d = N.d ∘ₗ f) (a j : ℤ) :
    BimoduleComplex.hochschildComplexMap f hf hd a j =
      Published3.hochschildComplexMap ((isBimodHom_zero_iff_isHom 0 f).2 hf)
        (LinearMap.congr_fun hd) a j := by
  ext b x
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- **Parity.** The homology of a complex is even and free exactly when it vanishes in odd degrees
and its groups are free of finite rank. -/
theorem isEvenFree_iff : HHH.IsEvenFree M ↔ IsParityComplex M 0 ∧
    ∀ a j b, Module.Free k (HHH M a j b) ∧ Module.Finite k (HHH M a j b) := by
  have h (b : ℤ) : (b : ZMod 2) ≠ 0 ↔ Odd b := by
    rw [Ne, ZMod.intCast_eq_zero_iff_even, Int.not_even_iff_odd]
  exact ⟨fun H => ⟨fun a j b hb => (H a j b).2.2 ((h b).1 hb),
      fun a j b => ⟨(H a j b).1, (H a j b).2.1⟩⟩,
    fun ⟨H, H'⟩ a j b => ⟨(H' a j b).1, (H' a j b).2, fun hb => H a j b ((h b).2 hb)⟩⟩

end Published3.Links.HochschildComplexes
