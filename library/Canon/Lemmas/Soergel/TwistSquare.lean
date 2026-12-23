/-
Twisting maps of complexes of graded bimodules are the Maurer–Cartan elements in one corner.
-/
import Canon.Lemmas.Soergel.Model.TwistMap

/-!
# Twisting maps and differentials of direct sums

* `Soergel.BimoduleComplex.exists_twistMap_iff`: a bimodule map `φ : M → N` of homological degree
  one is a twisting map exactly when the sum of the differential of `M ⊕ N` and of `φ` squares to
  zero.
-/

namespace Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- **Twisting maps are the Maurer–Cartan elements in one corner**: for a bimodule map `φ : M → N` of
homological degree one and the endomorphism `α` of `M ⊕ N` with the only component `φ`, the sum
`d + α` is a differential of `M ⊕ N` exactly when `φ` is a twisting map. -/
theorem exists_twistMap_iff {φ : M.carrier →ₗ[k] N.carrier} (h : IsBimodHom M N 0 1 φ) :
    (∃ f : TwistMap M N, f.toFun = φ) ↔
      (M.d.prodMap N.d + LinearMap.inr k _ _ ∘ₗ φ ∘ₗ LinearMap.fst k _ _) ^ 2 = 0 := by
  have hM (m) : M.d (M.d m) = 0 := LinearMap.congr_fun M.d_comp_d m
  have hN (m) : N.d (N.d m) = 0 := LinearMap.congr_fun N.d_comp_d m
  refine ⟨?_, fun e => ⟨⟨φ, h, fun m => ?_⟩, rfl⟩⟩
  · rintro ⟨f, rfl⟩
    ext x
    · simp [pow_two, hM]
    · simp [pow_two, add_comm, f.anti]
    · simp [pow_two]
    · simp [pow_two, hN]
  · simpa [pow_two, add_comm] using congrArg Prod.snd (LinearMap.congr_fun e (m, 0))

end Soergel.BimoduleComplex
