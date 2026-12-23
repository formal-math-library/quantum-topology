import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.VonNeumann.TraceStarEquiv

/-!
# Jones towers of conjugate inclusions

Two inclusions `N ⊆ M` and `P ⊆ Q` of factors of type II₁ are conjugate when some
star-isomorphism of `M` onto `Q` carries `N` onto `P`. Such an isomorphism preserves the traces
(`VonNeumannAlgebra.IsTrace.apply_starAlgEquiv`), so conjugate inclusions have the same Jones
towers:

* `Subfactor.IsJonesTower.of_starAlgEquiv`: a Jones tower of `N ⊆ M` is a Jones tower of every
  conjugate inclusion `P ⊆ Q` of factors of type II₁ of finite index.

Everything that is defined through the Jones tower alone, such as the higher relative commutants
and the standard invariant, is therefore an invariant of the inclusion up to conjugacy.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **Conjugate inclusions have the same Jones towers.** Let `N ⊆ M` and `P ⊆ Q` be inclusions of
factors of type II₁, the second of finite index, and let `θ` be a star-isomorphism of `M` onto `Q`
that carries `N` onto `P`. Then every Jones tower of `N ⊆ M` is a Jones tower of `P ⊆ Q`. Nothing
is asked of `θ` about the traces: a star-isomorphism of factors preserves them. -/
theorem IsJonesTower.of_starAlgEquiv (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hPQ : P ≤ Q)
    (hidx : VonNeumannAlgebra.jonesIndex P Q ≠ ⊤)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (hT : IsJonesTower N M T e tr) : IsJonesTower P Q T e tr := by
  obtain ⟨ι, hι, hιtr⟩ := hT.exists_equiv
  obtain ⟨τ, hτ⟩ := hT.isIIOneFactor_snd.2.2
  refine isJonesTower_of_isAlgebraicJonesTower hP hQ hPQ hidx hT.isAlgebraic
    ⟨θ.symm.trans ι, fun y => ?_, fun τ' hτ' y => ?_⟩
  · have h1 := hθ (θ.symm y)
    rw [StarAlgEquiv.apply_symm_apply] at h1
    rw [h1]
    exact hι (θ.symm y)
  · have h1 := hτ.apply_starAlgEquiv hT.isIIOneFactor_snd.1 hτ' θ (θ.symm y)
    rw [StarAlgEquiv.apply_symm_apply] at h1
    rw [h1]
    exact hιtr τ hτ (θ.symm y)

end Subfactor
