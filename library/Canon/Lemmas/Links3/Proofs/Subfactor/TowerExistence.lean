import Canon.Lemmas.Links3.Proofs.Subfactor.JonesTower
import Canon.Lemmas.Links3.Proofs.Subfactor.LeftMultiplications

/-!
# The Jones tower constructed from a subfactor of finite index

The proofs construct a Jones tower `Canon.Subfactor.jonesTowerOfFiniteIndex P` of a subfactor `P` of
finite index by iterating the basic construction, with a choice of a basis at each step. It is the
official Jones tower, which does not depend on the choices: in the union of its factors it is a
Jones tower of the inclusion, and it maps onto every other Jones tower of the inclusion.

## Main results

* `Published3.Links.isJonesTower_iff_jonesTowerOfFiniteIndex`
* `Published3.Links.isJonesTower_jonesTowerOfFiniteIndex`
-/

namespace Published3.Links

open Canon.FiniteVonNeumannAlgebra (tr)
open Canon.Subfactor (jonesTowerOfFiniteIndex)
open LeftMultiplications

universe u v w

/-- **The Jones tower of a subfactor.** Let `P` be a copy of the inclusion `N ⊆ M` of factors of
type II₁, traces included, of finite index. Subalgebras `T n` with projections `e n` and a trace `t`
are a Jones tower of `N ⊆ M` exactly when the tower constructed from `P` maps onto them, with its
inclusions, its projections and its traces. -/
theorem isJonesTower_iff_jonesTowerOfFiniteIndex {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {M' : Type v}
    [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra} (hθ : ∀ x, tr x = τ (θ x)) {P : Canon.Subfactor M'}
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (hfin : P.HasFiniteIndex)
    {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {t : B →ₗ[ℂ] ℂ} :
    Subfactor.IsJonesTower N M T e t ↔
      e 0 = 0 ∧ ∃ ψ : ∀ n, (jonesTowerOfFiniteIndex P hfin).obj n →⋆ₐ[ℂ] B,
        (∀ n x, x ∈ T n ↔ ∃ X, ψ n X = x) ∧
        (∀ n X, ψ (n + 1) ((jonesTowerOfFiniteIndex P hfin).incl n X) = ψ n X) ∧
        (∀ n, ψ (n + 2) ((jonesTowerOfFiniteIndex P hfin).proj n) = e (n + 1)) ∧
        ∀ n X, t (ψ n X) = tr X := by
  refine ⟨fun h => ⟨h.e_zero_eq, ?_⟩, fun ⟨h0, ψ, hψ⟩ =>
    (isJonesTower_iff_exists_jonesTower hN hM hNM hτ hθ hP).2 ⟨h0, _, ψ, hψ⟩⟩
  obtain ⟨ψ, -, hψ⟩ := exists_starAlgHom_of_isJonesTower hτ hθ hP h (jonesTowerOfFiniteIndex P hfin)
  exact ⟨ψ, hψ⟩

/-- In the union of its factors, the tower constructed from a subfactor `P` of finite index in `M`
is an official Jones tower of the inclusion of `P` in `M` on `L²(M)`. -/
theorem isJonesTower_jonesTowerOfFiniteIndex {M : Type u} [CStarAlgebra M]
    [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M] {P : Canon.Subfactor M}
    (hfin : P.HasFiniteIndex) :
    Subfactor.IsJonesTower (onL2 P) (onL2 (Canon.Subfactor.self M))
      (fun n => ((jonesTowerOfFiniteIndex P hfin).toUnion n).range)
      (fun n => n.casesOn 0 fun n => (jonesTowerOfFiniteIndex P hfin).toUnion (n + 2)
        ((jonesTowerOfFiniteIndex P hfin).proj n))
      (jonesTowerOfFiniteIndex P hfin).unionTr :=
  (isJonesTower_iff_jonesTowerOfFiniteIndex (isIIOneFactor_onL2 P)
    (isIIOneFactor_onL2 _) (onL2_le_onL2_iff.2 fun x _ => Canon.Subfactor.mem_self x)
    (isTrace_vectorTrace _) (θ := leftEquiv M) (fun x => (vectorTrace_leftMul x).symm)
    (fun _ => leftMul_mem_onL2_iff) hfin).2
    ⟨rfl, (jonesTowerOfFiniteIndex P hfin).toUnion, fun _ _ => Iff.rfl,
      (jonesTowerOfFiniteIndex P hfin).toUnion_incl, fun _ => rfl,
      (jonesTowerOfFiniteIndex P hfin).unionTr_toUnion⟩

end Published3.Links
