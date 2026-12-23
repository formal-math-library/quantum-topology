import Canon.Lemmas.Subfactor.EvenPartRigid
import Canon.Lemmas.Subfactor.IndexGap.RetractRank
import Canon.Lemmas.TensorCat.ExactPairingRetract

/-!
# The summands of the bimodule `M` cut by an idempotent of the relative commutant

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`, a
finite dual basis `b`, `bs` of `M` over `N` with `∑ j, b j * bs j = r`, and a trace `tr` of `M`
preserved by `E`. An idempotent `p` of `M` that commutes with `N` acts on the bimodule `M` by
left and by right multiplication. The two idempotent endomorphisms split, through the even
bimodules `p M` and `M p` of right ranks `r * tr p` and `tr (∑ j, b j * p * bs j)` over `N`.
These two bimodules are dual to each other, because left and right multiplication by `p` are
mates under the evaluation `[x ⊗ y] ↦ E (x * y)` of the bimodule `M` with itself.

## Main results

* `Subfactor.inclusionBimodule.mulRight_whiskerRight_evaluation`: right and left multiplication
  by `p` are mates under the evaluation.
* `Subfactor.exists_exactPairing_of_idempotent`: the two summands, their duality and their ranks.
-/

open CategoryTheory MonoidalCategory

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

include hEl hEr in
/-- For `p` commuting with `N`, right and left multiplication by `p` on the bimodule `M` are
mates under the evaluation `[x ⊗ y] ↦ E (x * y)`: both composites send `[x ⊗ y]` to
`E (x * p * y)`. -/
theorem inclusionBimodule.mulRight_whiskerRight_evaluation {p : M}
    (hpN : ∀ n ∈ N, n * p = p * n) :
    inclusionBimodule.mulRight N p hpN ▷ inclusionBimodule N ≫
        subalgebraBimod.evaluation N hEN hEl hEr =
      inclusionBimodule N ◁ inclusionBimodule.mulLeft N p hpN ≫
        subalgebraBimod.evaluation N hEN hEl hEr := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun x y => ?_)
  obtain ⟨x, rfl⟩ := (inclusionBimodule.equiv N).surjective x
  obtain ⟨y, rfl⟩ := (inclusionBimodule.equiv N).surjective y
  have e1 : (inclusionBimodule.mulRight N p hpN ▷ inclusionBimodule N).hom
      (bimodTensor.tmul (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y)) =
      bimodTensor.tmul (inclusionBimodule.equiv N (x * p)) (inclusionBimodule.equiv N y) := by
    have h := BimodCatB.tensorHom_tmul (inclusionBimodule.mulRight N p hpN)
      (𝟙 (inclusionBimodule N)) (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y)
    rw [inclusionBimodule.mulRight_apply] at h
    exact h
  have e2 : (inclusionBimodule N ◁ inclusionBimodule.mulLeft N p hpN).hom
      (bimodTensor.tmul (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y)) =
      bimodTensor.tmul (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N (p * y)) := by
    have h := BimodCatB.tensorHom_tmul (𝟙 (inclusionBimodule N))
      (inclusionBimodule.mulLeft N p hpN) (inclusionBimodule.equiv N x)
      (inclusionBimodule.equiv N y)
    rw [inclusionBimodule.mulLeft_apply] at h
    exact h
  show (subalgebraBimod.evaluation N hEN hEl hEr).hom
      ((inclusionBimodule.mulRight N p hpN ▷ inclusionBimodule N).hom
        (bimodTensor.tmul (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y))) =
    (subalgebraBimod.evaluation N hEN hEl hEr).hom
      ((inclusionBimodule N ◁ inclusionBimodule.mulLeft N p hpN).hom
        (bimodTensor.tmul (inclusionBimodule.equiv N x) (inclusionBimodule.equiv N y)))
  rw [e1, e2]
  exact ((subalgebraBimod.evaluation_tmul N hEN hEl hEr (x * p) y).trans
    (congrArg _ (Subtype.ext (by rw [_root_.mul_assoc])))).trans
    (subalgebraBimod.evaluation_tmul N hEN hEl hEr x (p * y)).symm

variable {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {r : ℝ} (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)

include hEN hEl hEr hb hbs hbr htr htrE in
/-- An idempotent `p` of `M` that commutes with `N` cuts the bimodule `M` into the even bimodules
`p M` and `M p`, which are dual to each other, of right ranks `r * tr p` and
`tr (∑ j, b j * p * bs j)` over `N`. -/
theorem exists_exactPairing_of_idempotent {p : M} (hp : p * p = p)
    (hpN : ∀ n ∈ N, n * p = p * n) :
    ∃ Y Y' : BimodCatB ℂ ↥N, IsEvenBimodule N Y ∧ IsEvenBimodule N Y' ∧
      Nonempty (ExactPairing Y Y') ∧
      HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) Y.toModuleCat
        (r * tr p) ∧
      HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) Y'.toModuleCat
        (tr (∑ j, b j * p * bs j)) := by
  obtain ⟨Y, i, q, hiq, hqi, hY⟩ :=
    exists_retract_mulLeft_hasRightRank hEN hEr b bs hb tr htrE htr hp hpN hbr
  obtain ⟨Y', i', q', hiq', hqi', hY'⟩ :=
    exists_retract_mulRight_hasRightRank hEN hEr b bs hb tr htrE htr hp hpN
  let _ : ExactPairing (inclusionBimodule N) (inclusionBimodule N) :=
    subalgebraBimod.exactPairing N hEN hEl hEr b bs hb hbs
  refine ⟨Y, Y', (isEvenBimodule_inclusionBimodule N).of_retract ⟨i, q, hiq⟩,
    (isEvenBimodule_inclusionBimodule N).of_retract ⟨i', q', hiq'⟩,
    ExactPairing.nonempty_of_retract i q i' q' hiq hiq' ?_, hY, hY'⟩
  rw [hqi, hqi']
  exact inclusionBimodule.mulRight_whiskerRight_evaluation hEN hEl hEr hpN

end Subfactor
