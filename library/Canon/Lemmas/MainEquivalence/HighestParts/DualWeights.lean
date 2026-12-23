import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Irregular.HighestWeightChain
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights

/-!
# Weights of representations of dual groups

Let two reductive groups be dual.  The weights of a representation of the second one bound the
differences of degrees, which are linear functions on the weights of the first one: it is enough to
compare their values at the weights of the irreducible representations of the first group with the
values of one weight at the highest weights.

## Main results

* `HopfAlgebra.Pinning.IsDual.exists_simple_apply_eq`: conjugates of weights.
* `HopfAlgebra.Pinning.IsDual.apply_le_of_hasWeightsLE`: the bound.
-/

noncomputable section

universe u v

open CategoryTheory RootPairing Set

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X}

/-- Weights that are not negative on simple coroots are the highest weights of irreducible
representations. -/
theorem Pinning.exists_simple_of_forall_coroot' (hH : IsReductive k H) {ι : Type v} {Y : Type u}
    [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (hR : P.HasBasedRootDatum R b) {x : X}
    (hx : ∀ i ∈ b.support, 0 ≤ R.coroot' i x) :
    ∃ U : FDComod.{u, u} k H, Simple U ∧ P.IsHighestWeight U x := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨-, ι₀, _, R₀, _, ⟨F⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨b₀, T, hb₀, hpos, -⟩ := F.exists_triangularFrame_borelLie
  refine BorelTorus.exists_simple_isHighestWeight F
    ((BorelTorus.isDominantWeight_iff hb₀ hpos).2 fun j hj => ?_)
  obtain ⟨i, hi, hroot⟩ : R₀.root j ∈ R.root '' b.support := by
    rw [hR.image_support, ← hb₀.image_support]
    exact mem_image_of_mem _ hj
  have h := DFunLike.congr_fun ((hR.isCoroot i).unique _ (hroot ▸ hb₀.isCoroot j)) x
  exact (hx i hi).trans_eq h

/-- **Weights of an irreducible representation and of those of the dual group**: each weight `x` of
the group is one of an irreducible representation of some highest weight `χ`, and the highest weight
`μ` of a representation of the dual group has a conjugate with the value `μ χ` at `x`. -/
theorem Pinning.IsDual.exists_simple_apply_eq {Pd : Pinning k A (Module.Dual ℤ X)}
    (hd : P.IsDual Pd) (hH : IsReductive k H) (hA : IsReductive k A) {V : FDComod.{u, u} k A}
    {μ : Module.Dual ℤ X} (hμ : FDComod.weightSpace Pd.torus V μ ≠ ⊥) (x : X) :
    ∃ (U : FDComod.{u, u} k H) (χ : X) (ν : Module.Dual ℤ X), Simple U ∧ P.IsHighestWeight U χ ∧
      FDComod.weightSpace P.torus U x ≠ ⊥ ∧ FDComod.weightSpace Pd.torus V ν ≠ ⊥ ∧ ν x = μ χ := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  obtain ⟨_, -⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  induction hn : {j | b.IsPos j ∧ 0 < R.coroot' j (-x)}.ncard using
    Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h : ∀ i ∈ b.support, 0 ≤ R.coroot' i x
    · obtain ⟨U, hU, hx⟩ := P.exists_simple_of_forall_coroot' hH hR h
      exact ⟨U, x, μ, hU, hx, (SatakeCategory.weightSpace_of_isHighestWeight hH hR hx).1, hμ, rfl⟩
    · push Not at h
      obtain ⟨i, hi, hix⟩ := h
      have hlt := Base.ncard_reflection_lt hi (μ := -x) (by rw [map_neg]; omega)
      rw [map_neg] at hlt
      obtain ⟨U, χ, ν, hU, hχ, hx, hν, e⟩ := ih _ (hn ▸ hlt) (R.reflection i x) rfl
      have h₁ := P.weightSpace_reflection_ne_bot hH hR hx hi
      have h₂ := Pd.weightSpace_reflection_ne_bot hA hRd hν (i := i) hi
      rw [R.reflection_same] at h₁
      refine ⟨U, χ, _, hU, hχ, h₁, h₂, Eq.trans ?_ e⟩
      have h₃ : R.flip.coroot' i ν = ν (R.root i) := hev _ ν
      have h₄ : R.coroot' i x = R.coroot i x := hev x _
      rw [reflection_apply, reflection_apply, h₃, h₄, map_sub, map_smul, LinearMap.sub_apply]
      exact congrArg (ν x - ·) (mul_comm _ _)

/-- Degrees that differ on the weights of irreducible representations by the values of a weight at
the highest ones differ by weights of the dual group. -/
theorem Pinning.IsDual.apply_le_of_hasWeightsLE {Pd : Pinning k A (Module.Dual ℤ X)}
    (hd : P.IsDual Pd) (hH : IsReductive k H) (hA : IsReductive k A) {V : FDComod.{u, u} k A}
    {μ : Module.Dual ℤ X} (hμ : FDComod.weightSpace Pd.torus V μ ≠ ⊥) {d d' : Module.Dual ℤ X}
    (h : ∀ {U : FDComod.{u, u} k H} [Simple U] {χ x : X}, P.IsHighestWeight U χ →
      FDComod.weightSpace P.torus U x ≠ ⊥ → d' x ≤ d x + μ χ)
    {l : Module.Dual ℤ X →+ ℤ} {w : ℤ} (hw : MainEquivalence.HasWeightsLE
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) w V.toComod) : l d' ≤ l d + w := by
  obtain ⟨x, hx⟩ : ∃ x : X, ∀ ν, l ν = ν x :=
    ⟨(Module.evalEquiv ℤ X).symm l.toIntLinearMap, fun ν =>
      (Module.apply_evalEquiv_symm_apply ℤ X ν l.toIntLinearMap).symm⟩
  obtain ⟨U, χ, ν, _, hχ, hU, hν, e⟩ := hd.exists_simple_apply_eq hH hA hμ x
  have h₁ := h hχ hU
  have h₂ : l ν ≤ w := not_lt.1 fun hlt => hν (MainEquivalence.hasWeightsLE_comp_iff.1 hw ν hlt)
  rw [hx] at h₂
  rw [hx, hx]
  omega

end HopfAlgebra

end
