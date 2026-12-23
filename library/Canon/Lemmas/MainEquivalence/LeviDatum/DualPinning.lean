import Canon.Lemmas.MainEquivalence.Groups.PinningsAlongIsomorphisms
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.Parabolic.DualLevi
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData

/-!
# The dual group of a Levi subgroup

Let `G` and `Ĝ` be dual pinned groups and `M̂` a Levi subgroup of `Ĝ`.  It is dual to a Levi
subgroup of `G`: one-parameter groups of the torus of `G` are characters of that of `Ĝ`, and those
that are orthogonal to the coroots of `M̂` only have this centraliser.

## Main results

* `MainEquivalence.IsLeviDatum.exists_isDual`: the pinning of `M̂`.
* `MainEquivalence.IsLeviDatum.exists_isDual_of_weight`: the Levi subgroup of `G`.
-/

universe u

open HopfAlgebra RootPairing SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) {P : Pinning k H Λ}
  (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)

include hGd hdual hD

/-- **Levi subgroups of the dual group are dual to Levi subgroups**, if their one-parameter groups
vanish on the same simple roots. -/
theorem IsLeviDatum.exists_isDual (hl : Pd.IsDominant l) {m : Λ →+ ℤ} (hm : P.IsDominant m)
    (h : ∀ α ∈ P.simpleRoots, ∀ c : Module.Dual ℤ Λ, P.IsCoroot α c.toAddMonoidHom →
      (m α = 0 ↔ l c = 0)) :
    ∃ Q : Pinning k B (Module.Dual ℤ Λ), (leviPinning hG P hm).IsDual Q ∧
      Q.torus.comp (ι.comp π) = Pd.torus ∧
      Q.positiveRoots = {β ∈ Pd.positiveRoots | l β = 0} := by
  have : Algebra.FiniteType k (Hd ⧸ fixedIdeal (innerAction Pd.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hB := hD.isReductive hGd
  have := hD.connectedSpace
  obtain ⟨J, hJ, R, b, hev, hR, hRd⟩ := isDual_leviPinning hG hGd hdual hm hl h
  obtain ⟨-, e, -, he, -⟩ := hD.exists_bialgEquiv
  have hL := LanglandsSatake.isReductive_of_bialgEquiv e.symm hB
  obtain ⟨Q, hQ, hQR⟩ := exists_pinning_of_bialgEquiv hL hRd e.symm
  refine ⟨Q, ⟨J, hJ, R, b, hev, hR, hQR⟩, BialgHom.ext fun a => ?_, ?_⟩
  · rw [hQ]
    exact congrArg (leviTorus Pd.torus l) ((congrArg e.symm (he a)).symm.trans
      (e.symm_apply_apply _))
  · rw [(hQR.isReduced_and_positiveRoots_eq hB).2, ← (hRd.isReduced_and_positiveRoots_eq hL).2]
    exact positiveRoots_leviBorelTorus hGd Pd.toBorelTorus l

/-- **The dual group of a proper Levi subgroup**: the Levi subgroup of `l` in the dual group is dual
to that of a character `μ` that is orthogonal to the coroots of the same roots, and this has less
simple roots than the group. -/
theorem IsLeviDatum.exists_isDual_of_weight (hl : Pd.IsDominant l) (hl₀ : ∃ α ∈ Pd.roots, l α ≠ 0)
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0)) :
    (leviPinning hG P hμ).simpleRoots.ncard < P.simpleRoots.ncard ∧
      ∃ Q : Pinning k B (Module.Dual ℤ Λ), (leviPinning hG P hμ).IsDual Q ∧
        Q.torus.comp (ι.comp π) = Pd.torus ∧
        Q.positiveRoots = {β ∈ Pd.positiveRoots | l β = 0} := by
  obtain ⟨J, _, R, b, hev, hR, hRd⟩ := id hdual
  have h {i : J} (hi : i ∈ b.support) : l (R.coroot i) = 0 ↔ μ (R.root i) = 0 := by
    rw [← hev]
    exact hlμ _ (Pd.simpleRoots_subset (hRd.image_support.le ⟨i, hi, rfl⟩)) _ (hRd.isCoroot i)
  refine ⟨Set.ncard_lt_ncard ?_ (P.finite_positiveRoots.subset P.simpleRoots_subset),
    hD.exists_isDual hG hGd hdual hl hμ fun γ hγ c hc => ?_⟩
  · rw [show (leviPinning hG P hμ).simpleRoots = _ from simpleRoots_leviBorelTorus hG _ hμ]
    refine (Set.sep_subset _ _).ssubset_of_ne fun he => ?_
    obtain ⟨_, hα, h₀⟩ := hl₀
    obtain ⟨j, rfl⟩ := hRd.range_root.ge hα
    refine h₀ ((Submodule.span_le (p := LinearMap.ker l.toIntLinearMap)).2 ?_
      (b.coroot_mem_span_int j))
    rintro _ ⟨i, hi, rfl⟩
    exact (h hi).2 (he.ge (hR.image_support.le ⟨i, hi, rfl⟩)).2
  · obtain ⟨i, hi, rfl⟩ := hR.image_support.ge hγ
    obtain rfl : R.coroot i = c := LinearMap.ext fun x => (hev x _).symm.trans
      (DFunLike.congr_fun ((hR.isCoroot i).unique P.toBorelTorus hc) x)
    exact (h hi).symm

end MainEquivalence
