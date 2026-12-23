import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# Roots of dual Levi subgroups

The centraliser of a cocharacter of a maximal torus depends on the positive roots on which the
cocharacter vanishes.  If the centralisers of two cocharacters of dual groups are dual, then the
cocharacters vanish on the same roots and coroots.

## Main results

* `MainEquivalence.fixedIdeal_eq_of_positiveRoots`
* `MainEquivalence.eq_zero_iff_of_isDual`
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The centraliser of a cocharacter depends on the positive roots on which it vanishes. -/
theorem fixedIdeal_eq_of_positiveRoots (hH : IsReductive k H) (T : BorelTorus k H Λ)
    {l l' : Λ →+ ℤ} (h : ∀ α ∈ T.positiveRoots, l α = 0 ↔ l' α = 0) :
    fixedIdeal (innerAction T.torus) l = fixedIdeal (innerAction T.torus) l' := by
  have := hH.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hξ
  obtain ⟨b, -, hR⟩ := F.exists_hasBasedRootDatum
  have hp := (hR.isReduced_and_positiveRoots_eq hH).2
  have hi (i : ι) : l (R.root i) = 0 ↔ l' (R.root i) = 0 := by
    obtain hi | hi := RootPairing.Base.IsPos.or_neg b i
    · exact h _ (hp ▸ ⟨i, hi, rfl⟩)
    · simpa using h (-R.root i) (hp ▸ ⟨R.reflectionPerm i i, hi, by simp⟩)
  have h' : (idealLie k (fixedIdeal (innerAction T.torus) l)).toSubmodule =
      (idealLie k (fixedIdeal (innerAction T.torus) l')).toSubmodule := by
    simp only [toSubmodule_idealLie_fixed F, hi]
  exact (eq_generatedIdeal_idealLie _).trans
    ((congrArg _ h').trans (eq_generatedIdeal_idealLie _).symm)

/-- **Dual Levi subgroups**: the cocharacters vanish on the same roots and coroots. -/
theorem eq_zero_iff_of_isDual {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H)
    {P : Pinning k H Λ} (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : P.IsDual Pd) {l : Λ →+ ℤ} (hl : P.IsDominant l) {m : Module.Dual ℤ Λ →+ ℤ}
    (hm : Pd.IsDominant m) (hdual' : (leviPinning hG P hl).IsDual (leviPinning hGd Pd hm))
    {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.positiveRoots) {c : _} (hc : Pd.IsCoroot α c) :
    m α = 0 ↔ c l.toIntLinearMap = 0 := by
  have := hG.1
  have := hGd.1
  obtain ⟨J, _, R, b, hev, hR, hRd⟩ := hdual
  obtain ⟨J', _, R', b', hev', hR', hRd'⟩ := hdual'
  obtain ⟨_, hp⟩ := hR.isReduced_and_positiveRoots_eq hG
  obtain ⟨_, hpd⟩ := hRd.isReduced_and_positiveRoots_eq hGd
  obtain ⟨_, hp'⟩ := hR'.isReduced_and_positiveRoots_eq (isReductive_levi hG P.toBorelTorus l)
  obtain ⟨_, hpd'⟩ := hRd'.isReduced_and_positiveRoots_eq (isReductive_levi hGd Pd.toBorelTorus m)
  have hp' := hp'.symm.trans (positiveRoots_leviBorelTorus hG P.toBorelTorus l)
  have hpd' := hpd'.symm.trans (positiveRoots_leviBorelTorus hGd Pd.toBorelTorus m)
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := hpd'.ge ⟨hα, h⟩
    rw [← (hRd'.isCoroot j).unique _ (isCoroot_leviPinning hGd hm h hc)]
    exact (hev' (R'.root j) l.toIntLinearMap).trans (hp'.le ⟨j, b'.flip.flip_isPos hj, rfl⟩).2
  · intro h
    obtain ⟨i, hi, rfl⟩ := hpd.le hα
    rw [← (hRd.isCoroot i).unique _ hc] at h
    have h' : l (R.root i) = 0 := (hev (R.root i) l.toIntLinearMap).symm.trans h
    obtain ⟨j, hj, e⟩ := hp'.ge ⟨hp.ge ⟨i, b.flip.flip_isPos hi, rfl⟩, h'⟩
    have hj' := (hR'.isCoroot j).unique _ (e ▸ isCoroot_leviPinning hG hl h' (hR.isCoroot i))
    have e' : R'.coroot j = R.coroot i := LinearMap.ext fun x =>
      (hev' x _).symm.trans ((DFunLike.congr_fun hj' x).trans (hev x _))
    exact e' ▸ (hpd'.le ⟨j, b'.flip_isPos hj, rfl⟩).2

end MainEquivalence
