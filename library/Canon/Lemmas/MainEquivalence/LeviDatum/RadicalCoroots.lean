import Canon.Lemmas.MainEquivalence.Groups.LeviBase
import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalWeights
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData

/-!
# The sum of the coroots of the radical of a parabolic subgroup

The sum of the coroots of the positive roots on which a dominant cocharacter is positive has the
same Levi subgroup and the same parabolic subgroup as this cocharacter.

## Main definitions

* `HopfAlgebra.BorelTorus.radicalCoroots`: the sum.

## Main results

* `HopfAlgebra.BorelTorus.apply_radicalCoroots`: its values on the positive roots.
* `HopfAlgebra.BorelTorus.radicalCoroots_radicalCoroots`: it is its own sum.
* `MainEquivalence.exists_eval_eq_of_isDual`: it is the sum of the roots of the dual radical.
-/

noncomputable section

open HopfAlgebra RootPairing MainEquivalence

universe u v

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The sum of the coroots of the positive roots on which the cocharacter `l` is positive. -/
def radicalCoroots (T : BorelTorus k H Λ) (l : Λ →+ ℤ) : Λ →+ ℤ :=
  ∑ᶠ c ∈ {c | ∃ α ∈ T.positiveRoots, 0 < l α ∧ T.IsCoroot α c}, c

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {T : BorelTorus k H Λ}
  {l : Λ →+ ℤ} (hl : T.IsDominant l)

include hH hl

/-- The sum in a based root datum. -/
theorem radicalCoroots_eq {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y]
    {R : RootDatum ι Λ Y} {b : R.Base} (hR : T.HasBasedRootDatum R b) :
    T.radicalCoroots l =
      (R.toLinearMap.flip (∑ i with 0 < l (R.root i), R.coroot i)).toAddMonoidHom := by
  have := hH.1
  obtain ⟨-, hpos⟩ := hR.isReduced_and_positiveRoots_eq hH
  have e : {c | ∃ α ∈ T.positiveRoots, 0 < l α ∧ T.IsCoroot α c} =
      (fun i => (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom) '' {i | 0 < l (R.root i)} := by
    ext c
    constructor
    · rintro ⟨α, hα, h, hc⟩
      obtain ⟨i, -, rfl⟩ := hpos ▸ hα
      exact ⟨i, h, (hR.isCoroot i).unique T hc⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨_, hpos ▸ Set.mem_image_of_mem _ (isPos_of_apply_pos hpos hl h), h, hR.isCoroot i⟩
  have hinj : Function.Injective fun i => (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom :=
    fun i j h => R.coroot.injective (R.isPerfPair_toLinearMap.bijective_right.1
      (LinearMap.toAddMonoidHom_injective h))
  rw [radicalCoroots, e, finsum_mem_image hinj.injOn, ← Finset.coe_filter_univ,
    finsum_mem_coe_finset]
  ext x
  simp

/-- The sum is dominant, and zero exactly on the positive roots on which `l` is zero. -/
theorem apply_radicalCoroots {α : Λ} (hα : α ∈ T.positiveRoots) :
    0 ≤ T.radicalCoroots l α ∧ (T.radicalCoroots l α = 0 ↔ l α = 0) := by
  have := hH.1
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hH
  obtain ⟨b, -, hR⟩ := F.exists_hasBasedRootDatum
  have := Fintype.ofFinite ι
  obtain ⟨-, hpos⟩ := hR.isReduced_and_positiveRoots_eq hH
  obtain ⟨i, -, rfl⟩ := hpos ▸ hα
  obtain ⟨m, hm⟩ := exists_sign_apply_coroot R l
  have h0 (j : ι) : 0 < m (R.coroot j) ↔ 0 < l (R.root j) := by
    have := hm j
    omega
  have h := coroot_sum_root R.flip m (j := i) ((hm i).1.2 (hl _ hα))
  have e : T.radicalCoroots l (R.root i) =
      R.flip.coroot' i (∑ j with 0 < m (R.flip.root j), R.flip.root j) := by
    rw [radicalCoroots_eq hH hl hR]
    simp only [← h0]
    rfl
  rw [e]
  exact ⟨h.1, h.2.trans (hm i).2⟩

/-- The sum is its own sum of coroots. -/
theorem radicalCoroots_radicalCoroots :
    T.radicalCoroots (T.radicalCoroots l) = T.radicalCoroots l := by
  refine congrArg (fun s : Set (Λ →+ ℤ) => ∑ᶠ c ∈ s, c) (Set.ext fun c => ?_)
  refine exists_congr fun α => and_congr_right fun hα => and_congr_left fun _ => ?_
  have h := apply_radicalCoroots hH hl hα
  have := hl α hα
  omega

end HopfAlgebra.BorelTorus

/-- The sum of the coroots of a radical is the value at the sum of the roots of the dual radical. -/
theorem MainEquivalence.exists_eval_eq_of_isDual {k H A Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A]
    [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hH : IsReductive k H) (hA : IsReductive k A) {P : Pinning k H Λ}
    {Pd : Pinning k A (Module.Dual ℤ Λ)} (hd : P.IsDual Pd) {l : Module.Dual ℤ Λ →+ ℤ}
    (hl : Pd.IsDominant l) : ∃ m : Λ →+ ℤ, P.IsDominant m ∧
      Pd.toBorelTorus.radicalCoroots l = (Module.Dual.eval ℤ Λ
        (∑ᶠ α ∈ P.positiveRoots ∩ {α | 0 < m α}, α)).toAddMonoidHom ∧
      ∀ α ∈ P.positiveRoots, ∀ c : Module.Dual ℤ Λ, P.IsCoroot α c.toAddMonoidHom →
        (m α = 0 ↔ l c = 0) := by
  have := hH.1
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have := Fintype.ofFinite ι
  obtain ⟨_, hpos⟩ := hR.isReduced_and_positiveRoots_eq hH
  obtain ⟨-, hposd⟩ := hRd.isReduced_and_positiveRoots_eq hA
  obtain ⟨m, hm⟩ := exists_sign_apply_coroot R.flip l
  have hdom : P.IsDominant m := fun α hα => by
    obtain ⟨i, hi, rfl⟩ := hpos ▸ hα
    exact (hm i).1.2 (hl _ (hposd ▸ Set.mem_image_of_mem _ (b.flip_isPos hi)))
  have h0 (j : ι) : 0 < m (R.root j) ↔ 0 < l (R.flip.root j) := by
    have := hm j
    change (0 ≤ m (R.root j) ↔ _) ∧ (m (R.root j) = 0 ↔ _) at this
    omega
  refine ⟨m, hdom, ?_, fun α hα c hc => ?_⟩
  · have e : P.positiveRoots ∩ {α | 0 < m α} = R.root '' {i | 0 < m (R.root i)} := by
      ext α
      constructor
      · rintro ⟨hα, h⟩
        obtain ⟨i, -, rfl⟩ := hpos ▸ hα
        exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩
        exact ⟨hpos ▸ Set.mem_image_of_mem _ (isPos_of_apply_pos hpos hdom h), h⟩
    rw [BorelTorus.radicalCoroots_eq hA hl hRd, e, finsum_mem_image R.root.injective.injOn,
      ← Finset.coe_filter_univ, finsum_mem_coe_finset]
    simp only [h0]
    ext c
    exact hev _ c
  · obtain ⟨i, -, rfl⟩ := hpos ▸ hα
    have hc' : c = R.coroot i := by
      ext x
      exact (DFunLike.congr_fun (hc.unique _ (hR.isCoroot i)) x).trans (hev x _)
    rw [hc']
    exact (hm i).2

end
