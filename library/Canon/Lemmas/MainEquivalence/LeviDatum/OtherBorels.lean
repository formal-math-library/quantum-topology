import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# Levi subgroups in two opposite parabolic subgroups

Let `G` and `Ĝ` be dual reductive groups, `M` the centraliser of a cocharacter `μ` of `G` and `M̂`
its dual group.  A Borel subgroup for which `μ` is dominant and one for which `-μ` is dominant, with
the same Borel subgroup of `M`, have dual Borel subgroups of `Ĝ`.  These are related in the same way
by the sum `l` of the coroots of the unipotent radical.

## Main results

* `HopfAlgebra.Pinning.IsDual.mem_positiveRoots_iff`: positive roots of the dual group are coroots.
* `MainEquivalence.isDominant_neg_of_isDual`: dual Borel subgroups of opposite parabolic subgroups.
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

variable {k H Hd B Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- Coroots depend only on the torus. -/
theorem HopfAlgebra.BorelTorus.isCoroot_iff_of_torus_eq {T T' : BorelTorus k H Λ}
    (h : T'.torus = T.torus) {α : Λ} {c : Λ →+ ℤ} : T'.IsCoroot α c ↔ T.IsCoroot α c := by
  cases T
  cases T'
  cases h
  rfl

namespace HopfAlgebra.BorelTorus.HasBasedRootDatum

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {T : BorelTorus k H Λ}
  {J : Type*} [Finite J] {Y : Type u} [AddCommGroup Y] {R : RootDatum J Λ Y} {b : R.Base}
  (hR : T.HasBasedRootDatum R b)

include hH hR

/-- A root on which a dominant cocharacter is positive is positive. -/
theorem mem_positiveRoots_of_pos {l : Λ →+ ℤ} (hl : T.IsDominant l) {α : Λ} (hα : α ∈ T.roots)
    (h : 0 < l α) : α ∈ T.positiveRoots := by
  obtain ⟨i, rfl⟩ := hR.range_root.ge hα
  have hp := (hR.isReduced_and_positiveRoots_eq hH).2
  exact hp.ge ⟨i, MainEquivalence.isPos_of_apply_pos hp hl h, rfl⟩

/-- The roots of the radicals of opposite parabolic subgroups are opposite. -/
theorem neg_mem_positiveRoots {T' : BorelTorus k H Λ} (h : T'.torus = T.torus) {l : Λ →+ ℤ}
    (hl : T.IsDominant (-l)) (hl' : T'.IsDominant l) {α : Λ} (hα : α ∈ T'.positiveRoots)
    (h0 : l α ≠ 0) : -α ∈ T.positiveRoots := by
  have h₁ : T'.roots = T.roots := by
    cases T
    cases T'
    cases h
    rfl
  obtain ⟨i, rfl⟩ := hR.range_root.ge (h₁.le (T'.positiveRoots_subset hα))
  refine hR.mem_positiveRoots_of_pos hH hl (hR.range_root.le ⟨R.reflectionPerm i i, by simp⟩) ?_
  have := (hl' _ hα).lt_of_ne' h0
  simpa

end HopfAlgebra.BorelTorus.HasBasedRootDatum

namespace HopfAlgebra.Pinning.IsDual

variable [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hP : P.IsDual Pd)

include hP

/-- **The coroot of a coroot** is the root. -/
theorem isCoroot_eval [Algebra.FiniteType k H] {α : Λ} {c : Module.Dual ℤ Λ}
    (hc : P.IsCoroot α c.toAddMonoidHom) :
    Pd.IsCoroot c (Module.Dual.eval ℤ Λ α).toAddMonoidHom := by
  obtain ⟨J, _, R, b, hev, hR, hRd⟩ := hP
  obtain ⟨i, rfl⟩ := hR.range_root.ge hc.1
  obtain rfl : R.coroot i = c := LinearMap.ext fun x => (hev x _).symm.trans
    (DFunLike.congr_fun ((hR.isCoroot i).unique P.toBorelTorus hc) x)
  convert! hRd.isCoroot i using 1
  exact AddMonoidHom.ext fun y => (hev _ y).symm

/-- **The positive roots of the dual group** are the coroots of the positive roots. -/
theorem mem_positiveRoots_iff [ConnectedSpace (PrimeSpectrum H)]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {c : Module.Dual ℤ Λ} :
    c ∈ Pd.positiveRoots ↔ ∃ α ∈ P.positiveRoots, P.IsCoroot α c.toAddMonoidHom := by
  obtain ⟨J, _, R, b, hev, hR, hRd⟩ := hP
  have := hG.1
  obtain ⟨_, hp⟩ := hR.isReduced_and_positiveRoots_eq hG
  rw [hp, (hRd.isReduced_and_positiveRoots_eq hGd).2]
  have h (i : J) : P.IsCoroot (R.root i) (R.coroot i).toAddMonoidHom := by
    convert! hR.isCoroot i using 1
    exact AddMonoidHom.ext fun x => (hev x _).symm
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, b.flip.flip_isPos hi, rfl⟩, h i⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hc⟩
    exact ⟨i, b.flip_isPos hi,
      LinearMap.toAddMonoidHom_injective ((h i).unique P.toBorelTorus hc)⟩

end HopfAlgebra.Pinning.IsDual

namespace MainEquivalence

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] [CommRing B]
  [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)]
  (hG : IsReductive k H) {P Q : Pinning k H Λ}
  (hGd : IsReductive k Hd) {Pd Qd : Pinning k Hd (Module.Dual ℤ Λ)} (hP : P.IsDual Pd)
  (hQ : Q.IsDual Qd) (ht : Q.torus = P.torus) {μ : Module.Dual ℤ Λ}
  (hμ : P.IsDominant μ.toAddMonoidHom) (hμ' : Q.IsDominant (-μ.toAddMonoidHom))
  (hpos : (leviPinning hG P hμ).positiveRoots = {α ∈ Q.positiveRoots | μ α = 0})
  {l : Module.Dual ℤ Λ →+ ℤ} (hl : Pd.IsDominant l) (hlr : Pd.toBorelTorus.radicalCoroots l = l)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  (hB : IsReductive k B) {Pd' : Pinning k B (Module.Dual ℤ Λ)}
  (hdual : (leviPinning hG P hμ).IsDual Pd')

include hGd hP hQ ht hμ' hpos hl hlr hlμ hB hdual

/-- **Dual Borel subgroups of opposite parabolic subgroups.** -/
theorem isDominant_neg_of_isDual :
    Pd'.positiveRoots = {β ∈ Pd.positiveRoots | l β = 0} ∧
      Pd'.positiveRoots ⊆ Qd.positiveRoots ∧ Qd.IsDominant (-l) ∧
      ∀ ν : Module.Dual ℤ Λ, ν (Q.twoRho - (leviPinning hG P hμ).twoRho) = -l ν := by
  have hL := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have hpos' := positiveRoots_leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom
  have hP' {β : Module.Dual ℤ Λ} := hP.mem_positiveRoots_iff hG hGd (c := β)
  have hmem {β : Module.Dual ℤ Λ} : β ∈ Pd'.positiveRoots ↔
      ∃ α ∈ P.positiveRoots, μ α = 0 ∧ P.IsCoroot α β.toAddMonoidHom := by
    rw [hdual.mem_positiveRoots_iff hL hB]
    constructor
    · rintro ⟨α, hα, hc⟩
      obtain ⟨hα, h0⟩ := hpos'.le hα
      obtain ⟨c, hc'⟩ := exists_isCoroot hG (P.positiveRoots_subset hα)
      exact ⟨α, hα, h0, (isCoroot_leviPinning hG hμ h0 hc').unique _ hc ▸ hc'⟩
    · rintro ⟨α, hα, h0, hc⟩
      exact ⟨α, hpos'.ge ⟨hα, h0⟩, isCoroot_leviPinning hG hμ h0 hc⟩
  have h0 {α : Λ} {β : Module.Dual ℤ Λ} (hα : α ∈ P.positiveRoots)
      (hc : P.IsCoroot α β.toAddMonoidHom) : l β = 0 ↔ μ α = 0 :=
    hlμ β (hP'.2 ⟨α, hα, hc⟩) _ (hP.isCoroot_eval hc)
  refine ⟨Set.ext fun β => hmem.trans ⟨?_, ?_⟩, fun β hβ => ?_, fun β hβ => not_lt.1 fun h => ?_,
    fun ν => ?_⟩
  · rintro ⟨α, hα, h, hc⟩
    exact ⟨hP'.2 ⟨α, hα, hc⟩, (h0 hα hc).2 h⟩
  · rintro ⟨hβ, h⟩
    obtain ⟨α, hα, hc⟩ := hP'.1 hβ
    exact ⟨α, hα, (h0 hα hc).1 h, hc⟩
  · obtain ⟨α, hα, h, hc⟩ := hmem.1 hβ
    exact (hQ.mem_positiveRoots_iff hG hGd).2 ⟨α, (hpos.le (hpos'.ge ⟨hα, h⟩)).1,
      (BorelTorus.isCoroot_iff_of_torus_eq ht).2 hc⟩
  · obtain ⟨α, hα, hc⟩ := (hQ.mem_positiveRoots_iff hG hGd).1 hβ
    have hc := (BorelTorus.isCoroot_iff_of_torus_eq ht).1 hc
    obtain ⟨J, _, R, b, -, -, hRd⟩ := id hP
    obtain ⟨α', hα', hc'⟩ := hP'.1 (hRd.mem_positiveRoots_of_pos hGd hl (hP.isCoroot_eval hc).1
      (neg_neg_iff_pos.1 h))
    have e : μ α = μ α' :=
      DFunLike.congr_fun ((hP.isCoroot_eval hc).unique _ (hP.isCoroot_eval hc')) μ
    have h₁ : 0 ≤ μ α' := hμ α' hα'
    have h₂ : 0 ≤ -μ α := hμ' α hα
    have h₃ := (h0 hα' hc').2 (by omega)
    exact h.ne (neg_eq_zero.2 h₃)
  · obtain ⟨m, hm, hlm, hml⟩ := exists_eval_eq_of_isDual hG hGd hP hl
    rw [hlr] at hlm
    have hm' : P.positiveRoots ∩ {α | 0 < m α} = P.positiveRoots \ {α | μ α = 0} := by
      refine Set.ext fun α => and_congr_right fun hα => ?_
      obtain ⟨c, hc⟩ := exists_isCoroot hG (P.positiveRoots_subset hα)
      exact (hm α hα).lt_iff_ne'.trans (not_congr ((hml α hα c.toIntLinearMap hc).trans (h0 hα hc)))
    have hneg : Q.positiveRoots \ {α | μ α = 0} = (-·) '' (P.positiveRoots \ {α | μ α = 0}) := by
      obtain ⟨_, _, _, _, -, hR, -⟩ := id hP
      obtain ⟨_, _, _, _, -, hR', -⟩ := id hQ
      refine Set.ext fun α => ⟨fun ⟨hα, h⟩ => ⟨-α, ⟨?_, ?_⟩, neg_neg α⟩, ?_⟩
      · exact hR.neg_mem_positiveRoots hG ht (l := -μ.toAddMonoidHom) (by rwa [neg_neg]) hμ' hα
          (neg_ne_zero.2 h)
      · simpa using h
      · rintro ⟨α, ⟨hα, h⟩, rfl⟩
        exact ⟨hR'.neg_mem_positiveRoots hG ht.symm hμ' hμ hα h, by simpa using h⟩
    have hρ : Q.twoRho = (leviPinning hG P hμ).twoRho -
        ∑ᶠ α ∈ P.positiveRoots \ {α | μ α = 0}, α := by
      rw [BorelTorus.twoRho, BorelTorus.twoRho, hpos, ← finsum_mem_inter_add_sdiff {α | μ α = 0}
        Q.finite_positiveRoots, hneg, finsum_mem_image neg_injective.injOn,
        finsum_mem_neg_distrib _ P.finite_positiveRoots.sdiff, ← sub_eq_add_neg]
      rfl
    rw [hρ, sub_sub_cancel_left, map_neg, hlm, hm']
    rfl

end MainEquivalence
