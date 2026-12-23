import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep

/-!
# The fundamental weight of a maximal Levi subgroup

A cocharacter that vanishes at all simple roots but one, at which it is negative, defines a maximal
Levi subgroup.  The fundamental weight at this simple root is a negative multiple of the sum of the
roots at which the cocharacter is positive.

## Main results

* `RootPairing.Base.exists_smul_eq_neg_sum_root`
* `HopfAlgebra.CellDatum.FundamentalRep.exists_mul_apply_weight_eq`: the values of the fundamental
  weight as values of a cocharacter of the dual group.
-/

noncomputable section

universe u

open HopfAlgebra RootPairing

/-- **A fundamental weight** is a negative multiple of the sum of the roots at which a cocharacter
is positive, if this cocharacter is negative at the simple root and vanishes at the others. -/
theorem RootPairing.Base.exists_smul_eq_neg_sum_root {ι X Y : Type*} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] [Fintype ι] {R : RootDatum ι X Y}
    (b : R.Base) {μ : X →+ ℤ} {i : ι} (h₀ : μ (R.root i) < 0)
    (h : ∀ j ∈ b.support, j ≠ i → μ (R.root j) = 0) {x : X}
    (hx : ∃ N : ℕ, 0 < N ∧ N • x ∈ AddSubgroup.closure (Set.range R.root))
    (hx₀ : 0 < R.coroot' i x) (hx' : ∀ j ∈ b.support, j ≠ i → R.coroot' j x = 0) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ p • x = -(q • ∑ j with 0 < μ (R.root j), R.root j) := by
  set v := ∑ j with 0 < μ (R.root j), R.root j
  have h₁ : R.root (R.reflectionPerm i i) = -R.root i :=
    (R.root_reflectionPerm _ _).trans (R.reflection_apply_self _)
  have h₂ := MainEquivalence.coroot_sum_root R μ (j := R.reflectionPerm i i)
    (by rw [h₁, map_neg]; omega)
  obtain ⟨N, hN, hNx⟩ := hx
  have h₃ : R.coroot' (R.reflectionPerm i i) v = -R.coroot' i v := by
    rw [coroot', R.coroot_reflectionPerm, R.coreflection_apply_self, map_neg]
    rfl
  rw [h₃, h₁, map_neg] at h₂
  refine ⟨-R.coroot' i v, R.coroot' i x, by omega, hx₀, ?_⟩
  have hv' : v ∈ R.rootSpan ℤ := sum_mem fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  have hx₁ : N • x ∈ R.rootSpan ℤ := by
    refine (AddSubgroup.closure_le (R.rootSpan ℤ).toAddSubgroup).2 ?_ hNx
    exact Submodule.subset_span
  have key : N • (R.coroot' i v • x - R.coroot' i x • v) = 0 := by
    refine b.eq_zero_of_forall_coroot'_eq_zero ?_ fun j hj ↦ ?_
    · rw [smul_sub, smul_comm N]
      exact sub_mem (Submodule.smul_mem _ _ hx₁)
        ((R.rootSpan ℤ).nsmul_mem (Submodule.smul_mem _ _ hv') N)
    · obtain rfl | hj' := eq_or_ne j i
      · simp [mul_comm]
      · have h₅ : R.coroot' j v = 0 :=
          (MainEquivalence.coroot_sum_root R μ (h j hj hj').ge).2.2 (h j hj hj')
        rw [map_nsmul, map_sub, map_zsmul, map_zsmul, hx' j hj hj', h₅, smul_zero, smul_zero,
          sub_zero, smul_zero]
  rw [← natCast_zsmul] at key
  rw [neg_smul, neg_inj]
  exact sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_left (by exact_mod_cast hN.ne'))

/-- **The fundamental weight of a maximal Levi subgroup**, as a character of the coweights: up to
factors, this is the negative of the cocharacter of the dual group for this Levi subgroup. -/
theorem HopfAlgebra.CellDatum.FundamentalRep.exists_mul_apply_weight_eq {k H Hd Λ Y : Type u}
    {ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [AddCommGroup Y] [Finite ι] (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom) {l : Module.Dual ℤ Λ →+ ℤ}
    (hl : Pd.IsDominant l) (hlr : Pd.toBorelTorus.radicalCoroots l = l)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition P.torus D.P) {b : D.P.Base}
    {i : ι} {n : ℕ} (V : D.FundamentalRep b i n) (h₀ : μ (D.P.root i) < 0)
    (h : ∀ j ∈ b.support, j ≠ i → μ (D.P.root j) = 0) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ ∀ ν : Module.Dual ℤ Λ, p * ν (V.weight 0) = -(q * l ν) := by
  have := Fintype.ofFinite ι
  have := hG.1
  obtain ⟨m, hm, hm₁, hm₂⟩ := MainEquivalence.exists_eval_eq_of_isDual hG hGd hdual hl
  have key {α} (hα : α ∈ P.positiveRoots) : 0 < m α ↔ 0 < μ α := by
    have h₁ := hm α hα
    have h₂ : 0 ≤ μ α := hμ α hα
    have h₃ : m α = 0 ↔ μ α = 0 := by
      obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
      obtain ⟨_, hpos⟩ := hR.isReduced_and_positiveRoots_eq hG
      obtain ⟨-, hposd⟩ := hRd.isReduced_and_positiveRoots_eq hGd
      obtain ⟨j, hj, rfl⟩ := hpos ▸ hα
      have e : (R.toLinearMap.flip (R.coroot j)).toAddMonoidHom = (R.coroot j).toAddMonoidHom := by
        ext x
        exact hev x _
      refine (hm₂ _ hα (R.coroot j) (e ▸ hR.isCoroot j)).trans ((hlμ (R.flip.root j)
        (hposd ▸ Set.mem_image_of_mem _ (b.flip_isPos hj)) _ (hRd.isCoroot j)).trans ?_)
      exact Eq.congr_left (hev _ μ)
    omega
  obtain ⟨b', -, hR⟩ := R.exists_hasBasedRootDatum (P := P.toBorelTorus)
  obtain ⟨-, hpos⟩ := hR.isReduced_and_positiveRoots_eq hG
  have e : P.positiveRoots ∩ {α | 0 < m α} = D.P.root '' {i | 0 < μ (D.P.root i)} := by
    ext α
    constructor
    · rintro ⟨hα, h⟩
      obtain ⟨j, -, rfl⟩ := hpos ▸ hα
      exact ⟨j, (key hα).1 h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      have hj : D.P.root j ∈ P.positiveRoots :=
        hpos ▸ Set.mem_image_of_mem _ (MainEquivalence.isPos_of_apply_pos hpos hμ h)
      exact ⟨hj, (key hj).2 h⟩
  rw [hlr, e, finsum_mem_image D.P.root.injective.injOn, ← Finset.coe_filter_univ,
    finsum_mem_coe_finset] at hm₁
  obtain ⟨p, q, hp, hq, hpq⟩ := b.exists_smul_eq_neg_sum_root (μ := μ.toAddMonoidHom) h₀ h
    V.exists_nsmul_mem V.coroot'_pos V.coroot'_eq_zero
  refine ⟨p, q, hp, hq, fun ν ↦ ?_⟩
  have h₁ : l ν = ν (∑ i with 0 < μ (D.P.root i), D.P.root i) := DFunLike.congr_fun hm₁ ν
  have h₂ := congrArg ν hpq
  rw [map_zsmul, map_neg, map_zsmul] at h₂
  rw [h₁]
  exact h₂

end
