import Canon.Lemmas.LanglandsSatake.Fibre.FlagDegree
import Canon.Lemmas.MainEquivalence.Groups.Lifts

/-!
# The form of the weights and the dominance order of a Levi subgroup

The weights of a faithful representation give an invariant form on the cocharacters. Paired with a
dominant cocharacter `l` it is non-negative on the positive coroots, and zero on those of the
centraliser of `l` alone. So it decides whether a cocharacter that is smaller for the group is
smaller for the centraliser.

## Main results

* `MainEquivalence.two_mul_sum_mul_eq`: the form at a coroot.
* `MainEquivalence.isCoroot_of_comp_eq`: coroots of subgroups with the same torus.
* `MainEquivalence.sum_mul_le_of_dominanceLE`: the form along the dominance order.
* `MainEquivalence.sum_mul_eq_of_dominanceLE`: the form along that of the centraliser.
* `MainEquivalence.dominanceLE_of_sum_mul_le`: the criterion.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsStatement LanglandsSatake

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ}

section Form

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c) (F : FDComod.WeightFrame T.torus c)

include hH hc

/-- The form of the weights at a coroot is a multiple of the root. -/
theorem two_mul_sum_mul_eq {α : Λ} {κ : Λ →+ ℤ} (h : T.IsCoroot α κ) (δ : Λ →+ ℤ) :
    2 * ∑ a, δ (F.weight a) * κ (F.weight a) =
      δ α * ∑ a, κ (F.weight a) * κ (F.weight a) := by
  have := hH.1
  obtain ⟨ι, _, D, b, -, htor, -, -, -, hev, -, -, -, hR, -⟩ := T.exists_cellDatum hH
  obtain ⟨i, rfl⟩ := hR.range_root.superset h.1
  rw [h.unique T (BorelTorus.isCoroot_coroot hev hR i)]
  simpa only [mul_comm (δ _) (D.P.coroot i _)] using
    two_mul_sum_coroot_mul_weight hev htor hc F i δ

/-- A dominant cocharacter is larger on larger cocharacters, in the form of the weights. -/
theorem sum_mul_le_of_dominanceLE {l κ μ : Λ →+ ℤ} (hl : T.IsDominant l) (h : T.DominanceLE κ μ) :
    ∑ a, l (F.weight a) * κ (F.weight a) ≤ ∑ a, l (F.weight a) * μ (F.weight a) := by
  suffices h0 : 0 ≤ ∑ a, l (F.weight a) * (μ - κ) (F.weight a) by
    simp only [AddMonoidHom.sub_apply, mul_sub, Finset.sum_sub_distrib] at h0
    omega
  refine AddSubmonoid.closure_induction
    (motive := fun x _ => 0 ≤ ∑ a, l (F.weight a) * x (F.weight a)) ?_ ?_ ?_ h
  · rintro x ⟨α, hα, hx⟩
    have h1 := two_mul_sum_mul_eq hH hc F hx l
    have h2 := mul_nonneg (hl α hα) (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
      mul_self_nonneg (x (F.weight a)))
    omega
  · simp
  · intro x y _ _ hx hy
    simp only [AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib]
    omega

/-- The form of the weights with a cocharacter that is zero on all roots. -/
theorem sum_mul_eq_of_dominanceLE {l κ μ : Λ →+ ℤ} (hl : ∀ α ∈ T.positiveRoots, l α = 0)
    (h : T.DominanceLE κ μ) :
    ∑ a, l (F.weight a) * κ (F.weight a) = ∑ a, l (F.weight a) * μ (F.weight a) := by
  have h1 := sum_mul_le_of_dominanceLE hH hc F (l := l) (fun α hα => (hl α hα).ge) h
  have h2 := sum_mul_le_of_dominanceLE hH hc F (l := -l) (fun α hα => by simp [hl α hα]) h
  simp only [AddMonoidHom.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2
  omega

end Form

variable {L : Type u} [CommRing L] [HopfAlgebra k L] {T' : BorelTorus k L Λ} {φ : H →ₐc[k] L}
  (hT : T'.torus.comp φ = T.torus)

include hT

/-- Coroots of a subgroup with the same torus are coroots of the group. -/
theorem isCoroot_of_comp_eq [Algebra.FiniteType k H] [Algebra.FiniteType k L] {α : Λ}
    (hα : α ∈ T.roots) {κ : Λ →+ ℤ} (h : T'.IsCoroot α κ) : T.IsCoroot α κ := by
  have hmap (m : Λ →+ k) :
      PointDerivation.map φ (torusLie T'.torus m) = torusLie T.torus m := by
    rw [map_torusLie_eq, hT]
  have hmem {β : Λ} {ξ : PointDerivation k L} (hξ : ξ ∈ T'.weightSpace β) :
      PointDerivation.map φ ξ ∈ T.weightSpace β :=
    T.mem_weightSpace_iff_forall_lie.2 fun m =>
      (congrArg (⁅·, PointDerivation.map φ ξ⁆) (hmap m)).symm.trans <|
        (LieHom.map_lie _ _ _).symm.trans <|
          (congrArg _ (T'.mem_weightSpace_iff_forall_lie.1 hξ m)).trans (map_smul _ _ _)
  refine ⟨hα, h.2.1, ?_⟩
  have key : T.cocharacterDerivation κ = PointDerivation.map φ (T'.cocharacterDerivation κ) := by
    rw [T.cocharacterDerivation_eq_torusLie, T'.cocharacterDerivation_eq_torusLie,
      torusLieHom_apply, torusLieHom_apply, hmap]
  rw [key]
  refine Submodule.span_induction (p := fun ξ _ => PointDerivation.map φ ξ ∈ Submodule.span k
    (Set.image2 (fun x y : PointDerivation k H => ⁅x, y⁆) (T.weightSpace α)
      (T.weightSpace (-α)))) ?_ ?_ ?_ ?_ h.2.2
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [LieHom.map_lie]
    exact Submodule.subset_span ⟨_, hmem hx, _, hmem hy, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum L)]

/-- **The dominance order of a centraliser**, by the form of the weights. -/
theorem dominanceLE_of_sum_mul_le (hH : IsReductive k H) (hL : IsReductive k L) {l : Λ →+ ℤ}
    (hl : T.IsDominant l) (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
    {ρ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame T.torus (ρ.coeff j)) {κ μ : Λ →+ ℤ}
    (h : T.DominanceLE κ μ) (hle : ∀ j, ∑ a, l ((F j).weight a) * μ ((F j).weight a) ≤
      ∑ a, l ((F j).weight a) * κ ((F j).weight a)) : T'.DominanceLE κ μ := by
  have := hH.1
  have := hL.1
  suffices key : (∀ j, 0 ≤ ∑ a, l ((F j).weight a) * (μ - κ) ((F j).weight a)) ∧
      ((∀ j, ∑ a, l ((F j).weight a) * (μ - κ) ((F j).weight a) ≤ 0) →
        μ - κ ∈ AddSubmonoid.closure T'.positiveCoroots) by
    refine key.2 fun j => ?_
    simp only [AddMonoidHom.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have := hle j
    omega
  refine AddSubmonoid.closure_induction (motive := fun x _ =>
    (∀ j, 0 ≤ ∑ a, l ((F j).weight a) * x ((F j).weight a)) ∧
      ((∀ j, ∑ a, l ((F j).weight a) * x ((F j).weight a) ≤ 0) →
        x ∈ AddSubmonoid.closure T'.positiveCoroots)) ?_ ?_ ?_ h
  · rintro x ⟨α, hα, hx⟩
    have h1 j := two_mul_sum_mul_eq hH (ρ.isComatrix j) (F j) hx l
    have h2 j : 0 ≤ ∑ a, x ((F j).weight a) * x ((F j).weight a) :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    refine ⟨fun j => by have := h1 j; have := mul_nonneg (hl α hα) (h2 j); omega, fun h0 => ?_⟩
    have hlα : l α = 0 := by
      by_contra hne
      refine two_ne_zero (hx.2.1.symm.trans (DFunLike.congr_fun
        (eq_zero_of_forall_weight hH F fun j a => ?_) α))
      have h3 : ∑ a, x ((F j).weight a) * x ((F j).weight a) = 0 := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) (h2 j)
        have := mul_pos (lt_of_le_of_ne (hl α hα) (Ne.symm hne)) hlt
        have := h1 j
        have := h0 j
        omega
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1
        h3 a (Finset.mem_univ a))
    have hα' : α ∈ T'.positiveRoots := hpos.superset ⟨hα, hlα⟩
    obtain ⟨ι, _, D, b, -, -, -, -, -, hev, -, -, -, hR, -⟩ := T'.exists_cellDatum hL
    obtain ⟨i, rfl⟩ := hR.range_root.superset (T'.positiveRoots_subset hα')
    have hi := BorelTorus.isCoroot_coroot hev hR i
    refine AddSubmonoid.subset_closure ⟨_, hα', ?_⟩
    rwa [hx.unique T (isCoroot_of_comp_eq hT (T.positiveRoots_subset hα) hi)]
  · exact ⟨fun j => by simp, fun _ => zero_mem _⟩
  · intro x y _ _ hx hy
    simp only [AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib]
    refine ⟨fun j => add_nonneg (hx.1 j) (hy.1 j), fun h0 => add_mem (hx.2 fun j => ?_)
      (hy.2 fun j => ?_)⟩
    · have := h0 j; have := hy.1 j; omega
    · have := h0 j; have := hx.1 j; omega

end MainEquivalence
