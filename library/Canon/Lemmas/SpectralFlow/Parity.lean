/-
Parity of spectral flows of families that commute with a complex structure on a summand.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Parity of spectral flows

Let `R` be an endomorphism of a real vector space with `R ^ 4 = 1`, so that `R ^ 2` is an
involution and `R` is a complex structure on the part where `R ^ 2 = -1`.  If `R` maps the
eigenspaces of every operator of a family into themselves, and the eigenvectors fixed by `R ^ 2`
are the same for all operators of the family, then every spectral flow of the family is even:
the eigenvalues counted on the part where `R ^ 2 = -1` come in pairs, and on the fixed part
nothing moves.  This is the argument for direct sums of a path of complex linear operators and a
constant path.
-/

open Module

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A finite-dimensional real vector space with an endomorphism of square `-1` has even
dimension: the square of the determinant is `(-1) ^ dim`. -/
theorem even_finrank_of_apply_apply_eq_neg {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (J : W →ₗ[ℝ] W) (hJ : ∀ x, J (J x) = -x) : Even (finrank ℝ W) := by
  have h1 : LinearMap.det (J ∘ₗ J) = LinearMap.det J * LinearMap.det J := LinearMap.det_comp J J
  have h2 : J ∘ₗ J = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x => by simp [hJ]
  rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h1
  nlinarith [mul_self_nonneg (LinearMap.det J)]

/-- Let `R` be an endomorphism with `R ^ 4 = 1` and `W` a finite-dimensional subspace which `R`
maps into itself.  The dimension of `W` and the dimension of the part of `W` fixed by `R ^ 2`
have the same parity: `W` is the direct sum of that part and of the part where `R ^ 2 = -1`, on
which `R` is a complex structure. -/
theorem even_finrank_add_finrank_inf_fixed (R : V →ₗ[ℝ] V) (hR : ∀ v, R (R (R (R v))) = v)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] (hW : W.map R ≤ W) :
    Even (finrank ℝ W + finrank ℝ ↥(W ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id))) := by
  have hRW : ∀ x ∈ W, R x ∈ W := fun x hx => hW (Submodule.mem_map_of_mem hx)
  set s : Submodule ℝ V := W ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) with hs
  set t : Submodule ℝ V := W ⊓ LinearMap.ker (R ∘ₗ R + LinearMap.id) with ht
  have hmem_s : ∀ x, x ∈ s ↔ x ∈ W ∧ R (R x) = x := fun x => by
    rw [hs, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, sub_eq_zero]
  have hmem_t : ∀ x, x ∈ t ↔ x ∈ W ∧ R (R x) = -x := fun x => by
    rw [ht, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have : FiniteDimensional ℝ s := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℝ t := Submodule.finiteDimensional_of_le inf_le_left
  have hinf : s ⊓ t = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h1 := ((hmem_s x).mp (Submodule.mem_inf.mp hx).1).2
    have h2 := ((hmem_t x).mp (Submodule.mem_inf.mp hx).2).2
    have h3 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1.symm.trans h2]
      exact neg_add_cancel x
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have hsup : s ⊔ t = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
    have hx2 : R (R x) ∈ W := hRW _ (hRW x hx)
    have e : x = (1 / 2 : ℝ) • (x + R (R x)) + (1 / 2 : ℝ) • (x - R (R x)) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
      norm_num
    rw [e]
    refine Submodule.add_mem_sup ((hmem_s _).mpr ⟨W.smul_mem _ (W.add_mem hx hx2), ?_⟩)
      ((hmem_t _).mpr ⟨W.smul_mem _ (W.sub_mem hx hx2), ?_⟩)
    · rw [map_smul, map_smul, map_add, map_add, hR, add_comm]
    · rw [map_smul, map_smul, map_sub, map_sub, hR, ← smul_neg, neg_sub]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq s t
  rw [hinf, hsup, finrank_bot, add_zero] at hdim
  have ht_inv : ∀ x ∈ t, R x ∈ t := fun x hx => by
    obtain ⟨h1, h2⟩ := (hmem_t x).mp hx
    exact (hmem_t _).mpr ⟨hRW x h1, by rw [h2, map_neg]⟩
  have heven : Even (finrank ℝ t) := by
    refine even_finrank_of_apply_apply_eq_neg (R.restrict ht_inv) fun x => Subtype.ext ?_
    rw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, Submodule.coe_neg]
    exact ((hmem_t _).mp x.2).2
  rw [hdim, add_right_comm]
  exact (Even.add_self _).add heven

/-- **Parity of partition counts of a family with a complex structure on a summand.**  Let `R`
be an endomorphism with `R ^ 4 = 1` which maps every eigenspace of every operator `D t` into
itself, and suppose that the eigenvectors fixed by `R ^ 2` are the same for all `t`.  Then every
integer counted by a partition with gap levels is even. -/
theorem IsPartitionCount.even_of_map_le {D : ℝ → (V →ₗ.[ℝ] V)} (R : V →ₗ[ℝ] V)
    (hR : ∀ v, R (R (R (R v))) = v)
    (hD : ∀ t μ, (eigenspace (D t) μ).map R ≤ eigenspace (D t) μ)
    (hfix : ∀ t t' μ,
      eigenspace (D t) μ ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) ≤ eigenspace (D t') μ)
    {α β : ℝ} {n : ℤ} (h : IsPartitionCount D α β n) : Even n := by
  -- the spectral subspaces are mapped into themselves
  have hS : ∀ t (s : Set ℝ), (spectralSubspace (D t) s).map R ≤ spectralSubspace (D t) s := by
    intro t s
    unfold spectralSubspace
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun μ _ => hD t μ
  -- the fixed parts of the spectral subspaces do not depend on `t`
  have hF : ∀ t t' (s : Set ℝ),
      spectralSubspace (D t) s ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) ≤
        spectralSubspace (D t') s := by
    intro t t' s x hx
    set P : V →ₗ[ℝ] V := (1 / 2 : ℝ) • (LinearMap.id + R ∘ₗ R) with hP
    have hPx : P x = x := by
      have h1 : R (R x) = x := by
        have := (Submodule.mem_inf.mp hx).2
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          sub_eq_zero] at this
      rw [hP, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, h1, ← two_smul ℝ x, smul_smul]
      norm_num
    have hmap : (spectralSubspace (D t) s).map P ≤ spectralSubspace (D t') s := by
      unfold spectralSubspace
      simp only [Submodule.map_iSup]
      refine iSup₂_mono fun μ _ => ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy2 : R (R y) ∈ eigenspace (D t) μ :=
        hD t μ (Submodule.mem_map_of_mem (hD t μ (Submodule.mem_map_of_mem hy)))
      refine hfix t t' μ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
      · rw [hP, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.comp_apply]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ hy hy2)
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          hP, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_smul, map_smul, map_add, map_add, hR, add_comm, sub_self]
    rw [← hPx]
    exact hmap (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hx).1)
  have hFeq : ∀ t t' (s : Set ℝ),
      spectralSubspace (D t) s ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) =
        spectralSubspace (D t') s ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) := fun t t' s =>
    le_antisymm (le_inf (hF t t' s) inf_le_right) (le_inf (hF t' t s) inf_le_right)
  obtain ⟨k, t, a, -, -, hstep, rfl⟩ := h
  refine Finset.even_sum _ fun i hi => ?_
  obtain ⟨hle, hgap⟩ := hstep i (Finset.mem_range.mp hi)
  have hfin : ∀ τ ∈ Set.Icc (t i) (t (i + 1)),
      FiniteDimensional ℝ (spectralSubspace (D τ) (Set.Icc 0 (a i))) := fun τ hτ =>
    have := (hgap.2 τ hτ).2.2.1
    Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (D τ) (Set.Icc_subset_Icc (neg_nonpos.mpr hgap.1.le) le_rfl))
  have := hfin (t i) (Set.left_mem_Icc.mpr hle)
  have := hfin (t (i + 1)) (Set.right_mem_Icc.mpr hle)
  have h1 := even_finrank_add_finrank_inf_fixed R hR
    (spectralSubspace (D (t i)) (Set.Icc 0 (a i))) (hS _ _)
  have h2 := even_finrank_add_finrank_inf_fixed R hR
    (spectralSubspace (D (t (i + 1))) (Set.Icc 0 (a i))) (hS _ _)
  rw [hFeq (t (i + 1)) (t i)] at h2
  unfold eigenCount
  have h3 : ((finrank ℝ (spectralSubspace (D (t (i + 1))) (Set.Icc 0 (a i))) : ℤ) -
      (finrank ℝ (spectralSubspace (D (t i)) (Set.Icc 0 (a i))) : ℤ)) =
      ((finrank ℝ (spectralSubspace (D (t (i + 1))) (Set.Icc 0 (a i))) +
        finrank ℝ ↥(spectralSubspace (D (t i)) (Set.Icc 0 (a i)) ⊓
          LinearMap.ker (R ∘ₗ R - LinearMap.id)) : ℕ) : ℤ) -
      ((finrank ℝ (spectralSubspace (D (t i)) (Set.Icc 0 (a i))) +
        finrank ℝ ↥(spectralSubspace (D (t i)) (Set.Icc 0 (a i)) ⊓
          LinearMap.ker (R ∘ₗ R - LinearMap.id)) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h3]
  exact ((Int.even_coe_nat _).mpr h2).sub ((Int.even_coe_nat _).mpr h1)

/-- **Parity of the spectral flow of a family with a complex structure on a summand.**  Let `R`
be an endomorphism with `R ^ 4 = 1` which maps every eigenspace of every operator `D t` into
itself, and suppose that the eigenvectors fixed by `R ^ 2` are the same for all `t`.  Then the
spectral flow of the family, if it has one, is even. -/
theorem IsSpectralFlow.even_of_map_le {D : ℝ → (V →ₗ.[ℝ] V)} (R : V →ₗ[ℝ] V)
    (hR : ∀ v, R (R (R (R v))) = v)
    (hD : ∀ t μ, (eigenspace (D t) μ).map R ≤ eigenspace (D t) μ)
    (hfix : ∀ t t' μ,
      eigenspace (D t) μ ⊓ LinearMap.ker (R ∘ₗ R - LinearMap.id) ≤ eigenspace (D t') μ)
    {α β : ℝ} {n : ℤ} (h : IsSpectralFlow D α β n) : Even n :=
  h.isPartitionCount.even_of_map_le R hR hD hfix

end SpectralFlow
