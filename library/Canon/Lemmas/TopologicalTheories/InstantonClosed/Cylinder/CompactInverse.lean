/-
End operators of the constant ends of an operator given by its compact inverse.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndOperator
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow

/-!
# Ends given by a compact inverse

A self-adjoint operator `L₀` with compact resolvent and without kernel is handled through its
inverse `D`, a compact injective self-adjoint operator of `H`: its domain is the range of `D`.
The equation `v' - (L₀ + K) v = f` is then the equation of `Cylinder.IsWeak` for the test vectors
`i = D`, the operator `A = -1` and the term `-K` of order zero.  Where `L₀ + K`, that is `1 + K D`,
has no kernel it has a compact self-adjoint inverse with an eigenbasis, so an end operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_eigenBasis_inverse`: the eigenbasis.
* `FarTopology.InstantonClosed.Cylinder.compactResolvent_add_comp`: `1 + K D` on the range of `D`.
* `FarTopology.InstantonClosed.Cylinder.exists_isEndOperator_inverse`: the end operator.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compact injective self-adjoint operator is diagonal in a Hilbert basis, with the inverses of
numbers that leave every bounded set. -/
theorem exists_eigenBasis_inverse {D : H →L[ℝ] H} (hD : IsCompactOperator D)
    (hs : (D : End ℝ H).IsSymmetric) (hinj : Function.Injective D) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ), (∀ k, lam k ≠ 0) ∧
      (∀ k, D (b k) = (lam k)⁻¹ • b k) ∧ ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  set ι := Σ μ : ℝ, Fin (finrank ℝ (End.eigenspace (D : End ℝ H) μ))
  have hzero : End.eigenspace (D : End ℝ H) 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
    rw [End.mem_eigenspace_iff, zero_smul] at hv
    exact hinj (hv.trans (map_zero D).symm)
  have hfd : ∀ μ, FiniteDimensional ℝ (End.eigenspace (D : End ℝ H) μ) := fun μ => by
    rcases eq_or_ne μ 0 with rfl | h
    · rw [hzero]; infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hD μ h
  set ψ : ι → H := fun k => ((stdOrthonormalBasis ℝ (End.eigenspace (D : End ℝ H) k.1)) k.2 :
    End.eigenspace (D : End ℝ H) k.1) with hψ
  have hon : Orthonormal ℝ ψ :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      fun μ => (stdOrthonormalBasis ℝ (End.eigenspace (D : End ℝ H) μ)).orthonormal
  have heig : ∀ k, D (ψ k) = k.1 • ψ k := fun k =>
    End.mem_eigenspace_iff.1 ((stdOrthonormalBasis ℝ (End.eigenspace (D : End ℝ H) k.1)) k.2).2
  have hbot : (Submodule.span ℝ (range ψ))ᗮ = ⊥ := by
    refine le_bot_iff.1 ((Submodule.orthogonal_le (iSup_le fun μ v hv => ?_)).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hD hs))
    rw [show v = ((⟨v, hv⟩ : End.eigenspace (D : End ℝ H) μ) : H) from rfl,
      ← (stdOrthonormalBasis ℝ (End.eigenspace (D : End ℝ H) μ)).sum_repr ⟨v, hv⟩,
      Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Submodule.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩)
  have hne : ∀ k : ι, k.1 ≠ 0 := fun k h => by
    have := k.2.pos
    rw [h, hzero, finrank_bot] at this
    exact lt_irrefl 0 this
  have hfin : ∀ ε : ℝ, 0 < ε → {k : ι | ε ≤ |k.1|}.Finite := fun ε hε => by
    by_contra hinf
    let f := Set.Infinite.natEmbedding _ hinf
    obtain ⟨S, hS, hS'⟩ := hD.image_closedBall_subset_compact 1
    obtain ⟨w, -, φ, hφ, hw⟩ := hS.tendsto_subseq (x := fun n => D (ψ (f n))) fun n =>
      hS' ⟨ψ (f n), mem_closedBall_zero_iff.2 (hon.1 _).le, rfl⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hw.cauchySeq ε hε
    have h1 := hN (N + 1) N.le_succ
    have hk : ((f (φ (N + 1))).1 : ι) ≠ (f (φ N)).1 :=
      fun h => N.succ_ne_self (hφ.injective (f.injective (Subtype.ext h)))
    rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, heig, heig] at h1
    set k := ((f (φ (N + 1))).1 : ι)
    set l := ((f (φ N)).1 : ι)
    have h2 : |k.1| ≤ ‖k.1 • ψ k - l.1 • ψ l‖ := by
      have := abs_real_inner_le_norm (ψ k) (k.1 • ψ k - l.1 • ψ l)
      rwa [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hon.2 hk, mul_zero,
        sub_zero, real_inner_self_eq_norm_sq, hon.1, one_pow, mul_one, one_mul] at this
    linarith [(f (φ (N + 1))).2.out]
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun k => (k.1)⁻¹,
    fun k => inv_ne_zero (hne k), fun k => ?_, fun N => ?_⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot, inv_inv]
    exact heig k
  refine ⟨(hfin (1 / (|N| + 1)) (by positivity)).toFinset, fun k hk => ?_⟩
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_le, one_div,
    lt_inv_comm₀ (abs_pos.2 (hne k)) (by positivity), ← abs_inv] at hk
  linarith [le_abs_self N]

omit [CompleteSpace H] in
/-- The operator with inverse `D` on the range of `D`. -/
theorem compactResolvent_inverse {D : H →L[ℝ] H} (hD : IsCompactOperator D)
    (hs : (D : End ℝ H).IsSymmetric) (hinj : Function.Injective D) :
    SpectralFlow.CompactResolvent D (ContinuousLinearMap.id ℝ H) where
  isCompactOperator := hD
  injective := hinj
  symm a b := (hs a b).symm
  exists_bijective := ⟨0, by simpa using Function.bijective_id⟩

/-- Its sums with symmetric terms of order zero. -/
theorem compactResolvent_add_comp {D : H →L[ℝ] H} (hD : IsCompactOperator D)
    (hs : (D : End ℝ H).IsSymmetric) (hinj : Function.Injective D) {K : H →L[ℝ] H}
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) :
    SpectralFlow.CompactResolvent D (ContinuousLinearMap.id ℝ H + K ∘L D) :=
  (compactResolvent_inverse hD hs hinj).add (hD.clm_comp K) fun a b => hK (D a) (D b)

/-- **The end operator.** If `1 + K D` is injective, the equation `v' - (L₀ + K) v = f` has an
end operator. -/
theorem exists_isEndOperator_inverse {D : H →L[ℝ] H} (hD : IsCompactOperator D)
    (hs : (D : End ℝ H).IsSymmetric) (hinj : Function.Injective D) {K : H →L[ℝ] H}
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (h0 : Function.Injective (ContinuousLinearMap.id ℝ H + K ∘L D)) :
    ∃ G, IsEndOperator (D : H →ₗ[ℝ] H) (-LinearMap.id) (-K) G := by
  set T := ContinuousLinearMap.id ℝ H + K ∘L D
  have hcr := compactResolvent_add_comp hD hs hinj hK
  have hbij : Function.Bijective (T - (0 : ℝ) • D) :=
    hcr.bijective_of_injective (by rwa [zero_smul, sub_zero])
  set R := SpectralFlow.CompactResolvent.resolventMap D T 0
  have hRT : ∀ a, R (T a) = D a := fun a => by
    simpa using SpectralFlow.CompactResolvent.resolventMap_apply_sub (j := D) hbij a
  have hRinj : Function.Injective R := fun v w hvw => by
    obtain ⟨a, rfl⟩ := hbij.2 v
    obtain ⟨c, rfl⟩ := hbij.2 w
    simp only [zero_smul, sub_zero] at hvw ⊢
    rw [hRT, hRT] at hvw
    rw [hinj hvw]
  obtain ⟨ι, b, lam, hlam, hb, hfin⟩ :=
    exists_eigenBasis_inverse (hcr.isCompactOperator_resolventMap 0)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hcr.isSelfAdjoint_resolventMap hbij))
      hRinj
  choose e he using fun k => hbij.2 (lam k • b k)
  simp only [zero_smul, sub_zero] at he
  have hDe : ∀ k, D (e k) = b k := fun k => by
    rw [← hRT, he, map_smul, hb, smul_smul, mul_inv_cancel₀ (hlam k), one_smul]
  obtain ⟨G, hG⟩ := exists_isEndOperator_diagonal (i := (D : H →ₗ[ℝ] H))
    (A := -LinearMap.id + (-K).toLinearMap ∘ₗ (D : H →ₗ[ℝ] H)) (lam := fun k => -lam k) (e := e)
    (b := b) hDe
    (fun k => by
      rw [neg_smul, ← he k]
      simp [T]
      abel)
    (fun φ ψ => by
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.id_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, neg_apply, inner_add_left,
        inner_add_right, inner_neg_left, inner_neg_right, hK]
      rw [← show ⟪D φ, ψ⟫ = ⟪φ, D ψ⟫ from hs φ ψ])
    (fun k => neg_ne_zero.2 (hlam k))
    (fun N => (hfin N).imp fun F hF k hk => by rw [abs_neg]; exact hF k hk)
  exact ⟨G, IsEndOperator.absorb (B₁ := -K) (fun x y => by simp [hK]) (by rwa [sub_self])⟩

end FarTopology.InstantonClosed.Cylinder
