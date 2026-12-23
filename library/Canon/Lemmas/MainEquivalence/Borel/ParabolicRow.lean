import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.GeneralLinearTwoPattern
import Canon.Lemmas.MainEquivalence.Borel.ParabolicLine

/-!
# Rows of comatrices that parabolic subgroups keep

A row of a comatrix `c` is the orbit of a line under the group, and the subgroup that keeps the
line is cut out by the other entries of the row.  Every proper parabolic subgroup of a connected
reductive group keeps a line in one of finitely many closed orbits of this kind.

## Main definitions and results

* `HopfAlgebra.rowIdeal`: the subgroup that keeps the line of a row.
* `HopfAlgebra.IsReductive.exists_row_of_isParabolic`: lines that parabolic subgroups keep.
-/

noncomputable section

open Module MvPolynomial

universe u v

namespace HopfAlgebra

section

variable {k : Type*} {H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {c : Fin n → Fin n → H}

/-- The ideal of the subgroup that keeps the line of the row `o` of a comatrix. -/
def rowIdeal (c : Fin n → Fin n → H) (o : Fin n) : Ideal H :=
  Ideal.span (c o '' {o}ᶜ)

/-- The other entries of the row lie in the ideal. -/
theorem mem_rowIdeal {o j : Fin n} (h : j ≠ o) : c o j ∈ rowIdeal c o :=
  Ideal.subset_span ⟨j, h, rfl⟩

/-- The points that keep the line of a row are a closed subgroup. -/
theorem isHopfIdeal_rowIdeal (hc : FDComod.IsComatrix (k := k) c) (o : Fin n) :
    (rowIdeal c o).IsHopfIdeal k := by
  have hmul (j : Fin n) : c o o * antipode k (c o j) - (if o = j then 1 else 0) ∈ rowIdeal c o := by
    rw [← hc.sum_mul_antipode, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), sub_add_cancel_left]
    exact neg_mem (Ideal.sum_mem _ fun i hi ↦
      Ideal.mul_mem_right _ _ (mem_rowIdeal (Finset.ne_of_mem_erase hi)))
  refine HopfPoint.isHopfIdeal_span k _ ?_ ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    exact (hc.2 o j).trans (if_neg (Ne.symm hj))
  · rintro _ ⟨j, hj, rfl⟩
    rw [hc.1, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 {j : Fin n} (hj : j ≠ o) :
        Ideal.Quotient.mkₐ k (Ideal.span (c o '' {o}ᶜ)) (c o j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_rowIdeal hj)
    rw [Algebra.TensorProduct.map_tmul]
    by_cases hl : l = o
    · rw [hl, h0 hj, TensorProduct.tmul_zero]
    · rw [h0 hl, TensorProduct.zero_tmul]
  · rintro _ ⟨j, hj, rfl⟩
    have h1 := hmul j
    have h2 := hmul o
    rw [if_neg (Ne.symm hj), sub_zero] at h1
    rw [if_pos rfl] at h2
    rw [show antipode k (c o j) = antipode k (c o o) * (c o o * antipode k (c o j)) -
      antipode k (c o j) * (c o o * antipode k (c o o) - 1) by ring]
    exact sub_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A closed subgroup keeps the line of a vector exactly when it contains the coefficients of the
vector under the linear forms that kill it. -/
theorem isStableUnder_span_singleton_iff {J : Ideal H} {V : FDComod k H} {v : V} :
    FDComod.IsStableUnder J (Submodule.span k {v}) ↔
      ∀ η : V →ₗ[k] k, η v = 0 → FDComod.coeffMap V η v ∈ J := by
  refine ⟨fun h η hη ↦ FDComod.forall_act_mem_iff_coeffMap_mem.1 (FDComod.coact_mem_range_mkQ_iff.1
    (h v (Submodule.mem_span_singleton_self v))) η fun w hw ↦ ?_, fun h w hw ↦
      FDComod.coact_mem_range_mkQ_iff.2 (FDComod.forall_act_mem_iff_coeffMap_mem.2 fun η hη ↦ ?_)⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, hη, smul_zero]
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, Algebra.smul_def]
    exact J.mul_mem_left _ (h η (hη v (Submodule.mem_span_singleton_self v)))

/-- **Lines that parabolic subgroups keep.**  A connected reductive group has finitely many rows of
comatrices with closed orbits whose subgroups are parabolic and proper, such that every proper
parabolic subgroup keeps a line in one of the orbits. -/
theorem IsReductive.exists_row_of_isParabolic (hH : IsReductive k H) :
    ∃ (S : Type u) (_ : Finite S) (n : S → ℕ) (c : ∀ s, Fin (n s) → Fin (n s) → H)
      (o : ∀ s, Fin (n s)), (∀ s, FDComod.IsComatrix (k := k) (c s)) ∧
      (∀ s (u : Fin (n s) → k), u ≠ 0 → IsConeSpecialization k (c s (o s)) u →
        ∃ (t : k) (g : H →ₐ[k] k), u = fun j ↦ t * g (c s (o s) j)) ∧
      (∀ s, rowIdeal (c s) (o s) ≠ ⊥ ∧ ∃ J : Ideal H, Minimal (fun I : Ideal H ↦
        IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J ∧
          rowIdeal (c s) (o s) ≤ J) ∧
      ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H'), IsParabolic π →
        ¬ Function.Injective π → ∃ s, ∃ (g : H →ₐ[k] k) (χ : H'),
          ∀ j, ∑ i, g (c s (o s) i) • π (c s i j) = g (c s (o s) j) • χ := by
  have := hH.1
  obtain ⟨S, _, V, v, h₁, h₂, h₃, h₄⟩ := hH.exists_isStableUnder_of_isParabolic
  have hv0 (s) : v s ≠ 0 := fun h ↦ by
    obtain ⟨J, -, hJ⟩ := h₂ s
    have := hJ.1
    rw [h, Submodule.span_zero_singleton, finrank_bot] at this
    exact zero_ne_one this
  have hb (s) : ∃ (n : ℕ) (b : Basis (Fin n) k (V s)) (o : Fin n), b o = v s := by
    have h : LinearIndepOn k id {v s} := .singleton (hv0 s)
    let B := Basis.extend h
    have := Module.Finite.finite_basis B
    have := Fintype.ofFinite (h.extend (Set.subset_univ _))
    exact ⟨_, B.reindex (Fintype.equivFin _), Fintype.equivFin _ ⟨v s, h.subset_extend _ rfl⟩, by
      simp [B]⟩
  choose n b o hbo using hb
  let m (s) := FDComod.coeff (V s) (b s)
  have hm (s) (η : V s →ₗ[k] k) (j) :
      FDComod.coeffMap (V s) η (b s j) = ∑ i, η (b s i) • m s i j := by
    rw [FDComod.coeffMap_apply, FDComod.coact_basis (V s) (b s), map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rfl
  have hmo (s) (j) : FDComod.coeffMap (V s) ((b s).coord j) (v s) = m s j (o s) := by
    rw [← hbo, hm]
    simp [Finsupp.single_apply]
  have hS (a : H) : antipode k (antipode k a) = a := Hopf.antipode_antipode_of_comm a
  refine ⟨S, inferInstance, n, fun s i j ↦ antipode k (m s j i), o,
    fun s ↦ (FDComod.isComatrix_coeff (V s) (b s)).transpose_antipode, ?_, ?_, ?_⟩
  · intro s u hu huc
    obtain ⟨t, g, h⟩ := h₁ s (n s) (b s) ((b s).equivFun.symm u)
      (fun h ↦ hu ((b s).equivFun.symm.map_eq_zero_iff.1 h)) (by
        refine (isConeSpecialization_comp _ (antipodeAlgHom k H)).trans ?_
        have : ⇑((b s).repr ((b s).equivFun.symm u)) = u := (b s).equivFun.apply_symm_apply u
        rw [this]
        simp only [hmo]
        exact huc)
    refine ⟨t, pointInv g, funext fun j ↦ ?_⟩
    have hj := congrArg ((b s).coord j) h
    rw [map_smul, FDComod.apply_act, hmo, smul_eq_mul] at hj
    rw [pointInv, AlgHom.comp_apply, antipodeAlgHom_apply, hS]
    exact (congrFun ((b s).equivFun.apply_symm_apply u) j).symm.trans hj
  · intro s
    refine ⟨fun h ↦ h₃ s (isStableUnder_span_singleton_iff.2 fun η hη ↦ ?_), ?_⟩
    · rw [← hbo, hm, Ideal.mem_bot]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = o s
      · rw [hi, hbo, hη, zero_smul]
      · have h0 : antipode k (m s i (o s)) = 0 := (Ideal.mem_bot).1 (h.le (mem_rowIdeal hi))
        rw [← hS (m s i (o s)), h0, map_zero, smul_zero]
    · obtain ⟨J, hJ, hJv⟩ := h₂ s
      refine ⟨J, hJ, Ideal.span_le.2 ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      refine hJ.prop.1.1.antipode_mem ?_
      rw [← hmo]
      refine isStableUnder_span_singleton_iff.1 hJv.2 _ ?_
      rw [← hbo, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj]
  · intro H' _ _ π hπ hinj
    obtain ⟨s, g, h⟩ := h₄ H' π hπ hinj
    have h := isStableUnder_span_singleton_iff.1 h
    set w := FDComod.act g.toLinearMap (V s) (v s)
    have hw (j) : (b s).coord j w = g (m s j (o s)) := by
      rw [← hmo]
      exact FDComod.apply_act _ _ _ _
    have hM (j) : FDComod.coeffMap (V s) ((b s).coord j) w =
        ∑ i, g (m s i (o s)) • m s j i := by
      conv_lhs => rw [← (b s).sum_repr w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hm, ← hw]
      simp [Finsupp.single_apply]
    obtain ⟨l, hl⟩ : ∃ l, g (m s l (o s)) ≠ 0 := by
      by_contra! h0
      refine hv0 s ?_
      rw [← (V s).act_pointInv_act g (v s), show FDComod.act g.toLinearMap (V s) (v s) = 0 from
        (b s).ext_elem fun j ↦ (hw j).trans (by rw [h0, map_zero, Finsupp.zero_apply]), map_zero]
    refine ⟨s, pointInv g, antipode k ((g (m s l (o s)))⁻¹ • π (∑ i, g (m s i (o s)) • m s l i)),
      fun j ↦ ?_⟩
    have hg (i) : pointInv g (antipode k (m s i (o s))) = g (m s i (o s)) := congrArg g (hS _)
    have h1 := h (g (m s l (o s)) • (b s).coord j - g (m s j (o s)) • (b s).coord l) (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hw, hw, smul_eq_mul,
        smul_eq_mul, mul_comm, sub_self])
    have h2 : π (∑ i, g (m s i (o s)) • m s j i) =
        g (m s j (o s)) • (g (m s l (o s)))⁻¹ • π (∑ i, g (m s i (o s)) • m s l i) := by
      rw [FDComod.coeffMap_apply, LinearMap.rTensor_sub, LinearMap.rTensor_smul,
        LinearMap.rTensor_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        map_sub, map_smul, map_smul, ← FDComod.coeffMap_apply, ← FDComod.coeffMap_apply, hM, hM,
        RingHom.mem_ker, map_sub, map_smul, map_smul, sub_eq_zero] at h1
      exact (inv_smul_smul₀ hl _).symm.trans ((congrArg _ h1).trans (smul_comm _ _ _))
    simp only [hg]
    rw [← map_smul, ← h2, ← Hopf.bialgHom_antipode, map_sum, map_sum]
    simp only [map_smul]

end HopfAlgebra
