/-
The index of the equation on the cylinder is minus the spectral flow.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompressed

/-!
# The index is minus the spectral flow

For the equation `v' - (L₀ + K t) v = f` with `L₀` the inverse of the compact operator `D` and
`K t` tending to symmetric limits `Km`, `Kp` with `L₀ + Km`, `L₀ + Kp` without kernel, the index
of bounded solutions is minus the spectral flow from `L₀ + Km` to `L₀ + Kp`.  Both sides are
unchanged when the path is made a step and its ends are compressed to finitely many eigenvectors of
`D`; what is left is a differential equation in finite dimension.

## Main results

* `FarTopology.InstantonClosed.Cylinder.tendsto_norm_sub_compress_comp`: compression loses little.
* `FarTopology.InstantonClosed.Cylinder.index_eq_neg_segmentFlow`: the theorem.
-/

open Module Set Filter Topology AffineMap
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Operators near a bijective one are injective. -/
theorem exists_pos_forall_injective {T : H →L[ℝ] H} (hT : Function.Bijective T) :
    ∃ c > 0, ∀ T' : H →L[ℝ] H, ‖T' - T‖ < c → Function.Injective T' := by
  set e := SpectralFlow.CompactResolvent.equivOfBijective hT
  refine ⟨1 / (‖(e.symm : H →L[ℝ] H)‖ + 1), by positivity,
    fun T' h => (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  have h1 : ‖x‖ ≤ ‖(e.symm : H →L[ℝ] H)‖ * ‖T x‖ := by
    have := (e.symm : H →L[ℝ] H).le_opNorm (T x)
    rwa [show T x = e x from rfl, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at this
  have h2 : ‖T x‖ ≤ ‖T' - T‖ * ‖x‖ := by
    simpa [hx] using (T' - T).le_opNorm x
  rw [lt_div_iff₀ (by positivity)] at h
  by_contra hne
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hne
  nlinarith [norm_nonneg (e.symm : H →L[ℝ] H), mul_lt_mul_of_pos_right h hpos,
    mul_le_mul_of_nonneg_left h2 (norm_nonneg (e.symm : H →L[ℝ] H)),
    mul_nonneg (norm_nonneg (T' - T)) hpos.le]

omit [CompleteSpace H] in
/-- Compressing a term to more and more eigenvectors of `D` loses little after `D`. -/
theorem tendsto_norm_sub_compress_comp {ι : Type*} {D : H →L[ℝ] H}
    (hs : (D : End ℝ H).IsSymmetric)
    {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} (hb : ∀ k, D (b k) = (lam k)⁻¹ • b k)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (K : H →L[ℝ] H) :
    Tendsto (fun F : Finset ι => ‖(cut b F ∘L K ∘L cut b F - K) ∘L D‖) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (4 * (‖K‖ + 1)) with hη
  obtain ⟨F₀, hF₀⟩ := hfin (1 / η)
  have hη0 : 0 < η := by positivity
  have hk : ∀ k y, ⟪b k, D y⟫ = (lam k)⁻¹ * ⟪b k, y⟫ := fun k y => by
    rw [show ⟪b k, D y⟫ = ⟪D (b k), y⟫ from (hs (b k) y).symm, hb, real_inner_smul_left]
  have hcomm : ∀ F : Finset ι, ∀ x, cut b F (D x) = D (cut b F x) := fun F x => by
    simp only [cut_apply, hk, map_sum, map_smul, hb, smul_smul, mul_comm]
  have htail : ∀ F : Finset ι, F₀ ⊆ F → ∀ x, ‖D x - cut b F (D x)‖ ≤ η * ‖x‖ := fun F hF x => by
    rw [hcomm, ← map_sub]
    refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
    calc ∑ k ∈ G, ⟪b k, D (x - cut b F x)⟫ ^ 2
        ≤ ∑ k ∈ G, η ^ 2 * ⟪b k, x⟫ ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [hk, inner_sub_right, inner_cut, mul_pow]
          split_ifs with h
          · simp [mul_nonneg (sq_nonneg η) (sq_nonneg ⟪b k, x⟫)]
          · rw [sub_zero]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs, abs_inv]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have := hF₀ k fun h' => h (hF h')
            rw [one_div] at this
            rw [← inv_inv η]
            exact inv_anti₀ (inv_pos.2 hη0) this
      _ = η ^ 2 * ∑ k ∈ G, ⟪b k, x⟫ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (η * ‖x‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (sum_inner_sq_le G x) (sq_nonneg η)
  have hlow : Tendsto (fun F : Finset ι => ∑ k ∈ F₀, ‖cut b F (K (D (b k))) - K (D (b k))‖)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum F₀ fun k _ =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (b.hasSum_repr (K (D (b k)))))
    simp only [Finset.sum_const_zero] at h
    exact h.congr fun F => by simp [cut_apply, HilbertBasis.repr_apply_apply]
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.1 hlow (ε / 4) (by positivity)
  refine ⟨F₀ ∪ F₁, fun F hF => ?_⟩
  have hn : ∀ (G : Finset ι) x, ‖cut b G x‖ ≤ ‖x‖ := fun G x =>
    norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun G' => (Finset.sum_le_sum fun k _ => by
      rw [inner_cut]
      split_ifs
      · exact le_rfl
      · nlinarith [sq_nonneg ⟪b k, x⟫]).trans (sum_inner_sq_le G' x)
  have hbound : ∀ x, ‖((cut b F ∘L K ∘L cut b F - K) ∘L D) x‖ ≤
      (3 * ‖K‖ * η + ε / 4) * ‖x‖ := fun x => by
    have e : ((cut b F ∘L K ∘L cut b F - K) ∘L D) x =
        cut b F (K (cut b F (D x) - D x)) +
          (cut b F (K (D x - cut b F₀ (D x))) - K (D x - cut b F₀ (D x))) +
          (cut b F (K (cut b F₀ (D x))) - K (cut b F₀ (D x))) := by
      simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      abel
    have h1 : ‖K (cut b F (D x) - D x)‖ ≤ ‖K‖ * (η * ‖x‖) :=
      (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_rev _ _).trans_le (htail F (Finset.union_subset_left hF) x)) (norm_nonneg K))
    have h2 : ‖K (D x - cut b F₀ (D x))‖ ≤ ‖K‖ * (η * ‖x‖) :=
      (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (htail F₀ subset_rfl x) (norm_nonneg K))
    have h3 : ‖cut b F (K (cut b F₀ (D x))) - K (cut b F₀ (D x))‖ ≤ ε / 4 * ‖x‖ := by
      have hsum : cut b F (K (cut b F₀ (D x))) - K (cut b F₀ (D x)) =
          ∑ k ∈ F₀, ⟪b k, x⟫ • (cut b F (K (D (b k))) - K (D (b k))) := by
        rw [hcomm, cut_apply F₀]
        simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      rw [hsum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
        (Finset.mul_sum F₀ (fun k => ‖cut b F (K (D (b k))) - K (D (b k))‖) ‖x‖).symm |>.trans ?_)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (by
          simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) x) (norm_nonneg _)
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        have := hF₁ F (Finset.union_subset_right hF)
        rw [dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
        exact this.le
    rw [e]
    refine (norm_add₃_le).trans ?_
    have h4 := norm_sub_le (cut b F (K (D x - cut b F₀ (D x)))) (K (D x - cut b F₀ (D x)))
    linarith [hn F (K (cut b F (D x) - D x)), hn F (K (D x - cut b F₀ (D x)))]
  rw [dist_zero_right, norm_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound).trans_lt ?_
  have : ‖K‖ * η < ε / 4 := by
    rw [hη, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

variable {D : H →L[ℝ] H}

/-- Two terms are compressed, with a loss as small as asked, to one space that `D` keeps. -/
theorem exists_compressed_near (hD : IsCompactOperator D) (hs : (D : End ℝ H).IsSymmetric)
    (hinj : Function.Injective D) {Km Kp : H →L[ℝ] H} (hsm : Km ∈ symmetricTerms)
    (hsp : Kp ∈ symmetricTerms) {cm cp : ℝ} (hcm : 0 < cm) (hcp : 0 < cp) :
    ∃ (H₁ : Submodule ℝ H) (_ : FiniteDimensional ℝ H₁), (∀ x ∈ H₁, D x ∈ H₁) ∧
      ∃ Qm Qp : H₁ →L[ℝ] H₁, Qm ∈ symmetricTerms ∧ Qp ∈ symmetricTerms ∧
        ‖(compressed H₁ Qm - Km) ∘L D‖ < cm ∧ ‖(compressed H₁ Qp - Kp) ∘L D‖ < cp := by
  obtain ⟨ι, b, lam, -, hb, hfin⟩ := exists_eigenBasis_inverse hD hs hinj
  classical
  obtain ⟨F, hFm, hFp⟩ := (((tendsto_norm_sub_compress_comp hs hb hfin Km).eventually
    (gt_mem_nhds hcm)).and ((tendsto_norm_sub_compress_comp hs hb hfin Kp).eventually
    (gt_mem_nhds hcp))).exists
  set H₁ : Submodule ℝ H := Submodule.span ℝ (b '' (F : Set ι))
  have : FiniteDimensional ℝ H₁ := FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _)
  have hcut : ∀ x, (H₁.orthogonalProjectionOnto x : H) = cut b F x := fun x => by
    show H₁.starProjection x = cut b F x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · rw [cut_apply]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, hk, rfl⟩)
    · induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, hk, rfl⟩ := hw
        rw [real_inner_comm, inner_sub_right, inner_cut, if_pos (Finset.mem_coe.1 hk), sub_self]
      | zero => simp
      | add u w _ _ hu hw => simp [inner_add_right, hu, hw]
      | smul c u _ hu => simp [real_inner_smul_right, hu]
  have hmap : ∀ x ∈ H₁, D x ∈ H₁ := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, hk, rfl⟩ := hw
      rw [hb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    | zero => simp
    | add u w _ _ hu hw => simpa using add_mem hu hw
    | smul c u _ hu => simpa using Submodule.smul_mem _ c hu
  set Q : (H →L[ℝ] H) → H₁ →L[ℝ] H₁ := fun L =>
    H₁.orthogonalProjectionOnto ∘L L ∘L H₁.subtypeL
  have hQ : ∀ L, compressed H₁ (Q L) = cut b F ∘L L ∘L cut b F := fun L => by
    ext x
    simp [Q, hcut]
  have hQs : ∀ L ∈ symmetricTerms, Q L ∈ (symmetricTerms : Set (H₁ →L[ℝ] H₁)) :=
    fun L hL x y => by
      simp only [Q, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact hL x y
  exact ⟨H₁, this, hmap, Q Km, Q Kp, hQs _ hsm, hQs _ hsp, by rwa [hQ], by rwa [hQ]⟩

omit [CompleteSpace H] in
/-- A segment of terms along which `D` loses little has no kernel. -/
theorem injective_lineMap {L C : H →L[ℝ] H} {c : ℝ} (hlt : ‖(C - L) ∘L D‖ < c)
    (hinj' : ∀ T', ‖T' - (ContinuousLinearMap.id ℝ H + L ∘L D)‖ < c → Function.Injective T')
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (ContinuousLinearMap.id ℝ H + lineMap L C s ∘L D) :=
  hinj' _ (lt_of_le_of_lt (le_of_eq_of_le (by
    rw [add_sub_add_left_eq_sub, ← ContinuousLinearMap.sub_comp, lineMap_apply_module',
      add_sub_cancel_right, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]) (mul_le_of_le_one_left (norm_nonneg _) hs.2)) hlt)

/-- Ends joined by segments without kernel have the same flow between them. -/
theorem segmentFlow_eq_of_injective {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Y → H →L[ℝ] H} {C : Set Y} (hC : Convex ℝ C) (hS : ContinuousOn S C)
    (hcr : ∀ y ∈ C, SpectralFlow.CompactResolvent D (S y)) (hinj : Function.Injective D)
    {x y x' y' : Y} (hx : x ∈ C) (hy : y ∈ C) (hx' : x' ∈ C) (hy' : y' ∈ C)
    (him : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (S (lineMap x x' s)))
    (hip : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (S (lineMap y y' s))) :
    SpectralFlow.segmentFlow D S x y = SpectralFlow.segmentFlow D S x' y' := by
  have hflat : ∀ {a c : Y}, a ∈ C → c ∈ C →
      (∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (S (lineMap a c s))) →
      SpectralFlow.segmentFlow D S a c = 0 := fun {a c} ha hc h =>
    SpectralFlow.CompactResolvent.segmentFlow_eq_zero hC hS hcr ha hc fun t ht => by
      rw [SpectralFlow.CompactResolvent.eigenCount_singleton_zero hinj (h t ht),
        SpectralFlow.CompactResolvent.eigenCount_singleton_zero hinj
          (by simpa using h 0 (by simp))]
  have e1 := SpectralFlow.CompactResolvent.segmentFlow_add hC hS hcr hx hx' hy'
  have e2 := SpectralFlow.CompactResolvent.segmentFlow_add hC hS hcr hx hy hy'
  rw [hflat hx hx' him, zero_add] at e1
  rw [hflat hy hy' hip, add_zero] at e2
  exact e2.trans e1.symm

/-- **The index is minus the spectral flow.** -/
theorem index_eq_neg_segmentFlow (hD : IsCompactOperator D) (hs : (D : End ℝ H).IsSymmetric)
    (hinj : Function.Injective D) (K : ℝ →ᵇ (H →L[ℝ] H)) {Km Kp : H →L[ℝ] H}
    (hKm : Tendsto K atBot (𝓝 Km)) (hKp : Tendsto K atTop (𝓝 Kp))
    (hsm : Km ∈ symmetricTerms) (hsp : Kp ∈ symmetricTerms)
    (h0m : Function.Injective (ContinuousLinearMap.id ℝ H + Km ∘L D))
    (h0p : Function.Injective (ContinuousLinearMap.id ℝ H + Kp ∘L D)) :
    index (D : H →ₗ[ℝ] H) (-LinearMap.id) (-K : ℝ →ᵇ (H →L[ℝ] H)) =
      -SpectralFlow.segmentFlow D (fun L => ContinuousLinearMap.id ℝ H + L ∘L D) Km Kp := by
  obtain ⟨G, hG⟩ := exists_isEndOperator_inverse hD hs hinj (K := 0) (by simp)
    (by rw [ContinuousLinearMap.zero_comp, add_zero]; exact Function.injective_id)
  rw [neg_zero] at hG
  have hbij : ∀ L, L ∈ symmetricTerms →
      Function.Injective (ContinuousLinearMap.id ℝ H + L ∘L D) →
      Function.Bijective (ContinuousLinearMap.id ℝ H + L ∘L D) := fun L hL h0 => by
    simpa using (compactResolvent_add_comp hD hs hinj hL).bijective_of_injective (c := 0)
      (by simpa using h0)
  obtain ⟨cm, hcm, hnm⟩ := exists_pos_forall_injective (hbij Km hsm h0m)
  obtain ⟨cp, hcp, hnp⟩ := exists_pos_forall_injective (hbij Kp hsp h0p)
  obtain ⟨H₁, _, hmap, Qm, Qp, hQm, hQp, hltm, hltp⟩ :=
    exists_compressed_near hD hs hinj hsm hsp hcm hcp
  set Cm := compressed H₁ Qm
  set Cp := compressed H₁ Qp
  have hCm : Cm ∈ symmetricTerms := compressed_mem_symmetricTerms hQm
  have hCp : Cp ∈ symmetricTerms := compressed_mem_symmetricTerms hQp
  have him := injective_lineMap hltm hnm
  have hip := injective_lineMap hltp hnp
  have hends : ∀ {L : H →L[ℝ] H}, L ∈ symmetricTerms →
      Function.Injective (ContinuousLinearMap.id ℝ H + L ∘L D) →
      ∃ G', IsEndOperator (D : H →ₗ[ℝ] H) (-LinearMap.id) (-L) G' := fun hL h0 =>
    exists_isEndOperator_inverse hD hs hinj hL h0
  have hs1 : index (D : H →ₗ[ℝ] H) (-LinearMap.id) (-K : ℝ →ᵇ (H →L[ℝ] H)) =
      index (D : H →ₗ[ℝ] H) (-LinearMap.id) (-stepPath Km Kp : ℝ →ᵇ (H →L[ℝ] H)) :=
    index_eq_of_segment hG _ _ hKp.neg hKm.neg (tendsto_stepPath Km Kp).2.neg
      (tendsto_stepPath Km Kp).1.neg fun s _ => by
      simp only [sub_self, smul_zero, add_zero]
      exact ⟨hends hsp h0p, hends hsm h0m⟩
  have hs2 : index (D : H →ₗ[ℝ] H) (-LinearMap.id) (-stepPath Km Kp : ℝ →ᵇ (H →L[ℝ] H)) =
      index (D : H →ₗ[ℝ] H) (-LinearMap.id) (-stepPath Cm Cp : ℝ →ᵇ (H →L[ℝ] H)) :=
    index_eq_of_segment hG _ _ (tendsto_stepPath Km Kp).2.neg (tendsto_stepPath Km Kp).1.neg
      (tendsto_stepPath Cm Cp).2.neg (tendsto_stepPath Cm Cp).1.neg fun s hs' => by
      have e : ∀ L C : H →L[ℝ] H, -L + s • (-C - -L) = -lineMap L C s := fun L C => by
        rw [lineMap_apply_module']
        module
      rw [e, e]
      exact ⟨hends (convex_symmetricTerms.lineMap_mem hsp hCp hs') (hip s hs'),
        hends (convex_symmetricTerms.lineMap_mem hsm hCm hs') (him s hs')⟩
  rw [hs1, hs2, index_compressed hD hs hinj hmap hQm hQp
    (by simpa using him 1 (by simp)) (by simpa using hip 1 (by simp)),
    segmentFlow_eq_of_injective (S := fun L => ContinuousLinearMap.id ℝ H + L ∘L D)
      convex_symmetricTerms (by fun_prop) (fun L hL => compactResolvent_add_comp hD hs hinj hL) hinj
      hsm hsp hCm hCp him hip]

end FarTopology.InstantonClosed.Cylinder
