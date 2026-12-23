/-
Normal product representations from a split inclusion.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Normal product representations from a split inclusion

Let `N` act inside a von Neumann algebra `R` on `H` so that this action and the commutant of `R`
give a normal representation of `N ⊗̄ R'`. In every normal representation `π` of `R` the action of
`N` and any algebra `M` commuting with the image of `R` then give a normal representation of
`N ⊗̄ M`: the components of an equivariant isometry `H → ⨁ L ⊗ H` are, as partial isometries of
`L ⊗ H`, elements of `B(L) ⊗̄ R`, and `1 ⊗ π` carries them to those of an isometry for `M`.

## Main results

* `VonNeumannAlgebra.exists_rep_spatialTensor_of_split`: the representation.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H L G : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace L] in
/-- The slice by a vector is the adjoint of tensoring with it. -/
theorem adjoint_tensorCLM_tensorVector (e a : L) (v : H) :
    ContinuousLinearMap.adjoint (tensorCLM (H := L) (K := H) e) (tensorVector a v) =
      ⟪e, a⟫_ℂ • v := ext_inner_left ℂ fun z => by
  rw [ContinuousLinearMap.adjoint_inner_right, tensorCLM_apply, inner_tensorVector,
    inner_smul_right]

/-- An operator of `L ⊗ H` that commutes with `1 ⊗ y` for `y` in the commutant of `R` lies in
`B(L) ⊗̄ R`. -/
theorem mem_spatialTensor_allOperators_left {R : VonNeumannAlgebra H}
    {T : HilbertTensor L H →L[ℂ] HilbertTensor L H}
    (hT : ∀ y ∈ R.commutant, rightAmp y * T = T * rightAmp y) :
    T ∈ spatialTensor (allOperators L) R := by
  have h : spatialTensor (allOperators L) R =
      (spatialTensor (allOperators L).commutant R.commutant).commutant := by
    rw [commutant_spatialTensor, commutant_commutant, commutant_commutant]
  rw [h, mem_commutant_spatialTensor_iff]
  refine ⟨fun x hx => ?_, hT⟩
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
  have e : (leftAmp (c • (1 : L →L[ℂ] L)) : HilbertTensor L H →L[ℂ] _) =
      c • (1 : HilbertTensor L H →L[ℂ] HilbertTensor L H) :=
    HilbertTensor.ext fun u v => by
      rw [leftAmp_tensorVector, smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self,
        smul_tensorVector]
  rw [e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

variable {R : VonNeumannAlgebra H} {N : VonNeumannAlgebra L} {M : VonNeumannAlgebra G}

/-- A split inclusion gives a family in `B(L) ⊗̄ R` that carries `1 ⊗ ι x` to `x ⊗ 1` and whose
squares sum weakly to the projection onto `e ⊗ H`. -/
theorem exists_split_components
    (Φ : (spatialTensor N R.commutant).toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hΦ : IsNormalMap fun z => Φ z) (ι : N.toStarSubalgebra → R.toStarSubalgebra)
    (hι : ∀ x, Φ (leftFactor _ x) = ι x) (hy : ∀ y, Φ (rightFactor _ y) = y) {e : L}
    (he : ‖e‖ = 1) :
    ∃ (κ : Type u) (T : κ → (spatialTensor (allOperators L) R).toStarSubalgebra),
      (∀ i x, T i * rightFactor _ (ι x) =
        leftFactor R ⟨(x : L →L[ℂ] L), mem_allOperators _⟩ * T i) ∧
      (∀ F : Finset κ, ‖((∑ i ∈ F, star (T i) * T i :
          (spatialTensor (allOperators L) R).toStarSubalgebra) :
            HilbertTensor L H →L[ℂ] HilbertTensor L H)‖ ≤ 1) ∧
      Tendsto (fun F : Finset κ => toWOT (∑ i ∈ F, star (T i) * T i)) atTop
        (𝓝 (toWOT (leftFactor R ⟨InnerProductSpace.rankOne ℂ e e, mem_allOperators _⟩))) := by
  classical
  obtain ⟨κ, U, hU⟩ := IsNormalMap.exists_isometry_amplification Φ hΦ
  set sl : HilbertTensor L H →L[ℂ] H :=
    ContinuousLinearMap.adjoint (tensorCLM (H := L) (K := H) e) with hsl
  have hslv : ∀ a v, sl (tensorVector a v) = ⟪e, a⟫_ℂ • v := adjoint_tensorCLM_tensorVector e
  have hsl1 : ∀ w, ‖sl w‖ ≤ ‖w‖ := fun w => by
    refine (sl.le_opNorm w).trans ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)).trans_eq
      (one_mul _))
    rw [hsl, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [tensorCLM_apply, norm_tensorVector, he]
  let Ui : κ → H →L[ℂ] HilbertTensor L H := fun i =>
    (lp.evalCLM (p := 2) ℂ (fun _ : κ => HilbertTensor L H) i) ∘L U.toContinuousLinearMap
  have hUi : ∀ (z : (spatialTensor N R.commutant).toStarSubalgebra) i v,
      Ui i (Φ z v) = (z : HilbertTensor L H →L[ℂ] HilbertTensor L H) (Ui i v) := fun z i v => by
    show U (Φ z v) i = _
    rw [hU]
    rfl
  let T₀ : κ → HilbertTensor L H →L[ℂ] HilbertTensor L H := fun i => Ui i ∘L sl
  have hT₀mem : ∀ i, T₀ i ∈ spatialTensor (allOperators L) R := fun i =>
    mem_spatialTensor_allOperators_left fun y hy' => by
      refine HilbertTensor.ext fun a v => ?_
      show rightAmp y (Ui i (sl (tensorVector a v))) = Ui i (sl (rightAmp y (tensorVector a v)))
      rw [rightAmp_tensorVector, hslv, hslv, map_smul, map_smul, map_smul]
      refine congrArg (⟪e, a⟫_ℂ • ·) (Eq.trans ?_ (congrArg (fun S => Ui i (S v)) (hy ⟨y, hy'⟩)))
      exact (hUi (rightFactor _ ⟨y, hy'⟩) i v).symm
  have hS : ∀ (F : Finset κ) z w, ⟪w, ((∑ i ∈ F, star (⟨T₀ i, hT₀mem i⟩ :
      (spatialTensor (allOperators L) R).toStarSubalgebra) * ⟨T₀ i, hT₀mem i⟩ :
      (spatialTensor (allOperators L) R).toStarSubalgebra) :
        HilbertTensor L H →L[ℂ] HilbertTensor L H) z⟫_ℂ =
      ∑ i ∈ F, ⟪T₀ i w, T₀ i z⟫_ℂ := fun F z w => by
    simp only [AddSubmonoidClass.coe_finsetSum, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ⟪w, (star (T₀ i) * T₀ i) z⟫_ℂ = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hnormU : ∀ u, HasSum (fun i => ‖Ui i u‖ ^ 2) (‖u‖ ^ 2) := fun u => by
    have h := lp.hasSum_norm (by norm_num) (U u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, U.norm_map] at h
    exact h
  refine ⟨κ, fun i => ⟨T₀ i, hT₀mem i⟩, fun i x => Subtype.ext <| HilbertTensor.ext fun a v => ?_,
    fun F => ?_, ?_⟩
  · show Ui i (sl (rightAmp (ι x : H →L[ℂ] H) (tensorVector a v))) =
      leftAmp (x : L →L[ℂ] L) (Ui i (sl (tensorVector a v)))
    rw [rightAmp_tensorVector, hslv, hslv, map_smul, map_smul, map_smul]
    refine congrArg (⟪e, a⟫_ℂ • ·) (Eq.trans (congrArg (fun S => Ui i (S v)) (hι x).symm) ?_)
    exact hUi (leftFactor _ x) i v
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    set y := ((∑ i ∈ F, star (⟨T₀ i, hT₀mem i⟩ :
      (spatialTensor (allOperators L) R).toStarSubalgebra) * ⟨T₀ i, hT₀mem i⟩ :
      (spatialTensor (allOperators L) R).toStarSubalgebra) :
        HilbertTensor L H →L[ℂ] HilbertTensor L H) z with hydef
    have hb : ∀ w, ∑ i ∈ F, ‖T₀ i w‖ ^ 2 ≤ ‖w‖ ^ 2 := fun w =>
      (sum_le_hasSum F (fun i _ => by positivity) (hnormU (sl w))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hsl1 w) 2)
    have h1 : ‖y‖ ^ 2 ≤ ∑ i ∈ F, ‖T₀ i y‖ * ‖T₀ i z‖ := by
      have e : (‖y‖ : ℂ) ^ 2 = ∑ i ∈ F, ⟪T₀ i y, T₀ i z⟫_ℂ :=
        (inner_self_eq_norm_sq_to_K y).symm.trans (hS F z y)
      calc ‖y‖ ^ 2 = ‖(‖y‖ : ℂ) ^ 2‖ := by rw [norm_pow, Complex.norm_real, norm_norm]
        _ ≤ ∑ i ∈ F, ‖⟪T₀ i y, T₀ i z⟫_ℂ‖ := e ▸ norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
    have h2 : ∑ i ∈ F, ‖T₀ i y‖ * ‖T₀ i z‖ ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_div _ _ _).symm.trans_le
        ((div_le_div_iff_of_pos_right two_pos).2 (Finset.sum_add_distrib.trans_le
          (add_le_add (hb y) (hb z)))))
      linarith [two_mul_le_add_sq (‖T₀ i y‖) (‖T₀ i z‖)]
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro z w
    have hP : ⟪w, leftAmp (InnerProductSpace.rankOne ℂ e e : L →L[ℂ] L) z⟫_ℂ = ⟪sl w, sl z⟫_ℂ := by
      have h : (leftAmp (InnerProductSpace.rankOne ℂ e e : L →L[ℂ] L) :
          HilbertTensor L H →L[ℂ] _) = tensorCLM (H := L) (K := H) e ∘L sl :=
        HilbertTensor.ext fun a v => by
          rw [leftAmp_tensorVector, ContinuousLinearMap.comp_apply, hslv, map_smul,
            tensorCLM_apply, InnerProductSpace.rankOne_apply, smul_tensorVector]
      rw [h, ContinuousLinearMap.comp_apply, hsl, ContinuousLinearMap.adjoint_inner_left]
    have h := lp.hasSum_inner (𝕜 := ℂ) (U (sl w)) (U (sl z))
    rw [U.inner_map_map, ← hP] at h
    exact Tendsto.congr (fun F => (hS F z w).symm) h

/-- An element of `B(L) ⊗̄ R` keeps commuting with `1 ⊗ m` in a representation of `R` whose image
commutes with `m`. -/
theorem apply_tensorVector_of_commute (π : R.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G))
    {π' : (spatialTensor (allOperators L) R).toStarSubalgebra →⋆ₐ[ℂ]
      (HilbertTensor L G →L[ℂ] HilbertTensor L G)} (hπ' : IsNormalMap fun z => π' z)
    (hπl : ∀ x, π' (leftFactor _ x) = leftAmp (x : L →L[ℂ] L))
    (hπr : ∀ y, π' (rightFactor _ y) = rightAmp (π y))
    (hM : ∀ m ∈ M, ∀ z, Commute m (π z)) (m : M.toStarSubalgebra)
    (t : (spatialTensor (allOperators L) R).toStarSubalgebra) (e : L) (v : G) :
    π' t (tensorVector e ((m : G →L[ℂ] G) v)) =
      rightAmp (m : G →L[ℂ] G) (π' t (tensorVector e v)) := by
  let S : Set (HilbertTensor L G →L[ℂ] HilbertTensor L G) :=
    Set.range fun m : M.toStarSubalgebra => rightAmp (m : G →L[ℂ] G)
  have hS : ∀ t ∈ S, star t ∈ S := by
    rintro _ ⟨m, rfl⟩
    exact ⟨star m, by
      show rightAmp (star (m : G →L[ℂ] G)) = star (rightAmp (m : G →L[ℂ] G))
      rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one]⟩
  have h := (mem_ofCommutant_of_star_mem hS).1 (IsNormalMap.apply_mem_of_generators
    (M := spatialTensor (allOperators L) R) le_rfl π' hπ' (ofCommutant S) (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy', rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl, (mem_ofCommutant_of_star_mem hS).2 ?_⟩
        rintro _ ⟨m, rfl⟩
        dsimp only
        rw [hπl, leftAmp_eq_map, rightAmp_eq_map, ← HilbertTensor.map_mul,
          ← HilbertTensor.map_mul, one_mul, mul_one, one_mul, mul_one]
      · refine ⟨rightFactor _ ⟨y, hy'⟩, rfl, (mem_ofCommutant_of_star_mem hS).2 ?_⟩
        rintro _ ⟨m, rfl⟩
        dsimp only
        rw [hπr, rightAmp_eq_map, rightAmp_eq_map, ← HilbertTensor.map_mul,
          ← HilbertTensor.map_mul, (hM _ m.2 _).eq]) t) _ ⟨m, rfl⟩
  have h' := congrArg (fun S => S (tensorVector e v)) h
  simp only [mul_apply_eq_comp, rightAmp_tensorVector] at h'
  exact h'.symm

/-- **A split inclusion extends to every normal representation.** -/
theorem exists_rep_spatialTensor_of_split [Nontrivial L]
    (Φ : (spatialTensor N R.commutant).toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hΦ : IsNormalMap fun z => Φ z) (ι : N.toStarSubalgebra → R.toStarSubalgebra)
    (hι : ∀ x, Φ (leftFactor _ x) = ι x) (hy : ∀ y, Φ (rightFactor _ y) = y)
    (π : R.toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ : IsNormalMap fun z => π z)
    (hM : ∀ m ∈ M, ∀ z, Commute m (π z)) :
    ∃ f : (spatialTensor N M).toStarSubalgebra →⋆ₐ[ℂ] (G →L[ℂ] G),
      IsNormalMap (fun z => f z) ∧ (∀ x, f (leftFactor _ x) = π (ι x)) ∧
        ∀ m, f (rightFactor _ m) = m := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : L)
  obtain ⟨e, he⟩ : ∃ e : L, ‖e‖ = 1 :=
    ⟨(‖a‖⁻¹ : ℂ) • a, by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]⟩
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  obtain ⟨κ, T, hT, hball, hlim⟩ := exists_split_components Φ hΦ ι hι hy he
  obtain ⟨π', hπ', hπl, hπr⟩ := exists_rep_spatialTensor (M := allOperators L) (N := R)
    (allOperators L).toStarSubalgebra.subtype (isNormalMap_subtype _) π hπ
  have hT₁ : ∀ x i v, π' (T i) (tensorVector e (π (ι x) v)) =
      leftAmp (x : L →L[ℂ] L) (π' (T i) (tensorVector e v)) := fun x i v => by
    have h' := congrArg (fun S => S (tensorVector e v)) (congrArg π' (hT i x))
    simp only [map_mul, hπl, hπr, mul_apply_eq_comp, rightAmp_tensorVector] at h'
    exact h'
  have hnorm : ∀ v, HasSum (fun i => ‖π' (T i) (tensorVector e v)‖ ^ 2) (‖v‖ ^ 2) := fun v => by
    have h := IsNormalMap.tendsto π' hπ' (.of_forall hball) hlim (tensorVector e v)
      (tensorVector e v)
    have eP : ⟪tensorVector e v, π' (leftFactor R ⟨InnerProductSpace.rankOne ℂ e e,
        mem_allOperators _⟩) (tensorVector e v)⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hπl, leftAmp_tensorVector, inner_tensorVector]
      show ⟪e, InnerProductSpace.rankOne ℂ e e e⟫_ℂ * _ = _
      rw [InnerProductSpace.rankOne_apply, hee, one_smul, hee, one_mul, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    rw [eP] at h
    refine Complex.hasSum_ofReal.1 (Tendsto.congr (fun F => ?_) h)
    simp only [map_sum, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hmem : ∀ v : G, Memℓp (fun i => π' (T i) (tensorVector e v)) 2 := fun v =>
    memℓp_gen <| by simpa using (hnorm v).summable
  let W₀ : G →ₗ[ℂ] lp (fun _ : κ => HilbertTensor L G) 2 :=
    { toFun := fun v => ⟨fun i => π' (T i) (tensorVector e v), hmem v⟩
      map_add' := fun u w => lp.ext (funext fun i => by
        show π' (T i) (tensorVector e (u + w)) = _
        rw [tensorVector_add, map_add]
        rfl)
      map_smul' := fun c u => lp.ext (funext fun i => by
        show π' (T i) (tensorVector e (c • u)) = _
        rw [tensorVector_smul, map_smul]
        rfl) }
  let W : G →ₗᵢ[ℂ] lp (fun _ : κ => HilbertTensor L G) 2 := ⟨W₀, fun v => by
    have h : HasSum (fun i => ‖W₀ v i‖ ^ 2) (‖W₀ v‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) (W₀ v)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h.unique (hnorm v))⟩
  let g := (Bicommutant.ampStarAlgHom κ).comp (spatialTensor N M).toStarSubalgebra.subtype
  have hWl : ∀ (x : N.toStarSubalgebra) v, W (π (ι x) v) = g (leftFactor _ x) (W v) := fun x v =>
    lp.ext (funext fun i => hT₁ x i v)
  have hWr : ∀ (m : M.toStarSubalgebra) v, W ((m : G →L[ℂ] G) v) = g (rightFactor _ m) (W v) :=
    fun m v => lp.ext (funext fun i => apply_tensorVector_of_commute π hπ' hπl hπr hM m (T i) e v)
  obtain ⟨f, hfn, hf⟩ := exists_rep_of_isometry (M := spatialTensor N M) le_rfl g
      (isNormalMap_ampCLM _ _) W <| by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy', rfl⟩)
    · refine ⟨leftFactor _ ⟨x, hx⟩, rfl, fun v => ⟨⟨_, hWl ⟨x, hx⟩ v⟩, _,
        (hWl (star ⟨x, hx⟩) v).trans ?_⟩⟩
      exact congrArg (fun q => g q (W v)) (Subtype.ext (show leftAmp (star x) = star
        (leftAmp x : HilbertTensor L G →L[ℂ] _) by
          rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one]))
    · refine ⟨rightFactor _ ⟨y, hy'⟩, rfl, fun v => ⟨⟨_, hWr ⟨y, hy'⟩ v⟩, _,
        (hWr (star ⟨y, hy'⟩) v).trans ?_⟩⟩
      exact congrArg (fun q => g q (W v)) (Subtype.ext (show rightAmp (star y) = star
        (rightAmp y : HilbertTensor L G →L[ℂ] _) by
          rw [rightAmp_eq_map, rightAmp_eq_map, star_map, star_one]))
  exact ⟨f, hfn,
    fun x => ContinuousLinearMap.ext fun v => W.injective ((hf _ v).trans (hWl x v).symm),
    fun m => ContinuousLinearMap.ext fun v => W.injective ((hf _ v).trans (hWr m v).symm)⟩

end VonNeumannAlgebra
