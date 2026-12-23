import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Symmetrizer.Conjugation
import Canon.Lemmas.Soergel.Symmetrizer.WordAction

/-!
# A Bott–Samelson bimodule slides through a Rouquier complex

Over a field, if the braids `σ_i β` and `β σ_j` are equal, then `F(β) ⊗ B_j ≃ B_i ⊗ F(β)`
(`Soergel.htpyEquiv_rouquierEH_tensor_soergel`), and so for the tensor products of the bimodules
along corresponding sequences (`Soergel.htpyEquiv_rouquierEH_tensor_bsBimodule`).

`B_i` is the mapping cone of the inclusion `ι_i : R(1) → F_i` of the second term of the complex
of the crossing.  The equivalence `F_i ⊗ F(β) ≃ F(β) ⊗ F_j` carries `1 ⊗ ι_j` to a multiple
`c (ι_i ⊗ 1)` up to homotopy, and `c` is not zero, since `ι_j` is not null-homotopic.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- The mapping cones of homotopic chain maps are homotopy equivalent. -/
theorem mcone_htpyEquiv_of_isNullHtpy_sub {f f' : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) (hf' : IsChainMap M N 0 0 f')
    (h : IsNullHtpy M N 0 0 (f' - f)) : HtpyEquiv (mcone f hf) (mcone f' hf') := by
  obtain ⟨s, hs, hs'⟩ := h
  have hs0 : IsBimodHom M N 0 (-1) s := hs.congr_deg rfl (by norm_num)
  have hd : ∀ m, f' m - f m = N.d (s m) + s (M.d m) := fun m => by
    have := hs' m
    simp only [LinearMap.sub_apply, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul] at this
    exact this
  refine ⟨{
    f := mcone.inl ∘ₗ mcone.fst + mcone.inr ∘ₗ (mcone.snd - s ∘ₗ mcone.fst)
    g := mcone.inl ∘ₗ mcone.fst + mcone.inr ∘ₗ (mcone.snd + s ∘ₗ mcone.fst)
    h := 0
    h' := 0
    hf := ((mcone.inl_isBimodHom.comp mcone.fst_isBimodHom).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp (mcone.snd_isBimodHom.sub
        ((hs0.comp mcone.fst_isBimodHom).congr_deg (by norm_num) (by norm_num)))).congr_deg
          (by norm_num) (by norm_num))
    hg := ((mcone.inl_isBimodHom.comp mcone.fst_isBimodHom).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp (mcone.snd_isBimodHom.add
        ((hs0.comp mcone.fst_isBimodHom).congr_deg (by norm_num) (by norm_num)))).congr_deg
          (by norm_num) (by norm_num))
    hh := IsBimodHom.zero _ _ 0 (-1)
    hh' := IsBimodHom.zero _ _ 0 (-1)
    f_d := fun u => ?_
    g_d := fun u => ?_
    gf := fun u => ?_
    fg := fun u => ?_ }⟩
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        mcone.fst_d, mcone.fst_inl, mcone.fst_inr, map_zero, neg_zero, add_zero]
    · have h1 := hd (mcone.fst u)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        map_sub, mcone.fst_d, mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl,
        mcone.snd_inr, map_neg, map_zero, neg_zero, add_zero, zero_add]
      linear_combination (norm := module) (-1 : k) • h1
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
        mcone.fst_d, mcone.fst_inl, mcone.fst_inr, map_zero, neg_zero, add_zero]
    · have h1 := hd (mcone.fst u)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
        mcone.fst_d, mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl,
        mcone.snd_inr, map_neg, map_zero, add_zero, zero_add]
      linear_combination (norm := module) h1
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        map_sub, mcone.fst_inl, mcone.fst_inr, map_zero, add_zero, sub_self,
        LinearMap.zero_apply]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        map_sub, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero,
        zero_add, LinearMap.zero_apply]
      abel
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        map_sub, mcone.fst_inl, mcone.fst_inr, map_zero, add_zero, sub_self,
        LinearMap.zero_apply]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add,
        map_sub, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero,
        zero_add, LinearMap.zero_apply]
      abel

/-- Multiplying a chain map by a scalar with an inverse does not change its mapping cone. -/
theorem mcone_htpyEquiv_smul {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    {c c' : k} (hc : c * c' = 1) : HtpyEquiv (mcone (c • f) (hf.smul c)) (mcone f hf) := by
  have hc' : c' * c = 1 := (mul_comm c' c).trans hc
  refine ⟨{
    f := mcone.inl ∘ₗ (c • mcone.fst) + mcone.inr ∘ₗ mcone.snd
    g := mcone.inl ∘ₗ (c' • mcone.fst) + mcone.inr ∘ₗ mcone.snd
    h := 0
    h' := 0
    hf := ((mcone.inl_isBimodHom.comp (mcone.fst_isBimodHom.smul c)).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp mcone.snd_isBimodHom).congr_deg
        (by norm_num) (by norm_num))
    hg := ((mcone.inl_isBimodHom.comp (mcone.fst_isBimodHom.smul c')).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp mcone.snd_isBimodHom).congr_deg
        (by norm_num) (by norm_num))
    hh := IsBimodHom.zero _ _ 0 (-1)
    hh' := IsBimodHom.zero _ _ 0 (-1)
    f_d := fun u => ?_
    g_d := fun u => ?_
    gf := fun u => ?_
    fg := fun u => ?_ }⟩
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_smul, mcone.fst_d, mcone.fst_inl, mcone.fst_inr, map_zero, neg_zero, add_zero,
        smul_neg]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_smul, mcone.fst_d, mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl,
        mcone.snd_inr, map_zero, add_zero, zero_add, smul_zero]
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_smul, mcone.fst_d, mcone.fst_inl, mcone.fst_inr, map_zero, neg_zero, add_zero,
        smul_neg]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_smul, mcone.fst_d, mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl,
        mcone.snd_inr, map_zero, add_zero, zero_add, smul_zero, smul_smul, hc', one_smul]
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_sub, map_smul, mcone.fst_inl, mcone.fst_inr, map_zero, add_zero, smul_zero, smul_smul,
        hc, one_smul, sub_self, LinearMap.zero_apply]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_sub, map_smul, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero, zero_add, smul_zero,
        sub_self, LinearMap.zero_apply]
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_sub, map_smul, mcone.fst_inl, mcone.fst_inr, map_zero, add_zero, smul_zero, smul_smul,
        hc', one_smul, sub_self, LinearMap.zero_apply]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
        map_sub, map_smul, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero, zero_add, smul_zero,
        sub_self, LinearMap.zero_apply]

/-- The mapping cones of chain maps with equal underlying maps are homotopy equivalent. -/
theorem mcone_htpyEquiv_of_eq {f f' : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f)
    (hf' : IsChainMap M N 0 0 f') (h : f = f') : HtpyEquiv (mcone f hf) (mcone f' hf') := by
  subst h
  exact HtpyEquiv.refl _

/-- The tensor product of a multiple of a map with the identity is the multiple of the tensor
product. -/
theorem tensorMap_smul_id {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f) (c : k)
    (U : BimoduleComplex k n) :
    tensorMap (c • f) (LinearMap.id : U.carrier →ₗ[k] U.carrier) (hf.smul c).xr (fun _ _ => rfl) =
      c • tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) :=
  tensor_ext M U fun m u => by
    simp only [tensorMap_tmul, LinearMap.smul_apply, BimoduleComplex.smul_tmul]

/-- If `(c f) ⊗ 1 - g` is null-homotopic, so is `c (f ⊗ 1) - g`. -/
theorem isNullHtpy_smul_tensorMap_id {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) (c : k) (U : BimoduleComplex k n)
    {g : (M.tensor U).carrier →ₗ[k] (N.tensor U).carrier}
    {h1 : ∀ p m, (c • f) (M.xr p m) = N.xr p ((c • f) m)}
    (h : IsNullHtpy (M.tensor U) (N.tensor U) 0 0
      (tensorMap (c • f) (LinearMap.id : U.carrier →ₗ[k] U.carrier) h1 (fun _ _ => rfl) - g)) :
    IsNullHtpy (M.tensor U) (N.tensor U) 0 0
      (c • tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) - g) :=
  tensorMap_smul_id hf c U ▸ h

end BimoduleComplex

open BimoduleComplex MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

/-- A central element of `B_i` is sent by the multiplication to a polynomial without constant
term. -/
theorem constantCoeff_mulMap_of_central (i : Fin (n - 1))
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : (X (lo n i) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * t =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] X (lo n i)) * t) :
    constantCoeff (mulMap k n i t) = 0 := by
  have h1 := congrArg (kappaOne k n i) ht
  rw [kappaOne_X_tmul_one_mul, eps_left (lo_ne_hi n i), one_smul, kappaOne,
    kappa_one_tmul_mul, ← kappaOne] at h1
  have h2 : kappaZero k n i t = -(X (hi n i) * kappaOne k n i t) := by
    linear_combination h1
  have h3 : mulMap k n i t = kappaZero k n i t + X (lo n i) * kappaOne k n i t := by
    conv_lhs => rw [eq_one_tmul_kappaZero_add k n i t]
    rw [map_add, mulMap_mul, mulMap_tmul, mulMap_tmul, mulMap_tmul, one_mul, mul_one, one_mul]
  rw [h3, h2, map_add, map_neg, map_mul, map_mul, constantCoeff_X, constantCoeff_X]
  ring

/-- The inclusion of the term `R(1)` into the complex of a positive crossing is not
null-homotopic. -/
theorem not_isNullHtpy_posInr (i : Fin (n - 1)) :
    ¬ IsNullHtpy ((regular k n).shift (-1) 1) (positiveEH k n i) 0 0 (posInr k n i) := by
  rintro ⟨h, hh, hh'⟩
  obtain ⟨h', rfl⟩ : ∃ h' : MvPolynomial (Fin n) k →ₗ[k] (positiveEH k n i).carrier, h' = h :=
    ⟨h, rfl⟩
  have hc : (X (lo n i) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * posFst k n i (h' 1) =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] X (lo n i)) *
        posFst k n i (h' 1) := by
    have h1 : h' (X (lo n i) * 1) = (positiveEH k n i).xl (lo n i) (h' 1) := hh.xl (lo n i) _
    have h2 : h' (X (lo n i) * 1) = (positiveEH k n i).xr (lo n i) (h' 1) := hh.xr (lo n i) _
    rw [← posFst_xl, ← posFst_xr, ← h1, h2]
  have h4 : posInr k n i 1 = (positiveEH k n i).d (h' 1) +
      (((0 : ℤ).negOnePow : ℤ) : k) • h' (((1 : ℤ).negOnePow : ℤ) • (0 : MvPolynomial (Fin n) k)) :=
    hh' (1 : MvPolynomial (Fin n) k) |>.trans (by
      congr 2
      change h' _ = h' _
      congr 1
      change (((1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) = _
      rw [smul_zero, smul_zero])
  rw [smul_zero, map_zero, smul_zero, add_zero] at h4
  have h5 := congrArg (posSnd k n i) h4
  rw [posSnd_posInr, posSnd_d] at h5
  have h6 := congrArg constantCoeff h5
  rw [constantCoeff_mulMap_of_central i hc, map_one] at h6
  exact one_ne_zero h6

/-- The bimodule `B_i` is the mapping cone of the inclusion of the term `R(1)` into the complex of
a positive crossing. -/
theorem mcone_posInr_htpyEquiv (i : Fin (n - 1)) :
    HtpyEquiv (mcone (M := (regular k n).shift (-1) 1) (N := positiveEH k n i) (posInr k n i)
      (isChainMap_posInr k n i)) (soergel k n i) :=
  ⟨HtpyData.mconeConeInr _ _ _ _ _⟩

/-- A Bott–Samelson bimodule slides through a Rouquier complex: if the braids `σ_i β` and `β σ_j`
are equal, then `F(β) ⊗ B_j ≃ B_i ⊗ F(β)`. -/
theorem htpyEquiv_rouquierEH_tensor_soergel {i j : Fin (n - 1)}
    {w : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk ((i, true) :: w)) =
      Braid.BraidGroup.mk n (FreeGroup.mk (w ++ [(j, true)]))) :
    HtpyEquiv ((rouquierEH k n w).tensor (soergel k n j))
      ((soergel k n i).tensor (rouquierEH k n w)) := by
  have hinv := isInvertible_rouquierEH k n w
  have he : HtpyEquiv ((positiveEH k n i).tensor (rouquierEH k n w))
      ((rouquierEH k n w).tensor (positiveEH k n j)) :=
    (rouquierEH_htpyEquiv_of_mk_eq k n _ _ h).trans
      ((htpyEquiv_rouquierEH_append w [(j, true)]).trans
        ((HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _)))
  have ht : HtpyEquiv (((regular k n).shift (-1) 1).tensor (rouquierEH k n w))
      ((rouquierEH k n w).tensor ((regular k n).shift (-1) 1)) :=
    (HtpyEquiv.shiftRegularTensor (rouquierEH k n w) (-1) 1).trans
      ((HtpyEquiv.tensorShift (rouquierEH k n w) (regular k n) (-1) 1).trans
        ((HtpyEquiv.rightUnit (rouquierEH k n w)).shift (-1) 1)).symm
  obtain ⟨U, hU⟩ : ∃ U : BimoduleComplex k n, U = rouquierEH k n w := ⟨_, rfl⟩
  rw [← hU] at hinv he ht ⊢
  obtain ⟨e⟩ := he
  obtain ⟨t⟩ := ht
  have hιi := isChainMap_posInr k n i
  have hιj := isChainMap_posInr k n j
  have hβ := hιj.tensorLeft U
  have hβt : IsChainMap (((regular k n).shift (-1) 1).tensor U) (U.tensor (positiveEH k n j)) 0 0
      (tensorMap LinearMap.id (posInr k n j) (fun _ _ => rfl) hιj.xl ∘ₗ t.f) :=
    (hβ.comp t.isChainMap_f).congr_deg (by norm_num) (by norm_num)
  have hΨ : IsChainMap (((regular k n).shift (-1) 1).tensor U) ((positiveEH k n i).tensor U) 0 0
      (e.g ∘ₗ tensorMap LinearMap.id (posInr k n j) (fun _ _ => rfl) hιj.xl ∘ₗ t.f) :=
    (e.isChainMap_g.comp hβt).congr_deg (by norm_num) (by norm_num)
  obtain ⟨g', hg', hnull⟩ := hinv.exists_tensorRight_htpy hΨ
  obtain ⟨c, rfl⟩ := exists_eq_smul_posInr k n i hg'.toIsBimodHom
  have hι := hιi.tensorRight U
  replace hnull := isNullHtpy_smul_tensorMap_id hιi c U hnull
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_sub] at hnull
    have hΨ0 := hnull.neg
    rw [neg_neg] at hΨ0
    have hβt0 : IsNullHtpy (((regular k n).shift (-1) 1).tensor U)
        (U.tensor (positiveEH k n j)) 0 0
        (tensorMap LinearMap.id (posInr k n j) (fun _ _ => rfl) hιj.xl ∘ₗ t.f) :=
      IsNullHtpy.of_htpyData_comp e.symm hβt hΨ0
    have hβ0 := IsNullHtpy.of_comp_htpyData t hβ hβt0
    obtain ⟨U', ⟨e₁⟩, ⟨e₂⟩⟩ := hinv
    exact not_isNullHtpy_posInr j (IsNullHtpy.of_tensorLeft e₁ hιj hβ0)
  have hneg : IsNullHtpy _ _ 0 0
      (e.g ∘ₗ tensorMap LinearMap.id (posInr k n j) (fun _ _ => rfl) hιj.xl ∘ₗ t.f -
        c • tensorMap (posInr k n i) LinearMap.id hιi.xr (fun _ _ => rfl)) := by
    have := hnull.neg
    rwa [neg_sub] at this
  have hBj := ((HtpyEquiv.refl U).tensor (mcone_posInr_htpyEquiv (k := k) j).symm).trans
    (tensor_mcone_htpyEquiv U hιj)
  have hBi := ((mcone_posInr_htpyEquiv (k := k) i).symm.tensor (HtpyEquiv.refl U)).trans
    (mcone_tensor_htpyEquiv hιi U)
  have h1 := (mcone_htpyEquiv_precomp hβ t hβt).symm
  have h2 := mcone_htpyEquiv_postcomp hβt e.symm hΨ
  have h3 := (mcone_htpyEquiv_of_isNullHtpy_sub (hι.smul c) hΨ hneg).symm
  have h4 := mcone_htpyEquiv_smul hι (mul_inv_cancel₀ hc)
  exact hBj.trans (h1.trans (h2.trans (h3.trans (h4.trans hBi.symm))))

variable (k n) in
/-- The tensor product of the bimodules `B_i` along a sequence, the Bott–Samelson bimodule. -/
def bsBimodule : List (Fin (n - 1)) → BimoduleComplex k n
  | [] => regular k n
  | i :: s => (soergel k n i).tensor (bsBimodule s)

/-- A Bott–Samelson bimodule of a sequence slides through a Rouquier complex: if
`σ_{π i} β = β σ_i` for every term `i` of the sequence, then
`F(β) ⊗ B(s) ≃ B(π s) ⊗ F(β)`. -/
theorem htpyEquiv_rouquierEH_tensor_bsBimodule {w : List (Fin (n - 1) × Bool)}
    {π : Fin (n - 1) → Fin (n - 1)} (s : List (Fin (n - 1)))
    (h : ∀ i ∈ s, Braid.BraidGroup.mk n (FreeGroup.mk ((π i, true) :: w)) =
      Braid.BraidGroup.mk n (FreeGroup.mk (w ++ [(i, true)]))) :
    HtpyEquiv ((rouquierEH k n w).tensor (bsBimodule k n s))
      ((bsBimodule k n (s.map π)).tensor (rouquierEH k n w)) := by
  induction s with
  | nil => exact (HtpyEquiv.rightUnit _).trans (HtpyEquiv.leftUnit _).symm
  | cons i s ih =>
    exact (HtpyEquiv.assoc _ _ _).symm.trans
      (((htpyEquiv_rouquierEH_tensor_soergel (h i List.mem_cons_self)).tensor
        (HtpyEquiv.refl _)).trans ((HtpyEquiv.assoc _ _ _).trans
          (((HtpyEquiv.refl _).tensor (ih fun j hj => h j (List.mem_cons_of_mem i hj))).trans
            (HtpyEquiv.assoc _ _ _).symm)))

end Soergel
