/-
Splittings of weight modules of the semi-restricted quantum group along typical modules.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepSpherical
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepFusion

/-!
# Typical modules split off, and their tensor products

For `α` not an integer every nonzero morphism out of `V_α` has a retraction, so a typical
submodule is a direct summand. If `β` and `α + β` are not integers, `V_α ⊗ V_β` is the direct
sum of the `r` modules `V_(α + β + r - 1 - 2 k)`, `k < r`. The pivotal trace of `V_α` is zero.

## Main results

* `QuantumGroup.SemiRestricted.WeightRep.exists_retraction_of_ne_zero`
* `QuantumGroup.SemiRestricted.WeightRep.nonempty_typical_tensor_decomposition`
* `QuantumGroup.SemiRestricted.WeightRep.trace_Kinv_pow_typical`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular

namespace QuantumGroup

namespace SemiRestricted

namespace WeightRep

open UnrolledSl2 (rootQ)

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- A non-integral parameter lies in a generic degree. -/
theorem mk_notMem_range {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rintro ⟨n, hn⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨m, hm⟩ := hn
  rw [zsmul_eq_mul] at hm
  refine hα (n + 2 * m - r + 1) ?_
  push_cast
  linear_combination -hm

/-- A nonzero morphism between typical modules comes from congruent parameters. -/
theorem nonempty_iso_of_hom_ne_zero {α γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n)
    {f : typical r α ⟶ typical r γ} (hf : f ≠ 0) : Nonempty (typical r α ≅ typical r γ) :=
  (nonempty_typical_iso_iff (NeZero.pos r) hγ).2
    (HopfGenerators.exists_eq_add_of_hom_ne_zero (intertwines_typical r α) (intertwines_typical r γ)
      (NeZero.pos r) hγ f.hom fun h0 => hf (ObjectProperty.hom_ext _ h0))

/-- A nonzero morphism out of a typical module has a retraction. -/
theorem exists_retraction_of_ne_zero {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {W : WeightRep r}
    {f : typical r α ⟶ W} (hf : f ≠ 0) : ∃ p : W ⟶ typical r α, f ≫ p = 𝟙 _ := by
  obtain ⟨n, g, U, b, hb, ⟨hb'⟩, hg⟩ := exists_decomposition W
  subst hb
  obtain ⟨i, hi⟩ : ∃ i, f ≫ b.π i ≠ 0 := by
    by_contra! h
    refine hf ?_
    rw [← Category.comp_id f, ← IsBilimit.total hb', Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h, zero_comp]
  have hgi : g i = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    by_contra h
    exact hi (isGrading.eq_zero_of_ne (hasDegree_typical α) (hg i) (Ne.symm h) _)
  obtain ⟨m, γ, c, hc, ⟨hc'⟩, hγ⟩ := exists_typical_decomposition' (NeZero.pos r)
    (mk_notMem_range hα) (hgi ▸ hg i)
  let π₀ : b.pt ⟶ c.pt := b.π i ≫ eqToHom hc.symm
  obtain ⟨j, hj⟩ : ∃ j, (f ≫ π₀) ≫ c.π j ≠ 0 := by
    by_contra! h
    refine hi ?_
    have h0 : f ≫ π₀ = 0 := by
      rw [← Category.comp_id (f ≫ π₀), ← IsBilimit.total hc', Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h, zero_comp]
    simpa [π₀] using congrArg (· ≫ eqToHom hc) h0
  obtain ⟨e⟩ := nonempty_iso_of_hom_ne_zero (hγ j).1 hj
  obtain ⟨a, ha⟩ := (isSimple_typical (NeZero.pos r) hα).2 (((f ≫ π₀) ≫ c.π j) ≫ e.inv)
  replace ha : a • 𝟙 (typical r α) = ((f ≫ π₀) ≫ c.π j) ≫ e.inv := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hj ((cancel_mono e.inv).1 (ha.symm.trans zero_comp.symm))
  refine ⟨a⁻¹ • (π₀ ≫ c.π j ≫ e.inv), ?_⟩
  rw [Linear.comp_smul]
  simp only [← Category.assoc]
  rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

/-- If `β` and `α + β` are not integers, `V_α ⊗ V_β` is the direct sum of the modules
`V_(α + β + r - 1 - 2 k)`, `k < r`. -/
theorem nonempty_typical_tensor_decomposition {α β : ℂ} (hβ : ∀ n : ℤ, β ≠ n)
    (hαβ : ∀ n : ℤ, α + β ≠ n) :
    ∃ b : Bicone fun k : Fin r => typical r (α + β + r - 1 - 2 * (k : ℕ)),
      b.pt = typical r α ⊗ typical r β ∧ Nonempty b.IsBilimit := by
  have hr : 0 < r := NeZero.pos r
  let c : Fin r → ℂ := fun k => α + β + r - 1 - 2 * (k : ℕ)
  have hc : ∀ k, ∀ n : ℤ, c k ≠ n := fun k n h =>
    hαβ (n - r + 1 + 2 * (k : ℕ)) (by push_cast; linear_combination h)
  have hsum : ∀ n : ℤ, α + β + r - 1 ≠ n := fun n h =>
    hαβ (n - r + 1) (by push_cast; linear_combination h)
  have hdeg : hasDegree r (((α + β + r - 1) + r - 1 : ℂ) : ℂ ⧸ _) (typical r α ⊗ typical r β) := by
    rw [show (((α + β + r - 1) + r - 1 : ℂ)) = (α + r - 1) + (β + r - 1) by ring,
      QuotientAddGroup.mk_add]
    exact isGrading.tensor_mem (hasDegree_typical α) (hasDegree_typical β)
  obtain ⟨n, γ, b, hb, ⟨hb'⟩, hγ⟩ :=
    exists_typical_decomposition' hr (mk_notMem_range hsum) hdeg
  have hone : ∀ k, Module.finrank ℂ (typical r (c k) ⟶ b.pt) = 1 := fun k => by
    rw [hb]
    exact finrank_hom_typical_tensor hβ hαβ (-(k : ℕ)) (by push_cast; ring)
  have hne : ∀ i, b.ι i ≠ 0 := fun i h0 => by
    refine one_ne_zero (α := ℂ) ((isSimple_typical hr (hγ i).1).1
      (show (1 : ℂ) • 𝟙 (typical r (γ i)) = (0 : ℂ) • 𝟙 _ by
        rw [← bicone_ι_π_self b i, h0, zero_comp, smul_zero, smul_zero]))
  -- every summand is one of the `r` classes
  have hclass : ∀ i, ∃ k, Nonempty (typical r (c k) ≅ typical r (γ i)) := fun i => by
    obtain ⟨m, hm⟩ := (AddSubgroup.mem_zmultiples_iff).1 (QuotientAddGroup.eq.1 (hγ i).2)
    rw [zsmul_eq_mul] at hm
    obtain ⟨k, ⟨l, hl⟩, -⟩ := existsUnique_shift hr 0 m
    exact ⟨k, (nonempty_typical_iso_iff hr (hγ i).1).2 ⟨-l, by
      push_cast
      simp only [c]
      linear_combination hm - hl⟩⟩
  -- and every class occurs exactly once
  have hex : ∀ k, ∃! i, Nonempty (typical r (c k) ≅ typical r (γ i)) := fun k => by
    obtain ⟨F, hF, hgen⟩ := finrank_eq_one_iff'.1 (hone k)
    refine existsUnique_of_exists_of_unique ?_ fun i j hi hj => ?_
    · by_contra! h
      refine hF ?_
      rw [← Category.comp_id F, ← IsBilimit.total hb', Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : F ≫ b.π i = 0 := by
        by_contra h0
        exact (h i).false (nonempty_iso_of_hom_ne_zero (hγ i).1 h0).some
      rw [← Category.assoc, h0, zero_comp]
    · by_contra hij
      obtain ⟨⟨e⟩, ⟨e'⟩⟩ := hi, hj
      obtain ⟨s, hs⟩ := hgen (e.hom ≫ b.ι i)
      obtain ⟨t, ht⟩ := hgen (e'.hom ≫ b.ι j)
      have hs0 : s • (F ≫ b.π j) = 0 := by
        rw [← Linear.smul_comp, hs, Category.assoc, b.ι_π, dif_neg hij, comp_zero]
      have ht0 : t • (F ≫ b.π j) = e'.hom := by
        rw [← Linear.smul_comp, ht, Category.assoc, bicone_ι_π_self, Category.comp_id]
      rcases smul_eq_zero.1 hs0 with h | h
      · rw [h, zero_smul] at hs
        exact hne i ((cancel_epi e.hom).1 (hs.symm.trans comp_zero.symm))
      · rw [h, smul_zero] at ht0
        refine hne j ((cancel_epi e'.hom).1 ?_)
        rw [← ht0, zero_comp, zero_comp]
  choose σ hσ hσu using hex
  have hbij : Function.Bijective σ := by
    refine ⟨fun k k' h => ?_, fun i => ?_⟩
    · obtain ⟨e⟩ := hσ k
      obtain ⟨e'⟩ := hσ k'
      obtain ⟨m, hm⟩ := (nonempty_typical_iso_iff (r := r) hr (hc k')).1
        ⟨(h ▸ e) ≪≫ e'.symm⟩
      obtain ⟨k₀, -, hu⟩ := existsUnique_shift hr 0 (k : ℕ)
      refine (hu k ⟨0, by push_cast; ring⟩).trans (hu k' ⟨m, ?_⟩).symm
      simp only [c] at hm
      push_cast
      linear_combination hm
    · obtain ⟨k, hk⟩ := hclass i
      exact ⟨k, ((hσu k) i hk).symm⟩
  let e : ∀ k, typical r (c k) ≅ typical r (γ (σ k)) := fun k => (hσ k).some
  refine ⟨{ pt := b.pt, π := fun k => b.π (σ k) ≫ (e k).inv,
            ι := fun k => (e k).hom ≫ b.ι (σ k), ι_π := fun k k' => ?_ }, hb,
    ⟨isBilimitOfTotal _ ?_⟩⟩
  · by_cases hkk : k = k'
    · subst hkk
      rw [dif_pos rfl, eqToHom_refl, Category.assoc, ← Category.assoc (b.ι _), bicone_ι_π_self,
        Category.id_comp, Iso.hom_inv_id]
    · rw [dif_neg hkk, Category.assoc, ← Category.assoc (b.ι _), b.ι_π,
        dif_neg fun h => hkk (hbij.1 h), zero_comp, comp_zero]
  · change ∑ k, (b.π (σ k) ≫ (e k).inv) ≫ (e k).hom ≫ b.ι (σ k) = 𝟙 b.pt
    refine Eq.trans ?_ (IsBilimit.total hb')
    refine Fintype.sum_bijective σ hbij _ _ fun k => ?_
    simp

omit [NeZero r] in
/-- The pivotal element has trace zero on a typical module: for `r ≥ 2` the quantum dimension of
`V_α` vanishes. -/
theorem trace_Kinv_pow_typical (hr : 2 ≤ r) (α : ℂ) :
    LinearMap.trace ℂ (typical r α).obj.V
      ((typical r α).obj.ρ (QuantumSlTwo.Kinv (rootQ r) ^ (r - 1))) = 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := toUnrolled_generators (q := rootQ r)
  let w : Fin r → ℂ := fun j => CGP.qPow r (-(α + r - 1 - 2 * (j : ℕ)))
  let T : Module.End ℂ (Fin r → ℂ) := Matrix.toLinAlgEquiv' (Matrix.diagonal w)
  have hK : (typical r α).obj.ρ (QuantumSlTwo.Kinv (rootQ r)) = T := by
    change (UnrolledSl2.typicalModule r α).obj.ρ (toUnrolled (rootQ r) _) = _
    rw [h4]
    exact UnrolledSl2.highestWeightRep_Kinv ..
  have hpow : (typical r α).obj.ρ (QuantumSlTwo.Kinv (rootQ r) ^ (r - 1)) =
      Matrix.toLinAlgEquiv' (Matrix.diagonal fun j => w j ^ (r - 1)) := by
    refine (map_pow _ _ _).trans ((congrArg (· ^ (r - 1)) hK).trans ?_)
    change T ^ (r - 1) = _
    rw [show T = Matrix.toLinAlgEquiv' (Matrix.diagonal w) from rfl, ← map_pow,
      Matrix.diagonal_pow]
    rfl
  refine (congrArg (LinearMap.trace ℂ (Fin r → ℂ)) hpow).trans ?_
  rw [show (Matrix.toLinAlgEquiv' (Matrix.diagonal fun j => w j ^ (r - 1)) :
      Module.End ℂ (Fin r → ℂ)) = Matrix.toLin' (Matrix.diagonal fun j => w j ^ (r - 1)) from rfl,
    Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
  set ζ : ℂ := CGP.qPow r 2 ^ (r - 1)
  have hgeo : ∀ j : Fin r, w j ^ (r - 1) =
      CGP.qPow r (-(α + r - 1)) ^ (r - 1) * ζ ^ (j : ℕ) := fun j => by
    have h2j : CGP.qPow r (2 * ((j : ℕ) : ℂ)) = CGP.qPow r 2 ^ (j : ℕ) := by
      rw [CGP.qPow_eq_exp, CGP.qPow_eq_exp, ← Complex.exp_nat_mul]
      ring_nf
    simp only [w]
    rw [show -(α + r - 1 - 2 * ((j : ℕ) : ℂ)) = -(α + r - 1) + 2 * ((j : ℕ) : ℂ) by ring,
      ← CGP.qPow_mul_qPow, h2j, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ)]
  rw [Finset.sum_congr rfl fun j _ => hgeo j, ← Finset.mul_sum]
  have hζr : ζ ^ r = 1 := by
    have h := (rootQ_sq_pow_eq_one (r := r) (by omega)).1
    rw [show ζ = ((rootQ r : ℂ) ^ 2) ^ (r - 1) from ?_, ← pow_mul, mul_comm, pow_mul, h, one_pow]
    simp only [ζ]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, CGP.qPow_natCast_eq_pow]
    rfl
  have hζ : ζ ≠ 1 := by
    intro h
    simp only [ζ, CGP.qPow_eq_exp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    field_simp at hm
    have h3 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) * m := by exact_mod_cast hm
    have h4 : (r : ℤ) ∣ ((r - 1 : ℕ) : ℤ) := ⟨m, h3⟩
    exact absurd (Int.le_of_dvd (by omega) h4) (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j), geom_sum_eq hζ, hζr, sub_self, zero_div,
    mul_zero]

end WeightRep

end SemiRestricted

end QuantumGroup
