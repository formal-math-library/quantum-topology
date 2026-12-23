/-
A torus band in a connected sum.
-/
import Canon.Lemmas.Manifold3.CliffordBand
import Canon.Lemmas.TopManifold.Boundary

/-!
# A torus band in a connected sum

In a connected sum of two spaces along punctured charts a torus round the punctured ball has as
complement the two summands, each without a solid torus of revolution in its chart.

## Main results

* `CliffordBand.isOpenEmbedding_sumBand`: the bicollar of the torus.
* `CliffordBand.sumBand_notMem_boundary`: it is off the boundary.
* `CliffordBand.nonempty_homeomorph_compl_sumBand`: its complement.
* `CliffordBand.exists_homeomorph_image_revolution`: the inner solid torus as a standard one.
-/

open Set Topology EuclideanGeometry

noncomputable section

namespace CliffordBand

/-- The inner solid torus, of level less than one half. -/
def core : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | level u < 1 / 2}

theorem isOpen_core : IsOpen core :=
  isOpen_Iio.preimage continuous_level

theorem zero_mem_core : (0 : EuclideanSpace ℝ (Fin 3)) ∈ core :=
  show level 0 < 1 / 2 by rw [level_zero]; norm_num

theorem ne_zero_of_mem_between {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ between) :
    u ≠ 0 := fun e => by
  subst e
  exact lt_irrefl _ (level_zero ▸ hu.1 : (-1 : ℝ) < -1)

/-- The inner solid torus is the image of the standard solid torus of revolution with radii two
and one under a homeomorphism of space. -/
theorem exists_homeomorph_image_revolution :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
    h '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1} = core := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hc : (0 : ℝ) < 2 - √3 := by nlinarith
  let a : ℝ → ℝ := fun ρ => (2 - √3 + √3 * (max ρ 1 - 1)) / max ρ 1
  let b : ℝ → ℝ := fun ρ => (1 + (max ρ (2 - √3) - (2 - √3)) / √3) / max ρ (2 - √3)
  have ha : ∀ ρ, 0 < a ρ := fun ρ => div_pos
    (add_pos_of_pos_of_nonneg hc (mul_nonneg hs.le (sub_nonneg.2 (le_max_right _ _))))
    (lt_max_of_lt_right one_pos)
  have hb : ∀ ρ, 0 < b ρ := fun ρ => div_pos
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.2 (le_max_right _ _)) hs.le))
    (lt_max_of_lt_right hc)
  have haz : ∀ z, 1 ≤ z → a z * z = 2 - √3 + √3 * (z - 1) := fun z hz => by
    have : z ≠ 0 := by linarith
    simp [a, max_eq_left hz, this]
  have hbz : ∀ z, 2 - √3 ≤ z → b z * z = 1 + (z - (2 - √3)) / √3 := fun z hz => by
    have : z ≠ 0 := by linarith
    simp [b, max_eq_left hz, this]
  have hab : ∀ ρ, b (a ρ * ρ) * a ρ = 1 := by
    intro ρ
    rcases le_or_gt ρ 1 with h | h
    · have e : a ρ = 2 - √3 := by simp [a, max_eq_right h]
      have hle : a ρ * ρ ≤ 2 - √3 := by rw [e]; exact mul_le_of_le_one_right hc.le h
      have e2 : b (a ρ * ρ) = 1 / (2 - √3) := by simp [b, max_eq_right hle]
      rw [e2, e, one_div_mul_cancel hc.ne']
    · refine mul_right_cancel₀ (show ρ ≠ 0 by linarith) ?_
      have e := haz ρ h.le
      rw [mul_assoc, hbz _ (by rw [e]; nlinarith), e]
      field_simp
      ring
  have hba : ∀ ρ, a (b ρ * ρ) * b ρ = 1 := by
    intro ρ
    rcases le_or_gt ρ (2 - √3) with h | h
    · have e : b ρ = 1 / (2 - √3) := by simp [b, max_eq_right h]
      have hle : b ρ * ρ ≤ 1 := by rw [e, div_mul_eq_mul_div, one_mul, div_le_one hc]; exact h
      have e2 : a (b ρ * ρ) = 2 - √3 := by simp [a, max_eq_right hle]
      rw [e2, e, mul_one_div_cancel hc.ne']
    · refine mul_right_cancel₀ (show ρ ≠ 0 by linarith) ?_
      have e := hbz ρ h.le
      have h1 : 0 ≤ (ρ - (2 - √3)) / √3 := div_nonneg (by linarith) hs.le
      rw [mul_assoc, haz _ (by linarith), e]
      field_simp
      ring
  have hρ : ∀ {k : ℝ}, 0 < k → ∀ p q : ℝ, √((k * p) ^ 2 + (k * q) ^ 2) = k * √(p ^ 2 + q ^ 2) :=
    fun {k} hk p q => by
      rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  let h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![a √(x 0 ^ 2 + x 1 ^ 2) * x 0 - 1,
        a √(x 0 ^ 2 + x 1 ^ 2) * x 1, √3 * x 2]
      invFun := fun u => WithLp.toLp 2 ![b √((u 0 + 1) ^ 2 + u 1 ^ 2) * (u 0 + 1),
        b √((u 0 + 1) ^ 2 + u 1 ^ 2) * u 1, u 2 / √3]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [hρ (ha _), ← mul_assoc, hab, hs.ne']
      right_inv := fun u => by
        ext i
        fin_cases i <;> simp [hρ (hb _), ← mul_assoc, hba, mul_div_cancel₀ _ hs.ne']
      continuous_toFun := by
        have : Continuous a := Continuous.div (by fun_prop) (by fun_prop) fun ρ =>
          (lt_max_of_lt_right one_pos).ne'
        fun_prop
      continuous_invFun := by
        have : Continuous b := Continuous.div (by fun_prop) (by fun_prop) fun ρ =>
          (lt_max_of_lt_right hc).ne'
        fun_prop }
  have key : ∀ x, h x ∈ core ↔ (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1 := by
    intro x
    rw [core, mem_ofPred_eq, level_lt_half_iff]
    simp only [h, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_add_cancel]
    rw [hρ (ha _), mul_pow √3, h3]
    generalize √(x 0 ^ 2 + x 1 ^ 2) = ρ
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · have e : a ρ = 2 - √3 := by simp [a, max_eq_right hρ1]
      have : (2 - √3) * ρ ≤ 2 - √3 := mul_le_of_le_one_right hc.le hρ1
      rw [e]
      exact iff_of_false (by nlinarith) (by nlinarith)
    · have e : a ρ * ρ - 2 = √3 * (ρ - 2) := by rw [haz ρ hρ1.le]; ring
      rw [e, mul_pow, h3]
      constructor <;> intro h <;> linarith
  refine ⟨h, ?_⟩
  ext u
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).2 hx, fun hu =>
    ⟨h.symm u, (key _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply u⟩⟩

variable {M₁ M₂ P : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace P]

/-- The bicollar of a torus in the punctured ball of a sum. -/
def sumBand (i₁ : EuclideanSpace ℝ (Fin 3) → M₁) (j₁ : M₁ → P) (p : (Circle × Circle) × ℝ) : P :=
  j₁ (i₁ (band p).1)

variable {i₁ : EuclideanSpace ℝ (Fin 3) → M₁} {i₂ : EuclideanSpace ℝ (Fin 3) → M₂}
  {j₁ : M₁ → P} {j₂ : M₂ → P}

/-- The punctured ball in the sum is an open embedding of the punctured space. -/
theorem isOpenEmbedding_puncturedBall (hi₁ : IsOpenEmbedding i₁)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set M₁).domRestrict j₁)) :
    IsOpenEmbedding (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))).domRestrict (j₁ ∘ i₁)) := by
  have h : IsOpenEmbedding fun u : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
      (⟨i₁ u, fun e => u.2 (hi₁.injective e)⟩ : ({i₁ 0}ᶜ : Set M₁)) := by
    refine IsOpenEmbedding.of_isEmbedding_isOpenMap
      ((hi₁.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict {i₁ 0}ᶜ
        fun u : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) => fun e => u.2 (hi₁.injective e))
        fun V hV => ?_
    refine ⟨i₁ '' (Subtype.val '' V), hi₁.isOpenMap _ ?_, ?_⟩
    · exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _ hV
    · ext ⟨y, hy⟩
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
        exact ⟨u, hu, Subtype.ext e⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨_, ⟨u, hu, rfl⟩, congrArg Subtype.val e⟩
  exact hj₁.comp h

theorem isOpenEmbedding_sumBand (hi₁ : IsOpenEmbedding i₁)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set M₁).domRestrict j₁)) :
    IsOpenEmbedding (sumBand i₁ j₁) := by
  let f : between → ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun u =>
    ⟨u.1, ne_zero_of_mem_between u.2⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_comp _
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal isOpen_between.isOpenEmbedding_subtypeVal
  exact (isOpenEmbedding_puncturedBall hi₁ hj₁).comp (hf.comp band.isOpenEmbedding)

theorem sumBand_notMem_boundary (hi₁ : IsOpenEmbedding i₁)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set M₁).domRestrict j₁)) (p : (Circle × Circle) × ℝ) :
    sumBand i₁ j₁ p ∉ TopManifold.boundary 3 P := by
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (isOpenEmbedding_puncturedBall hi₁ hj₁)
    (x := ⟨(band p).1, ne_zero_of_mem_between (band p).2⟩)
  have h' := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))).isOpenEmbedding_subtypeVal
    (x := ⟨(band p).1, ne_zero_of_mem_between (band p).2⟩)
  rw [TopManifold.boundary_eq_empty_of_chartedSpace, mem_empty_iff_false, false_iff] at h'
  exact fun hp => h' (h.1 hp)

omit [TopologicalSpace M₁] [TopologicalSpace P] in
/-- The band is the image of the middle levels. -/
theorem image_sumBand : sumBand i₁ j₁ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
    (j₁ ∘ i₁) '' {u | |level u| < 1 / 2} := by
  rw [← image_band, image_image]
  rfl

/-- **The complement of the torus band in a sum**: the summands, each without a solid torus of
revolution in its chart, the second after the linear map. -/
theorem nonempty_homeomorph_compl_sumBand [CompactSpace M₁] [CompactSpace M₂] [T2Space P]
    (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set M₁).domRestrict j₁))
    (hj₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set M₂).domRestrict j₂))
    (hcov : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hmatch : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (inversion 0 1 x))) :
    Nonempty (((i₁ '' core)ᶜ : Set M₁) ⊕ (((i₂ ∘ flip.symm) '' core)ᶜ : Set M₂) ≃ₜ
      ((sumBand i₁ j₁ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ : Set P)) := by
  set e₂ := i₂ ∘ flip.symm
  have he₂ : IsOpenEmbedding e₂ := hi₂.comp flip.symm.isOpenEmbedding
  have hflip0 : flip.symm (0 : EuclideanSpace ℝ (Fin 3)) = 0 := flip.symm_apply_eq.2 flip_zero.symm
  have h1 : ∀ {y}, y ∉ i₁ '' core → y ∈ ({i₁ 0}ᶜ : Set M₁) := fun hy e =>
    hy ⟨0, zero_mem_core, (mem_singleton_iff.1 e).symm⟩
  have h2 : ∀ {y}, y ∉ e₂ '' core → y ∈ ({i₂ 0}ᶜ : Set M₂) := fun hy e =>
    hy ⟨0, zero_mem_core, (congrArg i₂ hflip0).trans (mem_singleton_iff.1 e).symm⟩
  have inj₁ : InjOn j₁ {i₁ 0}ᶜ := injOn_iff_injective.2 hj₁.injective
  have inj₂ : InjOn j₂ {i₂ 0}ᶜ := injOn_iff_injective.2 hj₂.injective
  have hinv : ∀ {u : EuclideanSpace ℝ (Fin 3)}, u ≠ 0 → inversion 0 1 u ≠ 0 := fun hu e =>
    hu (by rwa [inversion_eq_center one_ne_zero] at e)
  have hlev : ∀ {u : EuclideanSpace ℝ (Fin 3)}, u ≠ 0 → level (flip (inversion 0 1 u)) = -level u :=
      fun {u} hu => by
    have := level_inversion (hinv hu)
    rw [inversion_inversion _ one_ne_zero] at this
    linarith
  have hmeet : ∀ {u : EuclideanSpace ℝ (Fin 3)}, u ≠ 0 →
      (i₂ (inversion 0 1 u) ∈ e₂ '' core ↔ -level u < 1 / 2) := by
    intro u hu
    constructor
    · rintro ⟨v, hv, e⟩
      have : v = flip (inversion 0 1 u) := by
        rw [← hi₂.injective e, flip.apply_symm_apply]
      rw [← hlev hu, ← this]
      exact hv
    · intro h
      exact ⟨flip (inversion 0 1 u), by rwa [core, mem_ofPred_eq, hlev hu],
        congrArg i₂ (flip.symm_apply_apply _)⟩
  rw [image_sumBand]
  have hside₁ : ∀ y ∉ i₁ '' core, j₁ y ∉ (j₁ ∘ i₁) '' {u | |level u| < 1 / 2} := by
    rintro y hy ⟨u, hu, e⟩
    have hu0 : u ≠ 0 := fun h => by subst h; simp [level_zero] at hu; norm_num at hu
    have := inj₁ (fun h => hu0 (hi₁.injective h)) (h1 hy) e
    exact hy ⟨u, (le_abs_self (level u)).trans_lt hu, this⟩
  have hside₂ : ∀ y ∉ e₂ '' core, j₂ y ∉ (j₁ ∘ i₁) '' {u | |level u| < 1 / 2} := by
    rintro y hy ⟨u, hu, e⟩
    have hu0 : u ≠ 0 := fun h => by subst h; simp [level_zero] at hu; norm_num at hu
    rw [Function.comp_apply, hmatch u hu0] at e
    have := inj₂ (fun h => hinv hu0 (hi₂.injective h)) (h2 hy) e
    exact hy (this ▸ (hmeet hu0).2 ((neg_le_abs (level u)).trans_lt hu))
  let f : ((i₁ '' core)ᶜ : Set M₁) ⊕ ((e₂ '' core)ᶜ : Set M₂) →
      (((j₁ ∘ i₁) '' {u | |level u| < 1 / 2})ᶜ : Set P) :=
    Sum.elim (fun y => ⟨j₁ y.1, hside₁ y.1 y.2⟩) (fun y => ⟨j₂ y.1, hside₂ y.1 y.2⟩)
  have hcross : ∀ (y : ((i₁ '' core)ᶜ : Set M₁)) (y' : ((e₂ '' core)ᶜ : Set M₂)),
      j₁ y.1 ≠ j₂ y'.1 := by
    intro y y' e
    obtain ⟨_, ⟨u, hu0, rfl⟩, hu⟩ :=
      hinter.subset ⟨mem_image_of_mem j₁ (h1 y.2), e ▸ mem_image_of_mem j₂ (h2 y'.2)⟩
    have hu0' : u ≠ 0 := hu0
    have e1 : i₁ u = y.1 := inj₁ (fun h => hu0' (hi₁.injective h)) (h1 y.2) hu
    rw [← e1, hmatch u hu0'] at e
    have e2 := inj₂ (fun h => hinv hu0' (hi₂.injective h)) (h2 y'.2) e
    have a : ¬ level u < 1 / 2 := fun h => y.2 ⟨u, h, e1⟩
    have b : ¬ -level u < 1 / 2 := fun h => y'.2 (e2 ▸ (hmeet hu0').2 h)
    linarith
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (y | y) (y' | y') e
      · exact congrArg Sum.inl (Subtype.ext (inj₁ (h1 y.2) (h1 y'.2) (congrArg Subtype.val e)))
      · exact absurd (congrArg Subtype.val e) (hcross y y')
      · exact absurd (congrArg Subtype.val e).symm (hcross y' y)
      · exact congrArg Sum.inr (Subtype.ext (inj₂ (h2 y.2) (h2 y'.2) (congrArg Subtype.val e)))
    · rintro ⟨x, hx⟩
      rcases hcov.symm.subset (mem_univ x) with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · by_cases hc : y ∈ i₁ '' core
        · obtain ⟨u, hu, rfl⟩ := hc
          have hu0 : u ≠ 0 := fun h => hy (h ▸ rfl)
          refine ⟨Sum.inr ⟨i₂ (inversion 0 1 u), fun h => hx ⟨u, ?_, rfl⟩⟩,
            Subtype.ext (hmatch u hu0).symm⟩
          show |level u| < 1 / 2
          exact abs_lt.2 ⟨by linarith [(hmeet hu0).1 h], hu⟩
        · exact ⟨Sum.inl ⟨y, hc⟩, rfl⟩
      · by_cases hc : y ∈ e₂ '' core
        · obtain ⟨v, hv, rfl⟩ := hc
          have hv0 : flip.symm v ≠ 0 := fun h => hy (congrArg i₂ h)
          have hu0 := hinv hv0
          have he : inversion 0 1 (inversion 0 1 (flip.symm v)) = flip.symm v :=
            inversion_inversion _ one_ne_zero _
          refine ⟨Sum.inl ⟨i₁ (inversion 0 1 (flip.symm v)), fun h => hx ?_⟩, ?_⟩
          · obtain ⟨u, hu, e⟩ := h
            obtain rfl := hi₁.injective e
            refine ⟨_, (abs_lt.2 ⟨?_, hu⟩ :
              |level (inversion 0 1 (flip.symm v))| < 1 / 2),
              (hmatch _ hu0).trans (congrArg (j₂ ∘ i₂) he)⟩
            have := hlev hu0
            rw [he, flip.apply_symm_apply] at this
            linarith [show level v < 1 / 2 from hv]
          · exact Subtype.ext ((hmatch _ hu0).trans (congrArg (j₂ ∘ i₂) he))
        · exact ⟨Sum.inr ⟨y, hc⟩, rfl⟩
  have : CompactSpace ((i₁ '' core)ᶜ : Set M₁) :=
    isCompact_iff_compactSpace.1 (hi₁.isOpenMap _ isOpen_core).isClosed_compl.isCompact
  have : CompactSpace ((e₂ '' core)ᶜ : Set M₂) :=
    isCompact_iff_compactSpace.1 (he₂.isOpenMap _ isOpen_core).isClosed_compl.isCompact
  have hf : Continuous f := Continuous.sumElim
    (Continuous.subtype_mk ((hj₁.continuous).comp
      (continuous_subtype_val.subtype_mk fun y => h1 y.2)) _)
    (Continuous.subtype_mk ((hj₂.continuous).comp
      (continuous_subtype_val.subtype_mk fun y => h2 y.2)) _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf⟩

end CliffordBand

end
