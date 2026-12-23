import Canon.NumberTheory.ModularForms.ModularSymbols.WeightTwo
import Canon.NumberTheory.ModularForms.ModularSymbols.WeightTwo.Sanity

open Matrix CongruenceSubgroup ModularCurve OnePoint ExtendedUpperHalfPlane CategoryTheory
  CategoryTheory.Limits AlgebraicTopology UpperHalfPlane
open scoped MatrixGroups

noncomputable section
namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.WeightTwo

/-- Clamping to `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min x 1)

lemma clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left _ _
lemma clamp_le_one (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  simp [clamp, h0, h1]
lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The convex combination `(1 - l) z + l w` in `ℍ`, `l` clamped to `[0, 1]`. -/
def cc (l : ℝ) (z w : ℍ) : ℍ :=
  ⟨(1 - clamp l : ℝ) * (z : ℂ) + (clamp l : ℝ) * w, by
    have h0 := clamp_nonneg l; have h1 := clamp_le_one l
    have hz := z.im_pos; have hw := w.im_pos
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, coe_im]
    rcases le_total z.im w.im with h | h <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]⟩

lemma coe_cc (l : ℝ) (z w : ℍ) : (cc l z w : ℂ) = (1 - clamp l : ℝ) * (z : ℂ) + (clamp l : ℝ) * w :=
  rfl

lemma continuous_cc {X : Type*} [TopologicalSpace X] {l : X → ℝ} {z w : X → ℍ}
    (hl : Continuous l) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => cc (l x) (z x) (w x) := by
  refine isEmbedding_coe.continuous_iff.mpr ?_
  simp only [Function.comp_def, coe_cc]
  have := continuous_clamp.comp hl
  have hz' := UpperHalfPlane.continuous_coe.comp hz
  have hw' := UpperHalfPlane.continuous_coe.comp hw
  simp only [Function.comp_def] at this hz' hw'
  fun_prop

/-- `w + i max(u, 0)`. -/
def vs (w : ℍ) (u : ℝ) : ℍ :=
  ⟨(w : ℂ) + (max u 0 : ℝ) * Complex.I, by
    have := w.im_pos
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, mul_one, coe_im]
    positivity⟩

lemma coe_vs (w : ℍ) (u : ℝ) : (vs w u : ℂ) = (w : ℂ) + (max u 0 : ℝ) * Complex.I := rfl

lemma vs_zero (w : ℍ) : vs w 0 = w := by ext; simp [coe_vs]

lemma im_vs (w : ℍ) (u : ℝ) : (vs w u).im = w.im + max u 0 := by
  change ((w : ℂ) + (max u 0 : ℝ) * Complex.I).im = _
  simp

lemma vadd_vs (n : ℝ) (w : ℍ) (u : ℝ) : n +ᵥ vs w u = vs (n +ᵥ w) u := by
  ext; simp only [coe_vadd, coe_vs]; ring

lemma continuous_smul_SL (h : SL(2, ℤ)) : Continuous fun z : ℍ => h • z := by
  exact continuous_const_smul (h : GL (Fin 2) ℝ)

/-- Horoball lemma: `h` maps `{Im w > T}` into the horoball of parameter `t` at `h ∞`. -/
lemma exists_smul_mem_horoball (h : SL(2, ℤ)) {t : ℝ} (ht : 0 < t) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w : ℍ, T < w.im → h • w ∈ horoball (h • (∞ : OnePoint ℚ)) t := by
  have hinf : h • (∞ : OnePoint ℚ) = SpecialLinearGroup.mapGL ℚ h • (∞ : OnePoint ℚ) := rfl
  rw [hinf, smul_infty_eq_ite]
  by_cases hc : h 1 0 = 0
  · have hc' : (SpecialLinearGroup.mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by simp [hc]
    rw [if_pos hc']
    refine ⟨t, ht.le, fun w hw => ?_⟩
    change t < (h • w).im
    have hdet := h.det_coe
    rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hw' : ((h • w : ℍ) : ℂ) = ((h 0 0 : ℂ) * w + h 0 1) / (h 1 1 : ℂ) := by
      rw [coe_specialLinearGroup_apply]; simp [hc]
    rw [← coe_im, hw']
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
      simp [ha, hd, hw, Complex.div_im]
  · have hc' : (SpecialLinearGroup.mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ≠ 0 := by simp [hc]
    rw [if_neg hc']
    have hcR : (h 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    refine ⟨1 / (2 * t * (h 1 0 : ℝ) ^ 2), by positivity, fun w hw => ?_⟩
    have hdet := h.det_coe
    rw [det_fin_two] at hdet
    set a : ℝ := ((h 0 0 : ℤ) : ℝ)
    set b : ℝ := ((h 0 1 : ℤ) : ℝ)
    set c : ℝ := ((h 1 0 : ℤ) : ℝ)
    set d : ℝ := ((h 1 1 : ℤ) : ℝ)
    have hdetR : a * d - b * c = 1 := by
      simp only [a, b, c, d]; exact_mod_cast hdet
    have hv : (c : ℂ) * w + d ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, coe_im, Complex.zero_im] at this
      exact mul_ne_zero hcR w.im_pos.ne' this
    change dist ((h • w : ℍ) : ℂ) (((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) : ℂ) + t * Complex.I) < t
    have hq : ((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) : ℂ) = (a : ℂ) / c := by
      simp [a, c]
    have hx : ((h • w : ℍ) : ℂ) - ((((h 0 0 : ℚ) / (h 1 0 : ℚ)) : ℚ) + t * Complex.I) =
        -(1 + t * Complex.I * c * (c * w + d)) / (c * (c * w + d)) := by
      rw [coe_specialLinearGroup_apply, hq]
      have hc'' : (c : ℂ) ≠ 0 := by exact_mod_cast hcR
      simp only [algebraMap_int_eq, eq_intCast]
      change ((a : ℂ) * w + b) / ((c : ℂ) * w + d) - ((a : ℂ) / c + t * Complex.I) = _
      rw [eq_div_iff (mul_ne_zero hc'' hv), sub_mul]
      have e1 : ((a : ℂ) * w + b) / (c * w + d) * (c * (c * w + d)) = (a * w + b) * c := by
        rw [mul_left_comm, div_mul_cancel₀ _ hv, mul_comm]
      have e2 : ((a : ℂ) / c + t * Complex.I) * (c * (c * w + d)) =
          (a + t * Complex.I * c) * (c * w + d) := by
        field_simp
      rw [e1, e2]
      have : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdetR
      linear_combination (-1 : ℂ) * this
    rw [Complex.dist_eq, hx, norm_div, div_lt_iff₀ (norm_pos_iff.2 (mul_ne_zero
      (by exact_mod_cast hcR) hv)), norm_neg]
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, mul_pow, Complex.sq_norm]
    have hy := w.im_pos
    have key : 1 < 2 * t * c ^ 2 * w.im := by
      rw [div_lt_iff₀ (by positivity)] at hw; linarith
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, coe_re,
      coe_im, Complex.one_re, Complex.one_im]
    nlinarith [sq_nonneg (c * w.re + d), sq_nonneg c,
      mul_pos (mul_pos ht ht) (sq_pos_of_ne_zero hcR)]

lemma isOpen_horoball (α : OnePoint ℚ) (t : ℝ) : IsOpen (horoball α t) := by
  cases α with
  | infty => exact isOpen_lt continuous_const UpperHalfPlane.continuous_im
  | coe q => exact isOpen_lt (continuous_dist.comp₂ UpperHalfPlane.continuous_coe
      continuous_const) continuous_const

lemma continuous_ofUpperHalfPlane : Continuous (ofUpperHalfPlane : ℍ → ExtendedUpperHalfPlane) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s (⟨U, hU, rfl⟩ | ⟨α, t, -, rfl⟩)
  · change IsOpen (Sum.inl ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)))
    rwa [Set.preimage_image_eq _ Sum.inl_injective]
  · change IsOpen (Sum.inl ⁻¹' (insert (Sum.inr α)
      (Sum.inl '' UpperHalfPlane.horoball α t) : Set (ℍ ⊕ OnePoint ℚ)))
    rw [show (Sum.inl ⁻¹' (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) :
      Set (ℍ ⊕ OnePoint ℚ))) = UpperHalfPlane.horoball α t by ext; simp]
    exact isOpen_horoball α t

/-- The point `h (w + i s / (1 - s))` of `ℍ*` for `s < 1`, and the cusp `h ∞` for `s ≥ 1`: as
`s → 1` it runs up the vertical ray above `w` and then through `h` into the cusp `h ∞`. -/
def lift (h : SL(2, ℤ)) (s : ℝ) (w : ℍ) : ExtendedUpperHalfPlane :=
  if s < 1 then ofUpperHalfPlane (h • vs w (s / (1 - s))) else cusp (h • ∞)

lemma continuous_lift {X : Type*} [TopologicalSpace X] (h : SL(2, ℤ)) {s : X → ℝ} {B : X → ℍ}
    (hs : Continuous s) (hB : Continuous B) : Continuous fun x => lift h (s x) (B x) := by
  have hU : IsOpen {x | s x < 1} := isOpen_lt hs continuous_const
  have hq : ContinuousOn (fun x => s x / (1 - s x)) {x | s x < 1} :=
    hs.continuousOn.div (continuous_const.sub hs).continuousOn
      (fun x hx => sub_ne_zero.2 (ne_of_gt hx))
  have hf : ContinuousOn (fun x => h • vs (B x) (s x / (1 - s x))) {x | s x < 1} := by
    refine (continuous_smul_SL h).comp_continuousOn ?_
    refine isEmbedding_coe.continuousOn_iff.2 ?_
    simp only [Function.comp_def, coe_vs]
    exact (UpperHalfPlane.continuous_coe.comp hB).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_id.max continuous_const).comp_continuousOn hq)).mul
        continuousOn_const)
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ (⟨U, hU', rfl⟩ | ⟨α, t, ht, rfl⟩)
  · have : (fun x => lift h (s x) (B x)) ⁻¹' (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)) =
        {x | s x < 1} ∩ (fun x => h • vs (B x) (s x / (1 - s x))) ⁻¹' U := by
      ext x
      change (lift h (s x) (B x) : ℍ ⊕ OnePoint ℚ) ∈ (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ)) ↔
        s x < 1 ∧ h • vs (B x) (s x / (1 - s x)) ∈ U
      by_cases h1 : s x < 1
      · rw [lift, if_pos h1]; simp only [h1, true_and]; exact Sum.inl_injective.mem_set_image
      · rw [lift, if_neg h1]; simp only [h1, false_and, iff_false]
        rintro ⟨z, -, hz⟩; exact Sum.inl_ne_inr hz
    rw [this]; exact hf.isOpen_inter_preimage hU hU'
  · have hO := hf.isOpen_inter_preimage hU (isOpen_horoball α t)
    by_cases hα : α = h • ∞
    · subst hα
      obtain ⟨T, hT0, hT⟩ := exists_smul_mem_horoball h ht
      have : (fun x => lift h (s x) (B x)) ⁻¹' (insert (Sum.inr (h • ∞))
          (Sum.inl '' horoball (h • ∞) t) : Set (ℍ ⊕ OnePoint ℚ)) =
          ({x | s x < 1} ∩ (fun x => h • vs (B x) (s x / (1 - s x))) ⁻¹' horoball (h • ∞) t) ∪
            {x | T / (T + 1) < s x} := by
        ext x
        change (lift h (s x) (B x) : ℍ ⊕ OnePoint ℚ) ∈ (insert (Sum.inr (h • ∞))
          (Sum.inl '' horoball (h • ∞) t) : Set (ℍ ⊕ OnePoint ℚ)) ↔
          (s x < 1 ∧ h • vs (B x) (s x / (1 - s x)) ∈ horoball (h • ∞) t) ∨ T / (T + 1) < s x
        by_cases h1 : s x < 1 <;> simp only [lift, h1, if_true, if_false, Set.mem_insert_iff,
          Set.mem_image]
        · simp only [h1, true_and]
          constructor
          · rintro (h2 | ⟨z, hz, h2⟩)
            · exact absurd h2 (by simp [ofUpperHalfPlane, cusp])
            · left; cases h2; exact hz
          · rintro (h2 | h2)
            · exact Or.inr ⟨_, h2, rfl⟩
            · refine Or.inr ⟨_, hT _ ?_, rfl⟩
              rw [im_vs]
              have h3 : T < s x / (1 - s x) := by
                rw [lt_div_iff₀ (by linarith)]
                rw [div_lt_iff₀ (by linarith)] at h2; nlinarith
              have := (vs (B x) 0).im_pos
              rw [vs_zero] at this
              linarith [le_max_left (s x / (1 - s x)) 0]
        · simp only [h1, false_and, false_or]
          refine ⟨fun _ => ?_, fun _ => Set.mem_insert _ _⟩
          rw [div_lt_iff₀ (by linarith)]; push_neg at h1; nlinarith
      rw [this]; exact hO.union (isOpen_lt continuous_const hs)
    · have : (fun x => lift h (s x) (B x)) ⁻¹' (insert (Sum.inr α)
          (Sum.inl '' horoball α t) : Set (ℍ ⊕ OnePoint ℚ)) =
          {x | s x < 1} ∩ (fun x => h • vs (B x) (s x / (1 - s x))) ⁻¹' horoball α t := by
        ext x
        change (lift h (s x) (B x) : ℍ ⊕ OnePoint ℚ) ∈ (insert (Sum.inr α)
          (Sum.inl '' horoball α t) : Set (ℍ ⊕ OnePoint ℚ)) ↔
          s x < 1 ∧ h • vs (B x) (s x / (1 - s x)) ∈ horoball α t
        by_cases h1 : s x < 1 <;> simp only [lift, h1, if_true, if_false, Set.mem_insert_iff,
          Set.mem_image]
        · simp only [h1, true_and]
          constructor
          · rintro (h2 | ⟨z, hz, h2⟩)
            · exact absurd h2 (by simp [ofUpperHalfPlane, cusp])
            · cases h2; exact hz
          · exact fun h2 => Or.inr ⟨_, h2, rfl⟩
        · simp only [h1, false_and, iff_false]
          rintro (h2 | ⟨z, -, h2⟩)
          · exact hα (Sum.inr_injective h2).symm
          · exact Sum.inl_ne_inr h2
      rw [this]; exact hO

/-- The singular simplicial set of `X₀(N)`. -/
abbrev SX (N : ℕ) : SSet := TopCat.toSSet.obj (TopCat.of (X0 N))

/-- The singular chain complex of `X₀(N)`. -/
abbrev KX (N : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ := (SX N).chainComplex (ModuleCat.of ℤ ℤ)

lemma injective_iCycles (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (i : ℕ) :
    Function.Injective ((forget₂ (ModuleCat.{0} ℤ) Ab).map (K.iCycles i)) :=
  (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance

/-- The singular 1-simplex `t ↦ c (t 1)` of a path `c`. -/
def sim1 {Y : Type} [TopologicalSpace Y] (c : C(ℝ, Y)) : C(stdSimplex ℝ (Fin 2), Y) :=
  ⟨fun t => c (t 1), c.continuous.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The singular 2-simplex `t ↦ F (t 1, t 2)` of a map `F`. -/
def sim2 {Y : Type} [TopologicalSpace Y] (F : C(ℝ × ℝ, Y)) : C(stdSimplex ℝ (Fin 3), Y) :=
  ⟨fun t => F (t 1, t 2), F.continuous.comp
    (((continuous_apply 1).comp continuous_subtype_val).prodMk
      ((continuous_apply 2).comp continuous_subtype_val))⟩

/-- The 1-chain of the path `c`, restricted to `[0, 1]`. -/
def ch1 {N : ℕ} (c : C(ℝ, X0 N)) : (forget₂ (ModuleCat.{0} ℤ) Ab).obj ((KX N).X 1) :=
  (forget₂ (ModuleCat.{0} ℤ) Ab).map ((SX N).ιChainComplex (R := ModuleCat.of ℤ ℤ)
    ((TopCat.toSSetObjEquiv _ _).symm (sim1 c))) (1 : ℤ)

/-- The 2-chain of the map `F`. -/
def ch2 {N : ℕ} (F : C(ℝ × ℝ, X0 N)) : (forget₂ (ModuleCat.{0} ℤ) Ab).obj ((KX N).X 2) :=
  (forget₂ (ModuleCat.{0} ℤ) Ab).map ((SX N).ιChainComplex (R := ModuleCat.of ℤ ℤ)
    ((TopCat.toSSetObjEquiv _ _).symm (sim2 F))) (1 : ℤ)

lemma ch1_congr {N : ℕ} {c c' : C(ℝ, X0 N)} (h : ∀ s, 0 ≤ s → s ≤ 1 → c s = c' s) :
    ch1 c = ch1 c' := by
  unfold ch1
  rw [show sim1 c = sim1 c' from ContinuousMap.ext fun t =>
    h _ (stdSimplex.zero_le t 1) (stdSimplex.le_one t 1)]

lemma map_coord {n m : ℕ} (f : Fin n → Fin m) (z : stdSimplex ℝ (Fin n)) (k : Fin m) :
    (stdSimplex.map f z : Fin m → ℝ) k = ∑ j : Fin n, if f j = k then z j else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

lemma coord_zero (z : stdSimplex ℝ (Fin 2)) : z 0 = 1 - z 1 := by
  have := stdSimplex.sum_eq_one z
  rw [Fin.sum_univ_two] at this
  linarith

/-- The boundaries in degree 1. -/
def Bd (N : ℕ) : AddSubgroup ((forget₂ (ModuleCat.{0} ℤ) Ab).obj ((KX N).X 1)) :=
  (AddCommGrpCat.Hom.hom ((forget₂ (ModuleCat.{0} ℤ) Ab).map ((KX N).d 2 1))).range

lemma δ_sim2 {N : ℕ} (F : C(ℝ × ℝ, X0 N)) (i : Fin 3) (e : C(ℝ, X0 N))
    (he : ∀ z : stdSimplex ℝ (Fin 2), F ((stdSimplex.map i.succAbove z : Fin 3 → ℝ) 1,
      (stdSimplex.map i.succAbove z : Fin 3 → ℝ) 2) = e (z 1)) :
    (SX N).δ i ((TopCat.toSSetObjEquiv _ _).symm (sim2 F)) =
      (TopCat.toSSetObjEquiv _ _).symm (sim1 e) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z
  rw [Equiv.apply_symm_apply]
  exact he z

lemma d_ch2 {N : ℕ} (F : C(ℝ × ℝ, X0 N)) :
    (forget₂ (ModuleCat.{0} ℤ) Ab).map ((KX N).d 2 1) (ch2 F) =
      ch1 ⟨fun s => F (1 - s, s), by fun_prop⟩ - ch1 ⟨fun s => F (0, s), by fun_prop⟩ +
        ch1 ⟨fun s => F (s, 0), by fun_prop⟩ := by
  have := congrArg (fun f => (forget₂ (ModuleCat.{0} ℤ) Ab).map f (1 : ℤ))
    ((SX N).ιChainComplex_d (R := ModuleCat.of ℤ ℤ) (n := 1)
      ((TopCat.toSSetObjEquiv _ _).symm (sim2 F)))
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at this
  unfold ch2
  rw [this]
  rw [Fin.sum_univ_three]
  simp only [Functor.map_add, Functor.map_zsmul, AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul,
    AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, Int.reduceNeg, even_two, Even.neg_pow,
    one_pow]
  rw [δ_sim2 F 0 ⟨fun s => F (1 - s, s), by fun_prop⟩ fun z => by
      simp [map_coord, Fin.sum_univ_two, Fin.succAbove, coord_zero],
    δ_sim2 F 1 ⟨fun s => F (0, s), by fun_prop⟩ fun z => by
      simp [map_coord, Fin.sum_univ_two, Fin.succAbove, coord_zero],
    δ_sim2 F 2 ⟨fun s => F (s, 0), by fun_prop⟩ fun z => by
      simp [map_coord, Fin.sum_univ_two, Fin.succAbove, coord_zero]]
  unfold ch1
  abel

lemma ch1_const_mem {N : ℕ} (p : X0 N) : ch1 (ContinuousMap.const ℝ p) ∈ Bd N := by
  refine ⟨ch2 (ContinuousMap.const _ p), ?_⟩
  change (forget₂ (ModuleCat.{0} ℤ) Ab).map ((KX N).d 2 1) (ch2 (ContinuousMap.const _ p)) = _
  rw [d_ch2]
  exact sub_add_cancel _ _

/-- Square lemma: for `H : ℝ × ℝ → X₀(N)`, bottom + right - top - left is a boundary. -/
lemma square_mem {N : ℕ} (H : C(ℝ × ℝ, X0 N)) :
    ch1 ⟨fun s => H (s, 0), by fun_prop⟩ + ch1 ⟨fun s => H (1, s), by fun_prop⟩ -
      ch1 ⟨fun s => H (s, 1), by fun_prop⟩ - ch1 ⟨fun s => H (0, s), by fun_prop⟩ ∈ Bd N := by
  let F1 : C(ℝ × ℝ, X0 N) := ⟨fun p => H (p.1 + p.2, p.2), by fun_prop⟩
  let F2 : C(ℝ × ℝ, X0 N) := ⟨fun p => H (p.2, p.1 + p.2), by fun_prop⟩
  refine ⟨ch2 F1 - ch2 F2, ?_⟩
  change (forget₂ (ModuleCat.{0} ℤ) Ab).map ((KX N).d 2 1) (ch2 F1 - ch2 F2) = _
  rw [map_sub, d_ch2, d_ch2]
  have e1 : ch1 ⟨fun s => F1 (1 - s, s), by fun_prop⟩ = ch1 ⟨fun s => H (1, s), by fun_prop⟩ :=
    ch1_congr fun s _ _ => by simp [F1]
  have e2 : ch1 ⟨fun s => F1 (0, s), by fun_prop⟩ = ch1 ⟨fun s => F2 (0, s), by fun_prop⟩ :=
    ch1_congr fun s _ _ => by simp [F1, F2]
  have e3 : ch1 ⟨fun s => F1 (s, 0), by fun_prop⟩ = ch1 ⟨fun s => H (s, 0), by fun_prop⟩ :=
    ch1_congr fun s _ _ => by simp [F1]
  have e4 : ch1 ⟨fun s => F2 (1 - s, s), by fun_prop⟩ = ch1 ⟨fun s => H (s, 1), by fun_prop⟩ :=
    ch1_congr fun s _ _ => by simp [F2]
  have e5 : ch1 ⟨fun s => F2 (s, 0), by fun_prop⟩ = ch1 ⟨fun s => H (0, s), by fun_prop⟩ :=
    ch1_congr fun s _ _ => by simp [F2]
  rw [e1, e2, e3, e4, e5]
  abel

lemma homologyπ_cyclesMk_eq_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (x : (forget₂ (ModuleCat.{0} ℤ) Ab).obj (K.X 1)) (hj : (ComplexShape.down ℕ).next 1 = 0)
    (hx : (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d 1 0) x = 0)
    (hb : x ∈ (AddCommGrpCat.Hom.hom ((forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d 2 1))).range) :
    (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.homologyπ 1) (K.cyclesMk x 0 hj hx) = 0 := by
  obtain ⟨y, rfl⟩ := hb
  have : K.cyclesMk _ 0 hj hx = (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.toCycles 2 1) y := by
    apply injective_iCycles
    rw [HomologicalComplex.i_cyclesMk, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      HomologicalComplex.toCycles_i]
  rw [this, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    HomologicalComplex.toCycles_comp_homologyπ, Functor.map_zero]
  rfl

/-- The path `s ↦ (1 - s) i + s γ i` (on `[0, 1]`) in `X₀(N)`. -/
def seg (N : ℕ) (z w : ℍ) : C(ℝ, X0 N) :=
  ⟨fun s => Quotient.mk _ (ofUpperHalfPlane (cc s z w)), continuous_quotient_mk'.comp
    ((continuous_ofUpperHalfPlane).comp (continuous_cc continuous_id continuous_const
      continuous_const))⟩

lemma ofGamma0_eq_zero {N : ℕ} (γ : Gamma0 N)
    (h : ch1 (seg N I ((γ : SL(2, ℤ)) • I)) ∈ Bd N) : H1.ofGamma0 N γ = 0 := by
  unfold H1.ofGamma0
  apply homologyπ_cyclesMk_eq_zero
  convert h using 1
  all_goals try rfl
  unfold ch1
  congr! 4
  refine congrArg _ (ContinuousMap.ext fun t => ?_)
  simp only [sim1, seg, ContinuousMap.coe_mk]
  congr 2
  ext
  rw [coe_cc, clamp_of_mem (stdSimplex.zero_le t 1) (stdSimplex.le_one t 1)]
  simp only [UpperHalfPlane.coe_mk]
  push_cast
  ring

lemma cc_zero (z w : ℍ) : cc 0 z w = z := by ext; simp [coe_cc, clamp]
lemma cc_one (z w : ℍ) : cc 1 z w = w := by ext; simp [coe_cc, clamp]
lemma cc_self (l : ℝ) (z : ℍ) : cc l z z = z := by ext; simp only [coe_cc]; push_cast; ring

lemma mk_smul {N : ℕ} (g : Gamma0 N) (x : ExtendedUpperHalfPlane) :
    (Quotient.mk _ (g • x) : X0 N) = Quotient.mk _ x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

lemma square_mem' {N : ℕ} (H : C(ℝ × ℝ, X0 N)) (b r t l : C(ℝ, X0 N))
    (hb : ∀ s, H (s, 0) = b s) (hr : ∀ s, H (1, s) = r s) (ht : ∀ s, H (s, 1) = t s)
    (hl : ∀ s, H (0, s) = l s) : ch1 b + ch1 r - ch1 t - ch1 l ∈ Bd N := by
  obtain rfl : b = ⟨fun s => H (s, 0), by fun_prop⟩ := ContinuousMap.ext fun s => (hb s).symm
  obtain rfl : r = ⟨fun s => H (1, s), by fun_prop⟩ := ContinuousMap.ext fun s => (hr s).symm
  obtain rfl : t = ⟨fun s => H (s, 1), by fun_prop⟩ := ContinuousMap.ext fun s => (ht s).symm
  obtain rfl : l = ⟨fun s => H (0, s), by fun_prop⟩ := ContinuousMap.ext fun s => (hl s).symm
  exact square_mem H

/-- `[gh] = [g] + [h]` at the level of chains, up to boundaries. -/
lemma seg_mul_mem {N : ℕ} (g h : Gamma0 N) :
    ch1 (seg N I (((g * h : Gamma0 N) : SL(2, ℤ)) • I)) - ch1 (seg N I ((g : SL(2, ℤ)) • I)) -
      ch1 (seg N I ((h : SL(2, ℤ)) • I)) ∈ Bd N := by
  set gI := (g : SL(2, ℤ)) • I
  set hI := (h : SL(2, ℤ)) • I
  set ghI := ((g * h : Gamma0 N) : SL(2, ℤ)) • I
  have hgh : (g : SL(2, ℤ)) • hI = ghI := by simp [hI, ghI, mul_smul]
  let HA : C(ℝ × ℝ, X0 N) := ⟨fun p => Quotient.mk _ (ofUpperHalfPlane (cc p.1 (cc p.2 I gI) ghI)),
    continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp (continuous_cc continuous_fst
      (continuous_cc continuous_snd continuous_const continuous_const) continuous_const))⟩
  let HB : C(ℝ × ℝ, X0 N) := ⟨fun p => Quotient.mk _ (ofUpperHalfPlane
      (cc p.2 (cc p.1 gI ghI) ((g : SL(2, ℤ)) • cc p.1 I hI))),
    continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp (continuous_cc continuous_snd
      (continuous_cc continuous_fst continuous_const continuous_const)
      ((continuous_smul_SL _).comp (continuous_cc continuous_fst continuous_const
        continuous_const))))⟩
  have hA := square_mem' HA (seg N I ghI)
    (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane ghI)))
    (seg N gI ghI) (seg N I gI) (fun s => by simp [HA, seg, cc_zero])
    (fun s => by simp [HA, cc_one]) (fun s => by simp [HA, seg, cc_one])
    (fun s => by simp [HA, seg, cc_zero])
  have hB := square_mem' HB (seg N gI ghI)
    (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane ghI)))
    (seg N I hI) (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane gI)))
    (fun s => by simp [HB, seg, cc_zero])
    (fun s => by
      simp only [HB, ContinuousMap.coe_mk, ContinuousMap.const_apply, cc_one, ← hgh, cc_self])
    (fun s => by
      simp only [HB, seg, ContinuousMap.coe_mk, cc_one]
      exact mk_smul g (ofUpperHalfPlane (cc s I hI)))
    (fun s => by
      simp only [HB, ContinuousMap.coe_mk, ContinuousMap.const_apply, cc_zero, smul_eq_mul]
      rw [show (g : SL(2, ℤ)) • I = gI from rfl, cc_self])
  have := add_mem (add_mem (add_mem hA hB) (ch1_const_mem (N := N)
    (Quotient.mk _ (ofUpperHalfPlane gI)))) (neg_mem (add_mem
      (ch1_const_mem (N := N) (Quotient.mk _ (ofUpperHalfPlane ghI)))
      (ch1_const_mem (N := N) (Quotient.mk _ (ofUpperHalfPlane ghI)))))
  convert this using 1
  abel

/-- A parabolic class dies: if `g h z = h (z + n)` on `ℍ` (`g` fixes the cusp `h ∞`), the loop `[g]`
is a boundary, contracted into the cusp along the rays `lift`. -/
lemma seg_parabolic_mem {N : ℕ} (g : Gamma0 N) (h : SL(2, ℤ)) (n : ℝ)
    (hg : ∀ z : ℍ, (g : SL(2, ℤ)) • h • z = h • (n +ᵥ z)) :
    ch1 (seg N I ((g : SL(2, ℤ)) • I)) ∈ Bd N := by
  set gI := (g : SL(2, ℤ)) • I
  have hn : h⁻¹ • gI = n +ᵥ h⁻¹ • I := by
    have := hg (h⁻¹ • I); rw [smul_inv_smul] at this; rw [show gI = _ from this, inv_smul_smul]
  have key : ∀ u w, (Quotient.mk _ (lift h u (n +ᵥ w)) : X0 N) = Quotient.mk _ (lift h u w) := by
    intro u w; unfold lift; split_ifs
    · rw [← vadd_vs, ← hg]; exact mk_smul g (ofUpperHalfPlane (h • vs w (u / (1 - u))))
    · rfl
  let H : C(ℝ × ℝ, X0 N) := ⟨fun p => Quotient.mk _ (lift h (clamp p.2) (h⁻¹ • cc p.1 I gI)),
    continuous_quotient_mk'.comp (continuous_lift h (continuous_clamp.comp continuous_snd)
      ((continuous_smul_SL _).comp (continuous_cc continuous_fst continuous_const
        continuous_const)))⟩
  let L : C(ℝ, X0 N) := ⟨fun u => Quotient.mk _ (lift h (clamp u) (h⁻¹ • I)),
    continuous_quotient_mk'.comp (continuous_lift h continuous_clamp continuous_const)⟩
  have hsq := square_mem' H (seg N I gI) L
    (ContinuousMap.const _ (Quotient.mk _ (cusp (h • (∞ : OnePoint ℚ))))) L
    (fun s => by
      simp only [H, seg, ContinuousMap.coe_mk, lift, clamp, max_self, min_eq_left zero_le_one,
        zero_lt_one, if_true, sub_zero, div_one, vs_zero, smul_inv_smul])
    (fun s => by simp only [H, L, ContinuousMap.coe_mk, cc_one, hn, key])
    (fun s => by
      simp only [H, ContinuousMap.coe_mk, ContinuousMap.const_apply, lift,
        clamp_of_mem zero_le_one le_rfl, lt_irrefl, if_false])
    (fun s => by simp only [H, L, ContinuousMap.coe_mk, cc_zero])
  convert add_mem hsq (ch1_const_mem (N := N) (Quotient.mk _ (cusp (h • (∞ : OnePoint ℚ)))))
    using 1
  abel

lemma seg_c_zero_mem {N : ℕ} (g : Gamma0 N) (hc : (g : SL(2, ℤ)) 1 0 = 0) :
    ch1 (seg N I ((g : SL(2, ℤ)) • I)) ∈ Bd N := by
  have hdet := (g : SL(2, ℤ)).det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
  refine seg_parabolic_mem g 1 ((g : SL(2, ℤ)) 0 1 * (g : SL(2, ℤ)) 1 1 : ℤ) fun z => ?_
  ext
  rw [one_smul, one_smul, coe_specialLinearGroup_apply, coe_vadd]
  simp only [algebraMap_int_eq, eq_intCast, hc, Int.cast_zero, zero_mul, zero_add]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    · simp only [ha, hd]; push_cast; ring

lemma moeb_aux (z c : ℂ) (hz : z ≠ 0) (hzc : z - c ≠ 0) :
    (-1 / z) / (c * (-1 / z) + 1) = -1 / (z - c) := by
  rw [show c * (-1 / z) + 1 = (z - c) / z by field_simp; ring, div_div_div_cancel_right₀ hz]

lemma seg_lower_mem {N : ℕ} (g : Gamma0 N) (ha : (g : SL(2, ℤ)) 0 0 = 1)
    (hb : (g : SL(2, ℤ)) 0 1 = 0) (hd : (g : SL(2, ℤ)) 1 1 = 1) :
    ch1 (seg N I ((g : SL(2, ℤ)) • I)) ∈ Bd N := by
  refine seg_parabolic_mem g ModularGroup.S (-((g : SL(2, ℤ)) 1 0 : ℤ) : ℝ) fun z => ?_
  ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    coe_vadd]
  simp only [algebraMap_int_eq, eq_intCast, ha, hb, hd, ModularGroup.coe_S, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_mul, zero_add, one_mul, add_zero, Fin.isValue, head_cons]
  set c : ℂ := (((g : SL(2, ℤ)) 1 0 : ℤ) : ℂ)
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hz' : (z : ℂ) - c ≠ 0 := by
    intro h0; have := congrArg Complex.im h0
    simp [c] at this; exact z.im_pos.ne' this
  push_cast
  simp only [one_mul, zero_mul, zero_add, add_zero]
  convert moeb_aux (z : ℂ) c hz hz' using 2
  ring

lemma seg_cancel {N : ℕ} (g h : Gamma0 N)
    (h1 : ch1 (seg N I (((g * h : Gamma0 N) : SL(2, ℤ)) • I)) ∈ Bd N)
    (h2 : ch1 (seg N I ((g : SL(2, ℤ)) • I)) ∈ Bd N) :
    ch1 (seg N I ((h : SL(2, ℤ)) • I)) ∈ Bd N := by
  have := sub_mem (sub_mem h1 h2) (seg_mul_mem g h)
  convert this using 1; abel

/-- `(1 k; 0 1) ∈ Γ₀(N)`. -/
def upperT (N : ℕ) (k : ℤ) : Gamma0 N :=
  ⟨⟨!![1, k; 0, 1], by simp [det_fin_two_of]⟩, Gamma0_mem.2 (by simp)⟩

/-- `(1 0; 2m 1) ∈ Γ₀(2)`. -/
def lowerU (m : ℤ) : Gamma0 2 :=
  ⟨⟨!![1, 0; 2 * m, 1], by simp [det_fin_two_of]⟩, Gamma0_mem.2 (by
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul])⟩

/-- Every class `[γ]`, `γ ∈ Γ₀(2)`, is a boundary: descent on `|c|` with `(1 k; 0 1)` and
`(1 0; 2m 1)`, both parabolic. -/
theorem seg_mem_two : ∀ n : ℕ, ∀ γ : Gamma0 2, ((γ : SL(2, ℤ)) 1 0).natAbs = n →
    ch1 (seg 2 I ((γ : SL(2, ℤ)) • I)) ∈ Bd 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hn
  by_cases hc : (γ : SL(2, ℤ)) 1 0 = 0
  · exact seg_c_zero_mem γ hc
  have hc2 : (2 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (Gamma0_mem.1 γ.2)
  set a := (γ : SL(2, ℤ)) 0 0
  set c := (γ : SL(2, ℤ)) 1 0
  set γ1 := upperT 2 (-(a / c)) * γ
  have e00 : (γ1 : SL(2, ℤ)) 0 0 = a % c := by
    change ((!![1, -(a / c); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : SL(2, ℤ))) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, c, Int.emod_def]; ring
  have e10 : (γ1 : SL(2, ℤ)) 1 0 = c := by
    change ((!![1, -(a / c); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : SL(2, ℤ))) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, c]
  have ha' : a % c ≠ 0 := by
    intro h0
    have hdet := (γ1 : SL(2, ℤ)).det_coe
    rw [det_fin_two, e00, e10, h0, zero_mul, zero_sub] at hdet
    have h1 : c ∣ 1 := ⟨-(γ1 : SL(2, ℤ)) 0 1, by linarith⟩
    have := Int.eq_one_of_dvd_one (by norm_num) (dvd_trans hc2 h1)
    norm_num at this
  have ha'0 : 0 < a % c := lt_of_le_of_ne (Int.emod_nonneg a hc) (Ne.symm ha')
  have ha'c : a % c < |c| := by have := Int.emod_lt a hc; rwa [Int.natCast_natAbs] at this
  set a' := a % c
  have hr := Int.emod_def c (2 * a')
  have hr0 : 0 ≤ c % (2 * a') := Int.emod_nonneg c (by omega)
  have hr1 : c % (2 * a') < 2 * a' := Int.emod_lt_of_pos c (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |c + 2 * m * a'| < |c| := by
    by_cases hra : c % (2 * a') ≤ a'
    · refine ⟨-(c / (2 * a')), ?_⟩
      rw [show c + 2 * -(c / (2 * a')) * a' = c % (2 * a') by linarith, abs_of_nonneg hr0]
      linarith
    · refine ⟨-(c / (2 * a') + 1), ?_⟩
      rw [show c + 2 * -(c / (2 * a') + 1) * a' = c % (2 * a') - 2 * a' by linarith]
      rw [abs_lt]; constructor <;> linarith
  set γ2 := lowerU m * γ1
  have e2 : (γ2 : SL(2, ℤ)) 1 0 = c + 2 * m * a' := by
    change ((!![1, 0; 2 * m, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ1 : SL(2, ℤ))) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e10]; ring
  have Q2 := ih _ (by
    rw [← hn]
    have := hm
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← e2] at this
    exact_mod_cast this) γ2 rfl
  have Q1 := seg_cancel _ _ Q2 (seg_lower_mem (lowerU m) rfl rfl rfl)
  exact seg_cancel _ _ Q1 (seg_c_zero_mem (upperT 2 _) rfl)

lemma toRelative_ofGamma0_two (γ : Gamma0 2) :
    H1.toRelative 2 (cusps 2) (H1.ofGamma0 2 γ) = 0 := by
  rw [ofGamma0_eq_zero γ (seg_mem_two _ γ rfl), map_zero]

lemma cuspRay_eq (N : ℕ) (α : OnePoint ℚ) (u : ℝ) :
    cuspRay N α u = Quotient.mk _ (lift (ModularGroup.cuspMatrix α) (clamp u)
      ((ModularGroup.cuspMatrix α)⁻¹ • I)) := rfl

lemma cuspPathClass_sub (N : ℕ) (α β γ : OnePoint ℚ) :
    cuspPathClass N α β = cuspPathClass N γ β - cuspPathClass N γ α := by
  dsimp only [cuspPathClass]
  refine Eq.trans ?_ (map_sub _ _ _)
  congr 1
  apply injective_iCycles
  simp only [map_sub, HomologicalComplex.i_cyclesMk]
  abel

lemma cuspPathClass_self (N : ℕ) (α : OnePoint ℚ) : cuspPathClass N α α = 0 := by
  rw [cuspPathClass_sub N α α α, sub_self]

/-- The chain map `C_•(cusps) → C_•(X₀(N))` on simplicial chains. -/
abbrev fC (N : ℕ) := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
  ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (cusps N) ⟶ TopCat.of (X0 N)))
    (ModuleCat.of ℤ ℤ)

/-- The relative class of a path whose chain `τ_β - τ_α` is an absolute boundary is zero. -/
lemma cuspPathClass_eq_zero {N : ℕ} {α β : OnePoint ℚ}
    (h : ch1 (cuspRay N β) - ch1 (cuspRay N α) ∈ Bd N) : cuspPathClass N α β = 0 := by
  obtain ⟨y, hy⟩ := h
  dsimp only [cuspPathClass]
  apply homologyπ_cyclesMk_eq_zero
  refine ⟨(forget₂ (ModuleCat.{0} ℤ) Ab).map ((cokernel.π (fC N)).f 2) y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, (cokernel.π (fC N)).comm 2 1,
    Functor.map_comp, ConcreteCategory.comp_apply]
  erw [hy]
  rfl

/-- Rays into `Γ₀(2)`-equivalent cusps: `τ_{gβ} - τ_β` is a boundary in `X₀(2)`. With
`h ∞ = β`, `h' ∞ = gβ`, `g h = h' (1 n; 0 1)` up to sign, so `τ_β` is the `h'`-image of a vertical
ray; a square moves it to `τ_{gβ}` along a loop from `g i` to `i`, which is `-[g] = 0`. -/
lemma ray_smul_mem (g : Gamma0 2) (β : OnePoint ℚ) :
    ch1 (cuspRay 2 ((g : SL(2, ℤ)) • β)) - ch1 (cuspRay 2 β) ∈ Bd 2 := by
  set h := ModularGroup.cuspMatrix β
  set h' := ModularGroup.cuspMatrix ((g : SL(2, ℤ)) • β)
  have hh : h • (∞ : OnePoint ℚ) = β := ModularSymbols.Sanity.cuspMatrix_smul_infty β
  have hh' : h' • (∞ : OnePoint ℚ) = (g : SL(2, ℤ)) • β :=
    ModularSymbols.Sanity.cuspMatrix_smul_infty _
  set k := h'⁻¹ * (g : SL(2, ℤ)) * h
  have hk : k • (∞ : OnePoint ℚ) = ∞ := by
    simp only [k, mul_smul, hh, ← hh', inv_smul_smul]
  have hc : k 1 0 = 0 := by
    by_contra hc
    have h1 : SpecialLinearGroup.mapGL ℚ k • (∞ : OnePoint ℚ) = ∞ := hk
    rw [smul_infty_eq_ite, if_neg (by simpa using hc)] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hdet := k.det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
  set n : ℝ := ((k 0 1 * k 1 1 : ℤ) : ℝ)
  have hkz : ∀ z : ℍ, k • z = n +ᵥ z := by
    intro z
    ext
    rw [coe_specialLinearGroup_apply, coe_vadd]
    simp only [algebraMap_int_eq, eq_intCast, hc, Int.cast_zero, zero_mul, zero_add]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
      · simp only [n, ha, hd]; push_cast; ring
  have hg : ∀ z : ℍ, (g : SL(2, ℤ)) • h • z = h' • (n +ᵥ z) := by
    intro z
    rw [← hkz, ← mul_smul, ← mul_smul]
    congr 1
    simp only [k, ← mul_assoc, mul_inv_cancel, one_mul]
  set w := h⁻¹ • I
  set z1 := n +ᵥ w
  set z2 := h'⁻¹ • I
  have hgI : (g : SL(2, ℤ)) • I = h' • z1 := by rw [← hg, smul_inv_smul]
  have key : ∀ u, cuspRay 2 β u = Quotient.mk _ (lift h' (clamp u) z1) := by
    intro u
    rw [cuspRay_eq, ← mk_smul g]
    congr 1
    unfold lift
    split_ifs
    · change ofUpperHalfPlane ((g : SL(2, ℤ)) • h • vs w _) = _
      rw [hg, vadd_vs]
    · change cusp ((g : SL(2, ℤ)) • h • ∞) = cusp (h' • ∞)
      rw [hh, hh']
  let H : C(ℝ × ℝ, X0 2) := ⟨fun p => Quotient.mk _ (lift h' (clamp p.2) (cc p.1 z1 z2)),
    continuous_quotient_mk'.comp (continuous_lift h' (continuous_clamp.comp continuous_snd)
      (continuous_cc continuous_fst continuous_const continuous_const))⟩
  let b : C(ℝ, X0 2) := ⟨fun s => Quotient.mk _ (ofUpperHalfPlane (h' • cc s z1 z2)),
    continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp ((continuous_smul_SL h').comp
      (continuous_cc continuous_id continuous_const continuous_const)))⟩
  have hsq := square_mem' H b (cuspRay 2 ((g : SL(2, ℤ)) • β))
    (ContinuousMap.const _ (Quotient.mk _ (cusp (h' • (∞ : OnePoint ℚ))))) (cuspRay 2 β)
    (fun s => by
      simp only [H, b, ContinuousMap.coe_mk, lift, clamp, max_self, min_eq_left zero_le_one,
        zero_lt_one, if_true, sub_zero, div_one, vs_zero])
    (fun s => by simp only [H, ContinuousMap.coe_mk, cc_one]; rfl)
    (fun s => by
      simp only [H, ContinuousMap.coe_mk, ContinuousMap.const_apply, lift,
        clamp_of_mem zero_le_one le_rfl, lt_irrefl, if_false])
    (fun s => by simp only [H, ContinuousMap.coe_mk, cc_zero]; exact (key s).symm)
  let gI := (g : SL(2, ℤ)) • I
  let H2 : C(ℝ × ℝ, X0 2) := ⟨fun p => Quotient.mk _ (ofUpperHalfPlane
      (cc p.2 (h' • cc p.1 z1 z2) (cc p.1 gI I))),
    continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp (continuous_cc continuous_snd
      ((continuous_smul_SL h').comp (continuous_cc continuous_fst continuous_const
        continuous_const)) (continuous_cc continuous_fst continuous_const continuous_const)))⟩
  have hsq2 := square_mem' H2 b (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane I)))
    (seg 2 gI I) (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane gI)))
    (fun s => by simp only [H2, b, ContinuousMap.coe_mk, cc_zero])
    (fun s => by
      simp only [H2, ContinuousMap.coe_mk, ContinuousMap.const_apply, cc_one]
      rw [show h' • z2 = I from smul_inv_smul _ _, cc_self])
    (fun s => by simp only [H2, seg, ContinuousMap.coe_mk, cc_one])
    (fun s => by
      simp only [H2, ContinuousMap.coe_mk, ContinuousMap.const_apply, cc_zero]
      rw [← hgI, cc_self])
  let F : C(ℝ × ℝ, X0 2) := ⟨fun p => Quotient.mk _ (ofUpperHalfPlane (cc p.1 gI I)),
    continuous_quotient_mk'.comp (continuous_ofUpperHalfPlane.comp
      (continuous_cc continuous_fst continuous_const continuous_const))⟩
  have hrev : ch1 (seg 2 I gI) - ch1 (ContinuousMap.const ℝ
      (Quotient.mk _ (ofUpperHalfPlane gI) : X0 2)) + ch1 (seg 2 gI I) ∈ Bd 2 := by
    refine ⟨ch2 F, ?_⟩
    change (forget₂ (ModuleCat.{0} ℤ) Ab).map ((KX 2).d 2 1) (ch2 F) = _
    rw [d_ch2]
    congr 2
    · refine ch1_congr fun s h0 h1 => ?_
      simp only [F, seg, ContinuousMap.coe_mk]
      congr 2
      ext
      rw [coe_cc, coe_cc, clamp_of_mem h0 h1, clamp_of_mem (by linarith) (by linarith)]
      push_cast
      ring
    · exact ch1_congr fun s _ _ => by simp only [F, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        cc_zero]
  have hseg := seg_mem_two _ g rfl
  have hcg := ch1_const_mem (N := 2) (Quotient.mk _ (ofUpperHalfPlane gI))
  have := sub_mem (sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem hsq hsq2) hrev) hseg)
    (ch1_const_mem (N := 2) (Quotient.mk _ (cusp (h' • (∞ : OnePoint ℚ))))))
    (ch1_const_mem (N := 2) (Quotient.mk _ (ofUpperHalfPlane I)))) hcg) hcg
  convert this using 1
  abel

lemma cuspPathClass_smul_two (g : Gamma0 2) (β : OnePoint ℚ) :
    cuspPathClass 2 β ((g : SL(2, ℤ)) • β) = 0 :=
  cuspPathClass_eq_zero (ray_smul_mem g β)

/-- The class `P ∈ H₁(X₀(2), cusps; ℤ)` of the path from the cusp `0` through `i` to the cusp
`∞`. -/
def pathClass : relativeH1 2 (cusps 2) := cuspPathClass 2 ((0 : ℚ) : OnePoint ℚ) ∞

/-- `P ≠ 0`: the invariant `σ ↦ χ(σ(1)) - χ(σ(0))`, `χ` the indicator of the cusp `0`, kills
boundaries and chains in the cusps and is `-1` on `τ_∞ - τ_0`. -/
theorem pathClass_ne_zero : pathClass ≠ 0 :=
  ModularSymbols.Sanity.cuspPathClass_zero_infty_ne_zero_two

/-- `φ {0, γ} = δ{0, γ}({∞}) · P`: `0` if `γ` is equivalent to `0`, `P` if to `∞`. -/
lemma cuspPathClass_zero_left (γ : OnePoint ℚ) : cuspPathClass 2 ((0 : ℚ) : OnePoint ℚ) γ =
    (Finsupp.single (Quotient.mk _ γ : ModularGroup.Cusps (Gamma0 2)) (1 : ℤ)
      (Quotient.mk _ ∞)) • pathClass := by
  classical
  obtain ⟨g, hg | hg⟩ := ModularSymbols.Sanity.cusp_two_cases γ
  · have e : (Quotient.mk _ γ : ModularGroup.Cusps (Gamma0 2)) = Quotient.mk _ ∞ :=
      Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩))
    rw [e, Finsupp.single_eq_same, one_smul, pathClass,
      cuspPathClass_sub 2 ((0 : ℚ) : OnePoint ℚ) γ ∞, ← hg, cuspPathClass_smul_two,
      cuspPathClass_sub 2 ∞ ((0 : ℚ) : OnePoint ℚ) ((0 : ℚ) : OnePoint ℚ), cuspPathClass_self]
    abel
  · have e : (Quotient.mk _ γ : ModularGroup.Cusps (Gamma0 2)) =
        Quotient.mk _ ((0 : ℚ) : OnePoint ℚ) :=
      Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩))
    rw [e, Finsupp.single_apply, if_neg ModularSymbols.Sanity.cusp_zero_ne_infty_two, zero_smul,
      ← hg, cuspPathClass_smul_two]

/-- The comparison map `φ : M₂(Γ₀(2)) → H₁(X₀(2), cusps; ℤ)` at level `2` (genus `0`, two cusps `∞`
and `0`): `φ x = (δ x)({∞}) · P`, `P = cuspPathClass 2 0 ∞` the class of the path from the cusp `0`
through `i` to the cusp `∞`, and `δ` the boundary map. The path law holds as the rays into
`Γ₀(2)`-equivalent cusps are homologous (`ray_smul_mem`, through `seg_mem_two`: every `[γ]`,
`γ ∈ Γ₀(2)`, is a boundary) and every cusp is equivalent to `0` or `∞`; `P ≠ 0`
(`pathClass_ne_zero`), so this inhabitant is not the zero map.
See more: Stein, *Modular Forms: A Computational Approach*, §3.2, (3.2.1), at level `N = 2`.
Catalogue: nt-con-modular-symbol-to-homology-comparison-map. -/
def comparisonMapTwo : ComparisonMapData 2 where
  toLinearMap :=
    { toFun := fun x => Gamma0ModularSymbols.boundary 2 x
        (Quotient.mk _ ∞ : ModularGroup.Cusps (Gamma0 2)) • pathClass
      map_add' := fun x y => by rw [map_add, Finsupp.add_apply, add_zsmul]
      map_smul' := fun n x => by
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (int_smul_eq_zsmul inferInstance n _).symm }
  map_symbol_smul γ α := by
    rw [toRelative_ofGamma0_two, LinearMap.coe_mk, AddHom.coe_mk,
      show Gamma0ModularSymbols.boundary 2 (Gamma0ModularSymbols.mk 2
        (ModularSymbols.symbol α (γ • α))) = 0 from
        ModularSymbols.Sanity.mk_symbol_smul_mem_cuspidal 2 γ γ.2 α]
    simp
  map_symbol α β := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ModularSymbols.Sanity.boundary_mk_symbol,
      Finsupp.sub_apply, sub_zsmul, ← cuspPathClass_zero_left, ← cuspPathClass_zero_left,
      cuspPathClass_sub 2 α β ((0 : ℚ) : OnePoint ℚ), sub_eq_add_neg]

end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.WeightTwo
