import Canon.Topology.Knot.Fibred
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic


noncomputable section

namespace UnknotFibration

open Set Function Topology Filter

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem isFiberBundle_of_homeomorph {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    [TopologicalSpace F] {p : Z → B} (h : Z ≃ₜ B × F) (hp : ∀ z, (h z).1 = p z) :
    Bundle.IsFiberBundle F p := by
  intro b
  exact ⟨{ toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
           baseSet := univ
           open_baseSet := isOpen_univ
           source_eq := by simp
           target_eq := by simp
           proj_toFun := fun z _ => by simp [hp] }, mem_univ b⟩

theorem nonempty_prod_homeomorph_euclidean : Nonempty (ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨((EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph.symm⟩

theorem isManifoldWithBoundary_of_homeomorph {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ EuclideanSpace ℝ (Fin 2)) : Topology.IsManifoldWithBoundary 2 X where
  t2Space := h.isEmbedding.t2Space
  secondCountableTopology := h.secondCountableTopology
  exists_homeomorph x := ⟨univ, isOpen_univ, mem_univ x, Or.inl ⟨(Homeomorph.Set.univ X).trans h⟩⟩

theorem isManifoldWithBoundary_unitDisc :
    Topology.IsManifoldWithBoundary 2 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨χ⟩ := nonempty_prod_homeomorph_euclidean
  exact isManifoldWithBoundary_of_homeomorph
    (((Homeomorph.unitBall (E := ℂ)).symm.trans Complex.equivRealProdCLM.toHomeomorph).trans χ)

def roundSphere3 : Set (ℂ × ℂ) := {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1}

def roundUnknot : Set roundSphere3 := {x | (x : ℂ × ℂ).2 = 0}

theorem div_norm_mem_circle {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 hw)

theorem norm_fst_lt_one (x : ↥roundUnknotᶜ) : ‖(x : roundSphere3).1.1‖ < 1 := by
  have h1 : ‖(x : roundSphere3).1.1‖ ^ 2 + ‖(x : roundSphere3).1.2‖ ^ 2 = 1 := x.1.2
  have h2 : 0 < ‖(x : roundSphere3).1.2‖ := norm_pos_iff.2 x.2
  nlinarith [norm_nonneg (x : roundSphere3).1.1, mul_pos h2 h2]

theorem sqrt_pos_of_mem_ball (u : Metric.ball (0 : ℂ) 1) :
    0 < Real.sqrt (1 - ‖(u : ℂ)‖ ^ 2) := by
  have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg (u : ℂ)]

theorem norm_sqrt_mul_circle (u : Metric.ball (0 : ℂ) 1) (z : Circle) :
    ‖(Real.sqrt (1 - ‖(u : ℂ)‖ ^ 2) : ℂ) * z‖ = Real.sqrt (1 - ‖(u : ℂ)‖ ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe,
    mul_one]

theorem inv_mem_roundSphere3 (y : Circle × Metric.ball (0 : ℂ) 1) :
    ((y.2 : ℂ), (Real.sqrt (1 - ‖(y.2 : ℂ)‖ ^ 2) : ℂ) * y.1) ∈ roundSphere3 := by
  have hu : ‖(y.2 : ℂ)‖ < 1 := mem_ball_zero_iff.1 y.2.2
  show ‖(y.2 : ℂ)‖ ^ 2 + ‖(Real.sqrt (1 - ‖(y.2 : ℂ)‖ ^ 2) : ℂ) * y.1‖ ^ 2 = 1
  rw [norm_sqrt_mul_circle, Real.sq_sqrt (by nlinarith [norm_nonneg (y.2 : ℂ)])]
  ring

def unknotTrivialization : ↥roundUnknotᶜ ≃ₜ Circle × Metric.ball (0 : ℂ) 1 where
  toFun x := (⟨(x : roundSphere3).1.2 / (‖(x : roundSphere3).1.2‖ : ℂ), div_norm_mem_circle x.2⟩,
    ⟨(x : roundSphere3).1.1, mem_ball_zero_iff.2 (norm_fst_lt_one x)⟩)
  invFun y := ⟨⟨_, inv_mem_roundSphere3 y⟩,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos_of_mem_ball y.2).ne') (Circle.coe_ne_zero _)⟩
  left_inv x := by
    obtain ⟨⟨⟨u, w⟩, hs⟩, hw⟩ := x
    have hw' : w ≠ 0 := hw
    have hs' : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 := hs
    have hsq : Real.sqrt (1 - ‖u‖ ^ 2) = ‖w‖ := by
      rw [show 1 - ‖u‖ ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw')
    refine Subtype.ext (Subtype.ext ?_)
    dsimp only
    rw [hsq, ← mul_div_assoc, mul_div_cancel_left₀ w hn]
  right_inv y := by
    obtain ⟨z, u⟩ := y
    have hs := sqrt_pos_of_mem_ball u
    have hn : (Real.sqrt (1 - ‖(u : ℂ)‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    refine Prod.ext (Circle.coe_injective ?_) rfl
    dsimp only
    rw [norm_sqrt_mul_circle, mul_div_cancel_left₀ _ hn]
  continuous_toFun := by
    have hw : Continuous fun x : ↥roundUnknotᶜ => (x : roundSphere3).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hu : Continuous fun x : ↥roundUnknotᶜ => (x : roundSphere3).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk hu _)
    exact hw.div (Complex.continuous_ofReal.comp hw.norm)
      (fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))
  continuous_invFun := by
    have hu : Continuous fun y : Circle × Metric.ball (0 : ℂ) 1 => (y.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have hz : Continuous fun y : Circle × Metric.ball (0 : ℂ) 1 => (y.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (Continuous.subtype_mk (hu.prodMk ?_) _) _
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub (hu.norm.pow 2)))).mul hz

def c2 (a b : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[a.re, a.im, b.re, b.im]

theorem norm_c2_sq (a b : ℂ) : ‖c2 a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp [c2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem continuous_c2 : Continuous fun p : ℂ × ℂ => c2 p.1 p.2 := by
  unfold c2
  fun_prop

theorem c2_injective {a b a' b' : ℂ} (h : c2 a b = c2 a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp [c2] at h0 h1 h2 h3
  exact ⟨Complex.ext h0 h1, Complex.ext h2 h3⟩

theorem mem_sphere_c2 {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : c2 a b ∈ 𝕊³ := by
  rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), norm_c2_sq, h, Real.sqrt_one]

def unknot (z : Circle) : 𝕊³ :=
  ⟨c2 z 0, mem_sphere_c2 (by simp [Circle.norm_coe])⟩

def firstCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := p 0 + p 1 * Complex.I

def secondCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := p 2 + p 3 * Complex.I

theorem c2_firstCoord_secondCoord (p : EuclideanSpace ℝ (Fin 4)) :
    c2 (firstCoord p) (secondCoord p) = p := by
  ext i; fin_cases i <;> simp [c2, firstCoord, secondCoord]

theorem firstCoord_c2 (a b : ℂ) : firstCoord (c2 a b) = a := by
  simp [firstCoord, c2]

theorem secondCoord_c2 (a b : ℂ) : secondCoord (c2 a b) = b := by
  simp [secondCoord, c2]

theorem secondCoord_re (p : EuclideanSpace ℝ (Fin 4)) : (secondCoord p).re = p 2 := by
  simp [secondCoord]

theorem secondCoord_im (p : EuclideanSpace ℝ (Fin 4)) : (secondCoord p).im = p 3 := by
  simp [secondCoord]

theorem norm_firstCoord_secondCoord (p : 𝕊³) :
    ‖firstCoord p‖ ^ 2 + ‖secondCoord p‖ ^ 2 = 1 := by
  rw [← norm_c2_sq, c2_firstCoord_secondCoord, mem_sphere_zero_iff_norm.1 p.2, one_pow]

theorem secondCoord_ne_zero (p : ↥(Set.range unknot)ᶜ) : secondCoord p.1.1 ≠ 0 := by
  intro h
  apply p.2
  have hn : ‖firstCoord p.1.1‖ = 1 := by
    have := norm_firstCoord_secondCoord p.1
    rw [h, norm_zero] at this
    nlinarith [norm_nonneg (firstCoord p.1.1)]
  refine ⟨⟨firstCoord p.1.1, mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext ?_⟩
  change c2 (firstCoord p.1.1) 0 = p.1.1
  rw [← h, c2_firstCoord_secondCoord]

def unknotComplEquiv : ↥(Set.range unknot)ᶜ ≃ₜ ↥roundUnknotᶜ where
  toFun p := ⟨⟨(firstCoord p.1.1, secondCoord p.1.1), norm_firstCoord_secondCoord p.1⟩,
    secondCoord_ne_zero p⟩
  invFun y := ⟨⟨c2 y.1.1.1 y.1.1.2, mem_sphere_c2 y.1.2⟩, by
    rintro ⟨z, hz⟩
    exact y.2 ((c2_injective (congrArg Subtype.val hz)).2.symm)⟩
  left_inv p := Subtype.ext (Subtype.ext (c2_firstCoord_secondCoord _))
  right_inv y := Subtype.ext (Subtype.ext (Prod.ext (firstCoord_c2 _ _) (secondCoord_c2 _ _)))
  continuous_toFun := by
    have hf : Continuous fun p : ↥(Set.range unknot)ᶜ => firstCoord p.1.1 := by
      unfold firstCoord; fun_prop
    have hs : Continuous fun p : ↥(Set.range unknot)ᶜ => secondCoord p.1.1 := by
      unfold secondCoord; fun_prop
    exact Continuous.subtype_mk (Continuous.subtype_mk (hf.prodMk hs) _) _
  continuous_invFun := by
    have h : Continuous fun y : ↥roundUnknotᶜ =>
        c2 (y : roundSphere3).1.1 (y : roundSphere3).1.2 :=
      continuous_c2.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact Continuous.subtype_mk (Continuous.subtype_mk h _) _

def unknotProj (x : ↥(Set.range unknot)ᶜ) : Circle :=
  (unknotTrivialization (unknotComplEquiv x)).1

theorem isFiberBundle_unknotProj : Bundle.IsFiberBundle (Metric.ball (0 : ℂ) 1) unknotProj :=
  isFiberBundle_of_homeomorph (unknotComplEquiv.trans unknotTrivialization) (fun _ => rfl)

theorem coe_unknotProj (x : ↥(Set.range unknot)ᶜ) :
    (unknotProj x : ℂ) = secondCoord x.1.1 / (‖secondCoord x.1.1‖ : ℂ) :=
  rfl

def unknotHalfDisc : Set 𝕊³ :=
  {x | 0 < (x : EuclideanSpace ℝ (Fin 4)) 2 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

def unknotDisc : Set 𝕊³ :=
  {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

theorem div_norm_eq_one_iff {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) = 1 ↔ 0 < w.re ∧ w.im = 0 := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [div_eq_one_iff_eq hn]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    exact ⟨h1 ▸ norm_pos_iff.2 hw, h2⟩
  · rintro ⟨h1, h2⟩
    have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [hw', Complex.norm_real, Real.norm_of_nonneg h1.le]

theorem mem_range_unknot_iff (x : 𝕊³) :
    x ∈ Set.range unknot ↔
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  have hz : secondCoord x.1 = 0 ↔
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    rw [Complex.ext_iff, secondCoord_re, secondCoord_im, Complex.zero_re, Complex.zero_im]
  rw [← hz]
  constructor
  · rintro ⟨z, rfl⟩
    exact secondCoord_c2 _ _
  · intro h
    by_contra hx
    exact secondCoord_ne_zero ⟨x, hx⟩ h

theorem continuous_coord (i : Fin 4) :
    Continuous fun x : 𝕊³ => (x : EuclideanSpace ℝ (Fin 4)) i := by
  fun_prop

def unknotArc (u : Circle) (t : ℝ) : 𝕊³ :=
  ⟨c2 ((Real.cos t : ℂ) * u) (Real.sin t), mem_sphere_c2 (by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq])⟩

theorem continuous_unknotArc (u : Circle) : Continuous (unknotArc u) := by
  refine Continuous.subtype_mk (continuous_c2.comp (Continuous.prodMk ?_ ?_)) _
  · fun_prop
  · exact Complex.continuous_ofReal.comp Real.continuous_sin

theorem closure_unknotHalfDisc : closure unknotHalfDisc = unknotDisc := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx => ⟨hx.1.le, hx.2⟩) ?_
    exact (isClosed_le continuous_const (continuous_coord 2)).inter
      (isClosed_eq (continuous_coord 3) continuous_const)
  · rintro x ⟨h2, h3⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact subset_closure ⟨h2, h3⟩
    · obtain ⟨u, rfl⟩ := (mem_range_unknot_iff x).2 ⟨h2.symm, h3⟩
      have h0 : unknotArc u 0 = unknot u := by
        apply Subtype.ext
        simp [unknotArc, unknot]
      rw [← h0]
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (((continuous_unknotArc u).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      refine ⟨?_, ?_⟩
      · simpa [unknotArc, c2, Complex.sin_ofReal_re] using Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      · simp [unknotArc, c2]

theorem unknotDisc_diff_unknotHalfDisc : unknotDisc \ unknotHalfDisc = Set.range unknot := by
  ext x
  rw [mem_range_unknot_iff]
  constructor
  · rintro ⟨⟨h2, h3⟩, h⟩
    exact ⟨le_antisymm (not_lt.1 fun hlt => h ⟨hlt, h3⟩) h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨h2.ge, h3⟩, fun h => h.1.ne' h2⟩

def unknotPlusPoint : Set (𝕊³ ⊕ Unit) := Sum.inl '' Set.range unknot ∪ {Sum.inr ()}

theorem range_inl_compl_unknot :
    Set.range (fun x : ↥(Set.range unknot)ᶜ => (Sum.inl x.1 : 𝕊³ ⊕ Unit)) = unknotPlusPointᶜ := by
  ext y
  rcases y with y | u
  · simp [unknotPlusPoint]
  · simp [unknotPlusPoint]

def plusPointComplEquiv : ↥(Set.range unknot)ᶜ ≃ₜ ↥unknotPlusPointᶜ :=
  (IsEmbedding.inl.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr range_inl_compl_unknot)

theorem coe_plusPointComplEquiv (x : ↥(Set.range unknot)ᶜ) :
    (plusPointComplEquiv x : 𝕊³ ⊕ Unit) = Sum.inl x.1 :=
  rfl

def plusPointProj (y : ↥unknotPlusPointᶜ) : Circle :=
  unknotProj (plusPointComplEquiv.symm y)

theorem isFiberBundle_plusPointProj :
    Bundle.IsFiberBundle (Metric.ball (0 : ℂ) 1) plusPointProj :=
  isFiberBundle_of_homeomorph
    (plusPointComplEquiv.symm.trans (unknotComplEquiv.trans unknotTrivialization)) (fun _ => rfl)

end UnknotFibration
