/-
Expansions at the boundary under changes of coordinates that keep it.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# Expansions under maps that keep the boundary

Let `T` be smooth up to `y = 0`, keep the boundary and not flatten `y`, so that `T³ = y w` with
`w` positive.  A term `y ^ γ (log y) ^ p c(x)` composed with `T` is a sum of terms in `y` times
functions of `w` and of the tangential part of `T`; both have expansions to every order, so
composition with `T` keeps expansions and polyhomogeneity.  Functions of `w` are expanded by
induction on the order, since `y ∂_y w` is conormal of order one.

## Main definitions

* `KapustinWitten.heightRatio T`: the quotient of the normal coordinates.

## Main results

* `KapustinWitten.HasExpansionTo.comp`: composition keeps the order of an expansion.
* `KapustinWitten.HasFullExpansion.comp`: composition keeps expansions to every order.
* `KapustinWitten.isPolyhomogeneousOn_affineChange`: composition followed by an affine map of
  the values that is smooth up to the boundary keeps polyhomogeneity.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V V' : Set Coord} {T : Coord → Coord}

/-- The quotient of the normal coordinates of the image and of the point. -/
def heightRatio (T : Coord → Coord) (z : Coord) : ℝ := (z 3)⁻¹ * T z 3

namespace IsBoundaryMap

variable (h : IsBoundaryMap V V' T)
include h

/-- The quotient is positive where `y > 0`. -/
theorem heightRatio_pos {z : Coord} (hz : z ∈ V ∩ upperPart) : 0 < heightRatio T z :=
  mul_pos (inv_pos.2 hz.2) (h.mapsTo_upperPart hz).2

/-- The quotient is conormal of order zero. -/
theorem isConormal_heightRatio : IsConormal 0 V (heightRatio T) := by
  have := (isConormal_rpow h.isOpen (-1)).smul h.isOpen h.isConormal_height
  rw [neg_add_cancel] at this
  exact this.congr h.isOpen fun z _ => by simp [heightRatio, Real.rpow_neg_one]

/-- Its normal derivative is conormal of order one. -/
theorem isConormal_normalDeriv_heightRatio :
    IsConormal 1 V (conormalDeriv [3] (heightRatio T)) := by
  have := (isConormal_rpow h.isOpen (-1)).smul h.isOpen h.isConormal_sub_height
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at this
  refine this.congr h.isOpen fun z hz => ?_
  have hy : (0 : ℝ) < z 3 := hz.2
  have hd := ((hasDerivAt_inv hy.ne').comp_hasFDerivAt z (hasFDerivAt_apply (3 : Fin 4) z)).mul
    ((contDiffAt_of_contDiffOn_closedUpperPart h.isOpen (h.contDiffOn_component 3)
      hz).differentiableAt (by simp)).hasFDerivAt
  simp only [conormalDeriv, if_true, Real.rpow_neg_one]
  rw [show fderiv ℝ (heightRatio T) z = _ from hd.fderiv]
  simp
  field_simp
  ring

/-- The quotient has expansions to every order. -/
theorem hasExpansionTo_heightRatio (N : ℝ) :
    HasExpansionTo V N fun z => (heightRatio T z : ℂ) := by
  have hk : ∀ M, HasExpansionTo V M (complexTerm (-1) 0 fun _ => 1) :=
    fun _ => .of_mem (complexTerm_mem _ _ contDiffOn_const)
  refine (hasExpansionTo_mul h.isOpen hk (hasExpansionTo_of_contDiffOn h.isOpen
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.contDiffOn_component 3))) N).congr fun z hz => ?_
  simp [heightRatio, complexTerm, Complex.exp_neg, Complex.ofReal_log hz.2.le,
    Complex.exp_log (Complex.ofReal_ne_zero.2 (show z 3 ≠ 0 from hz.2.ne'))]

/-- The derivatives of a function of the quotient. -/
theorem conormalDeriv_comp_heightRatio {Φ : ℝ → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ (Ioi 0)) (μ : Fin 4)
    {z : Coord} (hz : z ∈ V ∩ upperPart) :
    conormalDeriv [μ] (fun w => Φ (heightRatio T w)) z =
      conormalDeriv [μ] (heightRatio T) z • deriv Φ (heightRatio T z) := by
  have hw := ((h.isConormal_heightRatio 0).1 z hz).differentiableAt (by simp)
  have hΦ' := ((hΦ.contDiffAt (isOpen_Ioi.mem_nhds (h.heightRatio_pos hz))).differentiableAt
    (by simp)).hasDerivAt.hasFDerivAt
  simp only [conormalDeriv]
  rw [show fderiv ℝ (fun w => Φ (heightRatio T w)) z = _ from
    (hΦ'.comp z hw.hasFDerivAt).fderiv]
  simp
  split_ifs <;> ring

/-- Smooth functions of the quotient are conormal of order zero. -/
theorem isConormal_comp_heightRatio {Φ : ℝ → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ (Ioi 0)) :
    IsConormal 0 V fun z => Φ (heightRatio T z) := by
  intro n
  induction n generalizing Φ with
  | zero =>
    refine ⟨fun z hz => (hΦ.contDiffAt (isOpen_Ioi.mem_nhds (h.heightRatio_pos hz))).comp z
      ((h.isConormal_heightRatio 0).1 z hz), fun l hl K hK hKV => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨c, hc, hlow⟩ := h.exists_le_height K hK hKV
    obtain ⟨B, hB⟩ := (h.isConormal_heightRatio 0).2 [] le_rfl K hK hKV
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := B)).exists_bound_of_continuousOn
      (hΦ.continuousOn.mono fun r hr => hc.trans_le hr.1)
    refine ⟨C, fun z hz => ?_⟩
    have hy : (0 : ℝ) < z 3 := hz.2
    simp only [conormalDeriv, Real.rpow_zero, mul_one] at hB ⊢
    refine hC _ ⟨?_, (le_abs_self _).trans (hB z hz)⟩
    rw [heightRatio, inv_mul_eq_div, le_div_iff₀ hy]
    exact hlow z hz
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih hΦ).of_le (Nat.zero_le _), fun μ => ?_⟩
    have h1 := IsConormalUpTo.smul h.isOpen
      (k := fun z => conormalDeriv [μ] (heightRatio T) z)
      ((h.isConormal_heightRatio.deriv μ) n)
      (ih (hΦ.deriv_of_isOpen isOpen_Ioi le_rfl))
    rw [zero_add] at h1
    exact h1.congr h.isOpen fun z hz => (h.conormalDeriv_comp_heightRatio hΦ μ hz).symm

/-- Smooth functions of the quotient have expansions to every order. -/
theorem hasExpansionTo_comp_heightRatio {Φ : ℝ → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ (Ioi 0)) (N : ℝ) :
    HasExpansionTo V N fun z => Φ (heightRatio T z) := by
  suffices hnat : ∀ (n : ℕ) (Φ : ℝ → ℂ), ContDiffOn ℝ ∞ Φ (Ioi 0) →
      HasExpansionTo V (n : ℝ) fun z => Φ (heightRatio T z) by
    obtain ⟨n, hn⟩ := exists_nat_gt N
    exact (hnat n Φ hΦ).mono hn.le
  intro n
  induction n with
  | zero =>
    exact fun Φ hΦ => .of_isConormalNear (.of_isConormal
      (by simpa using h.isConormal_comp_heightRatio hΦ))
  | succ n ih =>
    intro Φ hΦ
    set k := fun z => ((conormalDeriv [3] (heightRatio T) z : ℝ) : ℂ)
    have hk : ∀ M, HasExpansionTo V M k := fun M =>
      ((h.hasExpansionTo_heightRatio M).deriv h.isOpen 3).congr fun z hz =>
        conormalDeriv_clm (h.isOpen.inter isOpen_upperPart)
          (h.isConormal_heightRatio 0).1 Complex.ofRealCLM [3] ⟨hz.1.1, hz.2⟩
    have hg := (ih _ (hΦ.deriv_of_isOpen isOpen_Ioi le_rfl)).mul h.isOpen hk
      (.of_isConormal (h.isConormal_normalDeriv_heightRatio.clm h.isOpen Complex.ofRealCLM))
    rw [Nat.cast_succ]
    refine hasExpansionTo_of_equation h.isOpen (r := 0)
      (.of_isConormal (h.isConormal_comp_heightRatio hΦ)) (fun z hz => ?_) hg (by positivity)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, k]
    rw [h.conormalDeriv_comp_heightRatio hΦ 3 hz, Complex.real_smul]

/-- A term composed with the map has expansions to every order, where its coefficient is defined
along the image. -/
theorem hasExpansionTo_complexTerm_comp {X : Set (Fin 3 → ℝ)}
    (hX : MapsTo (fun z => Fin.init (T z)) (V ∩ closedUpperPart) X) (γ : ℂ) (p : ℕ)
    {c : (Fin 3 → ℝ) → ℂ} (hc : ContDiffOn ℝ ∞ c X) (N : ℝ) :
    HasExpansionTo V N fun z => complexTerm γ p c (T z) := by
  set Φ : ℕ → ℝ → ℂ := fun m r => Complex.exp (γ * Real.log r) * (Real.log r : ℂ) ^ m
  have hΦ : ∀ m, ContDiffOn ℝ ∞ (Φ m) (Ioi 0) := fun m => by
    have hl : ContDiffOn ℝ ∞ (fun r : ℝ => (Real.log r : ℂ)) (Ioi 0) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiffOn_log.mono fun r (hr : 0 < r) => hr.ne')
    exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_const.mul hl)).mul
      (hl.pow m)
  have hcT : ContDiffOn ℝ ∞ (fun z => c (Fin.init (T z))) (V ∩ closedUpperPart) :=
    hc.comp (tangentialProj.contDiff.comp_contDiffOn h.contDiffOn) hX
  have key : ∀ m ∈ Finset.range (p + 1), HasExpansionTo V N fun z =>
      complexTerm γ m (fun _ => (p.choose m : ℂ)) z *
        (Φ (p - m) (heightRatio T z) * c (Fin.init (T z))) := fun m _ =>
    hasExpansionTo_mul h.isOpen (fun _ => .of_mem (complexTerm_mem _ _ contDiffOn_const))
      (hasExpansionTo_mul h.isOpen (h.hasExpansionTo_comp_heightRatio (hΦ _))
        (hasExpansionTo_of_contDiffOn h.isOpen hcT)) N
  refine (HasExpansionTo.sum _ key).congr fun z hz => ?_
  have hy : (0 : ℝ) < z 3 := hz.2
  have hw := h.heightRatio_pos (z := z) ⟨hz.1.1, hz.2⟩
  have hlog : Real.log (T z 3) = Real.log (z 3) + Real.log (heightRatio T z) := by
    rw [← Real.log_mul hy.ne' hw.ne', heightRatio, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  simp only [complexTerm, Φ, hlog, Complex.ofReal_add, mul_add, Complex.exp_add, add_pow,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- A finite sum of terms composed with the map has expansions to every order. -/
theorem hasExpansionTo_mem_comp {X : Set (Fin 3 → ℝ)}
    (hX : MapsTo (fun z => Fin.init (T z)) (V ∩ closedUpperPart) X) {S : Coord → ℂ}
    (hS : S ∈ termSubmodule X) (N : ℝ) : HasExpansionTo V N fun z => S (T z) := by
  induction hS using Submodule.span_induction generalizing N with
  | zero => exact .of_mem (zero_mem _)
  | add x y _ _ hx hy => exact ((hx N).add (hy N)).congr fun z _ => rfl
  | smul a x _ hx =>
    exact (hasExpansionTo_mul h.isOpen
      (hasExpansionTo_of_contDiffOn h.isOpen (contDiffOn_const (c := a))) hx N).congr
        fun z _ => rfl
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    exact h.hasExpansionTo_complexTerm_comp hX γ p hc N

end IsBoundaryMap

/-- **Composition keeps the order of an expansion.** -/
theorem HasExpansionTo.comp {M : ℝ} {f : Coord → ℂ} (hT : IsBoundaryMap V V' T)
    (hs : ∀ z ∈ V' ∩ upperPart, ContDiffAt ℝ ∞ f z) (hf : HasExpansionTo V' M f) :
    HasExpansionTo V M fun z => f (T z) := by
  obtain ⟨S, hS, hR⟩ := hf
  set X := boundaryPart V'
  have hXo : IsOpen X := isOpen_boundaryPart hT.isOpen_target
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 hT.contDiffOn.continuousOn _
    (hXo.preimage tangentialProj.continuous)
  have huo : IsOpen (u ∩ V) := hu.inter hT.isOpen
  have hT₁ : IsBoundaryMap (u ∩ V) V' T :=
    ⟨huo, hT.isOpen_target, hT.contDiffOn.mono (inter_subset_inter_left _ inter_subset_right),
      fun z hz => hT.mapsTo ⟨hz.1.2, hz.2⟩, fun z hz => hT.height_eq_zero z hz.2,
      fun K hK hKu => hT.exists_le_height K hK (hKu.trans inter_subset_right)⟩
  have hmap : MapsTo (fun z => Fin.init (T z)) (u ∩ V ∩ closedUpperPart) X := fun z hz =>
    (hue.symm.subset ⟨hz.1.1, hz.1.2, hz.2⟩).1
  have hfoot : ∀ x ∈ boundaryPart V, Fin.init (T (Fin.snoc x 0)) ∈ X := fun x hx => by
    have hz₀ : (Fin.snoc x 0 : Coord) 3 = 0 := snoc_height x 0
    show (Fin.snoc (Fin.init (T (Fin.snoc x 0))) 0 : Coord) ∈ V'
    have := (hT.mapsTo (x := Fin.snoc x 0) ⟨hx, by simp [closedUpperPart, hz₀]⟩).1
    have e := Fin.snoc_init_self (T (Fin.snoc x 0))
    rw [show T (Fin.snoc x 0) (Fin.last 3) = 0 from hT.height_eq_zero _ hx hz₀] at e
    rwa [e]
  have hparts : boundaryPart (u ∩ V) = boundaryPart V := by
    refine Subset.antisymm (fun x hx => hx.2) fun x hx => ⟨?_, hx⟩
    exact (hue.subset ⟨hfoot x hx, hx, by simp [closedUpperPart, snoc_height]⟩).1
  obtain ⟨S', hS', hR'⟩ := hT₁.hasExpansionTo_mem_comp hmap hS M
  rw [hparts] at hS'
  refine ⟨S', hS', ?_⟩
  suffices h : IsConormalNear (overBoundary V) M fun z => f (T z) - S' z from
    fun U Y hU hY hUV => h U Y hU hY (boundaryBox_subset_overBoundary hY hUV)
  refine IsConormalNear.of_forall_exists (fun z hz => ?_) fun x hx => ?_
  · exact ((hs _ (hT.mapsTo_upperPart ⟨hz.1.1, hz.2⟩)).comp z
      (contDiffAt_of_contDiffOn_closedUpperPart hT.isOpen hT.contDiffOn ⟨hz.1.1, hz.2⟩)).sub
        (contDiffAt_of_mem_termSubmodule (isOpen_boundaryPart hT.isOpen) hS' ⟨hz.1.2, hz.2⟩)
  rw [boundaryPart_overBoundary] at hx
  obtain ⟨U', Y', hU', hY', hxU', hUV'⟩ :=
    exists_boundaryBox_subset hT.isOpen_target (hfoot x hx)
  obtain ⟨w, hw, hwe⟩ := continuousOn_iff'.1 hT.contDiffOn.continuousOn _
    (isOpen_boundaryBox hU' Y')
  have hz₀ : (Fin.snoc x 0 : Coord) 3 = 0 := snoc_height x 0
  have hxw : (Fin.snoc x 0 : Coord) ∈ w := (hwe.subset ⟨⟨hxU', by
    rw [hT.height_eq_zero _ hx hz₀, abs_zero]; exact hY'⟩, hx, by
      simp [closedUpperPart, hz₀]⟩).1
  obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset (huo.inter hw)
    (x := x) ⟨hparts.symm.subset hx, hxw⟩
  have hB := isOpen_boundaryBox hU Y
  have hTB : IsBoundaryMap (boundaryBox U Y) (boundaryBox U' Y') T :=
    ⟨hB, isOpen_boundaryBox hU' Y',
      hT.contDiffOn.mono (inter_subset_inter_left _ fun z hz => (hUW hz).1.2),
      fun z hz => ⟨(hwe.symm.subset ⟨(hUW hz.1).2, (hUW hz.1).1.2, hz.2⟩).1,
        (hT.mapsTo ⟨(hUW hz.1).1.2, hz.2⟩).2⟩,
      fun z hz => hT.height_eq_zero z (hUW hz).1.2,
      fun K hK hKB => hT.exists_le_height K hK fun z hz => (hUW (hKB hz)).1.2⟩
  refine ⟨boundaryBox U Y, hB, ⟨by rwa [Fin.init_snoc], by rwa [hz₀, abs_zero]⟩, ?_⟩
  exact (((hR U' Y' hU' hY' hUV').comp hTB).add hB
    (hR' U Y hU hY fun z hz => (hUW hz).1)).congr hB fun z _ => sub_add_sub_cancel _ _ _

/-- **Composition keeps expansions to every order.** -/
theorem HasFullExpansion.comp {f : Coord → E} (hT : IsBoundaryMap V V' T)
    (hs : ∀ z ∈ V' ∩ upperPart, ContDiffAt ℝ ∞ f z) (hf : HasFullExpansion V' f) :
    HasFullExpansion V fun z => f (T z) := fun L N =>
  (hf L N).comp hT fun z hz => (Complex.ofRealCLM.comp L).contDiff.contDiffAt.comp z (hs z hz)

/-- A function polyhomogeneous on the half of an open set is smooth where `y > 0`. -/
theorem contDiffAt_of_isPolyhomogeneousOn (hV : IsOpen V) {f : Coord → E}
    (hf : IsPolyhomogeneousOn (V ∩ closedUpperPart) f) {z : Coord} (hz : z ∈ V ∩ upperPart) :
    ContDiffAt ℝ ∞ f z :=
  hf.2.1.contDiffAt (mem_of_superset ((hV.inter isOpen_upperPart).mem_nhds hz)
    fun _ hw => ⟨⟨hw.1, upperPart_subset hw.2⟩, hw.2⟩)

/-- **Composition followed by an affine map of the values, smooth up to the boundary, keeps
polyhomogeneity**, as in a change of chart and trivialisation of a connection form. -/
theorem isPolyhomogeneousOn_affineChange [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hT : IsBoundaryMap V V' T) {f : Coord → E} {J : Coord → E →L[ℝ] F} {R : Coord → F}
    (hJ : ContDiffOn ℝ ∞ J (V ∩ closedUpperPart)) (hR : ContDiffOn ℝ ∞ R (V ∩ closedUpperPart))
    (hf : IsPolyhomogeneousOn (V' ∩ closedUpperPart) f) :
    IsPolyhomogeneousOn (V ∩ closedUpperPart) fun z => J z (f (T z)) + R z := by
  have hs := fun z (hz : z ∈ V' ∩ upperPart) =>
    contDiffAt_of_isPolyhomogeneousOn hT.isOpen_target hf hz
  refine isPolyhomogeneousOn_of_hasExpansionTo hT.isOpen (fun z hz => ?_) ?_
  · exact (((contDiffAt_of_contDiffOn_closedUpperPart hT.isOpen hJ hz).clm_apply
      ((hs _ (hT.mapsTo_upperPart hz)).comp z (contDiffAt_of_contDiffOn_closedUpperPart
        hT.isOpen hT.contDiffOn hz))).add
      (contDiffAt_of_contDiffOn_closedUpperPart hT.isOpen hR hz)).contDiffWithinAt
  exact ((hasFullExpansion_of_contDiffOn hT.isOpen hJ).bilinear hT.isOpen
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    ((HasFullExpansion.of_isPolyhomogeneousOn hT.isOpen_target hf).comp hT hs)).add
    (hasFullExpansion_of_contDiffOn hT.isOpen hR)

end KapustinWitten

end
