/-
The twist vector field of a closed geodesic in logarithmic lambda coordinates.
-/
import Canon.Lemmas.Teichmuller.Penner.WPAxes
import Canon.Lemmas.Teichmuller.Penner.WPGeodesic

/-!
# Twist fields and lengths

The twist along the translates of the axis of `g` is a smooth bounded vector field in the
logarithms of the lambda lengths, and the two-form of the triangulation pairs it with any vector
to half the derivative of the length of `g`.

## Main definitions and statements

* `Teichmuller.Penner.axisLength`: the translation length of `g` as a function of the point.
* `Teichmuller.Penner.exists_twistField`: the field, with the pairing.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

/-- The translation length of the holonomy of `g`. -/
noncomputable def axisLength (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (y : ι → ℝ) :
    ℝ :=
  2 * Real.arcosh (|ρ g y 0 0 + ρ g y 1 1| / 2)

/-- A smooth function along a line. -/
theorem hasDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (y v : V) :
    HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiable (by simp) y).hasFDerivAt
  exact hd.comp_hasDerivAt (0 : ℝ) hline

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {g : G} (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|)

include hsm hyp in
omit [Group G] in
/-- The length is smooth. -/
theorem contDiff_axisLength : ContDiff ℝ ∞ (axisLength ρ g) := by
  refine contDiff_iff_contDiffAt.2 fun y => ContDiffAt.mul contDiffAt_const ?_
  have hx : |ρ g y 0 0 + ρ g y 1 1| / 2 ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.2 (by linarith [hyp y])
  have hf : ContDiffAt ℝ ∞ (fun y => |ρ g y 0 0 + ρ g y 1 1| / 2) y :=
    (((hsm g 0 0).add (hsm g 1 1)).contDiffAt.abs
      (abs_pos.1 (by linarith [hyp y] : (0 : ℝ) < |ρ g y 0 0 + ρ g y 1 1|))).div_const 2
  exact ContDiffAt.comp (g := Real.arcosh) (f := fun y => |ρ g y 0 0 + ρ g y 1 1| / 2) y
    (Real.contDiffAt_arcosh (n := ∞) hx) hf

include hsm hyp in
/-- The axes vary smoothly. -/
theorem contDiff_axisAt (k : G ⧸ Subgroup.zpowers g) (i j : Fin 2) :
    ContDiff ℝ ∞ fun y => axisAt ρ g y k i j := by
  have hM : ∀ i j, ContDiff ℝ ∞ fun y => axisMat (ρ g y) i j := fun i j => by
    have htr := (hsm g 0 0).add (hsm g 1 1)
    have h0 : ∀ y, ρ g y 0 0 + ρ g y 1 1 ≠ 0 := fun y =>
      abs_pos.1 (by linarith [hyp y])
    have h4 : ∀ y, 0 < (ρ g y 0 0 + ρ g y 1 1) ^ 2 - 4 := fun y => by
      nlinarith [sq_abs (ρ g y 0 0 + ρ g y 1 1), hyp y]
    have habs : ContDiff ℝ ∞ fun y => |ρ g y 0 0 + ρ g y 1 1| :=
      contDiff_iff_contDiffAt.2 fun y => htr.contDiffAt.abs (h0 y)
    simp only [axisMat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    refine ((htr.div habs fun y => abs_ne_zero.2 (h0 y)).div
      (((htr.pow 2).sub contDiff_const).sqrt fun y => (h4 y).ne') fun y =>
        (Real.sqrt_pos.2 (h4 y)).ne').mul ((hsm g i j).sub ?_)
    exact (htr.div_const 2).mul contDiff_const
  simp only [axisAt, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;>
    first
      | exact (((hsm _ _ _).mul (hM _ _)).add ((hsm _ _ _).mul (hM _ _))).mul (hsm _ _ _) |>.add
          ((((hsm _ _ _).mul (hM _ _)).add ((hsm _ _ _).mul (hM _ _))).mul (hsm _ _ _).neg)
      | fun_prop

include hdet hyp in
omit [Fintype ι] in
/-- Every translate has a unit generator. -/
theorem axisAt_trace_det (y : ι → ℝ) (k : G ⧸ Subgroup.zpowers g) :
    axisAt ρ g y k 0 0 + axisAt ρ g y k 1 1 = 0 ∧ 4 * (axisAt ρ g y k).det = -1 := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := exists_hyperbolic_decomp (hdet g y) (hyp y)
  refine ⟨by rw [axisAt, conj_trace (hdet _ _)]; exact axisMat_trace _, ?_⟩
  rw [axisAt, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, hdet, one_mul]
  simpa using h

include hdet hsm hsgn hyp

/-- **The twist field.**  It is smooth and bounded, it is the variation of the edges under the
shift from any base cusp, and the two-form pairs it with any vector to half the derivative of
the length. -/
theorem exists_twistField (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {F : Type*} [Fintype F] {side : F → Fin 3 → ι} (hlo : LiesOver G T.label side) :
    ∃ (X : (ι → ℝ) → ι → ℝ) (R : ℝ),
      (∀ i, ContDiff ℝ ∞ fun y => X y i) ∧ (∀ y i, |X y i| ≤ R) ∧
      (∀ y b₀, IsEdgeVariation T (logVec T B y)
        (fun c => shift (axisAt ρ g y) (axisSide T B ρ g) b₀ c *ᵥ logVec T B y c) (X y)) ∧
      ∀ y v, sideForm side (X y) v = fderiv ℝ (axisLength ρ g) y v / 2 := by
  classical
  have := T.isFareyAction
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  set left := axisSide T B ρ g
  have hA₀ : ∀ y k, axisAt ρ g y k 0 0 + axisAt ρ g y k 1 1 = 0 := fun y k =>
    (axisAt_trace_det hdet hyp y k).1
  have hfin := finite_separating hdet hsgn hyp hin
  choose ea eb hab using fun i => (T.exists_label_eq i).elim (fun s => Sym2.ind (fun a b h =>
    (⟨a, b, h⟩ : ∃ a b, T.label s(a, b) = some i)) s)
  have hne : ∀ i, ea i ≠ eb i := fun i => (T.isEdge_of_label_eq_some (hab i)).ne
  let X : (ι → ℝ) → ι → ℝ := fun y i =>
    ∑ k ∈ (hfin (eb i) (ea i)).toFinset, crossSign (K := ℝ) left k (eb i) (ea i) *
      det (of ![axisAt ρ g y k *ᵥ logVec T B y (ea i), logVec T B y (eb i)]) /
        det (of ![logVec T B y (ea i), logVec T B y (eb i)])
  have hsupp : ∀ (A : G ⧸ Subgroup.zpowers g → Matrix (Fin 2) (Fin 2) ℝ) i,
      (Function.support fun k => crossSign (K := ℝ) left k (eb i) (ea i) • A k) ⊆
        ↑(hfin (eb i) (ea i)).toFinset := fun A i k hk => by
    rw [Set.Finite.coe_toFinset]
    exact fun h => hk (by simp [crossSign, left, h])
  -- the variation of any lift of an edge is that of the chosen one
  have hval : ∀ y b₀ a b i, T.label s(a, b) = some i →
      dlogDet (logVec T B y a) (logVec T B y b)
        (shift (axisAt ρ g y) left b₀ a *ᵥ logVec T B y a)
        (shift (axisAt ρ g y) left b₀ b *ᵥ logVec T B y b) = X y i := by
    intro y b₀ a b i hi
    have hformula : ∀ a b, dlogDet (logVec T B y a) (logVec T B y b)
        (shift (axisAt ρ g y) left b₀ a *ᵥ logVec T B y a)
        (shift (axisAt ρ g y) left b₀ b *ᵥ logVec T B y b) =
        det (of ![shift (axisAt ρ g y) left b a *ᵥ logVec T B y a, logVec T B y b]) /
          det (of ![logVec T B y a, logVec T B y b]) := fun a b => by
      rw [dlogDet, det_shift_mulVec_add _ left (hA₀ y) hfin]
    have hsymm : ∀ a b, dlogDet (logVec T B y a) (logVec T B y b)
        (shift (axisAt ρ g y) left b₀ a *ᵥ logVec T B y a)
        (shift (axisAt ρ g y) left b₀ b *ᵥ logVec T B y b) =
        dlogDet (logVec T B y b) (logVec T B y a)
        (shift (axisAt ρ g y) left b₀ b *ᵥ logVec T B y b)
        (shift (axisAt ρ g y) left b₀ a *ᵥ logVec T B y a) := fun a b => by
      simp only [dlogDet, det_pair]
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    have hmove : ∀ (h : G) a b,
        det (of ![shift (axisAt ρ g y) left (h • b) (h • a) *ᵥ logVec T B y (h • a),
            logVec T B y (h • b)]) / det (of ![logVec T B y (h • a), logVec T B y (h • b)]) =
        det (of ![shift (axisAt ρ g y) left b a *ᵥ logVec T B y a, logVec T B y b]) /
          det (of ![logVec T B y a, logVec T B y b]) := by
      intro h a b
      obtain ⟨s, hs, ha⟩ := hsgn h a
      obtain ⟨t, ht, hb⟩ := hsgn h b
      rw [shift_smul (axisAt ρ g y) left h (axisAt_smul hdet hsgn y h)
        (axisSide_smul hdet hsgn h) hfin, ha y, hb y, mulVec_smul, mulVec_mulVec,
        Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.mul_one, ← mulVec_mulVec,
        det_smul_left, det_smul_right, det_mulVec_pair, det_smul_left, det_smul_right,
        det_mulVec_pair, hdet, one_mul, one_mul]
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> field_simp
    have hX : dlogDet (logVec T B y (ea i)) (logVec T B y (eb i))
        (shift (axisAt ρ g y) left b₀ (ea i) *ᵥ logVec T B y (ea i))
        (shift (axisAt ρ g y) left b₀ (eb i) *ᵥ logVec T B y (eb i)) = X y i := by
      rw [hformula, shift, finsum_eq_sum_of_support_subset _ (hsupp _ i)]
      simp only [X, det_pair, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨h, hh⟩ := T.exists_smul_eq _ _ i (hab i) hi
    rw [← hX, hformula (ea i)]
    rw [Sym2.map_mk, Sym2.eq_iff] at hh
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hformula, hmove]
    · rw [hsymm, hformula, hmove]
  have hvar : ∀ y b₀, IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ g y) left b₀ c *ᵥ logVec T B y c) (X y) := fun y b₀ a b i hi =>
    (hval y b₀ a b i hi).symm
  refine ⟨X, ∑ i, ((hfin (eb i) (ea i)).toFinset.card : ℝ), fun i => ?_, fun y i => ?_, hvar,
    fun y v => ?_⟩
  · simp only [X, det_pair, mulVec_pair]
    refine ContDiff.sum fun k _ => ?_
    have hA := contDiff_axisAt hsm hyp k
    have hu := fun c j => contDiff_logVec (T := T) (B := B) c j
    refine (contDiff_const.mul ((((hA 0 0).mul (hu _ 0)).add ((hA 0 1).mul (hu _ 1))).mul (hu _ 1)
      |>.sub ((((hA 1 0).mul (hu _ 0)).add ((hA 1 1).mul (hu _ 1))).mul (hu _ 0)))).div
      (((hu _ 0).mul (hu _ 1)).sub ((hu _ 1).mul (hu _ 0))) fun y => ?_
    have := det_logVec_ne_zero (T := T) (B := B) y (hne i)
    rwa [det_pair] at this
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((hfin (eb i) (ea i)).toFinset.card : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k hk => ?_).trans (by simp)
    rw [Set.Finite.mem_toFinset] at hk
    obtain ⟨hA, hA2⟩ := axisAt_trace_det hdet hyp y k
    have hiff := fun c => axisSide_iff hdet hsgn hyp hcont y k c
    have hnz : ∀ c, axisForm (axisAt ρ g y k) (logVec T B y c) ≠ 0 := fun c => by
      obtain ⟨s, hs, h⟩ := hsgn k.out (k.out⁻¹ • c)
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have h' := h y
      rw [smul_inv_smul] at h'
      rw [h', axisAt, axisForm_conj (hdet _ _) _ _ hss]
      exact axisForm_ne_zero hdet hsgn hyp y _
    have hd := abs_pos.2 (det_logVec_ne_zero (T := T) (B := B) y (hne i))
    have hsign : |crossSign (K := ℝ) left k (eb i) (ea i)| = 1 := by
      by_cases p : left k (ea i) <;> by_cases q : left k (eb i)
      · exact absurd (iff_of_true q p) hk
      · simp [crossSign, p, q]
      · simp [crossSign, p, q]
      · exact absurd (iff_of_false q p) hk
    rw [abs_div, abs_mul, hsign, one_mul, div_le_one hd]
    have hneg : ∀ {c}, ¬ left k c → axisForm (axisAt ρ g y k) (logVec T B y c) < 0 := fun {c} h =>
      lt_of_le_of_ne (not_lt.1 fun h' => h ((hiff c).2 h')) (hnz c)
    by_cases hl : left k (ea i)
    · have := abs_det_mulVec_lt hA hA2 ((hiff _).1 hl) (hneg fun h => hk (iff_of_true h hl))
      linarith [abs_nonneg (det (of ![axisAt ρ g y k *ᵥ logVec T B y (ea i),
        logVec T B y (eb i)]))]
    · have hr : left k (eb i) := Classical.byContradiction fun h => hk (iff_of_false h hl)
      have := abs_det_mulVec_lt hA hA2 ((hiff _).1 hr) (hneg hl)
      have e := det_mulVec_add_det_mulVec hA (logVec T B y (ea i)) (logVec T B y (eb i))
      have e1 : det (of ![axisAt ρ g y k *ᵥ logVec T B y (eb i), logVec T B y (ea i)]) =
          det (of ![axisAt ρ g y k *ᵥ logVec T B y (ea i), logVec T B y (eb i)]) := by
        simp only [det_pair] at e ⊢
        linear_combination -e
      have e2 : |det (of ![logVec T B y (eb i), logVec T B y (ea i)])| =
          |det (of ![logVec T B y (ea i), logVec T B y (eb i)])| := by
        simp only [det_pair]; rw [abs_sub_comm]; ring_nf
      rw [e1, e2] at this
      linarith [abs_nonneg (det (of ![axisAt ρ g y k *ᵥ logVec T B y (ea i),
        logVec T B y (eb i)]))]
  · -- the pairing
    let δu : C → Fin 2 → ℝ := fun c i => fderiv ℝ (fun y => logVec T B y c i) y v
    let δρ : G → Matrix (Fin 2) (Fin 2) ℝ := fun h => of fun i j =>
      fderiv ℝ (fun y => ρ h y i j) y v
    have hdu : ∀ c i, HasDerivAt (fun t : ℝ => logVec T B (y + t • v) c i) (δu c i) 0 :=
      fun c i => hasDerivAt_line (contDiff_logVec c i) y v
    have hdρ : ∀ h i j, HasDerivAt (fun t : ℝ => ρ h (y + t • v) i j) (δρ h i j) 0 :=
      fun h i j => hasDerivAt_line (hsm h i j) y v
    have hequiv : ∀ h c, ∃ s : ℝ, s ≠ 0 ∧
        logVec T B y (h • c) = s • (ρ h y *ᵥ logVec T B y c) ∧
        δu (h • c) = s • (δρ h *ᵥ logVec T B y c + ρ h y *ᵥ δu c) := by
      intro h c
      obtain ⟨s, hs, hh⟩ := hsgn h c
      refine ⟨s, by rcases hs with rfl | rfl <;> norm_num, hh y, funext fun i => ?_⟩
      have h1 := hdu (h • c) i
      have h2 := hasDerivAt_smul_mulVec (M := fun t => ρ h (y + t • v))
        (v := fun t => logVec T B (y + t • v) c) s (hdρ h) (hdu c) i
      simp only [zero_smul, add_zero] at h2
      refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
      exact congrFun (hh _) i
    have hY : IsEdgeVariation T (logVec T B y) δu v := by
      intro a b i hi
      have h1 := hasDerivAt_log_abs_det (u := fun t => logVec T B (y + t • v) a)
        (v := fun t => logVec T B (y + t • v) b) (hdu a) (hdu b)
        (det_logVec_ne_zero _ (T.isEdge_of_label_eq_some hi).ne)
      simp only [zero_smul, add_zero] at h1
      have h2 : HasDerivAt (fun t : ℝ => y i + t * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
      refine h2.unique (h1.congr_of_eventuallyEq (.of_forall fun t => ?_))
      dsimp only
      rw [log_abs_det_logVec hin _ hi]
      simp
    obtain ⟨e₀, he₀, hfwd⟩ := exists_crossing hdet hsgn hyp hin
    set k₀ : G ⧸ Subgroup.zpowers g := ((1 : G) : G ⧸ Subgroup.zpowers g) with hk₀
    obtain ⟨m, hm⟩ : ∃ m : ℤ, k₀.out = g ^ m := by
      obtain ⟨⟨z, hz⟩, hz'⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) (1 : G)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      exact ⟨m, by rw [hk₀, hz', one_mul]⟩
    have hAk₀ : axisAt ρ g y k₀ = axisMat (ρ g y) := by
      rw [axisAt, hm, ← axisMat_holonomy_conj hdet hsgn (g ^ m) g g
        ((Commute.refl g).zpow_right m).eq y]
    have hleft₀ : ∀ c, left k₀ c ↔ AxisLeft T B ρ g c := fun c => by
      show AxisLeft T B ρ g (k₀.out⁻¹ • c) ↔ _
      rw [hm, ← _root_.zpow_neg, axisLeft_zpow_smul hdet hsgn]
    have hset : {c | left k₀ c} = {c | AxisLeft T B ρ g c} := Set.ext hleft₀
    have hg1 : g ≠ 1 := fun h =>
      smul_ne_of_hyperbolic hdet hsgn hyp B.1.1 (by rw [h, one_smul])
    have key := sideForm_twist_eq (P := G ⧸ Subgroup.zpowers g) hlo hin
      (fun a b => det_logVec_ne_zero (T := T) (B := B) y) (fun h => hdet h y) hequiv (hA₀ y)
      (axisAt_smul hdet hsgn y) (axisSide_smul hdet hsgn) hfin (k₀ := k₀)
      (fun k => ⟨k.out, by
        show ((k.out * 1 : G) : G ⧸ Subgroup.zpowers g) = k
        rw [mul_one, QuotientGroup.out_eq']⟩) hg1
      (fun h => by
        show ((h * 1 : G) : G ⧸ Subgroup.zpowers g) = ((1 : G) : G ⧸ Subgroup.zpowers g) ↔ _
        rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff, Subgroup.mem_zpowers_iff])
      (fun a b x z ha hb hx hz => not_crosses_axisLeft hdet hsgn hyp ((hleft₀ a).1 ha)
        ((hleft₀ b).1 hb) (fun h => hx ((hleft₀ x).2 h)) (fun h => hz ((hleft₀ z).2 h)))
      (hset ▸ he₀) hfwd e₀.1 (hvar y e₀.1) hY
    rw [key, hAk₀]
    -- the trace is half the variation of the length
    have hne0 : ∀ y, ρ g y 0 0 + ρ g y 1 1 ≠ 0 := fun y => abs_pos.1 (by linarith [hyp y])
    have hsame : ∀ t : ℝ, |ρ g y 0 0 + ρ g y 1 1| / (ρ g y 0 0 + ρ g y 1 1) *
        (ρ g (y + t • v) 0 0 + ρ g (y + t • v) 1 1) =
        |ρ g (y + t • v) 0 0 + ρ g (y + t • v) 1 1| := by
      intro t
      have hpos : 0 < (ρ g y 0 0 + ρ g y 1 1) *
          (ρ g (y + t • v) 0 0 + ρ g (y + t • v) 1 1) :=
        mul_pos_of_forall_ne_zero ((hcont g 0 0).add (hcont g 1 1)) hne0 y (y + t • v)
      rcases lt_or_gt_of_ne (hne0 y) with h | h
      · rw [abs_of_neg h, abs_of_neg (neg_of_mul_pos_right hpos h.le), neg_div, div_self h.ne,
          neg_one_mul]
      · rw [abs_of_pos h, abs_of_pos ((pos_iff_pos_of_mul_pos hpos).1 h), div_self h.ne', one_mul]
    set ε := |ρ g y 0 0 + ρ g y 1 1| / (ρ g y 0 0 + ρ g y 1 1)
    have hε : ε * ε = 1 := by
      simp only [ε]
      rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero (hne0 y) (hne0 y))]
    have hL := hasDerivAt_line (contDiff_axisLength hsm hyp) y v
    have h := trace_adjugate_axisGen_mul (M := fun t : ℝ => ε • ρ g (y + t • v)) (M' := ε • δρ g)
      (L := fun t => axisLength ρ g (y + t • v)) (t := 0)
      (fun i j => (hdρ g i j).const_mul ε) (fun t => by
        rw [Matrix.det_smul, hdet]; simp [pow_two, hε])
      (fun t => by
        rw [axisLength, mul_div_cancel_left₀ _ two_ne_zero,
          Real.cosh_arcosh (by linarith [hyp (y + t • v)]), Matrix.trace_fin_two]
        simp only [Matrix.smul_apply, smul_eq_mul]
        linarith [hsame t]) hL (by
        simp only [zero_smul, add_zero, axisLength]
        exact (mul_pos two_pos (Real.arcosh_pos (by linarith [hyp y]))).ne')
    simp only [zero_smul, add_zero] at h
    have hgen : axisGen (ε • ρ g y) (axisLength ρ g y) = axisMat (ρ g y) := by
      rw [axisLength, ← axisMat_eq_axisGen (mul_pos two_pos (Real.arcosh_pos (by linarith [hyp y])))]
      · rcases mul_self_eq_one_iff.1 hε with h1 | h1
        · rw [h1, one_smul]
        · rw [h1, neg_one_smul, axisMat_neg]
      · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (by linarith [hyp y])]
        simp only [Matrix.smul_apply, smul_eq_mul]
        have := hsame 0
        simp only [zero_smul, add_zero] at this
        linarith
    rw [hgen] at h
    rw [← h, Matrix.adjugate_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Fintype.card_fin]
    simp [hε]

end Teichmuller.Penner
