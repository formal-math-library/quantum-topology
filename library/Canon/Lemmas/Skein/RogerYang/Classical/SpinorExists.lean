/-
The existence of spinor fields.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.SpinCircle
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Covering.Basic

/-!
# Existence of spinor fields

The lifted vectors form a circle bundle over the contractible half-plane, so every loop of them is
homotopic to a multiple of a fibre circle, whose transport is the identity.  So the transport of
spinors depends only on the two ends and gives a spinor field.

## Main statements

* `Skein.RogerYang.Classical.IsTransport.eq_one_of_loop`: loops have trivial transport.
* `Skein.RogerYang.Classical.exists_isSpinor`: the spinor field.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {P : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar} {T : SL(2, ℝ)}

/-- The straight homotopy to a point in the upper half-plane. -/
def segPoint (z z₀ : ℍ) (u : unitInterval) : ℍ :=
  UpperHalfPlane.mk ((1 - (u : ℝ)) • (z : ℂ) + (u : ℝ) • (z₀ : ℂ)) (by
    simp only [Complex.add_im, Complex.smul_im, UpperHalfPlane.coe_im, smul_eq_mul]
    rcases u.2.1.eq_or_lt with h | h
    · rw [← h]
      simpa using z.im_pos
    · nlinarith [mul_pos h z₀.im_pos, mul_nonneg (sub_nonneg.2 u.2.2) z.im_pos.le])

/-- The end of the homotopy, and a constant homotopy. -/
theorem segPoint_eq (z z₀ : ℍ) (u : unitInterval) :
    segPoint z z₀ 0 = z ∧ segPoint z z₀ 1 = z₀ ∧ segPoint z₀ z₀ u = z₀ := by
  refine ⟨UpperHalfPlane.ext ?_, UpperHalfPlane.ext ?_, UpperHalfPlane.ext ?_⟩
  · simp [segPoint]
  · simp [segPoint]
  · simp [segPoint]
    ring

/-- The homotopy is continuous. -/
theorem continuous_segPoint {X : Type*} [TopologicalSpace X] {z : X → ℍ} {u : X → unitInterval}
    (z₀ : ℍ) (hz : Continuous z) (hu : Continuous u) :
    Continuous fun x => segPoint (z x) z₀ (u x) := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  exact ((continuous_const.sub (continuous_subtype_val.comp hu)).smul
    (UpperHalfPlane.continuous_coe.comp hz)).add
    ((continuous_subtype_val.comp hu).smul continuous_const)

/-- The transport around several turns of a fibre circle is the identity. -/
theorem isTransport_fibreCircle_nat (hD : IsDirectionTransfer ι p D) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {z₀ : ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar} (hz : ι (p z₀) = v.1.1)
    {e : TangentSpace (𝓡 2) v.1.1} (h : LinearIndependent ℝ ![v.1.2, e]) (n : ℕ) :
    IsTransport j N D
      (fun t => (z₀, Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * (n * t))))) 0 1 1 := by
  set C : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar :=
    fun t => (z₀, Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * t)))
  have hC : Continuous C :=
    continuous_const.prodMk ((Surface.fibreCircle v e h).continuous.comp
      (Circle.exp.continuous.comp (by fun_prop)))
  have hCF : ∀ a b, ContinuousOn (fun t => vectorFrame j N (C t).2) (Icc a b) := fun a b =>
    (hF.comp (continuous_snd.comp hC)).continuousOn
  have h1 : IsTransport j N D C 0 1 1 := by
    obtain ⟨T, hT⟩ := exists_isTransport (j := j) (N := N) hD zero_le_one
      (P := C) ⟨hC.continuousOn, fun t _ => hz⟩
    exact hT.fibreCircle_eq_one hD hι hp hF hinj htr hz h ▸ hT
  have key : ∀ n : ℕ, IsTransport j N D C 0 n 1 := by
    intro n
    induction n with
    | zero => exact IsTransport.of_const (by simp) (q := C 0) (fun t ht => by
        simp only [Nat.cast_zero, Icc_self, mem_singleton_iff] at ht
        rw [ht])
    | succ n ih =>
      have h2 : IsTransport j N D C n (n + 1) 1 := by
        refine (h1.comp (θ := fun t => t - n) (by fun_prop) (by linarith)
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by simp) (by simp)
          (hCF 0 1)).congr (by linarith) fun t _ => ?_
        simp only [C, mul_sub, Circle.exp_sub, show 2 * Real.pi * (n : ℝ) =
          ((n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Circle.exp_int_mul_two_pi, div_one]
      have h3 := ih.trans h2 n.cast_nonneg (by linarith) (hCF 0 (n + 1))
      rw [mul_one] at h3
      exact_mod_cast h3
  exact (key n).comp (θ := fun t => n * t) (by fun_prop) zero_le_one
    (fun t ht => ⟨mul_nonneg n.cast_nonneg ht.1, mul_le_of_le_one_right n.cast_nonneg ht.2⟩)
    (by simp) (by simp) (hCF 0 n)

/-- **The transport around a loop of lifted vectors is the identity.** -/
theorem IsTransport.eq_one_of_loop (hD : IsDirectionTransfer ι p D) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hP : IsVectorPath ι p P 0 1) (hloop : P 0 = P 1) (hT : IsTransport j N D P 0 1 T) :
    T = 1 := by
  -- move the loop into one fibre
  let P' : unitInterval → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun s => P s
  have hP'c : Continuous P' :=
    hP.1.comp_continuous continuous_subtype_val fun s => s.2
  set z₀ := (P 0).1
  have hz₀ : ι (p z₀) = (P 0).2.1.1 := hP.2 (left_mem_Icc.2 zero_le_one)
  let h : C(unitInterval × unitInterval, Sbar) := ⟨fun x => ι (p (segPoint (P' x.1).1 z₀ x.2)),
    hι.continuous.comp (hp.continuous.comp
      (continuous_segPoint z₀ (hP'c.fst.comp continuous_fst) continuous_snd))⟩
  obtain ⟨H, hH0, hH⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local
    (π := fun q : PuncturedTangentBundle (𝓡 2) Sbar => proj q) exists_isOpen_transport h
    ⟨fun s => (P' s).2, hP'c.snd⟩ (fun s => by
      show (P' s).2.1.1 = ι (p (segPoint (P' s).1 z₀ 0))
      rw [(segPoint_eq _ _ 0).1]
      exact (hP.2 s.2).symm)
  let cl : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let up : ℝ × ℝ → unitInterval := fun q => cl (q.1 * min 1 (min (q.2 + 1) (2 - q.2)))
  let G : ℝ × ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun q =>
    (segPoint (P' (cl q.2)).1 z₀ (up q), H (cl q.2, up q))
  have hcl : Continuous cl := continuous_projIcc
  have hup : Continuous up := hcl.comp (by fun_prop)
  have hGc : Continuous G :=
    (continuous_segPoint z₀ (hP'c.fst.comp (hcl.comp continuous_snd)) hup).prodMk
      (H.continuous.comp ((hcl.comp continuous_snd).prodMk hup))
  have hGm : ∀ q, G q ∈ tangentPoints ι p := fun q => (hH (cl q.2, up q)).symm
  have hG0 : ∀ t, G (0, t) = P (cl t) := fun t => by
    have hu : up (0, t) = 0 := by simp [up, cl]
    simp only [G, hu, (segPoint_eq _ _ 0).1, hH0]
    rfl
  have hl0 : ∀ t : ℝ, t ≤ 0 → cl t = 0 := fun t ht => projIcc_of_le_left _ ht
  have hl1 : ∀ t : ℝ, 1 ≤ t → cl t = 1 := fun t ht => projIcc_of_right_le _ ht
  have hGloop : ∀ u ∈ Icc (0 : ℝ) 1, G (u, -1) = G (u, 2) := fun u _ => by
    have h1 : up (u, -1) = 0 := by norm_num [up, cl]
    have h2 : up (u, 2) = 0 := by norm_num [up, cl]
    simp only [G, h1, h2, hl0 (-1) (by norm_num), hl1 2 (by norm_num), (segPoint_eq _ _ 0).1,
      hH0]
    exact hloop
  have hG1 : ∀ t, (G (1, t)).1 = z₀ := fun t => by
    rcases le_total t 0 with h0 | h0
    · simp only [G, hl0 t h0]
      exact (segPoint_eq z₀ z₀ _).2.2
    rcases le_total 1 t with h1 | h1
    · simp only [G, hl1 t h1, P', Icc.coe_one, ← hloop]
      exact (segPoint_eq z₀ z₀ _).2.2
    · have hu : up (1, t) = 1 := by
        simp only [up, cl, one_mul]
        exact projIcc_of_right_le _ (le_min le_rfl (le_min (by linarith) (by linarith)))
      simp only [G, hu, (segPoint_eq _ _ 0).2.1]
  have hFG : ∀ s : ℝ, ∀ a b, ContinuousOn (fun t => vectorFrame j N (G (s, t)).2) (Icc a b) :=
    fun s a b => (hF.comp (continuous_snd.comp (hGc.comp (by fun_prop)))).continuousOn
  have hT0 : IsTransport j N D (fun t => G (0, t)) (-1) 2 T :=
    (hT.comp (θ := fun t => (cl t : ℝ)) (continuous_subtype_val.comp hcl) (by norm_num)
      (fun t _ => (cl t).2) (by simp [hl0 (-1) (by norm_num)]) (by simp [hl1 2 (by norm_num)])
      (hF.comp_continuousOn (continuous_snd.comp_continuousOn hP.1))).congr (by norm_num)
      fun t _ => hG0 t
  obtain ⟨T₁, hT₁⟩ := exists_isTransport (j := j) (N := N) hD (show (-1 : ℝ) ≤ 2 by norm_num)
    (P := fun t => G (1, t)) ⟨(hGc.comp (by fun_prop)).continuousOn, fun t _ => hGm _⟩
  rw [hT0.eq_of_loop_family hD hF (by norm_num) hGc.continuousOn (fun q _ => hGm q) hGloop hT₁]
  let ℓ : ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun t => (G (1, 3 * t - 1)).2
  have hℓc : Continuous ℓ := continuous_snd.comp (hGc.comp (by fun_prop))
  have hℓ : IsTransport j N D (fun t => (z₀, ℓ t)) 0 1 T₁ :=
    (hT₁.comp (θ := fun t => 3 * t - 1) (by fun_prop) zero_le_one
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num) (by norm_num)
      (hFG 1 _ _)).congr zero_le_one fun t _ => Prod.ext (hG1 _).symm rfl
  have hℓz : ∀ t, proj (ℓ t) = ι (p z₀) := fun t => by
    rw [← hG1 (3 * t - 1)]
    exact (hGm _).symm
  -- a loop in a fibre is a multiple of the circle
  set v := ℓ 0
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨e, he⟩ : ∃ e : TangentSpace (𝓡 2) v.1.1, LinearIndependent ℝ ![v.1.2, e] := by
    obtain ⟨w, hw, hwv⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ w = v.1.2 := ⟨_, v.2, rfl⟩
    obtain ⟨e, he⟩ := exists_linearIndependent_pair_of_one_lt_rank hrank hw
    rw [hwv] at he
    exact ⟨e, he⟩
  have hℓ1 : ℓ 1 = v := by
    simp only [v, ℓ]
    norm_num
    exact (congrArg Prod.snd (hGloop 1 (by norm_num))).symm
  obtain ⟨μ, hμ⟩ := Surface.exists_path_fibreUnits_eq v e he
    ⟨⟨fun s : unitInterval => ℓ s, hℓc.comp continuous_subtype_val⟩, rfl, hℓ1⟩
    fun s => (hℓz _).trans (hℓz 0).symm
  obtain ⟨Lg, hLg, hLe⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (s := Icc (0 : ℝ) 1)
    isCompact_Icc (convex_Icc 0 1) (f := fun t => ((μ (cl t) : ℂˣ) : ℂ))
    (Units.continuous_val.comp (μ.continuous.comp hcl)).continuousOn fun t _ => Units.ne_zero _
  have hL0 : Complex.exp (Lg 0) = 1 := by
    rw [← hLe 0 (left_mem_Icc.2 zero_le_one)]
    beta_reduce
    rw [hl0 0 le_rfl, μ.source, Units.val_one]
  have hL1 : Complex.exp (Lg 1) = 1 := by
    rw [← hLe 1 (right_mem_Icc.2 zero_le_one)]
    beta_reduce
    rw [hl1 1 le_rfl, μ.target, Units.val_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hL1.trans hL0.symm)
  let F : ℝ × ℝ → ℂ := fun q =>
    Complex.exp ((1 - q.1 : ℝ) * Lg q.2 + (q.1 : ℂ) * ((2 * Real.pi * (k * q.2) : ℝ) * Complex.I))
  have hFc : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) := by
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.add
      (ContinuousOn.mul (by fun_prop) (hLg.comp continuousOn_snd fun q hq => hq.2)) (by fun_prop))
  let R : ℝ × ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun q =>
    (z₀, Surface.fibreUnits v e he (Units.mk0 (F q) (Complex.exp_ne_zero _)))
  have hRc : ContinuousOn R (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_const.prodMk ((Surface.fibreUnits v e he).continuous.comp_continuousOn ?_)
    rw [continuousOn_iff_continuous_domRestrict] at hFc ⊢
    exact Units.isEmbedding_val₀.continuous_iff.2 hFc
  have hRm : ∀ q, R q ∈ tangentPoints ι p := fun q => by
    show ι (p z₀) = proj _
    exact (hℓz 0).symm
  have hRloop : ∀ s ∈ Icc (0 : ℝ) 1, R (s, 0) = R (s, 1) := fun s _ => by
    refine Prod.ext rfl (congrArg (Surface.fibreUnits v e he) (Units.ext ?_))
    show F (s, 0) = F (s, 1)
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    rw [hk]
    push_cast
    ring
  have hR0 : IsTransport j N D (fun t => R (0, t)) 0 1 T₁ := by
    refine hℓ.congr zero_le_one fun t ht => Prod.ext rfl ?_
    show Surface.fibreUnits v e he _ = ℓ t
    have h2 : F (0, t) = (μ (cl t) : ℂ) := by simpa [F] using (hLe t ht).symm
    rw [show Units.mk0 (F (0, t)) _ = μ (cl t) from Units.ext h2, hμ]
    show ℓ (cl t) = ℓ t
    rw [show ((cl t : unitInterval) : ℝ) = t from congrArg Subtype.val (projIcc_of_mem _ ht)]
  obtain ⟨T₂, hT₂⟩ := exists_isTransport (j := j) (N := N) hD zero_le_one
    (P := fun t => R (1, t))
    ⟨hRc.comp (by fun_prop) fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩, fun t _ => hRm _⟩
  rw [hR0.eq_of_loop_family hD hF zero_le_one hRc (fun q _ => hRm q) hRloop hT₂]
  have hR1 : ∀ t, R (1, t) =
      (z₀, Surface.fibreCircle v e he (Circle.exp (2 * Real.pi * (k * t)))) := fun t => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (⟨v.1.1, (F (1, t)).re • v.1.2 + (F (1, t)).im • e⟩ : TangentBundle (𝓡 2) Sbar) =
      ⟨v.1.1, _⟩
    simp [F, Circle.coe_exp, Complex.ofReal_mul]
  have hz : ι (p z₀) = v.1.1 := (hℓz 0).symm
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hT₂.unique hD zero_le_one ⟨hRc.comp (by fun_prop) fun t ht =>
      ⟨right_mem_Icc.2 zero_le_one, ht⟩, fun t _ => hRm _⟩
      ((isTransport_fibreCircle_nat hD hι hp hF hinj htr hz he n).congr zero_le_one fun t _ => by
        simpa using hR1 t)
  · have he' : LinearIndependent ℝ ![v.1.2, (-e : TangentSpace (𝓡 2) v.1.1)] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        have := LinearIndependent.pair_iff.1 he a (-b)
          (by rw [_root_.neg_smul, ← smul_neg]; exact hab)
        simpa using this
    refine hT₂.unique hD zero_le_one ⟨hRc.comp (by fun_prop) fun t ht =>
      ⟨right_mem_Icc.2 zero_le_one, ht⟩, fun t _ => hRm _⟩
      ((isTransport_fibreCircle_nat hD hι hp hF hinj htr hz he' n).congr zero_le_one
        fun t _ => ?_)
    show R (1, t) = _
    rw [hR1]
    refine Prod.ext rfl (Subtype.ext ?_)
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show (_ : ℂ).re • v.1.2 + (_ : ℂ).im • e = (_ : ℂ).re • v.1.2 + (_ : ℂ).im • (-e)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    push_cast
    rw [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg]
    module

variable (ι j N p D) in
/-- Two lifted vectors are joined by a path with the transport `T`. -/
def IsJoined (q q' : ℍ × PuncturedTangentBundle (𝓡 2) Sbar) (T : SL(2, ℝ)) : Prop :=
  ∃ P, IsVectorPath ι p P 0 1 ∧ P 0 = q ∧ P 1 = q' ∧ IsTransport j N D P 0 1 T

omit [TopologicalSpace S] in
/-- A path appended to a path. -/
theorem IsJoined.append (hF : Continuous (vectorFrame j N))
    {q q' : ℍ × PuncturedTangentBundle (𝓡 2) Sbar} {T T' : SL(2, ℝ)} {a b : ℝ}
    (h : IsJoined ι j N p D q q' T) (hab : a ≤ b) (hP : IsVectorPath ι p P a b)
    (ha : P a = q') (hT : IsTransport j N D P a b T') :
    IsJoined ι j N p D q (P b) (T' * T) := by
  obtain ⟨Q, hQ, hQ0, hQ1, hQT⟩ := h
  let θ : ℝ → ℝ := fun t => a + max 0 (min 1 (2 * t - 1)) * (b - a)
  let φ : ℝ → ℝ := fun t => min 1 (2 * t)
  have hθm : ∀ t, θ t ∈ Icc a b := fun t =>
    ⟨le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (sub_nonneg.2 hab)), by
      nlinarith [max_le zero_le_one (min_le_left 1 (2 * t - 1)), le_max_left 0 (min 1 (2 * t - 1))]⟩
  have hφm : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
  let L : ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun t =>
    if t ≤ 1 / 2 then Q (φ t) else P (θ t)
  have hsw : ∀ t ∈ Icc (1 / 2 : ℝ) 1, L t = P (θ t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · simp [L, φ, θ, ← h, hQ1, ha]
    · exact if_neg (not_le.2 h)
  have hlo : ∀ t ∈ Icc (0 : ℝ) (1 / 2), L t = Q (φ t) := fun t ht => if_pos ht.2
  have hLc : ContinuousOn L (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
    exact ((hQ.1.comp (by fun_prop) fun t ht => hφm ⟨ht.1, ht.2.trans (by norm_num)⟩).congr
      hlo).union_of_isClosed ((hP.1.comp (by fun_prop) fun t _ => hθm t).congr hsw)
      isClosed_Icc isClosed_Icc
  have hLm : MapsTo L (Icc 0 1) (tangentPoints ι p) := fun t ht => by
    rcases le_total t (1 / 2) with h | h
    · rw [hlo t ⟨ht.1, h⟩]
      exact hQ.2 (hφm ht)
    · rw [hsw t ⟨h, ht.2⟩]
      exact hP.2 (hθm t)
  have hFL : ContinuousOn (fun t => vectorFrame j N (L t).2) (Icc 0 1) :=
    hF.comp_continuousOn (continuous_snd.comp_continuousOn hLc)
  refine ⟨L, ⟨hLc, hLm⟩, ?_, ?_, ?_⟩
  · rw [hlo 0 (by norm_num), ← hQ0]
    norm_num [φ]
  · rw [hsw 1 (by norm_num)]
    norm_num [θ]
  · refine IsTransport.trans (b := 1 / 2) ?_ ?_ (by norm_num) (by norm_num) hFL
    · exact ((hQT.comp (θ := φ) (by fun_prop) (by norm_num)
        (fun t ht => hφm ⟨ht.1, ht.2.trans (by norm_num)⟩) (by norm_num [φ]) (by norm_num [φ])
        (hF.comp_continuousOn (continuous_snd.comp_continuousOn hQ.1)))).congr (by norm_num) hlo
    · exact ((hT.comp (θ := θ) (by fun_prop) (by norm_num) (fun t _ => hθm t) (by norm_num [θ])
        (by norm_num [θ]) (hF.comp_continuousOn (continuous_snd.comp_continuousOn hP.1)))).congr
        (by norm_num) hsw

/-- Any two lifted vectors are joined. -/
theorem exists_isJoined (hD : IsDirectionTransfer ι p D) (hι : Continuous ι) (hp : Continuous p)
    {q q' : ℍ × PuncturedTangentBundle (𝓡 2) Sbar} (hq : q ∈ tangentPoints ι p)
    (hq' : q' ∈ tangentPoints ι p) : ∃ T, IsJoined ι j N p D q q' T := by
  let z : C(unitInterval, ℍ) :=
    ⟨fun u => segPoint q.1 q'.1 u, continuous_segPoint _ continuous_const continuous_id⟩
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift (⟨fun u => ι (p (z u)), hι.comp (hp.comp z.continuous)⟩ :
    C(unitInterval, Sbar)) q.2 (by
      show q.2.1.1 = ι (p (segPoint q.1 q'.1 0))
      rw [(segPoint_eq _ _ 0).1]
      exact hq.symm)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨γ, hγ⟩ := exists_path_forall_proj_eq hrank (ℓ 1) q'.2 (by
    rw [hℓ]
    show ι (p (segPoint q.1 q'.1 1)) = _
    rw [(segPoint_eq _ _ 0).2.1]
    exact hq')
  let P₁ : Path q (q'.1, ℓ 1) :=
    { toFun := fun u => (z u, ℓ u)
      continuous_toFun := z.continuous.prodMk ℓ.continuous
      source' := Prod.ext (segPoint_eq _ _ 0).1 hℓ0
      target' := Prod.ext (segPoint_eq _ _ 0).2.1 rfl }
  let P₂ : Path (q'.1, ℓ 1) q' :=
    { toFun := fun u => (q'.1, γ u)
      continuous_toFun := continuous_const.prodMk γ.continuous
      source' := Prod.ext rfl γ.source
      target' := Prod.ext rfl γ.target }
  have hm : ∀ u, (P₁.trans P₂) u ∈ tangentPoints ι p := fun u => by
    rw [Path.trans_apply]
    split_ifs
    · exact (hℓ _).symm
    · show ι (p q'.1) = proj (γ _)
      rw [hγ, hℓ]
      exact congrArg (fun w => ι (p w)) (segPoint_eq _ _ 0).2.1.symm
  have hv : IsVectorPath ι p (P₁.trans P₂).extend 0 1 :=
    ⟨(P₁.trans P₂).continuous_extend.continuousOn, fun t ht => by
      rw [Path.extend_apply _ ht]
      exact hm _⟩
  obtain ⟨T, hT⟩ := exists_isTransport (j := j) (N := N) hD zero_le_one hv
  exact ⟨T, _, hv, Path.extend_zero _, Path.extend_one _, hT⟩

/-- The transport between two vectors does not depend on the path. -/
theorem IsJoined.unique (hD : IsDirectionTransfer ι p D) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {q q' : ℍ × PuncturedTangentBundle (𝓡 2) Sbar} {T T' : SL(2, ℝ)}
    (h : IsJoined ι j N p D q q' T) (h' : IsJoined ι j N p D q q' T') : T = T' := by
  obtain ⟨Q, hQ, hQ0, hQ1, hQT⟩ := h'
  have hrev : IsVectorPath ι p (fun t => Q (0 + 1 - t)) 0 1 :=
    ⟨hQ.1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun t ht => hQ.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  obtain ⟨L, hL, hL0, hL1, hLT⟩ := h.append hF zero_le_one hrev (by simpa using hQ1)
    (hQT.symm zero_le_one (hF.comp_continuousOn (continuous_snd.comp_continuousOn hQ.1)))
  have := hLT.eq_one_of_loop hD hι hp hF hinj htr hL (by simp [hL0, hL1, hQ0])
  exact (inv_mul_eq_one.1 this).symm

/-- **A spinor field exists.** -/
theorem exists_isSpinor [Nonempty S] (hD : IsDirectionTransfer ι p D) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) (hps : Function.Surjective p)
    (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    ∃ Ψ, IsSpinor ι j N p D Ψ := by
  classical
  obtain ⟨z, -⟩ := hps (Classical.arbitrary S)
  obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  set q₀ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar := (z, ⟨⟨ι (p z), w⟩, hw⟩)
  have hq₀ : q₀ ∈ tangentPoints ι p := rfl
  obtain ⟨A, hA⟩ := exists_carriesFrame_I q₀.1 (hD.ne_zero q₀ hq₀)
  have hJ : ∀ q : tangentPoints ι p, ∃ T, IsJoined ι j N p D q₀ q.1 T := fun q =>
    exists_isJoined hD hι.continuous hp.continuous hq₀ q.2
  choose T hT using hJ
  refine ⟨fun q => if h : q ∈ tangentPoints ι p then T ⟨q, h⟩ * A else 1,
    fun q hq => ?_, fun P a b hab hPc hPm M hM => ?_⟩
  · simp only [dif_pos hq]
    obtain ⟨P, -, h0, h1, hPT⟩ := hT ⟨q, hq⟩
    have := hPT.carries zero_le_one
    rw [h0, h1] at this
    exact hA.mul this
  · simp only [dif_pos (hPm (left_mem_Icc.2 hab)), dif_pos (hPm (right_mem_Icc.2 hab))]
    rw [← mul_assoc, IsJoined.unique hD hι hp hF hinj htr (hT ⟨_, hPm (right_mem_Icc.2 hab)⟩)
      ((hT ⟨_, hPm (left_mem_Icc.2 hab)⟩).append hF hab ⟨hPc, hPm⟩ rfl ⟨M, hM, rfl⟩)]

end Skein.RogerYang.Classical
