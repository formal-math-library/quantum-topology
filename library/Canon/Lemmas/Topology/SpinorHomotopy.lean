/-
Maps of the disc without zeros with the same pole degree are homotopic relative to the boundary.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Lemmas.Topology.CircleLog

/-!
# Homotopies relative to the boundary circle

Two maps of the disc to `ℝ × ℂ` without zeros which agree on the boundary circle, do not point to
the negative pole there and have the same pole degree are homotopic relative to the circle
through maps without zeros: their spinors can be chosen equal on the circle, and two such maps
to the non-zero pairs are homotopic relative to the circle because `π₂ S³` is trivial.

## Main results

* `PoleDegree.exists_homotopy_rel_rim`: the homotopy.
-/

open Set Metric ComplexConjugate EulerVect
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

namespace PoleDegree

/-- The product of pairs as quaternions. -/
private def qmul (p q : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * q.1 - p.2 * conj q.2, p.1 * q.2 + p.2 * conj q.1)

/-- A product of non-zero pairs is not zero. -/
private theorem qmul_ne_zero {p q : ℂ × ℂ} (hp : p ≠ 0) (hq : q ≠ 0) : qmul p q ≠ 0 := by
  intro h
  have h1 : p.1 * q.1 - p.2 * conj q.2 = 0 := congrArg Prod.fst h
  have h2 : p.1 * q.2 + p.2 * conj q.1 = 0 := congrArg Prod.snd h
  have e1 : p.1 * (q.1 * conj q.1 + q.2 * conj q.2) = 0 := by
    linear_combination conj q.1 * h1 + conj q.2 * h2
  have e2 : p.2 * (q.1 * conj q.1 + q.2 * conj q.2) = 0 := by
    linear_combination q.1 * h2 - q.2 * h1
  exact hp (Prod.ext ((mul_eq_zero.1 e1).resolve_right (sum_conj_ne_zero hq))
    ((mul_eq_zero.1 e2).resolve_right (sum_conj_ne_zero hq)))

/-- The product of pairs is continuous. -/
private theorem continuous_qmul : Continuous fun z : (ℂ × ℂ) × (ℂ × ℂ) => qmul z.1 z.2 := by
  unfold qmul
  fun_prop

/-- Products of continuous families of pairs are continuous. -/
private theorem continuousOn_qmul {X : Type*} [TopologicalSpace X] {A : Set X} {f g : X → ℂ × ℂ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (fun x => qmul (f x) (g x)) A :=
  (continuous_qmul.comp_continuousOn (hf.prodMk hg) :)

/-- A pair as a point of `ℝ⁴`. -/
private def toR4 (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]

/-- A point of `ℝ⁴` as a pair. -/
private def ofR4 (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I)

/-- A map of the plane to the 3-sphere which is constant outside the unit disc is contracted
relative to the unit circle. -/
private theorem exists_contraction {N : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1}
    {q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1} (hqc : Continuous q)
    (hq1 : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → q ζ = N) :
    ∃ Q : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, Continuous Q ∧
      (∀ ζ, Q (0, ζ) = q ζ) ∧ (∀ ζ, Q (1, ζ) = N) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, Q (t, rim θ) = N := by
  let pt : (Fin 2 → I) → ℂ := fun y => ((y 0 : ℝ) - 1 / 2 : ℝ) + ((y 1 : ℝ) - 1 / 2 : ℝ) * Complex.I
  have hbd : ∀ y ∈ Cube.boundary (Fin 2), q (2 * pt y) = N := by
    intro y hy
    refine hq1 _ ?_
    have h2 : 1 / 2 ≤ ‖pt y‖ := by
      obtain ⟨i, hi⟩ := hy
      have hre : (pt y).re = (y 0 : ℝ) - 1 / 2 := by simp [pt]
      have him : (pt y).im = (y 1 : ℝ) - 1 / 2 := by simp [pt]
      fin_cases i
      · refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [hre]
        rcases hi with h | h <;> simp at h <;> rw [h] <;> norm_num
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [him]
        rcases hi with h | h <;> simp at h <;> rw [h] <;> norm_num
    rw [norm_mul, Complex.norm_two]
    linarith
  let L : Ω^ (Fin 2) (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) N :=
    ⟨⟨fun y => q (2 * pt y), hqc.comp (by fun_prop)⟩, hbd⟩
  obtain ⟨F⟩ := SphereConnectivity.homotopic_const_of_lt two_pos (by norm_num : 2 < 3) L
  let proj : ℝ → I := projIcc 0 1 zero_le_one
  let Q : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := fun x =>
    if x.1 ≤ 1 / 2 then q ((1 + 2 * x.1 : ℝ) * x.2)
    else F (proj (2 * x.1 - 1), ![proj (x.2.re + 1 / 2), proj (x.2.im + 1 / 2)])
  have hproj : Continuous proj := continuous_projIcc
  have hedge : ∀ z : ℂ, F (0, ![proj (z.re + 1 / 2), proj (z.im + 1 / 2)]) = q (2 * z) := by
    intro z
    refine (F.apply_zero _).trans ?_
    show q (2 * pt _) = _
    by_cases hz : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2
    · obtain ⟨h1, h2⟩ := hz
      rw [abs_le] at h1 h2
      congr 2
      simp only [pt, proj, Matrix.cons_val_zero, Matrix.cons_val_one,
        projIcc_of_mem (a := (0 : ℝ)) _ (show z.re + 1 / 2 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩),
        projIcc_of_mem (a := (0 : ℝ)) _ (show z.im + 1 / 2 ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩)]
      simp
    · have hz' : 1 / 2 < |z.re| ∨ 1 / 2 < |z.im| := by
        rwa [not_and_or, not_le, not_le] at hz
      have hge : 1 / 2 ≤ ‖z‖ := by
        rcases hz' with h | h
        · linarith [Complex.abs_re_le_norm z]
        · linarith [Complex.abs_im_le_norm z]
      rw [hq1 (2 * z) (by rw [norm_mul, Complex.norm_two]; linarith)]
      refine hbd _ ?_
      have hend : ∀ r : ℝ, 1 / 2 < |r| → proj (r + 1 / 2) = 0 ∨ proj (r + 1 / 2) = 1 := by
        intro r hr
        rcases lt_abs.1 hr with h | h
        · exact Or.inr (projIcc_of_right_le _ (by linarith))
        · exact Or.inl (projIcc_of_le_left _ (by linarith))
      rcases hz' with h | h
      · exact ⟨0, hend _ h⟩
      · exact ⟨1, hend _ h⟩
  have hQc : Continuous Q := by
    refine Continuous.if_le (hqc.comp (by fun_prop)) ?_ continuous_fst continuous_const
      fun x hx => ?_
    · exact F.continuous.comp ((hproj.comp (by fun_prop)).prodMk (continuous_pi fun i => by
        fin_cases i <;> simp <;> exact hproj.comp (by fun_prop)))
    · rw [hx, show proj (2 * (1 / 2) - 1) = 0 from projIcc_of_le_left _ (by norm_num), hedge]
      norm_num
  have hQrim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, Q (t, rim θ) = N := by
    intro t ht θ
    simp only [Q]
    split_ifs with h
    · refine hq1 _ ?_
      rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    · have hb' : (![proj ((rim θ).re + 1 / 2), proj ((rim θ).im + 1 / 2)] : Fin 2 → I) ∈
          Cube.boundary (Fin 2) := by
        by_contra hnot
        have hin : ∀ r : ℝ, proj (r + 1 / 2) ≠ 0 → proj (r + 1 / 2) ≠ 1 → |r| < 1 / 2 := by
          intro r h0 h1
          rw [abs_lt]
          constructor
          · by_contra hc
            exact h0 (projIcc_of_le_left _ (by linarith))
          · by_contra hc
            exact h1 (projIcc_of_right_le _ (by linarith))
        have h1 := hin _ (fun e => hnot ⟨0, Or.inl e⟩) fun e => hnot ⟨0, Or.inr e⟩
        have h2 := hin _ (fun e => hnot ⟨1, Or.inl e⟩) fun e => hnot ⟨1, Or.inr e⟩
        have := Complex.norm_le_abs_re_add_abs_im (rim θ)
        rw [norm_rim] at this
        linarith
      rw [F.eq_fst _ hb']
      exact hbd _ hb'
  refine ⟨Q, hQc, fun ζ => ?_, fun ζ => ?_, hQrim⟩
  · simp only [Q, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, add_zero,
      Complex.ofReal_one, one_mul]
  · simp only [Q, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [show proj (2 * 1 - 1) = 1 from projIcc_of_right_le _ (by norm_num), F.apply_one]
    rfl

/-- Maps of the disc to non-zero pairs which agree on the boundary circle are homotopic relative
to it, up to positive factors. -/
private theorem exists_pair_homotopy {a b : ℂ → ℂ × ℂ} (ha : ContinuousOn a (closedBall 0 1))
    (hb : ContinuousOn b (closedBall 0 1)) (ha0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, a ζ ≠ 0)
    (hb0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, b ζ ≠ 0) (hab : ∀ θ, b (rim θ) = a (rim θ)) :
    ∃ S : ℝ × ℂ → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ closedBall 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, S x ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, S (t, rim θ) = a (rim θ)) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, S (0, ζ) = a ζ ∧
        ∃ c : ℝ, 0 < c ∧ S (1, ζ) = ((c : ℂ) * (b ζ).1, (c : ℂ) * (b ζ).2) := by
  -- the quotient, `1` on the circle and outside
  let quot : ℂ → ℂ × ℂ := fun ζ => qmul (b ζ) (conj (a ζ).1, -(a ζ).2)
  have hquot0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, quot ζ ≠ 0 := fun ζ hζ =>
    qmul_ne_zero (hb0 ζ hζ) fun e => ha0 ζ hζ (Prod.ext
      (by simpa using congrArg Prod.fst e) (by simpa using congrArg Prod.snd e))
  have hquotc : ContinuousOn quot (closedBall 0 1) :=
    (by unfold qmul; fun_prop : Continuous fun z : (ℂ × ℂ) × (ℂ × ℂ) =>
      qmul z.1 (conj z.2.1, -z.2.2)).comp_continuousOn (hb.prodMk ha)
  have hr4 : ∀ {p : ℂ × ℂ}, p ≠ 0 → toR4 p ≠ 0 := fun {p} hp h => by
    refine hp (Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_))
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  have hof : ∀ p, ofR4 (toR4 p) = p := fun p =>
    Prod.ext (Complex.re_add_im p.1) (Complex.re_add_im p.2)
  let w : ℂ → EuclideanSpace ℝ (Fin 4) := fun ζ => toR4 (quot (CircleLog.retract ζ))
  have hw0 : ∀ ζ, w ζ ≠ 0 := fun ζ => hr4 (hquot0 _ (CircleLog.retract_mem ζ))
  have hwc : Continuous w :=
    (by unfold toR4; fun_prop : Continuous toR4).comp
      (hquotc.comp_continuous CircleLog.continuous_retract CircleLog.retract_mem)
  let N : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun ζ =>
    ⟨‖w ζ‖⁻¹ • w ζ, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hw0 ζ))⟩
  have hqc : Continuous q :=
    ((hwc.norm.inv₀ fun ζ => norm_ne_zero_iff.2 (hw0 ζ)).smul hwc).subtype_mk _
  have hq1 : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → q ζ = N := fun ζ hζ => by
    obtain ⟨θ, hθ⟩ : ∃ θ, CircleLog.retract ζ = rim θ := by
      refine ⟨Complex.arg ζ, ?_⟩
      have hr : CircleLog.retract ζ = ((‖ζ‖⁻¹ : ℝ) : ℂ) * ζ := by
        simp [CircleLog.retract, max_eq_right hζ]
      rw [hr, rim]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, ← mul_assoc]
      rw [Complex.norm_mul_exp_arg_mul_I, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (by linarith), Complex.ofReal_one, one_mul]
    refine Subtype.ext ?_
    obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 < r ∧ quot (rim θ) = ((r : ℂ), 0) := by
      refine ⟨Complex.normSq (a (rim θ)).1 + Complex.normSq (a (rim θ)).2,
        normSq_add_pos (ha0 _ (rim_mem θ)), ?_⟩
      simp only [quot, qmul, hab]
      refine Prod.ext ?_ ?_ <;> simp [Complex.mul_conj]; ring
    have hwe : w ζ = r • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      simp only [w, hθ, he, toR4]
      ext i
      fin_cases i <;> simp
    show ‖w ζ‖⁻¹ • w ζ = _
    rw [hwe, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    simp [hr.ne', N]
  obtain ⟨Q, hQc, hQ0, hQ1, hQrim⟩ := exists_contraction hqc hq1
  -- the homotopy: the quotient times the first map, run from `1` to the quotient
  refine ⟨fun x => qmul (ofR4 (Q (1 - x.1, x.2) : EuclideanSpace ℝ (Fin 4))) (a x.2), ?_, ?_, ?_,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have h4 : Continuous ofR4 := by
      unfold ofR4
      fun_prop
    have hsw : Continuous fun x : ℝ × ℂ => ((1 : ℝ) - x.1, x.2) := by fun_prop
    have hR : Continuous fun x : ℝ × ℂ =>
        (Q (1 - x.1, x.2) : EuclideanSpace ℝ (Fin 4)) :=
      continuous_subtype_val.comp (hQc.comp hsw)
    have hA : ContinuousOn (fun x : ℝ × ℂ => a x.2) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
      ha.comp continuousOn_snd fun x hx => hx.2
    exact continuousOn_qmul
      (f := fun x : ℝ × ℂ => ofR4 (Q (1 - x.1, x.2) : EuclideanSpace ℝ (Fin 4)))
      (h4.comp hR).continuousOn hA
  · intro x hx
    refine qmul_ne_zero (fun h => ?_) (ha0 _ hx.2)
    have hn : ‖(Q (1 - x.1, x.2) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (Q (1 - x.1, x.2)).2
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
    have hz : ∀ {r s : ℝ}, (r : ℂ) + (s : ℂ) * Complex.I = 0 → r = 0 ∧ s = 0 := fun {r s} h =>
      ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
    have hzero : (Q (1 - x.1, x.2) : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext i
      fin_cases i
      exacts [(hz h1).1, (hz h1).2, (hz h2).1, (hz h2).2]
    rw [hzero, norm_zero] at hn
    exact zero_ne_one hn
  · intro t ht θ
    dsimp only
    rw [hQrim _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ θ]
    simp [qmul, ofR4, N]
  · dsimp only
    rw [sub_zero, hQ1]
    simp [qmul, ofR4, N]
  · have hn : 0 < ‖w ζ‖ := norm_pos_iff.2 (hw0 ζ)
    refine ⟨‖w ζ‖⁻¹ * (Complex.normSq (a ζ).1 + Complex.normSq (a ζ).2),
      mul_pos (inv_pos.2 hn) (normSq_add_pos (ha0 ζ hζ)), ?_⟩
    have h1 : ofR4 (Q (0, ζ) : EuclideanSpace ℝ (Fin 4)) =
        ((‖w ζ‖⁻¹ : ℂ) * (quot ζ).1, (‖w ζ‖⁻¹ : ℂ) * (quot ζ).2) := by
      rw [hQ0]
      show ofR4 (‖w ζ‖⁻¹ • w ζ) = _
      simp only [w, CircleLog.retract_of_mem hζ]
      generalize hv : toR4 (quot ζ) = v
      rw [← hof (quot ζ), hv]
      simp [ofR4, mul_add, mul_assoc]
    dsimp only
    rw [sub_self, h1]
    refine Prod.ext ?_ ?_ <;> simp [quot, qmul, ← Complex.mul_conj] <;> ring

/-- **Homotopic relative to the circle.**  Maps of the disc without zeros which agree on the
boundary circle, avoid the negative pole there and have the same degree are homotopic relative to
the circle through maps without zeros. -/
theorem exists_homotopy_rel_rim {f g : ℂ → ℝ × ℂ} {n : ℤ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (hf0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0)
    (hg0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ ≠ 0)
    (hb : ∀ θ, len (f (rim θ)) + (f (rim θ)).1 ≠ 0) (heq : ∀ θ, g (rim θ) = f (rim θ))
    (hn : HasPoleDegree f n) (hn' : HasPoleDegree g n) :
    ∃ H : ℝ × ℂ → ℝ × ℂ, ContinuousOn H (Icc 0 1 ×ˢ closedBall 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, H x ≠ 0) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, H (0, ζ) = f ζ ∧ H (1, ζ) = g ζ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, H (t, rim θ) = f (rim θ) := by
  obtain ⟨s, hs, hsx, ℓ, hℓ, hℓe, hℓn⟩ := hn
  obtain ⟨s', hs', hsx', ℓ', hℓ', hℓ'e, hℓ'n⟩ := hn'
  -- the lifts are made equal on the circle
  obtain ⟨l, hl, hle⟩ := exists_log_extension (g := fun ζ => spinorFactor (s ζ) (s' ζ)) (by
    refine ⟨fun θ => ℓ' θ - ℓ θ, hℓ'.sub hℓ, fun θ => ?_, ?_⟩
    · rw [Complex.exp_sub, hℓe, hℓ'e, div_eq_iff]
      · exact congrArg Prod.fst (eq_spinorFactor (hf0 _ (rim_mem θ)) (hsx _ (rim_mem θ)).1
          (hsx _ (rim_mem θ)).2 (heq θ ▸ (hsx' _ (rim_mem θ)).1))
      · exact (hsx _ (rim_mem θ)).1.fst_ne_zero_of_not_south (hsx _ (rim_mem θ)).2 (hb θ)
    · push_cast
      linear_combination hℓ'n - hℓn)
  obtain ⟨S, hS, hS0, hSrim, hSends⟩ := exists_pair_homotopy hs
    (b := fun ζ => (Complex.exp (-l ζ) * (s' ζ).1, Complex.exp (-l ζ) * (s' ζ).2))
    ((hl.neg.cexp.continuousOn.mul hs'.fst).prodMk (hl.neg.cexp.continuousOn.mul hs'.snd))
    (fun ζ hζ => (hsx ζ hζ).2) (fun ζ hζ e => by
      obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 e
      simp only [mul_eq_zero, Complex.exp_ne_zero, false_or] at e1 e2
      exact (hsx' ζ hζ).2 (Prod.ext e1 e2)) fun θ => by
    have h := eq_spinorFactor (hf0 _ (rim_mem θ)) (hsx _ (rim_mem θ)).1
      (hsx _ (rim_mem θ)).2 (heq θ ▸ (hsx' _ (rim_mem θ)).1)
    have h' : spinorFactor (s (rim θ)) (s' (rim θ)) = Complex.exp (l (rim θ)) := (hle θ).symm
    rw [h, h']
    simp [← mul_assoc, ← Complex.exp_add]
  -- the vectors of the spinors, with the interpolated lengths
  set H : ℝ × ℂ → ℝ × ℂ := fun x =>
    (((1 - x.1) * len (f x.2) + x.1 * len (g x.2)) /
      (Complex.normSq (S x).1 + Complex.normSq (S x).2)) • spinorRotation (S x) (1, 0)
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      0 < (1 - x.1) * len (f x.2) + x.1 * len (g x.2) := fun x hx => by
    have h1 := len_pos (hf0 _ hx.2)
    have h2 := len_pos (hg0 _ hx.2)
    rcases hx.1.1.eq_or_lt with h | h
    · rw [← h]
      simpa using h1
    · nlinarith [hx.1.2]
  have hval : ∀ {v : ℝ × ℂ} {s₀ : ℂ × ℂ}, IsSpinor v s₀ → s₀ ≠ 0 →
      (len v / (Complex.normSq s₀.1 + Complex.normSq s₀.2)) • spinorRotation s₀ (1, 0) = v := by
    intro v s₀ hs₀ hs₀0
    rw [div_eq_inv_mul, ← smul_smul, spinorRotation_north hs₀, smul_smul,
      inv_mul_cancel₀ (normSq_add_pos hs₀0).ne', one_smul]
  refine ⟨H, ?_, fun x hx => ?_, fun ζ hζ => ⟨?_, ?_⟩, fun t ht θ => ?_⟩
  · set K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
    have hrot : ContinuousOn (fun x => spinorRotation (S x) ((1 : ℝ), (0 : ℂ))) K :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℂ) ((1 : ℝ), (0 : ℂ))).continuous.comp_continuousOn
        (continuousOn_spinorRotation hS)
    have hnum : ContinuousOn (fun x : ℝ × ℂ => (1 - x.1) * len (f x.2) + x.1 * len (g x.2)) K :=
      ((continuousOn_const.sub continuousOn_fst).mul (continuous_len.comp_continuousOn
        (hf.comp continuousOn_snd fun x hx => hx.2))).add (continuousOn_fst.mul
          (continuous_len.comp_continuousOn (hg.comp continuousOn_snd fun x hx => hx.2)))
    have hden : ContinuousOn
        (fun x => Complex.normSq (S x).1 + Complex.normSq (S x).2) K :=
      (Complex.continuous_normSq.comp_continuousOn hS.fst).add
        (Complex.continuous_normSq.comp_continuousOn hS.snd)
    exact (hnum.div hden fun x hx => (normSq_add_pos (hS0 x hx)).ne').smul hrot
  · refine smul_ne_zero (div_ne_zero (hpos x hx).ne' (normSq_add_pos (hS0 x hx)).ne') fun h => ?_
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst
      (injective_spinorRotation (hS0 x hx) (h.trans (map_zero _).symm)))
  · simp only [H, (hSends ζ hζ).1, sub_zero, one_mul, zero_mul, add_zero]
    exact hval (hsx ζ hζ).1 (hsx ζ hζ).2
  · obtain ⟨c, hc, he⟩ := (hSends ζ hζ).2
    simp only [H, sub_self, zero_mul, one_mul, zero_add]
    refine hval ?_ ?_
    · rw [he]
      exact ((hsx' ζ hζ).1.mul _).mul _
    · exact hS0 (1, ζ) ⟨⟨zero_le_one, le_rfl⟩, hζ⟩
  · simp only [H, hSrim t ht θ, heq θ, ← add_mul, sub_add_cancel, one_mul]
    exact hval (hsx _ (rim_mem θ)).1 (hsx _ (rim_mem θ)).2

end PoleDegree
