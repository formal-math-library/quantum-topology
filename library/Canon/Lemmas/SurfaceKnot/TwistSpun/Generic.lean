/-
The projection of a model of the twist-spun trefoil is generic.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Crossing

/-!
# General position of the model

The points of the model over one point of three-space lie on the knotted part at one angle, and
their projected sheets are those of `sheetShadow`.  So the double and triple points are transverse,
there are no four points over one point, and the branch points, at the parameters `±1`, are
Whitney umbrellas.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.exists_of_shadow_eq`: the fibres;
* `SurfaceKnot.TwistSpun.IsModel.hasGenericProjection`: general position.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace SurfaceKnot.TwistSpun

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

namespace IsModel

theorem shadow_sheetPoint (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| ≤ 7) :
    L.shadow (sheetPoint q) = sheetShadow q := by
  rw [shadow, h.toFun_sheetPoint q hq, projection_sheetValue]

theorem height_sheetPoint (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| ≤ 7) :
    L.height (sheetPoint q) = turnedZ q.1 q.2 / 1024 := by
  rw [height, h.toFun_sheetPoint q hq, sheetValue_apply_three]

theorem eventually_shadow_eq (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| < 7) :
    L.shadow ∘ sheetPoint =ᶠ[𝓝 q] sheetShadow :=
  ((continuous_abs.comp continuous_snd).tendsto q |>.eventually (eventually_lt_nhds hq)).mono
    fun _ hp => h.shadow_sheetPoint (le_of_lt hp)

theorem shadowDeriv_sheetPoint (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| < 7) (x : ℝ × ℝ) :
    L.shadowDeriv (sheetPoint q) (chartDeriv sheetPoint q x) =
      x.1 • sheetAngleDeriv q + x.2 • sheetArcDeriv q := by
  rw [L.shadowDeriv_chartDeriv_apply (contMDiff_sheetPoint q),
    (h.eventually_shadow_eq hq).fderiv_eq, fderiv_sheetShadow_apply]

theorem exists_normal (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| < 7) :
    ∃ c > 0, L.normal (sheetPoint q) = (c * ε) • sheetNormal q := by
  obtain ⟨c, hc, e⟩ := exists_normal_sheetPoint h.sign h.orientation (K := L) (q := q) (by linarith)
  refine ⟨c, hc, ?_⟩
  rw [e, (h.eventually_shadow_eq hq).fderiv_eq, fderiv_sheetShadow_fst, fderiv_sheetShadow_snd]
  rfl

theorem injective_shadowDeriv_iff (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| < 7) :
    Function.Injective (L.shadowDeriv (sheetPoint q)) ↔ sheetNormal q ≠ 0 := by
  obtain ⟨c, hc, e⟩ := h.exists_normal hq
  have hce : c * ε ≠ 0 := mul_ne_zero hc.ne' (by rcases h.sign with r | r <;> simp [r])
  rw [injective_iff_cross₃_ne_zero, ← not_iff_not, not_not, not_not]
  rw [normal_eq_chartSign_smul] at e
  have hs : L.chartSign (sheetPoint q) ≠ 0 := by unfold chartSign; split_ifs <;> norm_num
  constructor
  · intro h0
    rw [h0, smul_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hce
  · intro h0
    rw [h0, smul_zero] at e
    exact (smul_eq_zero.1 e).resolve_left hs

/-- A point is outside the knotted part, where it is alone, or has parameters there. -/
theorem alone_or_exists (h : IsModel L ε) (a) :
    (Function.Injective (L.shadowDeriv a) ∧ ∀ b, L.shadow b = L.shadow a → b = a) ∨
      ∃ q : ℝ × ℝ, |q.2| < 7 ∧ sheetPoint q = a := by
  by_cases ha : ∃ q : ℝ × ℝ, |q.2| < 7 ∧ sheetPoint q = a
  · exact Or.inr ha
  · exact Or.inl (h.outer a fun q hq e => ha ⟨q, hq, e⟩)

/-- A point over the same point of three-space as a point of the knotted part has the same angle. -/
theorem exists_of_shadow_eq (h : IsModel L ε) {φ t : ℝ} (ht : |t| < 7) {b}
    (hb : L.shadow b = L.shadow (sheetPoint (φ, t))) :
    ∃ u, |u| < 7 ∧ b = sheetPoint (φ, u) ∧ trefoilX u = trefoilX t ∧
      turnedY φ u = turnedY φ t := by
  rcases h.alone_or_exists b with ⟨-, hb'⟩ | ⟨⟨ψ, u⟩, hu, rfl⟩
  · exact ⟨t, ht, (hb' _ hb.symm).symm, rfl, rfl⟩
  · rw [h.shadow_sheetPoint (le_of_lt hu), h.shadow_sheetPoint (q := (φ, t)) ht.le] at hb
    obtain ⟨⟨k, hk⟩, hX, hY⟩ := sheetShadow_eq_iff.1 hb
    exact ⟨u, hu, (sheetPoint_eq_iff (by simp only at hu ⊢; linarith)
      (by simp only at hu ⊢; linarith)).2 ⟨rfl, k, hk⟩, hX, hY⟩

/-- A point that is not alone over its image has parameters on the knotted part. -/
theorem exists_of_ne (h : IsModel L ε) {a b} (hne : b ≠ a) (hb : L.shadow b = L.shadow a) :
    ∃ φ t, |t| < 7 ∧ sheetPoint (φ, t) = a := by
  rcases h.alone_or_exists a with ⟨-, h'⟩ | ⟨⟨φ, t⟩, ht, rfl⟩
  · exact absurd (h' b hb) hne
  · exact ⟨φ, t, ht, rfl⟩

theorem smul_normal_combination (h : IsModel L ε) {n : ℕ} {φ : ℝ} (u : Fin n → ℝ)
    (hu : ∀ i, |u i| < 7) (g : Fin n → ℝ)
    (hg : ∑ i, g i • L.normal (sheetPoint (φ, u i)) = 0) :
    ∃ p : Fin n → ℝ, (∀ i, p i = 0 ↔ g i = 0) ∧ ∑ i, p i • sheetNormal (φ, u i) = 0 := by
  choose c hc e using fun i => h.exists_normal (q := (φ, u i)) (hu i)
  have hε : ε ≠ 0 := by rcases h.sign with r | r <;> simp [r]
  refine ⟨fun i => g i * (c i * ε), fun i => by simp [(hc i).ne', hε], ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun i _ => by rw [e, smul_smul]

theorem linearIndependent_normal_pair (h : IsModel L ε) {φ t u : ℝ} (ht : |t| < 7) (hu : |u| < 7)
    (hne : t ≠ u) (hX : trefoilX t = trefoilX u) (hY : turnedY φ t = turnedY φ u) :
    LinearIndependent ℝ
      ![L.normal (sheetPoint (φ, t)), L.normal (sheetPoint (φ, u))] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i, g i • L.normal (sheetPoint (φ, ![t, u] i)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hg
    fin_cases i <;> rfl
  obtain ⟨p, hp, hsum⟩ := h.smul_normal_combination ![t, u]
    (fun i => by fin_cases i <;> simpa) g hg'
  obtain ⟨e1, e2, e3⟩ := combination_sheetNormal_eq_zero (r := spinRadius (φ, t)) _ p
    (fun i => by fin_cases i <;> simp [spinRadius, hY]) hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2 e3
  have hη : turnedZ φ t - turnedZ φ u ≠ 0 :=
    sub_ne_zero.2 fun e => hne (eq_of_turned_eq hX hY e)
  have a : p 0 * deriv trefoilX t = 0 := by
    have : (p 0 * deriv trefoilX t) * (turnedZ φ t - turnedZ φ u) = 0 := by
      linear_combination e3 - turnedZ φ u * e2
    exact (mul_eq_zero.1 this).resolve_right hη
  have b : p 1 * deriv trefoilX u = 0 := by linarith
  have hz : p 0 = 0 ∧ p 1 = 0 := by
    by_cases hXt : deriv trefoilX t = 0
    · have hHt : turnedSlope φ t ≠ 0 := fun e => hne (eq_of_branch hXt e hX hY)
      have hXu : deriv trefoilX u ≠ 0 := fun e => by
        rcases eq_one_or_of_deriv_trefoilX_eq_zero hXt with rfl | rfl <;>
          rcases eq_one_or_of_deriv_trefoilX_eq_zero e with rfl | rfl <;>
          first
            | exact hne rfl
            | (rw [trefoilX_eq (by norm_num), trefoilX_eq (by norm_num)] at hX
               norm_num [cubic] at hX)
      have h1 := (mul_eq_zero.1 b).resolve_right hXu
      rw [h1, zero_mul, add_zero] at e1
      exact ⟨(mul_eq_zero.1 e1).resolve_right hHt, h1⟩
    · have h0 := (mul_eq_zero.1 a).resolve_right hXt
      refine ⟨h0, ?_⟩
      by_cases hXu : deriv trefoilX u = 0
      · have hHu : turnedSlope φ u ≠ 0 := fun e => hne (eq_of_branch hXu e hX.symm hY.symm).symm
        rw [h0, zero_mul, zero_add] at e1
        exact (mul_eq_zero.1 e1).resolve_right hHu
      · exact (mul_eq_zero.1 b).resolve_right hXu
  intro i
  fin_cases i
  · exact (hp 0).1 hz.1
  · exact (hp 1).1 hz.2

theorem det_ne_zero {φ : ℝ} {u : Fin 3 → ℝ} (hinj : Function.Injective u)
    (hX : ∀ i, trefoilX (u i) = trefoilX (u 0))
    (hY : ∀ i, turnedY φ (u i) = turnedY φ (u 0)) :
    (Matrix.of fun i => ![turnedSlope φ (u i), deriv trefoilX (u i),
      deriv trefoilX (u i) * turnedZ φ (u i)]).det ≠ 0 := by
  obtain ⟨a0, a1, a2, -, c1, c2, hC, hφ⟩ := triple_condition (φ := φ)
    (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hinj.ne (by decide : (1 : Fin 3) ≠ 2)) (hX 1).symm (hX 2).symm (hY 1).symm (hY 2).symm
  rw [det_triple u (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i; exacts [rfl, c1, c2]) hC hφ]
  have hcos : cos φ ≠ 0 := fun e => by
    have := sin_sq_add_cos_sq φ
    rw [hφ, e] at this
    norm_num at this
  have hC0 : cubic (u 0) ≠ 0 := fun e => by norm_num [e] at hC
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcos) hC0) (by norm_num))
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hinj.ne (by decide)))
      (sub_ne_zero.2 (hinj.ne (by decide)))) (sub_ne_zero.2 (hinj.ne (by decide))))

theorem linearIndependent_normal_triple (h : IsModel L ε) {φ : ℝ} {u : Fin 3 → ℝ}
    (hu : ∀ i, |u i| < 7) (hinj : Function.Injective u)
    (hX : ∀ i, trefoilX (u i) = trefoilX (u 0))
    (hY : ∀ i, turnedY φ (u i) = turnedY φ (u 0)) :
    LinearIndependent ℝ fun i => L.normal (sheetPoint (φ, u i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨p, hp, hsum⟩ := h.smul_normal_combination u hu g hg
  obtain ⟨e1, e2, e3⟩ := combination_sheetNormal_eq_zero (r := spinRadius (φ, u 0)) u p
    (fun i => by simp [spinRadius, hY i]) hsum
  have hdet := det_ne_zero hinj hX hY
  set M := Matrix.of fun i => ![turnedSlope φ (u i), deriv trefoilX (u i),
    deriv trefoilX (u i) * turnedZ φ (u i)]
  have hM : Matrix.vecMul p M = 0 := by
    ext j
    fin_cases j <;> simpa [Matrix.vecMul, dotProduct, M]
  have := Matrix.eq_zero_of_vecMul_eq_zero hdet hM
  exact fun i => (hp i).1 (congrFun this i)

/-- A branch point is a Whitney umbrella. -/
theorem isWhitneyUmbrella_sheetPoint (h : IsModel L ε) {q : ℝ × ℝ} (hq : |q.2| < 7)
    (hn : sheetNormal q = 0) : L.IsWhitneyUmbrella (sheetPoint q) := by
  obtain ⟨hX, hH⟩ := (sheetNormal_eq_zero_iff q).1 hn
  obtain ⟨hR, hX2, ht0⟩ := branch_data hX hH
  have hρ := spinRadius_pos q
  have hev := h.eventually_shadow_eq hq
  have hg : DifferentiableAt ℝ (fderiv ℝ sheetShadow) q :=
    (contDiff_sheetShadow.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
  set D2 := fderiv ℝ (fderiv ℝ sheetShadow) q
  have hflip : ∀ y, HasFDerivAt (fun p => fderiv ℝ sheetShadow p y) (D2.flip y) q := fun y =>
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const y q)).congr_fderiv (by simp [D2])
  have hA : D2 (0, 1) (0, 1) 0 = 6 * q.2 / 64 := by
    have h1 := ((hflip (0, 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => (fderiv_sheetShadow_snd p).symm)).comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt q.2 h1
    have hd : HasDerivAt (deriv trefoilX) (6 * q.2) q.2 :=
      hX2 ▸ ((contDiff_infty_iff_deriv.1 contDiff_trefoilX).2.differentiable (by simp) q.2).hasDerivAt
    have h3 : HasDerivAt (fun s => deriv trefoilX s / 64) (6 * q.2 / 64) q.2 := hd.div_const 64
    simpa [sheetArcDeriv, Function.comp_def] using h2.unique h3
  set R := turnedRise q.1 q.2 / 1024
  have hB : D2 (0, 1) (1, 0) = !₂[0, R * cos (q.1 / 2), R * sin (q.1 / 2)] := by
    have h1 := ((hflip (1, 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => (fderiv_sheetShadow_fst p).symm)).comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have hz := (hasDerivAt_turnedZ_right q.1 q.2).div_const 1024
    have hr : HasDerivAt (fun s => spinRadius (q.1, s)) 0 q.2 :=
      (((hasDerivAt_turnedY_right q.1 q.2).div_const 1024).const_add 2).congr_deriv (by simp [hH])
    refine h1.unique ((hasDerivAt_vec3 (a := fun _ => 0) (hasDerivAt_const q.2 _)
      ((hz.mul_const (cos (q.1 / 2))).add (hr.mul_const (-sin (q.1 / 2) * (1 / 2))))
      ((hz.mul_const (sin (q.1 / 2))).add (hr.mul_const (cos (q.1 / 2) * (1 / 2))))).congr_deriv ?_)
    simp [R]
  have hk : sheetArcDeriv q = 0 := by
    ext i; fin_cases i <;> simp [sheetArcDeriv, hX, hH]
  refine L.isWhitneyUmbrella_of_parametrisation (contMDiff_sheetPoint q) (0, 1) (1, 0) ?_ ?_
    fun z => ?_
  · rw [hev.fderiv_eq, fderiv_sheetShadow_snd, hk]
  · intro a b
    rw [hev.fderiv_eq, hev.fderiv.fderiv_eq, fderiv_sheetShadow_fst, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun u : E3 => u 0) hg
    have h1 := congrArg (fun u : E3 => u 1) hg
    have h2 := congrArg (fun u : E3 => u 2) hg
    simp [Fin.sum_univ_three, show fderiv ℝ (fderiv ℝ sheetShadow) q = D2 from rfl, hA, hB,
      sheetAngleDeriv] at h0 h1 h2
    have g1 : g 1 = 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd h0 ht0
    simp only [g1, zero_mul, add_zero] at h1 h2
    set s := sin (q.1 / 2)
    set c := cos (q.1 / 2)
    have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    have hP : spinRadius q * (g 0 + g 2 * b) = 0 := by
      linear_combination 2 * c * h2 - 2 * s * h1 - spinRadius q * (g 0 + g 2 * b) * hsc
    have hP' := (mul_eq_zero.1 hP).resolve_left hρ.ne'
    have hR' : R * g 2 = 0 := by
      linear_combination c * h1 + s * h2 - g 2 * R * hsc -
        turnedZ q.1 q.2 / 1024 * (s ^ 2 + c ^ 2) * hP'
    have g2 : g 2 = 0 := (mul_eq_zero.1 hR').resolve_left (div_ne_zero hR (by norm_num))
    rw [g2, zero_mul, add_zero] at hP'
    intro i; fin_cases i <;> assumption
  · obtain ⟨x, rfl⟩ := (bijective_of_injective (injective_chartDeriv_sheetPoint (q := q)
      (by linarith))).2 z
    exact ⟨x.2, x.1, congrArg _ (by simp)⟩

/-- **The projection of a model is generic.** -/
theorem hasGenericProjection (h : IsModel L ε) : L.HasGenericProjection := fun x => by
  refine ⟨fun a ha => ?_, fun a b ha hb hna => ?_, fun a b hab ha hb => ?_,
    fun a b c hab hbc hac ha hb hc => ?_, fun p hp hall => ?_⟩
  · rcases h.alone_or_exists a with ⟨hi, -⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl hi
    · by_cases hn : sheetNormal q = 0
      · exact Or.inr (h.isWhitneyUmbrella_sheetPoint hq hn)
      · exact Or.inl ((h.injective_shadowDeriv_iff hq).2 hn)
  · rcases h.alone_or_exists a with ⟨hi, -⟩ | ⟨⟨φ, t⟩, hq, rfl⟩
    · exact absurd hi hna
    · obtain ⟨hX, hH⟩ := (sheetNormal_eq_zero_iff _).1
        (not_not.1 fun hn => hna ((h.injective_shadowDeriv_iff hq).2 hn))
      obtain ⟨u, -, rfl, eX, eY⟩ := h.exists_of_shadow_eq (φ := φ) hq (hb.trans ha.symm)
      exact congrArg (fun z => sheetPoint (φ, z)) (eq_of_branch hX hH eX.symm eY.symm).symm
  · obtain ⟨φ, t, ht, rfl⟩ := h.exists_of_ne (Ne.symm hab) (hb.trans ha.symm)
    obtain ⟨u, hu, rfl, eX, eY⟩ := h.exists_of_shadow_eq ht (hb.trans ha.symm)
    exact h.linearIndependent_normal_pair ht hu (fun e => hab (by rw [e])) eX.symm eY.symm
  · obtain ⟨φ, t, ht, rfl⟩ := h.exists_of_ne (Ne.symm hab) (hb.trans ha.symm)
    obtain ⟨u, hu, rfl, eX, eY⟩ := h.exists_of_shadow_eq ht (hb.trans ha.symm)
    obtain ⟨w, hw, rfl, eX', eY'⟩ := h.exists_of_shadow_eq ht (hc.trans ha.symm)
    have htu : t ≠ u := fun e => hab (by rw [e])
    have htw : t ≠ w := fun e => hac (by rw [e])
    have huw : u ≠ w := fun e => hbc (by rw [e])
    have hinj : Function.Injective ![t, u, w] := fun i j e => by
      fin_cases i <;> fin_cases j <;> simp at e <;>
        first
          | rfl
          | exact absurd e htu
          | exact absurd e.symm htu
          | exact absurd e htw
          | exact absurd e.symm htw
          | exact absurd e huw
          | exact absurd e.symm huw
    have := h.linearIndependent_normal_triple (φ := φ) (u := ![t, u, w])
      (fun i => by fin_cases i <;> simpa) hinj
      (fun i => by fin_cases i <;> simp [eX, eX']) (fun i => by fin_cases i <;> simp [eY, eY'])
    convert this using 1
    funext i
    fin_cases i <;> rfl
  · have hne : ∀ i j, i ≠ j → p i ≠ p j := fun i j hij => hp.ne hij
    obtain ⟨φ, t, ht, hpt⟩ := h.exists_of_ne (hne 1 0 (by decide)) ((hall 1).trans (hall 0).symm)
    have hfib : ∀ i, ∃ u, p i = sheetPoint (φ, u) ∧ trefoilX u = trefoilX t ∧
        turnedY φ u = turnedY φ t := fun i => by
      obtain ⟨u, -, e, eX, eY⟩ := h.exists_of_shadow_eq ht
        (b := p i) ((hall i).trans ((hall 0).symm.trans (congrArg _ hpt.symm)))
      exact ⟨u, e, eX, eY⟩
    choose u hu hX hY using hfib
    have hu_ne : ∀ i j, i ≠ j → u i ≠ u j := fun i j hij e =>
      hne i j hij (by rw [hu i, hu j, e])
    have hsum : ∀ i, i ≠ 0 → i ≠ 1 → u 0 + u 1 + u i = 0 := fun i h0 h1 =>
      (triple_condition (φ := φ) (hu_ne 0 1 (by decide)) (hu_ne 0 i (Ne.symm h0))
        (hu_ne 1 i (Ne.symm h1)) ((hX 0).trans (hX 1).symm) ((hX 0).trans (hX i).symm)
        ((hY 0).trans (hY 1).symm) ((hY 0).trans (hY i).symm)).2.2.2.1
    exact hu_ne 2 3 (by decide)
      (by linarith [hsum 2 (by decide) (by decide), hsum 3 (by decide) (by decide)])

end IsModel

end SurfaceKnot.TwistSpun
