import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Push
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Every component of a braided link brought outside

On each component of a braided link in general position a short arc without double points is
first raised above the whole link and then pushed out from the axis beyond it. The link stays
braided, so its blackboard field moves along, and each component gets a point that lies
strictly outside the link on its ray. After a small shear this still holds in general position.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Link

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Braiding (planeDot planeDot_self_pos)

/-- The point at parameter `m` of the component `i` lies strictly outside all other points of
the link on its ray from the origin. -/
def IsOuterPoint (L : Link) (i : Fin L.numComponents) (m : ℝ) : Prop :=
  ∀ j s, planeCross (L.shadow i m) (L.shadow j s) = 0 →
    0 ≤ planeDot (L.shadow i m) (L.shadow j s) → SameParam (i, m) (j, s) ∨
      planeDot (L.shadow j s) (L.shadow j s) < planeDot (L.shadow i m) (L.shadow i m)

variable {L : Link}

/-- A braided link has an immersed shadow. -/
lemma IsBraided.immersed (hb : L.IsBraided) (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.shadow i) t ≠ 0 := fun h => by
  have h' := hb i t
  simp [h, planeCross] at h'

/-- Two points on one ray from the origin are a positive multiple of one another and their
angles differ by whole turns. -/
lemma IsBraided.exists_smul_of_ray (hb : L.IsBraided) {i j : Fin L.numComponents} {s t : ℝ}
    (h : planeCross (L.shadow i s) (L.shadow j t) = 0)
    (h' : 0 ≤ planeDot (L.shadow i s) (L.shadow j t)) :
    ∃ c : ℝ, 0 < c ∧ L.shadow j t = c • L.shadow i s := by
  have hp := planeDot_self_pos (hb.shadow_ne_zero i s)
  set p := L.shadow i s
  set q := L.shadow j t
  refine ⟨planeDot p q / planeDot p p, ?_, ?_⟩
  · refine div_pos (h'.lt_of_ne fun e => ?_) hp
    have hq := planeDot_self_pos (hb.shadow_ne_zero j t)
    simp only [planeCross, planeDot] at h e hp hq
    nlinarith [sq_nonneg (p.1 * q.1 + p.2 * q.2), sq_nonneg (p.1 * q.2 - p.2 * q.1),
      mul_pos hp hq]
  · simp only [planeCross, planeDot] at h hp ⊢
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
      linear_combination -p.2 * h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
      linear_combination p.1 * h

/-- Positive multiples have the same angle up to whole turns. -/
lemma IsBraided.exists_turns_eq_of_smul (hb : L.IsBraided) {i j : Fin L.numComponents}
    {s t c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : d • L.shadow j t = c • L.shadow i s) :
    ∃ k : ℤ, L.turns j t = L.turns i s + k := by
  have e : (d : ℂ) * L.planePoint j t = (c : ℂ) * L.planePoint i s := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    simp only [planePoint, mul_add, ← mul_assoc, ← Complex.ofReal_mul, h1, h2]
  rw [← hb.exp_logShadow, ← hb.exp_logShadow, ← Real.exp_log hd, ← Real.exp_log hc,
    Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨k, hk⟩ := e
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  simp only [turns]
  field_simp
  linarith

/-- Points at angles that differ by whole turns lie on one ray. -/
lemma IsBraided.ray_of_turns_eq (hb : L.IsBraided) {i j : Fin L.numComponents} {s t : ℝ} {k : ℤ}
    (h : L.turns j t = L.turns i s + k) :
    L.shadow j t = (L.radius j t / L.radius i s) • L.shadow i s := by
  have e : L.planePoint j t = ((L.radius j t / L.radius i s : ℝ) : ℂ) * L.planePoint i s := by
    rw [← hb.exp_logShadow, ← hb.exp_logShadow, radius, radius, ← Real.exp_sub,
      Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, Complex.ext (by simp) ?_⟩
    simp only [turns] at h
    field_simp at h
    simp
    linarith
  simp [planePoint, Complex.ext_iff] at e
  exact Prod.ext e.1 e.2

lemma IsBraided.contDiff_turns (hb : L.IsBraided) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (L.turns i) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hb.hasDerivAt_turns i t).differentiableAt, ?_⟩
  rw [show deriv (L.turns i) = fun t => (L.logVelocity i t).im / (2 * Real.pi) from
    funext fun t => (hb.hasDerivAt_turns i t).deriv]
  have hc := contDiff_euclidean.1 (L.smooth i)
  have hd := contDiff_euclidean.1 (contDiff_infty_iff_deriv.mp (L.smooth i)).2
  have hco : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => (f t : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.comp hf
  have hnum : ContDiff ℝ ∞ fun t =>
      (((deriv (L.shadow i) t).1 : ℂ) + (deriv (L.shadow i) t).2 * Complex.I) := by
    simp only [deriv_shadow]
    exact (hco (hd 0)).add ((hco (hd 1)).mul contDiff_const)
  have hden : ContDiff ℝ ∞ (L.planePoint i) := (hco (hc 0)).add ((hco (hc 1)).mul contDiff_const)
  have hlog : ContDiff ℝ ∞ (L.logVelocity i) := hnum.mul (hden.inv (hb.planePoint_ne_zero i))
  exact (Complex.imCLM.contDiff.comp hlog).div_const _

namespace IsBraided

open BraidTwist

/-- A bump along a component, supported on a window of angles round `φ` in one of its turns. -/
def bump (hb : L.IsBraided) (φ a b : ℝ) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  cutoff (a / hb.winding i) (b / hb.winding i) ((L.turns i t - φ) / hb.winding i)

variable (hb : L.IsBraided) {φ a b : ℝ} {i : Fin L.numComponents}

lemma contDiff_bump : ContDiff ℝ ∞ (hb.bump φ a b i) :=
  contDiff_cutoff.comp (((hb.contDiff_turns i).sub contDiff_const).div_const _)

lemma periodic_bump : Periodic (hb.bump φ a b i) 1 := fun t => by
  have hW : (hb.winding i : ℝ) ≠ 0 := by exact_mod_cast (hb.winding_pos i).ne'
  simp only [bump, hb.turns_add_one]
  rw [show (L.turns i t + hb.winding i - φ) / hb.winding i =
    (L.turns i t - φ) / hb.winding i + 1 by field_simp; ring]
  exact periodic_cutoff _

lemma bump_eq_one (ha : 0 ≤ a) (hab : a < b) (hbb : b ≤ 1 / 2) {t : ℝ} {k : ℤ}
    (h : |L.turns i t - φ - k * hb.winding i| ≤ a) : hb.bump φ a b i t = 1 := by
  have hW : (1 : ℝ) ≤ hb.winding i := by exact_mod_cast hb.winding_pos i
  rw [bump, ← cutoff_sub_int k]
  refine cutoff_eq_one (by positivity) (div_lt_div_of_pos_right hab (by linarith))
    ((div_le_self (by linarith) hW).trans hbb) ?_
  rw [show (L.turns i t - φ) / hb.winding i - k =
      (L.turns i t - φ - k * hb.winding i) / hb.winding i by field_simp,
    abs_div, abs_of_pos (show (0 : ℝ) < hb.winding i by linarith)]
  exact div_le_div_of_nonneg_right h (by linarith)

lemma exists_of_bump_ne_zero (ha : 0 ≤ a) (hab : a < b) (hbb : b ≤ 1 / 2) {t : ℝ}
    (h : hb.bump φ a b i t ≠ 0) : ∃ k : ℤ, |L.turns i t - φ - k * hb.winding i| < b := by
  have hW : (1 : ℝ) ≤ hb.winding i := by exact_mod_cast hb.winding_pos i
  set x := (L.turns i t - φ) / hb.winding i with hx
  refine ⟨round x, ?_⟩
  by_contra hle
  push Not at hle
  refine h ?_
  rw [bump, ← hx, ← cutoff_sub_int (round x)]
  refine cutoff_eq_zero' (by positivity) (div_lt_div_of_pos_right hab (by linarith))
    ((div_le_self (by linarith) hW).trans hbb) ?_ (abs_sub_round x)
  rw [show L.turns i t - φ - round x * hb.winding i = (x - round x) * hb.winding i by
    rw [hx]; field_simp, abs_mul, abs_of_pos (show (0 : ℝ) < hb.winding i by linarith)] at hle
  exact (div_le_iff₀ (by linarith)).2 hle

end IsBraided

/-- A smooth family of braided links with the same components carries blackboard framings. -/
lemma isIsotopic_blackboard_of_family {L' : Link} (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (h' : ∀ i t, deriv (L'.shadow i) t ≠ 0) (N : ℝ → Link)
    (e : ∀ u, Fin L.numComponents ≃ Fin (N u).numComponents)
    (H : Fin L.numComponents → ℝ → ℝ → E) (hN : ∀ u i, (N u).curve (e u i) = H i u)
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hb : ∀ u, (N u).IsBraided)
    (f : Fin L.numComponents ≃ Fin L'.numComponents) (h0 : ∀ i, H i 0 = L.curve i)
    (h1 : ∀ i, H i 1 = L'.curve (f i)) :
    (L.blackboard h).IsIsotopic (L'.blackboard h') := by
  have hd : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (H i p.1) p.2 := fun i => by
    have he : (fun p : ℝ × ℝ => deriv (H i p.1) p.2) =
        fun p => fderiv ℝ (uncurry (H i)) p (0, 1) := by
      funext p
      have h : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hH i).differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 h).deriv
    rw [he]
    exact ((hH i).fderiv_right (by norm_num)).clm_apply contDiff_const
  refine SpatialFramedLink.isIsotopic_of_family (F := L.blackboard h) (G := L'.blackboard h') f
    (H := H) (W := fun i u => blackboardField (H i u)) hH (fun i => ?_)
    (fun i u => hN u i ▸ (N u).periodic (e u i))
    (fun i u t => hN u i ▸ (N u).deriv_ne_zero (e u i) t)
    (fun u i j s t hst => ?_)
    (fun i u => hN u i ▸ ((N u).blackboard (hb u).immersed).isFraming (e u i))
    h0 (fun i => congrArg blackboardField (h0 i)) h1 fun i => congrArg blackboardField (h1 i)
  · have hc := contDiff_euclidean.1 (hd i)
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l <;> simp [uncurry_def, blackboardField]
    exacts [(hc 1).neg, hc 0, contDiff_const]
  · replace hst : (N u).curve (e u i) s = (N u).curve (e u j) t :=
      (congrFun (hN u i) s).trans (hst.trans (congrFun (hN u j) t).symm)
    obtain ⟨hij, hk⟩ := (N u).eq_imp _ _ _ _ hst
    exact ⟨(e u).injective hij, hk⟩

/-- Distinct angles away from the double points, with a common width of window. -/
lemma IsBraided.exists_windows (hb : L.IsBraided) (hg : L.IsGeneric) :
    ∃ (φ : Fin L.numComponents → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ i, ε < φ i ∧ φ i < 1 - ε) ∧ (∀ i j, i ≠ j → 2 * ε < |φ i - φ j|) ∧
      ∀ i t, (∃ k : ℤ, |L.turns i t - φ i - k| < ε) → ¬ L.IsDoublePoint (i, t) := by
  classical
  set S := (fun p : Fin L.numComponents × ℝ => Int.fract (L.turns p.1 p.2)) ''
    {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p} with hS
  have hSfin : S.Finite := (hg.finite_doublePoints.subset fun p hp => hp).image _
  obtain ⟨e⟩ : Nonempty (Fin L.numComponents ↪ (Ioo (0 : ℝ) 1 \ S : Set ℝ)) := by
    have := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hSfin).to_subtype
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩
  set φ := fun i => ((e i : ℝ)) with hφ
  have hm : ∀ i, φ i ∈ Ioo (0 : ℝ) 1 ∧ φ i ∉ S := fun i => (e i).2
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 ∧ (∀ i, ε < φ i ∧ φ i < 1 - ε) ∧
      (∀ i j, i ≠ j → 2 * ε < |φ i - φ j|) ∧ ∀ i, ∀ x ∈ S, ε < |φ i - x| := by
    have small : ∀ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun c hc =>
      nhdsWithin_le_nhds (eventually_lt_nhds hc)
    refine (small _ one_half_pos).and ((eventually_all.2 fun i => ?_).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
        (eventually_all.2 fun i => (eventually_all_finite hSfin).2 fun x hx => ?_)))
    · filter_upwards [small _ (hm i).1.1, small (1 - φ i) (sub_pos.2 (hm i).1.2)] with ε h₁ h₂
      exact ⟨h₁, by linarith⟩
    · by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have h : 0 < |φ i - φ j| :=
          abs_pos.2 (sub_ne_zero.2 fun h => hij (e.injective (Subtype.ext h)))
        filter_upwards [small (|φ i - φ j| / 2) (by linarith)] with ε hε _
        linarith
    · exact small _ (abs_pos.2 (sub_ne_zero.2 fun h => (hm i).2 (h ▸ hx)))
  obtain ⟨ε, ⟨h₁, h₂, h₃, h₄⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨φ, ε, hε, h₁.le, h₂, h₃, fun i t ⟨k, hk⟩ hd => ?_⟩
  have hd' : L.IsDoublePoint (i, Int.fract t) := hd.fract
  have hx : Int.fract (L.turns i (Int.fract t)) = Int.fract (L.turns i t) := by
    rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
      hb.turns_add_int, show ((-⌊t⌋ : ℤ) : ℝ) * hb.winding i =
        ((-⌊t⌋ * hb.winding i : ℤ) : ℝ) by push_cast; rfl, Int.fract_add_intCast]
  have hbd := abs_lt.1 hk
  have hfr : Int.fract (L.turns i t) = L.turns i t - k := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [(h₂ i).1], by linarith [(h₂ i).2], k, by ring⟩
  have := h₄ i _ ⟨(i, Int.fract t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hd'⟩, rfl⟩
  simp only [hx, hfr] at this
  rw [abs_sub_comm, show L.turns i t - k - φ i = L.turns i t - φ i - k by ring] at this
  linarith

namespace IsBraided

open BraidTwist

variable (hb : L.IsBraided) (φ : Fin L.numComponents → ℝ) (ε K R : ℝ)

/-- The window of a component: the parameters at which it passes the chosen angle. -/
def InWindow (i : Fin L.numComponents) (t : ℝ) : Prop :=
  ∃ k : ℤ, |L.turns i t - φ i - k * hb.winding i| < ε

/-- The factor by which the distance from the axis grows at the stage `u` of the push. -/
def pushScale (i : Fin L.numComponents) (u t : ℝ) : ℝ :=
  1 + R * (Real.smoothTransition (2 * u - 1) * hb.bump (φ i) (ε / 4) (ε / 2) i t)

/-- The height gained at the stage `u` of the push. -/
def pushLift (i : Fin L.numComponents) (u t : ℝ) : ℝ :=
  K * (Real.smoothTransition (2 * u) * hb.bump (φ i) (ε / 2) ε i t)

/-- A component at the stage `u` of the push: first raised, then moved away from the axis. -/
def pushCurve (i : Fin L.numComponents) (u t : ℝ) : E :=
  !₂[hb.pushScale φ ε R i u t * L.curve i t 0, hb.pushScale φ ε R i u t * L.curve i t 1,
    L.curve i t 2 + hb.pushLift φ ε K i u t]

variable {φ ε K R}

lemma pushScale_pos (hR : 0 ≤ R) (i : Fin L.numComponents) (u t : ℝ) :
    0 < hb.pushScale φ ε R i u t := by
  have h := mul_nonneg hR (mul_nonneg (Real.smoothTransition.nonneg (2 * u - 1))
    (show 0 ≤ hb.bump (φ i) (ε / 4) (ε / 2) i t from (BraidTwist.cutoff_mem).1))
  unfold pushScale
  linarith

lemma outside_window (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {i : Fin L.numComponents} {t : ℝ}
    (h : ¬ hb.InWindow φ ε i t) (u : ℝ) :
    hb.pushScale φ ε R i u t = 1 ∧ hb.pushLift φ ε K i u t = 0 := by
  have h1 : hb.bump (φ i) (ε / 4) (ε / 2) i t = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hb.exists_of_bump_ne_zero (by linarith) (by linarith) (by linarith) hne
    exact h ⟨k, by linarith⟩
  have h2 : hb.bump (φ i) (ε / 2) ε i t = 0 := by
    by_contra hne
    exact h (hb.exists_of_bump_ne_zero (by linarith) (by linarith) hε2 hne)
  simp [pushScale, pushLift, h1, h2]

lemma eq_of_inWindow (hφ : ∀ i, ε < φ i ∧ φ i < 1 - ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |φ i - φ j|) {i j : Fin L.numComponents} {s t : ℝ}
    (hs : hb.InWindow φ ε i s) (ht : hb.InWindow φ ε j t)
    (h : ∃ k : ℤ, L.turns j t = L.turns i s + k) : i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  obtain ⟨q, hq⟩ := h
  rw [abs_lt] at hk hl
  set x : ℤ := q + k * hb.winding i - l * hb.winding j with hx
  have hxr : |φ j - φ i - x| < 2 * ε := by
    rw [abs_lt, hx]; push_cast; constructor <;> linarith [hk.1, hk.2, hl.1, hl.2]
  have hx0 : x = 0 := by
    have h1 := abs_lt.1 hxr
    have : |(x : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [(hφ i).1, (hφ i).2, (hφ j).1, (hφ j).2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have hij : i = j := by
    by_contra hne
    have := hsep j i (Ne.symm hne)
    rw [hx0, Int.cast_zero, sub_zero] at hxr
    linarith
  subst hij
  refine ⟨rfl, l - k, (hb.turns_strictMono i).injective ?_⟩
  rw [hb.turns_add_int, hq]
  have : q + k * hb.winding i - l * hb.winding i = 0 := hx ▸ hx0
  have : (q : ℝ) + k * hb.winding i - l * hb.winding i = 0 := by exact_mod_cast this
  push_cast
  linarith

/-- The push keeps the link embedded. -/
lemma pushCurve_eq_imp (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hφ : ∀ i, ε < φ i ∧ φ i < 1 - ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |φ i - φ j|)
    (hfree : ∀ i t, hb.InWindow φ ε i t → ¬ L.IsDoublePoint (i, t))
    (hK : ∀ i j s t, L.curve j t 2 < L.curve i s 2 + K) (hR : 0 ≤ R) (u : ℝ)
    (i j : Fin L.numComponents) (s t : ℝ)
    (h : hb.pushCurve φ ε K R i u s = hb.pushCurve φ ε K R j u t) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have e0 := congrArg (fun v : E => v 0) h
  have e1 := congrArg (fun v : E => v 1) h
  have e2 := congrArg (fun v : E => v 2) h
  simp [pushCurve] at e0 e1 e2
  clear h
  wlog hs : hb.InWindow φ ε i s generalizing i j s t
  · by_cases ht : hb.InWindow φ ε j t
    · obtain ⟨hij, l, hl⟩ := this j i t s e0.symm e1.symm e2.symm ht
      exact ⟨hij.symm, -l, by push_cast; linarith⟩
    · obtain ⟨hA, hB⟩ := hb.outside_window (R := R) (K := K) hε hε2 hs u
      obtain ⟨hA', hB'⟩ := hb.outside_window (R := R) (K := K) hε hε2 ht u
      simp [hA, hA', hB, hB'] at e0 e1 e2
      refine L.eq_imp i j s t ?_
      ext l; fin_cases l <;> assumption
  by_cases ht : hb.InWindow φ ε j t
  · exact hb.eq_of_inWindow hφ hsep hs ht (hb.exists_turns_eq_of_smul
      (hb.pushScale_pos (φ := φ) (ε := ε) hR i u s) (hb.pushScale_pos (φ := φ) (ε := ε) hR j u t)
      (Prod.ext e0.symm e1.symm))
  obtain ⟨hA, hB⟩ := hb.outside_window (R := R) (K := K) hε hε2 ht u
  rw [hA, one_mul] at e0 e1
  rw [hB, add_zero] at e2
  by_cases hga : Real.smoothTransition (2 * u - 1) * hb.bump (φ i) (ε / 4) (ε / 2) i s = 0
  · simp [pushScale, hga] at e0 e1
    by_contra hne
    refine hfree i s hs (L.isDoublePoint_of_eq (p := (i, s)) (q := (j, t))
      (Prod.ext e0.symm e1.symm) ?_)
    rintro ⟨hji, k, hk⟩
    simp only at hji hk
    exact hne ⟨hji.symm, -k, by push_cast; linarith⟩
  · obtain ⟨hg0, ha0⟩ := mul_ne_zero_iff.1 hga
    have hu : Real.smoothTransition (2 * u) = 1 := Real.smoothTransition.one_of_one_le <| by
      by_contra hle
      push Not at hle
      exact hg0 (Real.smoothTransition.zero_of_nonpos (by linarith))
    obtain ⟨k, hk⟩ := hb.exists_of_bump_ne_zero (by linarith) (by linarith) (by linarith) ha0
    have hbe : hb.bump (φ i) (ε / 2) ε i s = 1 :=
      hb.bump_eq_one (by linarith) (by linarith) hε2 hk.le
    simp [pushLift, hu, hbe] at e2
    exact absurd e2.symm (hK i j s t).ne

lemma contDiff_pushCurve (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (uncurry (hb.pushCurve φ ε K R i)) := by
  have hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => L.curve i p.2 l := fun l =>
    (contDiff_euclidean.1 (L.smooth i) l).comp contDiff_snd
  have hu : ∀ d : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1 - d) :=
    fun d => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => hb.pushScale φ ε R i p.1 p.2 :=
    contDiff_const.add (contDiff_const.mul ((hu 1).mul (hb.contDiff_bump.comp contDiff_snd)))
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => hb.pushLift φ ε K i p.1 p.2 :=
    contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul (hb.contDiff_bump.comp contDiff_snd))
  refine contDiff_euclidean.2 fun l => ?_
  fin_cases l <;> simp [pushCurve, uncurry_def]
  exacts [hs.mul (hc 0), hs.mul (hc 1), (hc 2).add hl]

lemma contDiff_pushCurve_apply (i : Fin L.numComponents) (u : ℝ) :
    ContDiff ℝ ∞ (hb.pushCurve φ ε K R i u) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => uncurry (hb.pushCurve φ ε K R i) (u, t)) :=
    (hb.contDiff_pushCurve (φ := φ) (ε := ε) (K := K) (R := R) i).comp
      (contDiff_const.prodMk contDiff_id)
  exact h

lemma periodic_pushCurve (i : Fin L.numComponents) (u : ℝ) :
    Periodic (hb.pushCurve φ ε K R i u) 1 := fun t => by
  simp [pushCurve, pushScale, pushLift, L.periodic i t, hb.periodic_bump (φ := φ i) t]

/-- The push multiplies the angular momentum of the shadow by the square of its factor. -/
lemma planeCross_pushCurve (i : Fin L.numComponents) (u t : ℝ) :
    planeCross (hb.pushCurve φ ε K R i u t 0, hb.pushCurve φ ε K R i u t 1)
      (deriv (hb.pushCurve φ ε K R i u) t 0, deriv (hb.pushCurve φ ε K R i u) t 1) =
        hb.pushScale φ ε R i u t ^ 2 * planeCross (L.shadow i t) (deriv (L.shadow i) t) := by
  have hc := fun l => ((contDiff_euclidean.1 (L.smooth i) l).differentiable (by simp) t).hasDerivAt
  have hs : DifferentiableAt ℝ (hb.pushScale φ ε R i u) t :=
    (((hb.contDiff_bump.differentiable (by simp) t).const_mul _).const_mul _).const_add _
  have hd : HasDerivAt (hb.pushCurve φ ε K R i u) (deriv (hb.pushCurve φ ε K R i u) t) t :=
    ((hb.contDiff_pushCurve_apply i u).differentiable (by simp) t).hasDerivAt
  have hcomp : ∀ l : Fin 3, deriv (fun x => hb.pushCurve φ ε K R i u x l) t =
      deriv (hb.pushCurve φ ε K R i u) t l := fun l =>
    ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hd).deriv
  rw [← hcomp, ← hcomp,
    show (fun x => hb.pushCurve φ ε K R i u x 0) =
      fun x => hb.pushScale φ ε R i u x * L.curve i x 0 from funext fun x => by simp [pushCurve],
    show (fun x => hb.pushCurve φ ε K R i u x 1) =
      fun x => hb.pushScale φ ε R i u x * L.curve i x 1 from funext fun x => by simp [pushCurve],
    (hs.hasDerivAt.fun_mul (hc 0)).deriv, (hs.hasDerivAt.fun_mul (hc 1)).deriv,
    show deriv (L.shadow i) t =
      (deriv (fun t => L.curve i t 0) t, deriv (fun t => L.curve i t 1) t) from
        ((hc 0).prodMk (hc 1)).deriv]
  simp [pushCurve, planeCross, shadow]
  ring

end IsBraided

/-- The heights and the squared distances from the origin of a link are bounded. -/
lemma exists_bound (L : Link) : ∃ C : ℝ, ∀ i t, |L.curve i t 2| ≤ C ∧
    planeDot (L.shadow i t) (L.shadow i t) ≤ C := by
  have hc : ∀ i, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      |L.curve i t 2| + planeDot (L.shadow i t) (L.shadow i t) ≤ C := fun i => by
    have h := fun j => (contDiff_euclidean.1 (L.smooth i) j).continuous
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
      (f := fun t => |L.curve i t 2| + planeDot (L.shadow i t) (L.shadow i t))
      (((h 2).abs.add (((h 0).mul (h 0)).add ((h 1).mul (h 1)))).continuousOn)
    exact ⟨C, fun t ht => hC ⟨t, ht, rfl⟩⟩
  choose C hC using hc
  refine ⟨∑ i, |C i|, fun i t => ?_⟩
  have h := hC i (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [← L.curve_eq_of_sameParam (L.sameParam_fract' (i, t)),
    ← L.shadow_eq_of_sameParam (L.sameParam_fract' (i, t))] at h
  have h0 : 0 ≤ planeDot (L.shadow i t) (L.shadow i t) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hle := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
  have := abs_nonneg (L.curve i t 2)
  constructor <;> linarith [le_abs_self (C i)]

namespace IsBraided

variable (hb : L.IsBraided) {φ : Fin L.numComponents → ℝ} {ε K R : ℝ}

/-- After the push the middle of a window is strictly outside on its ray. -/
lemma pushCurve_outer (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hφ : ∀ i, ε < φ i ∧ φ i < 1 - ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |φ i - φ j|) (hR0 : 0 ≤ R) {C : ℝ}
    (hC : ∀ i t, planeDot (L.shadow i t) (L.shadow i t) ≤ C) (i : Fin L.numComponents)
    (hR : C < (1 + R) ^ 2 *
      planeDot (L.shadow i (hb.paramAt i (φ i))) (L.shadow i (hb.paramAt i (φ i))))
    (j : Fin L.numComponents) (s : ℝ) {P Q : ℝ × ℝ}
    (hP : P = (hb.pushCurve φ ε K R i 1 (hb.paramAt i (φ i)) 0,
      hb.pushCurve φ ε K R i 1 (hb.paramAt i (φ i)) 1))
    (hQ : Q = (hb.pushCurve φ ε K R j 1 s 0, hb.pushCurve φ ε K R j 1 s 1))
    (hz : planeCross P Q = 0) (hd : 0 ≤ planeDot P Q) :
    SameParam (i, hb.paramAt i (φ i)) (j, s) ∨ planeDot Q Q < planeDot P P := by
  set m := hb.paramAt i (φ i) with hm
  set S := hb.pushScale φ ε R j 1 s with hS
  have hg1 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hal : hb.bump (φ i) (ε / 4) (ε / 2) i m = 1 := hb.bump_eq_one (k := 0)
    (by linarith) (by linarith) (by linarith) (by simp [hm, hb.turns_paramAt]; linarith)
  have hs1 : hb.pushScale φ ε R i 1 m = 1 + R := by rw [pushScale, hg1, hal]; ring
  have hP' : P = ((1 + R) * (L.shadow i m).1, (1 + R) * (L.shadow i m).2) := by
    rw [hP]; simp [pushCurve, shadow, hs1]
  have hQ' : Q = (S * (L.shadow j s).1, S * (L.shadow j s).2) := by
    rw [hQ]; simp [pushCurve, shadow, hS]
  subst hP' hQ'
  simp only [planeCross, planeDot] at hz hd ⊢
  have hR1 : 0 < 1 + R := by linarith
  have hpq := mul_pos hR1 (hb.pushScale_pos (φ := φ) (ε := ε) hR0 j 1 s)
  rw [← hS] at hpq
  have hz' : planeCross (L.shadow i m) (L.shadow j s) = 0 := by
    refine (mul_eq_zero.1 (?_ : (1 + R) * S * _ = 0)).resolve_left hpq.ne'
    simp only [planeCross]
    linarith
  have hd' : 0 ≤ planeDot (L.shadow i m) (L.shadow j s) := by
    refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ (1 + R) * S * _) hpq
    simp only [planeDot]
    linarith
  obtain ⟨c, hc, hcq⟩ := hb.exists_smul_of_ray hz' hd'
  have hturn := hb.exists_turns_eq_of_smul (d := 1) hc one_pos (by rw [one_smul]; exact hcq)
  by_cases hs : hb.InWindow φ ε j s
  · exact Or.inl (hb.eq_of_inWindow hφ hsep ⟨0, by simp [hm, hb.turns_paramAt, hε]⟩ hs hturn)
  · refine Or.inr ?_
    rw [hS, (hb.outside_window (R := R) (K := (0 : ℝ)) hε hε2 hs 1).1]
    have := hC j s
    simp only [planeDot] at hR this ⊢
    linarith

end IsBraided

namespace IsBraided

variable (hb : L.IsBraided) {φ : Fin L.numComponents → ℝ} {ε K R : ℝ}

lemma planeCross_pushCurve_pos (hR : 0 ≤ R) (i : Fin L.numComponents) (u t : ℝ) :
    0 < planeCross (hb.pushCurve φ ε K R i u t 0, hb.pushCurve φ ε K R i u t 1)
      (deriv (hb.pushCurve φ ε K R i u) t 0, deriv (hb.pushCurve φ ε K R i u) t 1) := by
  rw [hb.planeCross_pushCurve]
  exact mul_pos (pow_pos (hb.pushScale_pos hR i u t) 2) (hb i t)

/-- The link at the stage `u` of the push. -/
@[reducible]
def pushLink (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hφ : ∀ i, ε < φ i ∧ φ i < 1 - ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < |φ i - φ j|)
    (hfree : ∀ i t, hb.InWindow φ ε i t → ¬ L.IsDoublePoint (i, t))
    (hK : ∀ i j s t, L.curve j t 2 < L.curve i s 2 + K) (hR : 0 ≤ R) (u : ℝ) : Link where
  numComponents := L.numComponents
  curve i := hb.pushCurve φ ε K R i u
  smooth i := hb.contDiff_pushCurve_apply i u
  periodic i := hb.periodic_pushCurve i u
  deriv_ne_zero i t h0 := by
    have := hb.planeCross_pushCurve_pos (φ := φ) (ε := ε) (K := K) hR i u t
    simp [h0, planeCross] at this
  eq_imp := hb.pushCurve_eq_imp hε hε2 hφ hsep hfree hK hR u

lemma pushCurve_zero (i : Fin L.numComponents) : hb.pushCurve φ ε K R i 0 = L.curve i :=
  funext fun t => by
    have hg0 : Real.smoothTransition (-1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    ext l
    fin_cases l <;> simp [pushCurve, pushScale, pushLift, hg0]

end IsBraided

/-- Every component of a braided link in general position can be given a point strictly outside
the link on its ray, keeping the link braided and the blackboard framing. -/
theorem IsBraided.exists_pushed (hb : L.IsBraided) (hg : L.IsGeneric) :
    ∃ (L' : Link) (hb' : L'.IsBraided), (∀ i, ∃ m, L'.IsOuterPoint i m) ∧
      (L.blackboard hg.immersed).IsIsotopic (L'.blackboard hb'.immersed) := by
  obtain ⟨φ, ε, hε, hε2, hφ, hsep, hφd⟩ := hb.exists_windows hg
  have hfree : ∀ i t, hb.InWindow φ ε i t → ¬ L.IsDoublePoint (i, t) := fun i t ⟨k, hk⟩ =>
    hφd i t ⟨k * hb.winding i, by push_cast; exact hk⟩
  obtain ⟨C, hC⟩ := L.exists_bound
  set p := fun i => planeDot (L.shadow i (hb.paramAt i (φ i))) (L.shadow i (hb.paramAt i (φ i)))
  have hpos : ∀ i, 0 < p i := fun i => planeDot_self_pos (hb.shadow_ne_zero i _)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, C < (1 + R) ^ 2 * p i := by
    refine ⟨∑ i, (|C| + 1) / p i,
      Finset.sum_nonneg fun i _ => (div_pos (by positivity) (hpos i)).le, fun i => ?_⟩
    set R := ∑ i, (|C| + 1) / p i
    have hle : (|C| + 1) / p i ≤ R := Finset.single_le_sum (f := fun i => (|C| + 1) / p i)
      (fun j _ => (div_pos (by positivity) (hpos j)).le) (Finset.mem_univ i)
    rw [div_le_iff₀ (hpos i)] at hle
    nlinarith [hpos i, le_abs_self C, mul_nonneg (sq_nonneg R) (hpos i).le, abs_nonneg C]
  have hK : ∀ i j s t, L.curve j t 2 < L.curve i s 2 + (2 * |C| + 1) := fun i j s t => by
    have h1 := abs_le.1 (hC i s).1
    have h2 := abs_le.1 (hC j t).1
    linarith [le_abs_self C, h1.1, h2.2]
  have hNb : ∀ u, (hb.pushLink hε hε2 hφ hsep hfree hK hR0 u).IsBraided := fun u i t => by
    rw [deriv_shadow]
    exact hb.planeCross_pushCurve_pos hR0 i u t
  refine ⟨_, hNb 1, fun i => ⟨hb.paramAt i (φ i), fun j s hz hd =>
    hb.pushCurve_outer hε hε2 hφ hsep hR0 (fun i t => (hC i t).2) i (hR i) j s rfl rfl hz hd⟩,
    ?_⟩
  exact isIsotopic_blackboard_of_family (L := L) hg.immersed (hNb 1).immersed
    (hb.pushLink hε hε2 hφ hsep hfree hK hR0)
    (fun _ => Equiv.refl (Fin L.numComponents)) (hb.pushCurve φ ε (2 * |C| + 1) R)
    (fun _ _ => rfl) hb.contDiff_pushCurve hNb (Equiv.refl (Fin L.numComponents))
    hb.pushCurve_zero fun _ => rfl

open GeneralPosition in
lemma continuous_tilt_comp {X : Type} [TopologicalSpace X] {a : X → ℝ × ℝ} (ha : Continuous a)
    {f : X → E} (hf : ∀ l, Continuous fun x => f x l) :
    Continuous fun x => tilt (a x) (f x) := by
  simp only [tilt]
  exact ((hf 0).add (ha.fst.mul (hf 2))).prodMk ((hf 1).add (ha.snd.mul (hf 2)))

lemma continuous_planeCross_comp {X : Type} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => planeCross (f x) (g x) :=
  (hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)

lemma continuous_planeDot_comp {X : Type} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => planeDot (f x) (g x) :=
  (hf.fst.mul hg.fst).add (hf.snd.mul hg.snd)

open GeneralPosition in
/-- A small shear keeps a point strictly outside on its ray. -/
lemma IsOuterPoint.eventually_shearLink (hb : L.IsBraided) {i : Fin L.numComponents} {m : ℝ}
    (h : L.IsOuterPoint i m) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), (shearLink L v).IsOuterPoint i m := by
  classical
  have hc := fun j l => (contDiff_euclidean.1 (L.smooth j) l).continuous
  have hc' := fun j l =>
    (contDiff_euclidean.1 (contDiff_infty_iff_deriv.mp (L.smooth j)).2 l).continuous
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    planeCross (tilt q.1 (L.curve i m)) (tilt q.1 (deriv (L.curve i) q.2))
  have hP : Continuous fun q : (ℝ × ℝ) × ℝ => tilt q.1 (L.curve i m) :=
    continuous_tilt_comp (f := fun _ => L.curve i m) continuous_fst fun _ => continuous_const
  have hQ : ∀ j, Continuous fun q : (ℝ × ℝ) × ℝ => tilt q.1 (L.curve j q.2) := fun j =>
    continuous_tilt_comp (f := fun q : (ℝ × ℝ) × ℝ => L.curve j q.2) continuous_fst
      fun l => (hc j l).comp continuous_snd
  have hg : Continuous g := continuous_planeCross_comp hP
    (continuous_tilt_comp (f := fun q : (ℝ × ℝ) × ℝ => deriv (L.curve i) q.2) continuous_fst
      fun l => (hc' i l).comp continuous_snd)
  have hg0 : 0 < g (0, m) := by
    have := hb i m
    rw [L.deriv_shadow] at this
    simpa [g, tilt, shadow] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (lt_mem_nhds hg0))
  set η := min (δ / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  let K : Fin L.numComponents → Set ℝ := fun j =>
    if j = i then Icc (m + η) (m + 1 - η) else Icc 0 1
  let Good : (ℝ × ℝ) → Fin L.numComponents → ℝ → Prop := fun v j s =>
    planeCross (tilt v (L.curve i m)) (tilt v (L.curve j s)) ≠ 0 ∨
      planeDot (tilt v (L.curve i m)) (tilt v (L.curve j s)) < 0 ∨
        planeDot (tilt v (L.curve j s)) (tilt v (L.curve j s)) <
          planeDot (tilt v (L.curve i m)) (tilt v (L.curve i m))
  have hfar : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ j, ∀ s ∈ K j, Good v j s := by
    refine eventually_all.2 fun j => ?_
    have hK : IsCompact (K j) := by
      show IsCompact (ite _ _ _)
      split_ifs <;> exact isCompact_Icc
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have h0 : Good 0 j s := by
      have ht : ∀ k u, tilt (0 : ℝ × ℝ) (L.curve k u) = L.shadow k u := fun k u => by
        simp [tilt, shadow]
      simp only [Good, ht]
      by_contra hcon
      push Not at hcon
      obtain ⟨hz, hd, hle⟩ := hcon
      rcases h j s hz hd with ⟨hij, k, hk⟩ | hlt
      · simp only at hij hk
        subst hij
        simp only [K, ↓reduceIte, mem_Icc] at hs
        rcases le_or_gt k 0 with hk0 | hk0
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          linarith [hs.1]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          linarith [hs.2]
      · exact absurd hlt hle.not_gt
    have hz := continuous_planeCross_comp hP (hQ j)
    have hd := continuous_planeDot_comp hP (hQ j)
    have hq := (continuous_planeDot_comp (hQ j) (hQ j)).sub (continuous_planeDot_comp hP hP)
    rcases h0 with h0 | h0 | h0
    · exact ((hz.continuousAt (x := ((0 : ℝ × ℝ), s))).eventually
          (isOpen_ne.eventually_mem h0)).mono fun q hq => Or.inl hq
    · exact (hd.continuousAt.eventually (gt_mem_nhds h0)).mono fun q hq => Or.inr (Or.inl hq)
    · exact (hq.continuousAt.eventually (gt_mem_nhds (sub_neg.2 h0))).mono
        fun q hq => Or.inr (Or.inr (sub_neg.1 hq))
  filter_upwards [hfar, Metric.ball_mem_nhds (0 : ℝ × ℝ) hη0] with v hv hvη
  intro j s hz hd
  change Fin L.numComponents at j
  rw [shadow_shearLink, shadow_shearLink] at hz hd
  rw [shadow_shearLink, shadow_shearLink]
  have hper : ∀ (s : ℝ) (k : ℤ), tilt v (L.curve j (s + k)) = tilt v (L.curve j s) := fun s k => by
    rw [L.curve_add_int]
  have key : ∀ s' (k : ℤ), s' = s + k → s' ∈ K j →
      planeDot (tilt v (L.curve j s)) (tilt v (L.curve j s)) <
        planeDot (tilt v (L.curve i m)) (tilt v (L.curve i m)) := by
    intro s' k hk hs'
    have h' := hv j s' hs'
    simp only [Good, hk, hper] at h'
    exact (h'.resolve_left (not_not.2 hz)).resolve_left hd.not_gt
  by_cases hji : j = i
  · subst hji
    set s' := m - η + Int.fract (s - m + η) with hs'
    have hks : s' = s + (-⌊s - m + η⌋ : ℤ) := by rw [hs', Int.fract]; push_cast; ring
    rcases le_or_gt s' (m + η) with hle | hgt
    · refine Or.inl ⟨rfl, ⌊s - m + η⌋, ?_⟩
      have hmem : s' ∈ Icc (m - η) (m + η) :=
        ⟨by linarith [Int.fract_nonneg (s - m + η)], hle⟩
      have hmono : StrictMonoOn (fun x => planeCross (tilt v (L.curve j m)) (tilt v (L.curve j x)))
          (Icc (m - η) (m + η)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) ?_
          (f' := fun x => g (v, x)) (fun x _ => HasDerivAt.hasDerivWithinAt ?_) fun x hx => ?_
        · exact (continuous_planeCross_comp continuous_const ((hQ j).comp
            (continuous_const.prodMk continuous_id) :)).continuousOn
        · have hd : ∀ l : Fin 3, HasDerivAt (fun u => L.curve j u l) (deriv (L.curve j) x l) x :=
            fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt x
              ((L.smooth j).differentiable (by simp) x).hasDerivAt
          exact (((hd 1).add ((hd 2).const_mul v.2)).const_mul (tilt v (L.curve j m)).1).sub
            (((hd 0).add ((hd 2).const_mul v.1)).const_mul (tilt v (L.curve j m)).2)
        · rw [interior_Icc] at hx
          refine hball (max_lt ?_ ?_)
          · have := Metric.mem_ball.1 hvη
            linarith [min_le_left (δ / 2) (1 / 4)]
          · rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hx.1, hx.2, min_le_left (δ / 2) (1 / 4)]
      have : s' = m := hmono.injOn hmem ⟨by linarith, by linarith⟩ <| by
        simp only [hks, hper]
        rw [hz]
        simp [planeCross, mul_comm]
      have := hks ▸ this
      push_cast at this ⊢
      linarith
    · refine Or.inr (key s' _ hks ?_)
      simp only [K, ↓reduceIte, mem_Icc]
      exact ⟨hgt.le, by linarith [Int.fract_lt_one (s - m + η)]⟩
  · refine Or.inr (key (Int.fract s) (-⌊s⌋) (by rw [Int.fract]; push_cast; ring) ?_)
    simp only [K, hji, ↓reduceIte, mem_Icc]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

open GeneralPosition in
/-- Every framed link with the blackboard framing of a braided link in general position is
isotopic to one in which each component has a point strictly outside on its ray. -/
theorem IsBraided.exists_outerPoints (hb : L.IsBraided) (hg : L.IsGeneric) :
    ∃ (L' : Link) (_ : L'.IsBraided) (hg' : L'.IsGeneric), (∀ i, ∃ m, L'.IsOuterPoint i m) ∧
      (L.blackboard hg.immersed).IsIsotopic (L'.blackboard hg'.immersed) := by
  obtain ⟨M, hM, hout, hiso⟩ := hb.exists_pushed hg
  choose m hm using hout
  obtain ⟨r, hr, hball⟩ := BraidTwist.exists_ball_isBraided hM
  obtain ⟨r', hr', hev⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_all.2 fun i => (hm i).eventually_shearLink hM)
  obtain ⟨v, hv, hgen⟩ := exists_mem_isGeneric_shearLink M Metric.isOpen_ball
    (Metric.nonempty_ball.2 (lt_min hr hr'))
  have hvr : ∀ u, (shearLink M (Real.smoothTransition u • v)).IsBraided := fun u => by
    refine hball _ ?_
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) (Real.smoothTransition.le_one u))
      (hv.trans_le (min_le_left _ _))
  refine ⟨shearLink M v, hball v (Metric.ball_subset_ball (min_le_left _ _) hv), hgen,
    fun i => ⟨m i, hev v (Metric.ball_subset_ball (min_le_right _ _) hv) i⟩,
    hiso.trans (isIsotopic_blackboard_of_family (L := M) hM.immersed hgen.immersed
      (fun u => shearLink M (Real.smoothTransition u • v))
          (fun _ => Equiv.refl (Fin M.numComponents))
      (fun i u t => shearBy (Real.smoothTransition u • v) (M.curve i t)) (fun _ _ => rfl)
      (fun i => ?_) hvr (Equiv.refl (Fin M.numComponents)) (fun i => funext fun t => ?_)
      fun i => funext fun t => ?_)⟩
  · have hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => M.curve i p.2 l := fun l =>
      (contDiff_euclidean.1 (M.smooth i) l).comp contDiff_snd
    have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l <;> simp [uncurry_def, shearBy]
    exacts [(hc 0).add ((hσ.mul contDiff_const).mul (hc 2)),
      (hc 1).add ((hσ.mul contDiff_const).mul (hc 2)), hc 2]
  · simp [shearBy_zero]
  · show shearBy _ _ = shearBy v (M.curve i t)
    simp

end Canon.Link
