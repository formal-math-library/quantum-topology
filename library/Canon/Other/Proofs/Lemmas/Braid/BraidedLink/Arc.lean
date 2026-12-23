import Canon.Other.Proofs.Lemmas.Braid.BraidedLink
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Window
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow

/-!
# An arc raised and curled round the axis

Near the integer parameters a closed curve is raised to a strictly monotone height and its
shadow is pulled towards the axis and turned round it. Horizontal fields along such a curve are
framings wherever it moves vertically.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.BraidTwist

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The curve with given coordinates. -/
def vec (f g h : ℝ → ℝ) (t : ℝ) : E := !₂[f t, g t, h t]

lemma contDiff_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g h : G → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p, h p] : E) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simpa

lemma deriv_vec {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    deriv (vec f g h) t = !₂[deriv f t, deriv g t, deriv h t] := by
  have hd := (contDiff_vec hf hg hh).differentiable (by simp) t
  have hc := fun j : Fin 3 =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  rw [show vec f g h = fun p => (!₂[f p, g p, h p] : E) from rfl]
  ext j
  fin_cases j
  · simpa [vec, comp_def] using (hc 0).symm
  · simpa [vec, comp_def] using (hc 1).symm
  · simpa [vec, comp_def] using (hc 2).symm

lemma periodic_deriv {f : ℝ → ℝ} (hf : Periodic f 1) : Periodic (deriv f) 1 := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g t) (funext hf)

/-- The pair `(p, q)` rotated by `θ` and by a right angle, as a horizontal field. -/
def rotField (θ p q : ℝ → ℝ) : ℝ → E :=
  vec (fun t => -(sin (θ t) * p t + cos (θ t) * q t))
    (fun t => cos (θ t) * p t - sin (θ t) * q t) fun _ => 0

/-- A rotated horizontal field is a framing where the curve moves vertically or where it is the
blackboard field of the curve. -/
lemma isFraming_rotField {c : ℝ → E} {θ p q : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hpp : Periodic p 1) (hqp : Periodic q 1)
    (hcs : ∀ t, cos (θ (t + 1)) = cos (θ t) ∧ sin (θ (t + 1)) = sin (θ t))
    (hne : ∀ t, 0 < p t ^ 2 + q t ^ 2)
    (hor : ∀ t, deriv c t 2 ≠ 0 ∨
      (cos (θ t) = 1 ∧ sin (θ t) = 0 ∧ deriv c t 0 = p t ∧ deriv c t 1 = q t)) :
    IsFraming c (rotField θ p q) where
  smooth := contDiff_vec ((hθ.sin.mul hp).add (hθ.cos.mul hq)).neg
    ((hθ.cos.mul hp).sub (hθ.sin.mul hq)) contDiff_const
  periodic t := by simp [rotField, vec, hpp t, hqp t, hcs t]
  ne_smul_deriv t a h := by
    have e0 := congrArg (fun x : E => x 0) h
    have e1 := congrArg (fun x : E => x 1) h
    have e2 := congrArg (fun x : E => x 2) h
    simp [rotField, vec] at e0 e1 e2
    refine absurd ?_ (hne t).ne'
    rcases hor t with hz | ⟨hc, hs, h0, h1⟩
    · obtain rfl := e2.resolve_right hz
      simp at e0 e1
      linear_combination (sin (θ t) * p t + cos (θ t) * q t) * (-e0) +
        (cos (θ t) * p t - sin (θ t) * q t) * e1 -
        (p t ^ 2 + q t ^ 2) * sin_sq_add_cos_sq (θ t)
    · rw [hc, hs, h0] at e0
      rw [hc, hs, h1] at e1
      have ha : a * (p t ^ 2 + q t ^ 2) = 0 := by linear_combination -p t * e0 - q t * e1
      obtain rfl := (mul_eq_zero.1 ha).resolve_right (hne t).ne'
      linear_combination p t * e1 - q t * e0

/-- The height `z` moved by the share `u` towards a height above `M` that is strictly monotone
near the integers, increasing for `ε = 1` and decreasing for `ε = -1`. -/
def liftHeight (M ε : ℝ) (z : ℝ → ℝ) (u t : ℝ) : ℝ :=
  z t + u * cutoff (1 / 5) (7 / 20) t * (M + 2 + ε * sin (2 * π * t) - z t)

/-- The factor by which the twisted arc is pulled towards the axis. -/
def pull (δ t : ℝ) : ℝ := 1 - (1 - δ) * cutoff (1 / 10) (3 / 20) t

/-- First coordinate of the arc pulled towards the axis and turned `N` times round it. -/
def curlX (δ : ℝ) (N : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  pull δ t * (cos (angle N t) * x t - sin (angle N t) * y t)

/-- Second coordinate of the arc pulled towards the axis and turned `N` times round it. -/
def curlY (δ : ℝ) (N : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  pull δ t * (sin (angle N t) * x t + cos (angle N t) * y t)

section lift

variable {M ε : ℝ} {z : ℝ → ℝ}

lemma contDiff_liftHeight (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => liftHeight M ε z p.1 p.2 :=
  (hz.comp contDiff_snd).add ((contDiff_fst.mul (contDiff_cutoff.comp contDiff_snd)).mul
    (((contDiff_const (c := M + 2)).add (contDiff_const.mul
      (contDiff_sin.comp (contDiff_const.mul contDiff_snd)))).sub (hz.comp contDiff_snd)))

lemma periodic_liftHeight (hz : Periodic z 1) (u : ℝ) : Periodic (liftHeight M ε z u) 1 :=
  fun t => by simp [liftHeight, hz t, periodic_cutoff t, mul_add]

lemma liftHeight_eq {u t : ℝ} (k : ℤ) (h : 7 / 20 ≤ |t - k|) (h' : |t - k| ≤ 1 / 2) :
    liftHeight M ε z u t = z t := by
  have := cutoff_eq_zero' (a := 1 / 5) (b := 7 / 20) (by norm_num) (by norm_num) (by norm_num)
    h h'
  rw [cutoff_sub_int] at this
  simp only [liftHeight, this]
  ring

lemma liftHeight_one {t : ℝ} (k : ℤ) (h : |t - k| ≤ 1 / 5) :
    liftHeight M ε z 1 t = M + 2 + ε * sin (2 * π * (t - k)) := by
  have := cutoff_eq_one (a := 1 / 5) (b := 7 / 20) (by norm_num) (by norm_num) (by norm_num) h
  rw [cutoff_sub_int] at this
  rw [liftHeight, this, show 2 * π * (t - k) = 2 * π * t - k * (2 * π) by ring,
    sin_sub_int_mul_two_pi]
  ring

lemma deriv_liftHeight_one {t : ℝ} (k : ℤ) (h : |t - k| < 1 / 5) :
    deriv (liftHeight M ε z 1) t = ε * (2 * π * cos (2 * π * (t - k))) := by
  have he : liftHeight M ε z 1 =ᶠ[𝓝 t] fun v => M + 2 + ε * sin (2 * π * (v - k)) := by
    filter_upwards [(isOpen_Ioo.preimage (by fun_prop :
      Continuous fun v : ℝ => v - k)).mem_nhds (abs_lt.1 h)] with v hv
    exact liftHeight_one k (abs_le.2 ⟨hv.1.le, hv.2.le⟩)
  rw [he.deriv_eq]
  have hd := ((((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (2 * π)).sin.const_mul ε).const_add
    (M + 2)
  exact (hd.congr_deriv (by simp only [id_eq]; ring)).deriv

lemma cos_pos_of_abs_lt {r : ℝ} (h : |r| < 1 / 4) : 0 < cos (2 * π * r) := by
  have := pi_pos
  have := abs_lt.1 h
  exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

end lift

section curl

variable {δ : ℝ} {N : ℕ} {x y : ℝ → ℝ}

lemma contDiff_pull : ContDiff ℝ ∞ (pull δ) :=
  contDiff_const.sub (contDiff_const.mul contDiff_cutoff)

lemma pull_pos (hδ : 0 < δ) (t : ℝ) : 0 < pull δ t := by
  have h := cutoff_mem (a := 1 / 10) (b := 3 / 20) (t := t)
  rcases eq_or_lt_of_le h.2 with e | e
  · simp only [pull, e]; linarith
  · have := mul_nonneg hδ.le h.1
    simp only [pull]
    nlinarith

lemma contDiff_curl (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (curlX δ N x y) ∧ ContDiff ℝ ∞ (curlY δ N x y) :=
  ⟨contDiff_pull.mul ((contDiff_angle.cos.mul hx).sub (contDiff_angle.sin.mul hy)),
    contDiff_pull.mul ((contDiff_angle.sin.mul hx).add (contDiff_angle.cos.mul hy))⟩

lemma periodic_curl (hx : Periodic x 1) (hy : Periodic y 1) :
    Periodic (curlX δ N x y) 1 ∧ Periodic (curlY δ N x y) 1 := by
  have h := fun t => cos_angle_add_int (N := N) t 1
  simp only [Int.cast_one] at h
  constructor <;> intro t <;> simp [curlX, curlY, pull, hx t, hy t, periodic_cutoff t, h t]

/-- Outside the windows nothing is curled. -/
lemma curl_eq {t : ℝ} (k : ℤ) (h : t - k ∈ Icc (3 / 20 : ℝ) (17 / 20) ∨
    k - t ∈ Icc (3 / 20 : ℝ) (17 / 20)) :
    curlX δ N x y t = x t ∧ curlY δ N x y t = y t ∧
      cos (angle N t) = 1 ∧ sin (angle N t) = 0 := by
  have ha : 1 / 10 ≤ |t - k| ∧ |t - k| < 9 / 10 := by
    rcases h with h | h
    · rw [abs_of_nonneg (by linarith [h.1])]; constructor <;> linarith [h.1, h.2]
    · rw [abs_of_nonpos (by linarith [h.1])]; constructor <;> linarith [h.1, h.2]
  have hc := cos_angle_eq (N := N) ha.1 ha.2
  rw [← (cos_angle_add_int (N := N) (t - k) k).1, ← (cos_angle_add_int (N := N) (t - k) k).2,
    sub_add_cancel] at hc
  have h0 : cutoff (1 / 10) (3 / 20) t = 0 := by
    rw [← cutoff_sub_int k]
    rcases h with h | h
    · exact cutoff_eq_zero (by norm_num) (by norm_num) (by norm_num) ⟨h.1, by linarith [h.2]⟩
    · rw [show cutoff (1 / 10) (3 / 20) (t - k) = cutoff (1 / 10) (3 / 20) (k - t) by
        simp only [cutoff]; rw [show 2 * π * ((k : ℝ) - t) = -(2 * π * (t - k)) by ring, cos_neg]]
      exact cutoff_eq_zero (by norm_num) (by norm_num) (by norm_num) ⟨h.1, by linarith [h.2]⟩
  simp only [curlX, curlY, pull, h0, hc.1, hc.2]
  norm_num

lemma outer_of_abs {t : ℝ} (k : ℤ) (h : 3 / 20 ≤ |t - k|) (h' : |t - k| ≤ 1 / 2) :
    t - k ∈ Icc (3 / 20 : ℝ) (17 / 20) ∨ k - t ∈ Icc (3 / 20 : ℝ) (17 / 20) := by
  rcases le_abs.1 h with e | e
  · exact .inl ⟨e, by linarith [le_abs_self (t - k)]⟩
  · exact .inr ⟨by linarith, by linarith [neg_le_abs (t - k)]⟩

/-- Where nothing is curled, the velocity is the old one. -/
lemma deriv_curl_eq {t : ℝ} (k : ℤ) (h : 3 / 20 < |t - k|) (h' : |t - k| ≤ 1 / 2) :
    deriv (curlX δ N x y) t = deriv x t ∧ deriv (curlY δ N x y) t = deriv y t := by
  obtain ⟨U, hU, hUt⟩ : ∃ U ∈ 𝓝 t, ∀ v ∈ U,
      v - k ∈ Icc (3 / 20 : ℝ) (17 / 20) ∨ k - v ∈ Icc (3 / 20 : ℝ) (17 / 20) := by
    rcases lt_abs.1 h with e | e
    · exact ⟨Ioo (k + 3 / 20) (k + 17 / 20), Ioo_mem_nhds (by linarith)
        (by linarith [le_abs_self (t - k)]), fun v hv => .inl ⟨by linarith [hv.1],
          by linarith [hv.2]⟩⟩
    · exact ⟨Ioo (k - 17 / 20) (k - 3 / 20), Ioo_mem_nhds (by linarith [neg_le_abs (t - k)])
        (by linarith), fun v hv => .inr ⟨by linarith [hv.2], by linarith [hv.1]⟩⟩
  constructor <;> refine EventuallyEq.deriv_eq ?_ <;> filter_upwards [hU] with v hv
  · exact (curl_eq k (hUt v hv)).1
  · exact (curl_eq k (hUt v hv)).2.1

/-- Velocity of the curled arc before it is rotated. -/
def curlVelX (δ : ℝ) (N : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (pull δ) t * x t + pull δ t * deriv x t - pull δ t * deriv (angle N) t * y t

/-- Velocity of the curled arc before it is rotated. -/
def curlVelY (δ : ℝ) (N : ℕ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (pull δ) t * y t + pull δ t * deriv y t + pull δ t * deriv (angle N) t * x t

lemma deriv_curl (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (t : ℝ) :
    deriv (curlX δ N x y) t =
        cos (angle N t) * curlVelX δ N x y t - sin (angle N t) * curlVelY δ N x y t ∧
      deriv (curlY δ N x y) t =
        sin (angle N t) * curlVelX δ N x y t + cos (angle N t) * curlVelY δ N x y t := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f t) t := fun hf =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hc := (hd (contDiff_angle (N := N))).cos
  have hs := (hd (contDiff_angle (N := N))).sin
  constructor
  · refine (((hd contDiff_pull).mul ((hc.mul (hd hx)).sub (hs.mul (hd hy)))).congr_deriv ?_).deriv
    simp only [curlVelX, curlVelY, Pi.mul_apply, Pi.sub_apply]
    ring
  · refine (((hd contDiff_pull).mul ((hs.mul (hd hx)).add (hc.mul (hd hy)))).congr_deriv ?_).deriv
    simp only [curlVelX, curlVelY, Pi.mul_apply, Pi.add_apply]
    ring

end curl

/-- The component `i` has an arc around parameter `0` whose shadow meets no other point of the
shadow and advances strictly round the axis. -/
structure HasFreeArc (L : Link) (i : Fin L.numComponents) : Prop where
  free : ∀ j (s t : ℝ) (k : ℤ), |t - k| ≤ 2 / 5 → L.shadow j s = L.shadow i t →
    j = i ∧ ∃ m : ℤ, s = t + m
  strictMonoOn : StrictMonoOn (fun t => Link.planeCross (L.shadow i 0) (L.shadow i t))
    (Icc (-(2 / 5)) (2 / 5))

/-- The coordinate `l` of a curve. -/
def coord (γ : ℝ → E) (l : Fin 3) (t : ℝ) : ℝ := γ t l

variable {γ : ℝ → E}

lemma contDiff_coord (hγ : ContDiff ℝ ∞ γ) (l : Fin 3) : ContDiff ℝ ∞ (coord γ l) :=
  contDiff_euclidean.1 hγ l

lemma periodic_coord (hγ : Periodic γ 1) (l : Fin 3) : Periodic (coord γ l) 1 := fun t => by
  simp [coord, hγ t]

lemma deriv_coord_eq (hγ : ContDiff ℝ ∞ γ) (l : Fin 3) (t : ℝ) :
    deriv (coord γ l) t = deriv γ t l :=
  ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- A curve with its height raised by the share `u`. -/
def raised (γ : ℝ → E) (M ε u : ℝ) : ℝ → E :=
  vec (coord γ 0) (coord γ 1) (liftHeight M ε (coord γ 2) u)

/-- The plane cross product of the shadow at parameter `0` with the point `(a, b)`. -/
def axisCross (γ : ℝ → E) (a b : ℝ) : ℝ := coord γ 0 0 * b - coord γ 1 0 * a

lemma cross_pos {L : Link} (hb : L.IsBraided) (i : Fin L.numComponents) (t : ℝ) :
    0 < coord (L.curve i) 0 t * deriv (coord (L.curve i) 1) t -
      coord (L.curve i) 1 t * deriv (coord (L.curve i) 0) t := by
  have h := hb i t
  rw [L.deriv_shadow] at h
  simpa [Link.planeCross, Link.shadow, coord, deriv_coord_eq (L.smooth i)] using h

lemma sq_pos {L : Link} (hb : L.IsBraided) (i : Fin L.numComponents) (t : ℝ) :
    0 < deriv (coord (L.curve i) 0) t ^ 2 + deriv (coord (L.curve i) 1) t ^ 2 := by
  by_contra hn
  have h0 : deriv (coord (L.curve i) 0) t = 0 ∧ deriv (coord (L.curve i) 1) t = 0 := by
    constructor <;> nlinarith [sq_nonneg (deriv (coord (L.curve i) 0) t),
      sq_nonneg (deriv (coord (L.curve i) 1) t)]
  simpa [h0.1, h0.2] using cross_pos hb i t

end Canon.BraidTwist
