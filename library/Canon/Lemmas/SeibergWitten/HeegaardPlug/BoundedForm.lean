/-
Bounds for one-forms along the lines of an exact field that change in time.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CoordinateForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm

/-!
# Bounds for moving one-forms

A one-form on the product of the line with a three-manifold that is given in coordinates along the
lines of an exact field is bounded, with its derivative, if it is bounded in these coordinates.

## Main results

* `SeibergWitten.MovingPath.PathForm.ofOneForm_congr` and
  `SeibergWitten.MovingPath.PathForm.ofOneForm_add`: the derivative of a one-form is local and
  additive.
* `SeibergWitten.HeegaardPlug.exists_norm_movingForm_le`: the bounds.
-/

open Complex Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.MovingPath Set Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath.PathForm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {f f' : ℝ → Y → ℝ}
  {α α' : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {t : ℝ} {y : Y}

/-- **The derivative of a one-form** at a point is given by the one-form near this point. -/
theorem ofOneForm_congr (h : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 = f' p.1 p.2 ∧ α p.1 p.2 = α' p.1 p.2) :
    (ofOneForm e f α).1 t y = (ofOneForm e f' α').1 t y ∧
      (ofOneForm e f α).2 t y = (ofOneForm e f' α').2 t y := by
  have h1 : ∀ᶠ x in 𝓝 y, f t x = f' t x ∧ α t x = α' t x :=
    (Continuous.prodMk_right t).tendsto y |>.eventually h
  have h2 : ∀ᶠ s in 𝓝 t, f s y = f' s y ∧ α s y = α' s y :=
    (Continuous.prodMk_left y).tendsto t |>.eventually h
  refine ⟨funext fun k => congrArg₂ (· - ·) (EventuallyEq.deriv_eq (h2.mono fun s hs => ?_)) ?_,
    funext fun k => ?_⟩
  · exact congrArg (fun β => β fun _ => e k y) hs.2
  · exact frameDeriv_eq_of_eventuallyEq (h1.mono fun x hx => hx.1) k
  · exact congrArg (fun β => β ![e (k + 1) y, e (k + 2) y])
      (extDeriv_congr_of_eventuallyEq (h1.mono fun x hx => hx.2))

section Frame

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- **The components of a two-form** are its values on the vectors of the frame. -/
theorem eq_apply (θ : PathForm Y) (t : ℝ) (y : Y) (k : Fin 3) :
    θ.1 t y k = θ.apply he (t, y) (1, 0) (0, e k y) ∧
      θ.2 t y k = θ.apply he (t, y) (0, e (k + 1) y) (0, e (k + 2) y) := by
  let b := he.toBasisAt (mem_univ y)
  have h0 : b.equivFun (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero b.equivFun
  have h1 (k : Fin 3) : b.equivFun (e k y) = Pi.single k 1 := by
    rw [← he.toBasisAt_coe (mem_univ y) k]
    exact funext fun i => (b.equivFun_self k i).trans (by simp [Pi.single_apply, eq_comm])
  constructor
  · simp [apply, b, h0, h1]
  · fin_cases k <;> simp [apply, b, h1, cross_apply] <;> rfl

/-- The derivative of a sum of smooth one-forms. -/
theorem ofOneForm_add (hf : IsSmoothFunctionFamily f) (hf' : IsSmoothFunctionFamily f')
    (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (hα' : IsSmoothFunctionFamily fun t => formField e (α' t)) :
    ofOneForm e (f + f') (α + α') = ofOneForm e f α + ofOneForm e f' α' := by
  refine Prod.ext (funext fun t => funext fun y => funext fun k => ?_) (funext fun t => ?_)
  · have h1 : deriv (fun s => formField e (α s) y k + formField e (α' s) y k) t = _ :=
      deriv_fun_add (differentiableAt_pi.1 (hα.differentiableAt y t) k)
        (differentiableAt_pi.1 (hα'.differentiableAt y t) k)
    have h2 : frameDeriv e k (fun y => f t y + f' t y) y = _ :=
      frameDeriv_fun_add e k ((hf.contMDiff t).mdifferentiableAt (by simp))
        ((hf'.contMDiff t).mdifferentiableAt (by simp))
    exact (congrArg₂ (· - ·) h1 h2).trans (add_sub_add_comm _ _ _ _)
  · have h1 := extDeriv_add (isSmoothForm_of_formField he (hα.contMDiff t))
      (isSmoothForm_of_formField he (hα'.contMDiff t))
    exact funext fun y => funext fun k => congrArg (fun β => β ![e (k + 1) y, e (k + 2) y])
      (congrFun h1 y)

/-- The derivative of a one-form that vanishes near a point. -/
theorem ofOneForm_eq_zero (h : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 = 0 ∧ α p.1 p.2 = 0) :
    (ofOneForm e f α).1 t y = 0 ∧ (ofOneForm e f α).2 t y = 0 := by
  have h0 : IsSmoothFunctionFamily (0 : ℝ → Y → ℝ) := contMDiff_const
  have h1 : IsSmoothFunctionFamily fun t : ℝ =>
      formField e ((0 : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) t) :=
    (contMDiff_const (c := (0 : Fin 3 → ℝ))).congr fun _ => rfl
  have h2 := ofOneForm_add he h0 h0 h1 h1
  rw [add_zero, add_zero, left_eq_add] at h2
  have h3 := ofOneForm_congr (e := e) (f' := 0) (α' := 0) h
  rwa [h2] at h3

end Frame

end SeibergWitten.MovingPath.PathForm

namespace SeibergWitten.HeegaardPlug

/-- The derivative of a one-form in coordinates is bounded by that of its components. -/
private theorem abs_timeFormDeriv_le (f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ) (x u v : ℝ × ℂ × ℝ) :
    |timeFormDeriv f x u v| ≤ (1 + 6 * ‖fderiv ℝ f x‖) * (‖u‖ * ‖v‖) := by
  have h1 (u v : ℝ × ℂ × ℝ) {a : (ℝ × ℝ) × ℝ → ℝ} {b : ℝ × ℂ × ℝ → ℝ} (ha : ∀ z, |a z| ≤ ‖z‖)
      (hb : ∀ z, |b z| ≤ ‖z‖) :=
    abs_le.1 (show |a (fderiv ℝ f x u) * b v| ≤ ‖fderiv ℝ f x‖ * (‖u‖ * ‖v‖) by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul ((ha _).trans ((fderiv ℝ f x).le_opNorm u)) (hb v) (abs_nonneg _)
        (by positivity))
  have h2 (z : (ℝ × ℝ) × ℝ) : |z.1.1| ≤ ‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
  have h3 (z : (ℝ × ℝ) × ℝ) : |z.1.2| ≤ ‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have h4 (z : (ℝ × ℝ) × ℝ) : |z.2| ≤ ‖z‖ := norm_snd_le z
  have h5 (z : ℝ × ℂ × ℝ) : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have h6 (z : ℝ × ℂ × ℝ) : |z.2.1.re| ≤ ‖z‖ := (abs_re_le_norm z.2.1).trans (h5 z)
  have h7 (z : ℝ × ℂ × ℝ) : |z.2.2| ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
  have h8 (z : ℝ × ℂ × ℝ) : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h9 := abs_le.1 (show |(conj u.2.1 * v.2.1).im| ≤ ‖u‖ * ‖v‖ by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (h5 u) (h5 v) (norm_nonneg _) (norm_nonneg _))
  have h10 := h1 u v h2 h6
  have h11 := h1 v u h2 h6
  have h12 := h1 u v h3 h7
  have h13 := h1 v u h3 h7
  have h14 := h1 u v h4 h8
  have h15 := h1 v u h4 h8
  rw [mul_comm ‖v‖] at h11 h13 h15
  rw [add_mul, one_mul, mul_assoc]
  exact abs_le.2 (by simp only [timeFormDeriv]; constructor <;> linarith)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}

/-- The bounds at one point. -/
private theorem norm_ofOneForm_le {n : ℂ × ℝ → M} {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ} {φ : ℝ → M → ℝ}
    {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hφ : IsSmoothFunctionFamily φ)
    (hα : IsSmoothFunctionFamily fun s => formField N.frame (α s)) {s : ℝ} {p : ℂ × ℝ}
    (hf : DifferentiableAt ℝ f (s, p)) (h : ∀ᶠ q in 𝓝 (s, p), φ q.1 (n q.2) = (f q).2 ∧
      ∀ u : ℂ × ℝ, α q.1 (n q.2) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q.2 u) =
        (f q).1.1 * u.1.re + (f q).1.2 * u.2)
    (hn : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p) {L B : ℝ}
    (hL : ‖f (s, p)‖ + ‖fderiv ℝ f (s, p)‖ ≤ L) (hB : 1 ≤ B) {U : Fin 3 → ℂ × ℝ}
    (hU : ∀ k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (U k) = N.frame k (n p) ∧ ‖U k‖ ≤ B) :
    let θ := PathForm.ofOneForm N.frame φ α
    |φ s (n p)| + ‖formField N.frame (α s) (n p)‖ + ‖θ.1 s (n p)‖ + ‖θ.2 s (n p)‖ ≤
      18 * ((1 + L) * B ^ 2) := by
  intro θ
  let i : ℝ × ℂ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))).prod 0).prod 0
  have hi : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one fun q => by
    have h2 : |q.2.1.im| ≤ ‖q‖ :=
      (abs_im_le_norm q.2.1).trans ((norm_fst_le q.2).trans (norm_snd_le q))
    simpa [i, Prod.norm_def] using h2
  have h1 := apply_ofOneForm hφ hα (f := fun q => f q + i q) (hf.add i.differentiableAt)
    (h.mono fun q hq => ⟨by simp [hq.1, i], fun u => by simp [hq.2, i]⟩) hn
  have h2 : ‖f (s, p)‖ ≤ L := (le_add_of_nonneg_right (norm_nonneg _)).trans hL
  have h3 : ‖fderiv ℝ f (s, p)‖ ≤ L := (le_add_of_nonneg_left (norm_nonneg _)).trans hL
  have hL0 : 0 ≤ L := (norm_nonneg _).trans h2
  have h4 : ‖fderiv ℝ (fun q => f q + i q) (s, p)‖ ≤ L + 1 := by
    rw [fderiv_fun_add hf i.differentiableAt, i.fderiv]
    exact (norm_add_le _ _).trans (add_le_add h3 hi)
  have h5 (u v : ℝ × ℂ × ℝ) {A : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
      |θ.apply N.isFrame (s, n p) (u.1, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u.2)
        (v.1, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p v.2)| ≤ (1 + 6 * (L + 1)) * (A * B) := by
    rw [h1 u v]
    exact (abs_timeFormDeriv_le _ _ _ _).trans (mul_le_mul (by linarith)
      (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)) (by positivity) (by positivity))
  have h6 (k : Fin 3) : |θ.1 s (n p) k| ≤ (1 + 6 * (L + 1)) * (1 * B) := by
    have h7 := h5 (1, 0) (0, U k) (A := 1) (by simp) (by simpa using (hU k).2)
    rw [(hU k).1, show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (0 : ℂ × ℝ) = 0 from map_zero _] at h7
    rwa [(θ.eq_apply N.isFrame s (n p) k).1]
  have h7 (k : Fin 3) : |θ.2 s (n p) k| ≤ (1 + 6 * (L + 1)) * (B * B) := by
    have h7 := h5 (0, U (k + 1)) (0, U (k + 2)) (by simpa using (hU _).2) (by simpa using (hU _).2)
    rw [(hU _).1, (hU _).1] at h7
    rwa [(θ.eq_apply N.isFrame s (n p) k).2]
  have h8 (k : Fin 3) : |formField N.frame (α s) (n p) k| ≤ L * B + L * B := by
    have h9 := h.self_of_nhds.2 (U k)
    rw [(hU k).1] at h9
    refine (congrArg abs h9).trans_le ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ((norm_fst_le _).trans ((norm_fst_le _).trans h2))
      ((abs_re_le_norm _).trans ((norm_fst_le _).trans (hU k).2)) (abs_nonneg _) hL0)
      (mul_le_mul ((norm_snd_le _).trans ((norm_fst_le _).trans h2))
        ((norm_snd_le _).trans (hU k).2) (abs_nonneg _) hL0)
  have h9 : |φ s (n p)| ≤ L := by
    rw [h.self_of_nhds.1]
    exact (norm_snd_le _).trans h2
  have h10 {g : Fin 3 → ℝ} {K : ℝ} (hg : ∀ k, |g k| ≤ K) : ‖g‖ ≤ K :=
    (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hg 0))).2 hg
  refine (add_le_add (add_le_add (add_le_add h9 (h10 h8)) (h10 h6)) (h10 h7)).trans ?_
  nlinarith [mul_nonneg hL0 (sub_nonneg.2 hB)]

/-- **Moving one-forms along lines are bounded**, with their derivatives, if they are in
coordinates. -/
theorem exists_norm_movingForm_le [T2Space M] [CompactSpace M] {J : Type*} [Finite J] {τ : J → ℝ}
    {w : ℝ} {D C : J → Set (ℂ × ℝ)} {n : J → ℂ × ℝ → M} (hτ : ∀ j, τ j = 1 ∨ τ j = -1)
    (hn : ∀ j, N.IsLineStrip (τ j) w (D j) (n j)) (hCD : ∀ j, C j ⊆ D j)
    (hC : ∀ j, IsCompact (n j '' C j)) {f : J → ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (univ ×ˢ D j))
    (hfb : ∀ j, ∃ K, ∀ s, ∀ p ∈ D j, ‖f j (s, p)‖ + ‖fderiv ℝ (f j) (s, p)‖ ≤ K) {φ : ℝ → M → ℝ}
    {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hφ : IsSmoothFunctionFamily φ)
    (hα : IsSmoothFunctionFamily fun s => formField N.frame (α s))
    (h0 : ∀ s, ∀ x ∉ ⋃ j, n j '' C j, φ s x = 0 ∧ α s x = 0)
    (h1 : ∀ j s, ∀ p ∈ D j, φ s (n j p) = (f j (s, p)).2 ∧ ∀ u : ℂ × ℝ,
      α s (n j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u) =
        (f j (s, p)).1.1 * u.1.re + (f j (s, p)).1.2 * u.2) :
    ∃ K, ∀ s x, let θ := PathForm.ofOneForm N.frame φ α
      |φ s x| + ‖formField N.frame (α s) x‖ + ‖θ.1 s x‖ + ‖θ.2 s x‖ ≤ K := by
  have hτ0 (j : J) : τ j ≠ 0 := by rcases hτ j with h | h <;> simp [h]
  have hn' (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) := (hn j).isLocalDiffeomorphAt (hτ0 j) hp
  choose K hKD hK hCK using fun j =>
    exists_isCompact_subset (hn' j) (hn j).isOpen (hC j) (image_mono (hCD j))
  choose U hU hUn using fun j => exists_mfderiv_eq_frame N.isFrame (hn' j)
  choose B hB using fun j => (hK j).exists_bound_of_continuousOn (f := fun p i => U j i p)
    (continuousOn_pi.2 fun i => (hU j i).continuousOn.mono (hKD j))
  choose L hL using hfb
  cases nonempty_fintype J
  refine ⟨∑ j, 18 * ((1 + |L j|) * (1 + |B j|) ^ 2), fun s x => ?_⟩
  have hsum {j : J} : 18 * ((1 + |L j|) * (1 + |B j|) ^ 2) ≤
      ∑ j, 18 * ((1 + |L j|) * (1 + |B j|) ^ 2) :=
    Finset.single_le_sum (f := fun j => 18 * ((1 + |L j|) * (1 + |B j|) ^ 2))
      (fun _ _ => by positivity) (Finset.mem_univ j)
  by_cases hx : x ∈ ⋃ j, n j '' C j
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := hCK j hj
    have hpD : univ ×ˢ D j ∈ 𝓝 (s, p) :=
      (isOpen_univ.prod (hn j).isOpen).mem_nhds ⟨trivial, hKD j hp⟩
    exact (norm_ofOneForm_le hφ hα (((hf j).contDiffAt hpD).differentiableAt (by simp))
      (eventually_of_mem hpD fun q hq => h1 j q.1 q.2 hq.2) (hn' j p (hKD j hp)).contMDiffAt
      ((hL j s p (hKD j hp)).trans (le_abs_self _)) (le_add_of_nonneg_right (abs_nonneg _))
      fun k => ⟨hUn j k p (hKD j hp), (norm_le_pi_norm (fun k => U j k p) k).trans
        ((hB j p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))⟩).trans hsum
  · have h3 : IsClosed (⋃ j, n j '' C j) := isClosed_iUnion_of_finite fun j => (hC j).isClosed
    have h4 : ∀ᶠ p in 𝓝 (s, x), p.2 ∉ ⋃ j, n j '' C j :=
      continuousAt_snd.eventually (h3.isOpen_compl.eventually_mem (show (s, x).2 ∈ _ᶜ from hx))
    obtain ⟨h5, h6⟩ := PathForm.ofOneForm_eq_zero N.isFrame (h4.mono fun p hp => h0 p.1 p.2 hp)
    have h7 : formField N.frame (α s) x = 0 := by
      change (fun k => α s x fun _ => N.frame k x) = 0
      rw [(h0 s x hx).2]
      rfl
    simp only [h5, h6, h7, (h0 s x hx).1]
    simp
    positivity

end SeibergWitten.HeegaardPlug
