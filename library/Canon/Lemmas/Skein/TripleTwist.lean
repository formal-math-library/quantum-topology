/-
The full twist of three strips as a combination of static pictures.
-/
import Canon.Lemmas.Skein.TripleTwistStep
import Canon.Lemmas.Skein.TripleTwistCapsCyl
import Canon.Lemmas.Skein.TripleTwistMoves
import Canon.Lemmas.Skein.TripleTwistTurns

/-!
# The full twist of three strips

Three parallel strips `out`, `far`, `inn` of a framed link cross a cylinder of a chart at the
corners of a triangle, and the cylinder is twisted once.  This file expresses the class of the
twisted link in the Kauffman bracket skein module by the classes of five links which differ
from the given one only inside the cylinder
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`): the given link, the links in which
the pairs `out`, `inn` and `far`, `inn` are replaced by turn-backs over a zone of heights
(`Skein.TripleTwist.picA`, `Skein.TripleTwist.picB`), the link with both turn-backs
(`Skein.TripleTwist.picAB`), and the link in which the pair `out`, `far` is replaced by
turn-backs along the axis (`Skein.TripleTwist.picAxis`).

The computation applies the two-strand twist lemma four times: to the pair `out`, `far` in the
twisted cylinder, the strip `inn` going round the pair
(`Skein.TripleTwist.IsTripleSetting.exists_mk_axis`); then, after an isotopy which splits the
loop of `inn` into a loop about `out` and a loop about `far`, to the pair `out`, `inn` over
the zone `A` (`Skein.TripleTwist.IsTripleSetting.exists_zoneA_twist`) and to the pair `far`,
`inn` over the zone `B`, with and without the turn-backs of the zone `A`
(`Skein.TripleTwist.IsTripleSetting.exists_zoneB_twist`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

/-- Two pictures of three strips agree if their centre lines and band vectors agree. -/
theorem triPic_congr {w δ : ℝ} {q q' : Fin 3 → ℝ → ℂ} {φ φ' : Fin 3 → ℝ → ℝ}
    (hq : ∀ k y, q k y = q' k y) (hφ : ∀ k y, exp (φ k y * I) = exp (φ' k y * I)) :
    triPic w δ q φ = triPic w δ q' φ' := by
  ext p
  rw [mem_triPic, mem_triPic]
  exact and_congr_right fun _ => exists_congr fun k =>
    ⟨mem_strip_of_eq (hq k _) (hφ k _), mem_strip_of_eq (hq k _).symm (hφ k _).symm⟩

/-- The image of a picture of three strips under a twist about the axis. -/
theorem axisTwist_image_triPic (θ : ℝ → ℝ) (w δ : ℝ) (q : Fin 3 → ℝ → ℂ)
    (φ : Fin 3 → ℝ → ℝ) :
    Surface.axisTwist θ '' triPic w δ q φ =
      triPic w δ (fun k y => exp (θ y * I) * q k y) fun k y => θ y + φ k y := by
  rw [triPic, axisTwist_image_inter_slab, image_iUnion]
  simp only [axisTwist_image_strip, triPic, exp_add_mul_I, mul_assoc]

/-- The centre line of `inn` on its way, along the chords, from the circle round the axis
(`u = 0`) to its static position (`u = 1`). -/
def innMove (s a u y : ℝ) : ℂ :=
  innPos s * ((1 - u) * exp (Surface.twistAngle a y * I) + u)

/-- The band angle of `inn` on its way from the angle of the twist (`u = 0`) to a full turn
below the twist (`u = 1`). -/
def innAngle (a δ u y : ℝ) : ℝ := (1 - u) * Surface.twistAngle a y + u * angBot a δ y

/-- The angle of `inn` round the axis when the turn made over the heights `[-a, a]` (`u = 0`)
is moved to the heights `[-a₁, a₁]` (`u = 1`). -/
def orbitAngle (a a₁ u y : ℝ) : ℝ :=
  (1 - u) * Surface.twistAngle a y + u * Surface.twistAngle a₁ y

/-- The centre line of `inn` going round the axis by the angle `orbitAngle`. -/
def innOrbit (s a a₁ u y : ℝ) : ℂ := exp (orbitAngle a a₁ u y * I) * innPos s

/-- A function of two variables which is smooth is smooth in the second variable. -/
theorem contDiff_of_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℝ → F}
    (h : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) (u : ℝ) : ContDiff ℝ ∞ (f u) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-- Off the heights `(-a, a)` the twist angle is a multiple of `2 π`. -/
theorem exp_twistAngle_of_notMem {a y : ℝ} (ha : 0 < a) (hy : y ∉ Ioo (-a) a) :
    exp (Surface.twistAngle a y * I) = 1 := by
  rcases le_or_gt y (-a) with h | h
  · rw [Surface.twistAngle_of_le ha h]
    simp
  · rw [Surface.twistAngle_of_ge ha (not_lt.1 fun h2 => hy ⟨h, h2⟩)]
    push_cast
    exact Complex.exp_two_pi_mul_I

/-- Off the heights `[-δ, -a]` the angle of the turn below the twist is a multiple of `2 π`. -/
theorem exp_angBot_of_notMem {a δ y : ℝ} (haδ : a < δ) (hy : y ∉ Icc (-δ) (-a)) :
    exp (angBot a δ y * I) = 1 := by
  rcases lt_or_ge y (-δ) with h | h
  · rw [angBot_of_le haδ (by linarith)]
    simp
  · have h' : -a < y := not_le.1 fun h2 => hy ⟨h, h2⟩
    rw [angBot_of_ge haδ (by linarith)]
    push_cast
    exact Complex.exp_two_pi_mul_I

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}
  {s w δ a : ℝ}

namespace IsTripleSetting

/-- **The twist of the pair `out`, `far` about the axis.**  The strip `inn` is static
(`ι = 0`) or goes round the axis with the twist (`ι = 1`). -/
theorem exists_axis_twist (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwδ : 70 * w ≤ δ)
    {ι : ℝ} (hι : ι = 0 ∨ ι = 1) {L LT : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (axisPos s a ![0, 0, ι]) (axisAngle a δ ![0, 0, ι] 0))
    (hLT : (LT : Set U) =
      O ∪ c '' triPic w δ (axisPos s a ![1, 1, ι]) (axisAngle a δ ![1, 1, ι] 0)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b'
        ((triPic w δ (axisPos s a ![0, 0, ι]) (axisAngle a δ ![0, 0, ι] 0) \ tubeAxis s δ) ∪
          capAxis s w δ) ∧
      HasWindow c b' (-δ) δ (axisPos s a ![0, 0, ι] 2)
        (fun y => exp (axisAngle a δ ![0, 0, ι] 0 2 y * I) * w) ∧
      ∀ Le : FramedLink (𝓡 3) U,
        (Le : Set U) = O ∪ c '' ((triPic w δ (axisPos s a ![0, 0, ι])
            (axisAngle a δ ![0, 0, ι] 0) \ tubeAxis s δ) ∪ capAxis s w δ) →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have he : ∀ k, (![0, 0, ι] : Fin 3 → ℝ) k = 0 ∨ (![0, 0, ι] : Fin 3 → ℝ) k = 1 := by
    intro k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hι
  have he' : ∀ k, (![1, 1, ι] : Fin 3 → ℝ) k = 0 ∨ (![1, 1, ι] : Fin 3 → ℝ) k = 1 := by
    intro k
    fin_cases k
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact hι
  have hD := isTripleData_axis hs ha haδ he rfl 0
  have hD' := isTripleData_axis hs ha haδ he' rfl 0
  have hl : ∀ y ∈ Icc (0 - δ) (0 + δ),
      7 * s / 2 + w < ‖axisPos s a ![0, 0, ι] 2 y - 0‖ := fun y _ => by
    rw [sub_zero, axisPos, norm_mul, norm_exp_mul_I, one_mul, pos_two, norm_innPos hs.le]
    linarith
  obtain ⟨n', b', hpic, hwin, -, hrel⟩ := hS.exists_twist R A hA₁ hA₂ hD hD' hL hLT (i := 1)
    (j := 0) (l := 2) (by decide) (y₀ := 0) (z₀ := 0) (ε := 1) norm_one (h := 3 * s) (a' := a)
    (μ := 2 * w) (δ' := δ) (ρ := 7 * s / 2) (by linarith) (by linarith) ha haδ (by linarith)
    le_rfl (by linarith) (by linarith)
    (by rw [zero_sub, zero_add]) (by rw [norm_zero]; linarith)
    (fun y _ => by simp [axisPos, axisAngle, farPos])
    (fun y _ => by simp [axisPos, axisAngle, outPos])
    hl
    (fun y _ => by simp [axisPos, axisAngle, farPos])
    (fun y _ => by simp [axisPos, axisAngle, outPos])
    (fun y _ => by simp [axisPos, axisAngle])
    (fun k y hy => by
      rw [zero_sub, zero_add] at hy
      exact ⟨(hD.ends k y hy).1.trans (hD'.ends k y hy).1.symm,
        (hD.ends k y hy).2.trans (hD'.ends k y hy).2.symm⟩)
  rw [zero_sub, zero_add] at hpic hrel
  exact ⟨n', b', hpic, hwin 2 (-δ) δ le_rfl (by linarith) le_rfl fun y hy =>
    Or.inr (hl y (by rw [zero_sub, zero_add]; exact hy)), hrel⟩

end IsTripleSetting

/-- A point of the plane of the pair `out`, `far` is at least `4 s` away from `inn`. -/
theorem le_norm_sub_innPos (hs : 0 ≤ s) {z : ℂ} (hz : z.im = 0) : 4 * s ≤ ‖z - innPos s‖ := by
  have h1 := Complex.abs_im_le_norm (z - innPos s)
  rw [Complex.sub_im, hz, innPos] at h1
  simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at h1
  rw [show (0 : ℝ) - ((4 * s - 0 * 0) * 1 + (4 * 0 + 0 * s) * 0) = -(4 * s) by ring, abs_neg,
    abs_of_nonneg (by linarith)] at h1
  rw [innPos]
  exact h1

/-- The family which makes the turn of `inn` round the axis over the heights `[-a₁, a₁]`
instead of `[-a, a]`: it is smooth, fixed outside the heights `[-δ, δ]`, on the circle of
radius `4 s`, and away from every set in the plane of `out`, `far` within `3 s + w` of the
axis. -/
theorem retime_inn (hs : 0 < s) (hws : 8 * w ≤ s) (ha : 0 < a) (haδ : a < δ)
    {a₁ : ℝ} (ha₁ : 0 < a₁) (ha₁δ : a₁ < δ) {E : Set (EuclideanSpace ℝ (Fin 3))}
    (hE : ∀ p ∈ E, ∃ r : ℝ, |r| ≤ 3 * s + w ∧ cx p = r) :
    (ContDiff ℝ ∞ fun p : ℝ × ℝ => innOrbit s a a₁ p.1 p.2) ∧
      (ContDiff ℝ ∞ fun p : ℝ × ℝ => orbitAngle a a₁ p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ Icc (-δ) δ →
        innOrbit s a a₁ u y = innPos s ∧ exp (orbitAngle a a₁ u y * I) = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, ‖innOrbit s a a₁ u y‖ ≤ 4 * s) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ E, w < ‖cx p - innOrbit s a a₁ u (p 0)‖ := by
  have hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ => orbitAngle a a₁ p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul
      ((Surface.contDiff_twistAngle a).comp contDiff_snd)).add
      (contDiff_fst.mul ((Surface.contDiff_twistAngle a₁).comp contDiff_snd))
  have hexp : ∀ u y, y ∉ Icc (-δ) δ → exp (orbitAngle a a₁ u y * I) = 1 := by
    intro u y hy
    rcases lt_or_ge y (-δ) with h | h
    · rw [orbitAngle, Surface.twistAngle_of_le ha (by linarith),
        Surface.twistAngle_of_le ha₁ (by linarith)]
      simp
    · have h' : δ < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      rw [orbitAngle, Surface.twistAngle_of_ge ha (by linarith),
        Surface.twistAngle_of_ge ha₁ (by linarith),
        show (1 - u) * (2 * Real.pi) + u * (2 * Real.pi) = 2 * Real.pi by ring]
      push_cast
      exact Complex.exp_two_pi_mul_I
  have hnorm : ∀ u y, ‖innOrbit s a a₁ u y‖ = 4 * s := fun u y => by
    rw [innOrbit, norm_mul, norm_exp_mul_I, one_mul, norm_innPos hs.le]
  refine ⟨(Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hΘ).mul
    contDiff_const)).mul contDiff_const, hΘ, fun u _ y hy => ?_, fun u _ y => (hnorm u y).le,
    fun u _ p hp => ?_⟩
  · rw [innOrbit, hexp u y hy, one_mul]
    exact ⟨rfl, rfl⟩
  · obtain ⟨r, hr, hpr⟩ := hE p hp
    have h1 := norm_sub_norm_le (innOrbit s a a₁ u (p 0)) (cx p)
    rw [hnorm, hpr, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h1
    rw [hpr]
    linarith

/-- The family which moves `inn` along the chords from the circle round the axis to its static
position: it is smooth, fixed outside the heights `[-δ, δ]`, in the disc of radius `4 s`, and
away from every set in the plane of `out`, `far` over heights outside `[-a, a]`. -/
theorem contract_inn (hs : 0 < s) (hws : 8 * w ≤ s) (ha : 0 < a) (haδ : a < δ)
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : ∀ p ∈ E, a < |p 0| ∧ (cx p).im = 0) :
    (ContDiff ℝ ∞ fun p : ℝ × ℝ => innMove s a p.1 p.2) ∧
      (ContDiff ℝ ∞ fun p : ℝ × ℝ => innAngle a δ p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ Icc (-δ) δ →
        innMove s a u y = innPos s ∧ exp (innAngle a δ u y * I) = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, ‖innMove s a u y‖ ≤ 4 * s) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ E, w < ‖cx p - innMove s a u (p 0)‖ := by
  have hmove : ∀ u y, y ∉ Ioo (-a) a → innMove s a u y = innPos s := by
    intro u y hy
    rw [innMove, exp_twistAngle_of_notMem ha hy]
    ring
  refine ⟨?_, ?_, fun u _ y hy => ⟨?_, ?_⟩, fun u hu y => ?_, fun u _ p hp => ?_⟩
  · unfold innMove
    exact contDiff_const.mul (((contDiff_const.sub
      (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
      ((contDiff_exp_mul_I (Surface.contDiff_twistAngle a)).comp contDiff_snd)).add
      (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  · unfold innAngle
    exact ((contDiff_const.sub contDiff_fst).mul
      ((Surface.contDiff_twistAngle a).comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_angBot a δ).comp contDiff_snd))
  · exact hmove u y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  · rcases lt_or_ge y (-δ) with h | h
    · rw [innAngle, Surface.twistAngle_of_le ha (by linarith), angBot_of_le haδ (by linarith)]
      simp
    · have h' : δ < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      rw [innAngle, Surface.twistAngle_of_ge ha (by linarith), angBot_of_ge haδ (by linarith),
        show (1 - u) * (2 * Real.pi) + u * (2 * Real.pi) = 2 * Real.pi by ring]
      push_cast
      exact Complex.exp_two_pi_mul_I
  · have h1 : ‖(1 - (u : ℂ)) * exp (Surface.twistAngle a y * I) + u‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_exp_mul_I, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
      linarith
    rw [innMove, norm_mul, norm_innPos hs.le]
    exact mul_le_of_le_one_right (by linarith) h1
  · rw [hmove u (p 0) fun h => by
      have h3 := (hE p hp).1
      rw [lt_abs] at h3
      rcases h3 with h3 | h3 <;> linarith [h.1, h.2]]
    have := le_norm_sub_innPos hs.le (hE p hp).2
    linarith

/-- A strip move of the single strip `inn`. -/
theorem isStripMove_inn (hs : 0 < s) (hw : 0 < w) (hws : 8 * w ≤ s) {Q : ℝ → ℂ} {Φ : ℝ → ℝ}
    (hends : ∀ y, y ∉ Icc (-δ) δ → Q y = innPos s ∧ exp (Φ y * I) = 1)
    (hnorm : ∀ y, ‖Q y‖ ≤ 4 * s) :
    IsStripMove (Icc (-δ) δ) (16 * s) (s / 6) (s / 3) (fun (_ : Fin 1) (_ : ℝ) => innPos s)
      (fun _ _ => (w : ℂ)) (fun _ => Q) fun _ => Φ := by
  refine ⟨by positivity, by linarith, fun i y _ => ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i y _ => ?_,
    fun i y hy => hends y hy, fun i y _ => ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    linarith
  · rw [norm_innPos hs.le]
    linarith
  · linarith [hnorm y]

namespace IsTripleSetting

/-- **The isotopy of a family of positions of the strip `inn` beside a flat set.**  Let bands
show a picture which consists of the static strip `inn` and of a set `E` in the plane of the
pair `out`, `far`.  The framed links of the two ends of a smooth family of positions and band
angles of `inn`, which stays in the disc of radius `4 s` and away from `E`, have the same class
in the skein module. -/
theorem mk_eq_of_inn_family (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : ∀ p ∈ E, (cx p).im = 0) {n₅ : ℕ}
    {b₅ : Fin n₅ → ℝ × ℝ → U}
    (hpic : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b₅
      (E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)))
    {Q : ℝ → ℝ → ℂ} {Φ : ℝ → ℝ → ℝ} (hQ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Q p.1 p.2)
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 p.2)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, y ∉ Icc (-δ) δ →
      Q u y = innPos s ∧ exp (Φ u y * I) = 1)
    (hnorm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, ‖Q u y‖ ≤ 4 * s)
    (hfar : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ E, w < ‖cx p - Q u (p 0)‖)
    {L₀ L₁ : FramedLink (𝓡 3) U}
    (hL₀ : (L₀ : Set U) = O ∪ c '' (E ∪ StripTube.strip (Q 0)
      (fun y => exp (Φ 0 y * I) * w) ∩ slab (Icc (-δ) δ)))
    (hL₁ : (L₁ : Set U) = O ∪ c '' (E ∪ StripTube.strip (Q 1)
      (fun y => exp (Φ 1 y * I) * w) ∩ slab (Icc (-δ) δ))) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₀ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₁ := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hsub := hpic.subset
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, IsStripMove (Icc (-δ) δ) (16 * s) (s / 6) (s / 3)
      (fun (_ : Fin 1) (_ : ℝ) => innPos s) (fun _ _ => (w : ℂ)) (fun _ => Q u)
      fun _ => Φ u :=
    fun u hu => isStripMove_inn hs hw hS.w_le (hends u hu) (hnorm u hu)
  have hP : (E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)) ∩
      cyl (Icc (-δ) δ) (16 * s) =
      E ∪ (⋃ i : Fin 1, StripTube.strip ((fun (_ : Fin 1) (_ : ℝ) => innPos s) i)
        ((fun (_ : Fin 1) (_ : ℝ) => (w : ℂ)) i)) ∩ slab (Icc (-δ) δ) := by
    rw [inter_eq_left.2 hsub, iUnion_const]
  have hY : ∀ p ∈ E, ∀ i : Fin 1,
      s / 3 < ‖cx p - (fun (_ : Fin 1) (_ : ℝ) => innPos s) i (p 0)‖ := fun p hp i => by
    have h1 := le_norm_sub_innPos hs.le (hE p hp)
    show s / 3 < ‖cx p - innPos s‖
    linarith
  have hYq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ E, ∀ i : Fin 1,
      p ∉ IsStripMove.moved (fun _ _ => (w : ℂ)) (fun _ => Q u) (fun _ => Φ u) i := by
    rintro u hu p hp i ⟨t, ht, htp⟩
    have h2 := hfar u hu p hp
    beta_reduce at htp
    rw [htp, add_sub_cancel_left] at h2
    have h3 := norm_ofReal_mul_exp_mul_le hw.le (abs_le.1 ht) (Φ u (p 0))
    linarith
  have hset : ∀ u : ℝ,
      ((E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)) \
          cyl (Icc (-δ) δ) (16 * s)) ∪
        (E ∪ (⋃ i : Fin 1, IsStripMove.moved (fun _ _ => (w : ℂ)) (fun _ => Q u)
          (fun _ => Φ u) i) ∩ slab (Icc (-δ) δ)) =
      E ∪ StripTube.strip (Q u) (fun y => exp (Φ u y * I) * w) ∩ slab (Icc (-δ) δ) := by
    intro u
    rw [Set.sdiff_eq_empty.2 hsub, empty_union]
    simp only [IsStripMove.moved]
    rw [iUnion_const]
  exact SkeinModule.mk_eq_of_isotopic _ R A (IsPicture.bandIsotopic_move hpic hS.chart hS.subset
    hS.disjoint subset_rfl (fun _ => contDiff_const) (fun _ => hQ) (fun _ => hΦ) hm hP hY hYq
    (by rw [hL₀, hset 0]) (by rw [hL₁, hset 1])).isotopic

/-- **The framed link of a position of the strip `inn` beside a flat set.**  Let bands show a
picture which consists of the static strip `inn` and of a set `E` in the plane of the pair
`out`, `far`.  For a position and a band angle of `inn`, in the disc of radius `4 s` and away
from `E`, there is a framed link showing `E` and the strip `inn` in this position. -/
theorem exists_framedLink_inn (hS : IsTripleSetting c c' Z O b s w δ)
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : ∀ p ∈ E, (cx p).im = 0) {n₅ : ℕ}
    {b₅ : Fin n₅ → ℝ × ℝ → U}
    (hpic : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b₅
      (E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)))
    {Q : ℝ → ℂ} {Φ : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (hΦ : ContDiff ℝ ∞ Φ)
    (hends : ∀ y, y ∉ Icc (-δ) δ → Q y = innPos s ∧ exp (Φ y * I) = 1)
    (hnorm : ∀ y, ‖Q y‖ ≤ 4 * s) (hfar : ∀ p ∈ E, w < ‖cx p - Q (p 0)‖) :
    (E ∪ StripTube.strip Q (fun y => exp (Φ y * I) * w) ∩ slab (Icc (-δ) δ) ⊆
        cyl (Icc (-δ) δ) (16 * s)) ∧
      ∃ L : FramedLink (𝓡 3) U, (L : Set U) =
        O ∪ c '' (E ∪ StripTube.strip Q (fun y => exp (Φ y * I) * w) ∩ slab (Icc (-δ) δ)) := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hsub := hpic.subset
  have hP : (E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)) ∩
      cyl (Icc (-δ) δ) (16 * s) =
      E ∪ (⋃ i : Fin 1, StripTube.strip ((fun (_ : Fin 1) (_ : ℝ) => innPos s) i)
        ((fun (_ : Fin 1) (_ : ℝ) => (w : ℂ)) i)) ∩ slab (Icc (-δ) δ) := by
    rw [inter_eq_left.2 hsub, iUnion_const]
  have hY : ∀ p ∈ E, ∀ i : Fin 1,
      s / 3 < ‖cx p - (fun (_ : Fin 1) (_ : ℝ) => innPos s) i (p 0)‖ := fun p hp i => by
    have h1 := le_norm_sub_innPos hs.le (hE p hp)
    show s / 3 < ‖cx p - innPos s‖
    linarith
  have hYq : ∀ p ∈ E, ∀ i : Fin 1,
      p ∉ IsStripMove.moved (fun _ _ => (w : ℂ)) (fun _ => Q) (fun _ => Φ) i := by
    rintro p hp i ⟨t, ht, htp⟩
    have h2 := hfar p hp
    beta_reduce at htp
    rw [htp, add_sub_cancel_left] at h2
    have h3 := norm_ofReal_mul_exp_mul_le hw.le (abs_le.1 ht) (Φ (p 0))
    linarith
  have hpic1 := hpic.move hS.chart hS.subset hS.disjoint
    (isStripMove_inn hs hw hS.w_le hends hnorm) subset_rfl (fun _ => contDiff_const)
    (fun _ => hQ) (fun _ => hΦ) hP hY hYq
  have hset : ((E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩
          slab (Icc (-δ) δ)) \ cyl (Icc (-δ) δ) (16 * s)) ∪
        (E ∪ (⋃ i : Fin 1, IsStripMove.moved (fun _ _ => (w : ℂ)) (fun _ => Q)
          (fun _ => Φ) i) ∩ slab (Icc (-δ) δ)) =
      E ∪ StripTube.strip Q (fun y => exp (Φ y * I) * w) ∩ slab (Icc (-δ) δ) := by
    rw [Set.sdiff_eq_empty.2 hsub, empty_union]
    simp only [IsStripMove.moved]
    rw [iUnion_const]
  rw [hset] at hpic1
  exact ⟨hpic1.subset, hpic1.exists_framedLink⟩

/-- **The strip `inn` beside turn-backs of the pair `out`, `far`.**  Let bands show a picture
which consists of the static strip `inn`, a window of the bands, and of a set `E` in the plane
of the pair `out`, `far`, within `3 s + w` of the axis and over heights outside `[-a₁, a₁]`.
Then the framed link in which `inn` goes once round the axis has `-A³` times the class of the
framed link of the picture. -/
theorem mk_cap_turn (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R] (A : Rˣ)
    (ha : 0 < a) (haδ : a < δ) {a₁ : ℝ} (ha₁ : 0 < a₁) (ha₁δ : a₁ < δ)
    {E : Set (EuclideanSpace ℝ (Fin 3))}
    (hE : ∀ p ∈ E, a₁ < |p 0| ∧ ∃ r : ℝ, |r| ≤ 3 * s + w ∧ cx p = r) {n₅ : ℕ}
    {b₅ : Fin n₅ → ℝ × ℝ → U}
    (hpic : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b₅
      (E ∪ StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ)))
    (hwin : HasWindow c b₅ (-δ) δ (fun _ => innPos s) fun _ => (w : ℂ))
    {L₂ L₅ : FramedLink (𝓡 3) U}
    (hL₂ : (L₂ : Set U) = O ∪ c '' (E ∪ StripTube.strip (axisPos s a ![0, 0, 1] 2)
      (fun y => exp (axisAngle a δ ![0, 0, 1] 0 2 y * I) * w) ∩ slab (Icc (-δ) δ)))
    (hL₅ : (L₅ : Set U) = O ∪ c '' (E ∪ StripTube.strip (fun _ => innPos s)
      (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ))) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₂ =
      (((-(A ^ 3)) ^ (1 : ℤ) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₅ := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hws := hS.w_le
  have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hJ : Icc (-δ) (-a₁) ⊆ Icc (-δ) δ := Icc_subset_Icc le_rfl (by linarith)
  have hEim : ∀ p ∈ E, (cx p).im = 0 := fun p hp => by
    obtain ⟨-, r, -, hpr⟩ := hE p hp
    rw [hpr, Complex.ofReal_im]
  -- the first family: the turn of `inn` round the axis is made over the heights `[-a₁, a₁]`
  obtain ⟨hQ₁, hΦ₁, hends₁, hnorm₁, hfar₁⟩ := retime_inn hs hws ha haδ ha₁ ha₁δ (E := E)
    fun p hp => (hE p hp).2
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : innOrbit s a a₁ 0 = axisPos s a ![0, 0, 1] 2 := by
    funext y
    simp [innOrbit, orbitAngle, axisPos]
  have h0' : (fun y => exp (orbitAngle a a₁ 0 y * I) * (w : ℂ)) =
      fun y => exp (axisAngle a δ ![0, 0, 1] 0 2 y * I) * w := by
    funext y
    simp [orbitAngle, axisAngle]
  have h1 : innOrbit s a a₁ 1 = innMove s a₁ 0 := by
    funext y
    simp [innOrbit, orbitAngle, innMove, mul_comm]
  have h1' : (fun y => exp (orbitAngle a a₁ 1 y * I) * (w : ℂ)) =
      fun y => exp (innAngle a₁ δ 0 y * I) * w := by
    funext y
    simp [orbitAngle, innAngle]
  obtain ⟨-, L₃, hL₃⟩ := hS.exists_framedLink_inn hEim hpic (Q := innOrbit s a a₁ 1)
    (Φ := orbitAngle a a₁ 1) (contDiff_of_prod hQ₁ 1) (contDiff_of_prod hΦ₁ 1) (hends₁ 1 h11)
    (hnorm₁ 1 h11) (hfar₁ 1 h11)
  have hiso₁ := hS.mk_eq_of_inn_family R A hEim hpic hQ₁ hΦ₁ hends₁ hnorm₁ hfar₁
    (L₀ := L₂) (L₁ := L₃) (by rw [hL₂, ← h0, ← h0']) hL₃
  -- the second family: `inn` goes to its static position along the chords
  obtain ⟨hQ₂, hΦ₂, hends₂, hnorm₂, hfar₂⟩ := contract_inn hs hws ha₁ ha₁δ (E := E)
    fun p hp => ⟨(hE p hp).1, hEim p hp⟩
  obtain ⟨hP'C, L₁, hL₁⟩ := hS.exists_framedLink_inn hEim hpic (Q := innMove s a₁ 1)
    (Φ := innAngle a₁ δ 1) (contDiff_of_prod hQ₂ 1) (contDiff_of_prod hΦ₂ 1) (hends₂ 1 h11)
    (hnorm₂ 1 h11) (hfar₂ 1 h11)
  have hiso₂ := hS.mk_eq_of_inn_family R A hEim hpic hQ₂ hΦ₂ hends₂ hnorm₂ hfar₂
    (L₀ := L₃) (L₁ := L₁) (by rw [hL₃, h1, h1']) hL₁
  -- the full turn of the band of the static strip `inn`
  have e1 : ∀ y, innMove s a₁ 1 y = innPos s := fun y => by simp [innMove]
  have e2 : ∀ y, innAngle a₁ δ 1 y = angBot a₁ δ y := fun y => by simp [innAngle]
  have hT : sqTube (-δ) (-a₁) (innPos s) w ⊆ cyl (Icc (-δ) δ) (16 * s) := by
    intro p hp
    obtain ⟨hpJ, hpz⟩ := sqTube_subset _ _ _ _ hp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at hpz
    refine ⟨hJ hpJ, ?_⟩
    have h1 : ‖cx p‖ ≤ ‖cx p - innPos s‖ + ‖innPos s‖ := by
      have := norm_add_le (cx p - innPos s) (innPos s)
      rwa [sub_add_cancel] at this
    rw [norm_innPos hs.le] at h1
    linarith
  have hTs : sqTube (-δ) (-a₁) (innPos s) w ⊆ slab (Icc (-δ) (-a₁)) := fun p hp => hp.1
  have hET : Disjoint E (sqTube (-δ) (-a₁) (innPos s) w) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨-, ζ, -, hζ, hpζ⟩
    have h1 := congrArg Complex.im hpζ
    rw [hEim p hp] at h1
    simp [innPos] at h1
    have h2 := abs_le.1 hζ
    nlinarith
  have hin₀ : StripTube.strip (fun _ => innPos s) (fun _ => (w : ℂ)) ∩ slab (Icc (-δ) (-a₁)) ⊆
      sqTube (-δ) (-a₁) (innPos s) w :=
    strip_inter_slab_subset_sqTube hw0 (fun _ _ => rfl) fun _ _ => le_rfl
  have hin₁ : StripTube.strip (innMove s a₁ 1) (fun y => exp (innAngle a₁ δ 1 y * I) * w) ∩
      slab (Icc (-δ) (-a₁)) ⊆ sqTube (-δ) (-a₁) (innPos s) w :=
    strip_inter_slab_subset_sqTube hw0 (fun y _ => e1 y) fun y _ => by
      rw [norm_mul, norm_exp_mul_I, one_mul]
  rw [hiso₁, hiso₂]
  exact mk_eq_zpow_smul_of_picture_turn _ R A hS.chart (fun p hp => hS.preservesAt hp)
    hS.subset hS.disjoint hpic hL₅ hL₁ hP'C (by linarith) hw0 hT
    (hwin.mono le_rfl (by linarith) (by linarith))
    (union_strip_inter_eq hJ hTs hET (fun y _ => ⟨rfl, rfl⟩) hin₀) (contDiff_angBot a₁ δ)
    (k := 1) (fun y hy => angBot_of_le ha₁δ (by linarith))
    (fun y hy => by rw [angBot_of_ge ha₁δ (by linarith)]; simp)
    (union_strip_inter_eq hJ hTs hET (fun y _ => ⟨e1 y, by rw [e2]⟩) hin₁)
    (union_strip_sdiff_congr hin₀ hin₁ fun y hy =>
      ⟨(e1 y).symm, by rw [e2, exp_angBot_of_notMem ha₁δ hy, one_mul]⟩)

end IsTripleSetting

/-! ### The pairs turned about their midpoints -/

/-- The unit vector of the side from `inn` to `far` has norm `1`. -/
theorem norm_exp_neg_tilt : ‖exp (-(tilt : ℂ) * I)‖ = 1 := by
  rw [show -(tilt : ℂ) * I = ((-tilt : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_mul_I _

/-- The strip `inn` lies at the distance `5 s / 2` from the midpoint of `out` and `inn`, in the
direction of the side from `out` to `inn`. -/
theorem midA_add (s : ℝ) : midA s + exp (tilt * I) * ((5 * s / 2 : ℝ) : ℂ) = innPos s := by
  rw [exp_tilt, midA, innPos]
  push_cast
  ring

/-- The strip `out` lies at the distance `5 s / 2` from the midpoint of `out` and `inn`, against the
direction of the side from `out` to `inn`. -/
theorem midA_sub (s : ℝ) : midA s - exp (tilt * I) * ((5 * s / 2 : ℝ) : ℂ) = outPos s := by
  rw [exp_tilt, midA, outPos]
  push_cast
  ring

/-- The strip `far` lies at the distance `5 s / 2` from the midpoint of `far` and `inn`, in the
direction of the side from `inn` to `far`. -/
theorem midB_add (s : ℝ) :
    midB s + exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ) = farPos s := by
  rw [exp_neg_tilt, midB, farPos]
  push_cast
  ring

/-- The strip `inn` lies at the distance `5 s / 2` from the midpoint of `far` and `inn`, against the
direction of the side from `inn` to `far`. -/
theorem midB_sub (s : ℝ) :
    midB s - exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ) = innPos s := by
  rw [exp_neg_tilt, midB, innPos]
  push_cast
  ring

/-- The position of `inn` turned by `θ` about the midpoint of `out` and `inn`, in terms of the
direction of the side from `out` to `inn`. -/
theorem turn_midA_innPos (s θ : ℝ) : turn (midA s) θ (innPos s) =
    midA s + exp (tilt * I) * (exp (θ * I) * ((5 * s / 2 : ℝ) : ℂ)) := by
  rw [turn, ← midA_add s]
  ring

/-- The position of `out` turned by `θ` about the midpoint of `out` and `inn`, in terms of the
direction of the side from `out` to `inn`. -/
theorem turn_midA_outPos (s θ : ℝ) : turn (midA s) θ (outPos s) =
    midA s - exp (tilt * I) * (exp (θ * I) * ((5 * s / 2 : ℝ) : ℂ)) := by
  rw [turn, ← midA_sub s]
  ring

/-- The position of `far` turned by `θ` about the midpoint of `far` and `inn`, in terms of the
direction of the side from `inn` to `far`. -/
theorem turn_midB_farPos (s θ : ℝ) : turn (midB s) θ (farPos s) =
    midB s + exp (-(tilt : ℂ) * I) * (exp (θ * I) * ((5 * s / 2 : ℝ) : ℂ)) := by
  rw [turn, ← midB_add s]
  ring

/-- The position of `inn` turned by `θ` about the midpoint of `far` and `inn`, in terms of the
direction of the side from `inn` to `far`. -/
theorem turn_midB_innPos (s θ : ℝ) : turn (midB s) θ (innPos s) =
    midB s - exp (-(tilt : ℂ) * I) * (exp (θ * I) * ((5 * s / 2 : ℝ) : ℂ)) := by
  rw [turn, ← midB_sub s]
  ring

/-- The turn about a centre depends on the angle only through its exponential. -/
theorem turn_congr {θ θ' : ℝ} (h : exp (θ * I) = exp (θ' * I)) (c p : ℂ) :
    turn c θ p = turn c θ' p := by
  rw [turn, turn, h]

/-- The centre lines of the two turned pairs at a height depend on the two angles at that height
only through their unit complex numbers. -/
theorem pairPos_congr {θA θA' θB θB' : ℝ → ℝ} {y : ℝ} (hA : exp (θA y * I) = exp (θA' y * I))
    (hB : exp (θB y * I) = exp (θB' y * I)) (k : Fin 3) :
    pairPos s θA θB k y = pairPos s θA' θB' k y := by
  fin_cases k
  · exact turn_congr hA _ _
  · exact turn_congr hB _ _
  · show turn (midA s) (θA y) (innPos s) + turn (midB s) (θB y) (innPos s) - innPos s =
      turn (midA s) (θA' y) (innPos s) + turn (midB s) (θB' y) (innPos s) - innPos s
    rw [turn_congr hA, turn_congr hB]

/-- The unit complex number of the band angle of `out`: the tilt over the zone `A` times the turn of
the pair `out`, `inn`. -/
theorem exp_pairAngle_zero (a εA εB : ℝ) (θA θB : ℝ → ℝ) (y : ℝ) :
    exp (pairAngle a εA εB θA θB 0 y * I) =
      exp ((εA * (tilt * bumpA a y) : ℝ) * I) * exp (θA y * I) :=
  exp_add_mul_I _ _

/-- The unit complex number of the band angle of `far`: the tilt over the zone `B` times the turn of
the pair `far`, `inn`. -/
theorem exp_pairAngle_one (a εA εB : ℝ) (θA θB : ℝ → ℝ) (y : ℝ) :
    exp (pairAngle a εA εB θA θB 1 y * I) =
      exp ((-(εB * (tilt * bumpB a y)) : ℝ) * I) * exp (θB y * I) :=
  exp_add_mul_I _ _

/-- The unit complex number of the band angle of `inn`: the product of those of `out` and of `far`.
-/
theorem exp_pairAngle_two (a εA εB : ℝ) (θA θB : ℝ → ℝ) (y : ℝ) :
    exp (pairAngle a εA εB θA θB 2 y * I) =
      exp ((εA * (tilt * bumpA a y) : ℝ) * I) * exp (θA y * I) *
        (exp ((-(εB * (tilt * bumpB a y)) : ℝ) * I) * exp (θB y * I)) := by
  rw [← exp_add_mul_I, ← exp_add_mul_I, ← exp_add_mul_I]
  rfl

/-- The unit complex numbers of the band angles of the two turned pairs at a height depend on the
two turning angles at that height only through their unit complex numbers. -/
theorem exp_pairAngle_congr (a εA εB : ℝ) {θA θA' θB θB' : ℝ → ℝ} {y : ℝ}
    (hA : exp (θA y * I) = exp (θA' y * I)) (hB : exp (θB y * I) = exp (θB' y * I))
    (k : Fin 3) :
    exp (pairAngle a εA εB θA θB k y * I) = exp (pairAngle a εA εB θA' θB' k y * I) := by
  fin_cases k
  · exact (exp_pairAngle_zero a εA εB θA θB y).trans
      (by rw [hA]; exact (exp_pairAngle_zero a εA εB θA' θB' y).symm)
  · exact (exp_pairAngle_one a εA εB θA θB y).trans
      (by rw [hB]; exact (exp_pairAngle_one a εA εB θA' θB' y).symm)
  · exact (exp_pairAngle_two a εA εB θA θB y).trans
      (by rw [hA, hB]; exact (exp_pairAngle_two a εA εB θA' θB' y).symm)

/-- Off the heights `(-5a/8, -3a/8)` the angle of the zone `A` is a multiple of `2 π`. -/
theorem exp_angA_of_notMem {y : ℝ} (ha : 0 < a)
    (hy : y ∉ Ioo (-(5 * a / 8)) (-(3 * a / 8))) : exp (angA a y * I) = 1 := by
  rcases le_or_gt y (-(5 * a / 8)) with h | h
  · rw [angA_of_le ha h]
    simp
  · rw [angA_of_ge ha (not_lt.1 fun h2 => hy ⟨h, h2⟩)]
    push_cast
    exact Complex.exp_two_pi_mul_I

/-- Off the heights `(3a/8, 5a/8)` the angle of the zone `B` is a multiple of `2 π`. -/
theorem exp_angB_of_notMem {y : ℝ} (ha : 0 < a) (hy : y ∉ Ioo (3 * a / 8) (5 * a / 8)) :
    exp (angB a y * I) = 1 := by
  rcases le_or_gt y (3 * a / 8) with h | h
  · rw [angB_of_le ha h]
    simp
  · rw [angB_of_ge ha (not_lt.1 fun h2 => hy ⟨h, h2⟩)]
    push_cast
    exact Complex.exp_two_pi_mul_I

namespace IsTripleSetting

/-- **The twist of the pair `far`, `inn` over the zone `B`.**  The pair `out`, `inn` is turned
over the zone `A` by an angle `θA`.  The picture may differ from the picture of the three
strips in a set `S` away from the tube of the zone `B`, where it is a given set `E`.  The cores
of the bands of the picture with the turn-backs are the cores of the given bands outside the
tube and the centre lines of the turn-backs. -/
theorem exists_zoneB_twist (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) (εA : ℝ) {θA : ℝ → ℝ}
    (hθA : ContDiff ℝ ∞ θA) (hA : ∀ y, y ∉ Ioo (-a) 0 → exp (θA y * I) = 1)
    {S E : Set (EuclideanSpace ℝ (Fin 3))} (hES : E ⊆ S) (hST : Disjoint S (tubeB s a))
    (hEC : E ⊆ cyl (Icc (-δ) δ) (16 * s)) {n₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → U}
    (hpic : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b₁
      ((triPic w δ (pairPos s θA 0) (pairAngle a εA 1 θA 0) \ S) ∪ E))
    (hw₁ : HasWindow c b₁ (a / 8) (7 * a / 8) (pairPos s θA 0 1)
      fun y => exp (pairAngle a εA 1 θA 0 1 y * I) * w)
    (hw₂ : HasWindow c b₁ (a / 8) (7 * a / 8) (pairPos s θA 0 2)
      fun y => exp (pairAngle a εA 1 θA 0 2 y * I) * w)
    {L LT : FramedLink (𝓡 3) U}
    (hL : (L : Set U) =
      O ∪ c '' ((triPic w δ (pairPos s θA 0) (pairAngle a εA 1 θA 0) \ S) ∪ E))
    (hLT : (LT : Set U) = O ∪ c '' ((triPic w δ (pairPos s θA (angB a))
      (pairAngle a εA 1 θA (angB a)) \ S) ∪ E)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b'
        ((((triPic w δ (pairPos s θA 0) (pairAngle a εA 1 θA 0) \ S) ∪ E) \ tubeB s a) ∪
          capB s w a) ∧
      (∀ x : U, (∃ i t, b' i (t, 0) = x) ↔
        ((∃ i t, b₁ i (t, 0) = x) ∧ x ∉ c '' tubeB s a) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8))) ∧
      ∀ Le : FramedLink (𝓡 3) U,
        (Le : Set U) = O ∪ c '' ((((triPic w δ (pairPos s θA 0) (pairAngle a εA 1 θA 0) \ S) ∪
          E) \ tubeB s a) ∪ capB s w a) →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have e1 : a / 2 - 3 * a / 8 = a / 8 := by ring
  have e2 : a / 2 + 3 * a / 8 = 7 * a / 8 := by ring
  have hBa : ∀ y, y ∉ Ioo 0 a → exp (angB a y * I) = 1 := fun y hy =>
    exp_angB_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have hD' := isTripleData_pair hs ha haδ εA 1 hθA (contDiff_angB a) hA hBa
  have hmem : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), a / 8 ≤ y ∧ y ≤ 7 * a / 8 :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hθ1 : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), exp (θA y * I) = 1 :=
    fun y hy => hA y fun h => by linarith [h.2, (hmem y hy).1]
  have hbA : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), bumpA a y = 0 := fun y hy =>
    bumpA_of_ge ha (by linarith [(hmem y hy).1])
  have hbB : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), bumpB a y = 1 := fun y hy =>
    bumpB_of_mem ha (hmem y hy).1 (hmem y hy).2
  have hε1 : exp (((-(1 * (tilt * 1)) : ℝ) : ℂ) * I) = exp (-(tilt : ℂ) * I) := by
    congr 1
    push_cast
    ring
  have hi : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      pairPos s θA 0 1 y = midB s + exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ) ∧
        exp (pairAngle a εA 1 θA 0 1 y * I) = exp (-(tilt : ℂ) * I) := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [midB_add]
      show turn (midB s) ((0 : ℝ → ℝ) y) (farPos s) = farPos s
      simp
    · rw [exp_pairAngle_one, hbB y hy, hε1]
      simp
  have hj : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      pairPos s θA 0 2 y = midB s - exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ) ∧
        exp (pairAngle a εA 1 θA 0 2 y * I) = exp (-(tilt : ℂ) * I) := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [midB_sub]
      show turn (midA s) (θA y) (innPos s) + turn (midB s) ((0 : ℝ → ℝ) y) (innPos s) -
        innPos s = innPos s
      rw [turn_of_exp_eq_one (hθ1 y hy)]
      simp
    · rw [exp_pairAngle_two, hbA y hy, hbB y hy, hθ1 y hy, hε1]
      simp
  have hl : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      7 * s / 2 + w < ‖pairPos s θA 0 0 y - midB s‖ := fun y hy => by
    show 7 * s / 2 + w < ‖turn (midA s) (θA y) (outPos s) - midB s‖
    rw [turn_of_exp_eq_one (hθ1 y hy)]
    linarith [le_norm_outPos_sub_midB s, hS.w_le]
  have hi' : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      pairPos s θA (angB a) 1 y = midB s + exp (-(tilt : ℂ) * I) *
          (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * ((5 * s / 2 : ℝ) : ℂ)) ∧
        exp (pairAngle a εA 1 θA (angB a) 1 y * I) =
          exp (-(tilt : ℂ) * I) * exp (Surface.twistAngle (a / 8) (y - a / 2) * I) :=
    fun y hy => by
      refine ⟨turn_midB_farPos s _, ?_⟩
      rw [exp_pairAngle_one, hbB y hy, hε1]
      rfl
  have hj' : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      pairPos s θA (angB a) 2 y = midB s - exp (-(tilt : ℂ) * I) *
          (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * ((5 * s / 2 : ℝ) : ℂ)) ∧
        exp (pairAngle a εA 1 θA (angB a) 2 y * I) =
          exp (-(tilt : ℂ) * I) * exp (Surface.twistAngle (a / 8) (y - a / 2) * I) :=
    fun y hy => by
      refine ⟨?_, ?_⟩
      · show turn (midA s) (θA y) (innPos s) + turn (midB s) (angB a y) (innPos s) -
          innPos s = _
        rw [turn_of_exp_eq_one (hθ1 y hy), turn_midB_innPos, angB]
        ring
      · rw [exp_pairAngle_two, hbA y hy, hbB y hy, hθ1 y hy, hε1, angB]
        simp
  have hout : ∀ k y, y ∉ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8) →
      pairPos s θA 0 k y = pairPos s θA (angB a) k y ∧
        exp (pairAngle a εA 1 θA 0 k y * I) = exp (pairAngle a εA 1 θA (angB a) k y * I) :=
    fun k y hy => by
      have h1 : exp ((0 : ℝ → ℝ) y * I) = exp (angB a y * I) := by
        rw [exp_angB_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩]
        simp
      exact ⟨pairPos_congr rfl h1 k, exp_pairAngle_congr a εA 1 rfl h1 k⟩
  obtain ⟨n', b', hpic', -, hcores, hrel⟩ := hS.exists_twist_of_picture R A hA₁ hA₂ hD' (i := 1)
    (j := 2) (l := 0) (by decide) (y₀ := a / 2) (z₀ := midB s) (ε := exp (-(tilt : ℂ) * I))
    norm_exp_neg_tilt (h := 5 * s / 2) (a' := a / 8) (μ := 2 * w) (δ' := 3 * a / 8)
    (ρ := 7 * s / 2) hES (by rw [e1, e2]; exact hST) hEC hpic (by rw [e1, e2]; exact hw₁)
    (by rw [e1, e2]; exact hw₂) hL hLT (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl (by linarith) (by linarith)
    (Icc_subset_Icc (by linarith) (by linarith)) (by rw [norm_midB hs.le]; linarith)
    hi hj hl hi' hj' (fun y hy => ⟨rfl, rfl⟩) hout
  rw [e1, e2] at hpic' hcores hrel
  exact ⟨n', b', hpic', hcores, hrel⟩

/-- **The twist of the pair `out`, `inn` over the zone `A`.**  The pair `far`, `inn` is turned
over the zone `B` by an angle `θB`.  The bands of the picture with the turn-backs have the
strips `far` and `inn` over the zone `B` as windows, and their cores are the cores of the moved
bands of the setting outside the tube and the centre lines of the turn-backs. -/
theorem exists_zoneA_twist (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) (εB : ℝ) {θB : ℝ → ℝ}
    (hθB : ContDiff ℝ ∞ θB) (hB : ∀ y, y ∉ Ioo 0 a → exp (θB y * I) = 1)
    {L LT : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = O ∪ c '' triPic w δ (pairPos s 0 θB) (pairAngle a 1 εB 0 θB))
    (hLT : (LT : Set U) =
      O ∪ c '' triPic w δ (pairPos s (angA a) θB) (pairAngle a 1 εB (angA a) θB)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
      IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b'
        ((triPic w δ (pairPos s 0 θB) (pairAngle a 1 εB 0 θB) \ tubeA s a) ∪ capA s w a) ∧
      HasWindow c b' (a / 8) (7 * a / 8) (pairPos s 0 θB 1)
        (fun y => exp (pairAngle a 1 εB 0 θB 1 y * I) * w) ∧
      HasWindow c b' (a / 8) (7 * a / 8) (pairPos s 0 θB 2)
        (fun y => exp (pairAngle a 1 εB 0 θB 2 y * I) * w) ∧
      (∀ x : U, (∃ i t, b' i (t, 0) = x) ↔
        ((∃ i t, chartMap c c' Z (stripMap (s / 6) (s / 3) (fun k _ => pos s k)
            (pairPos s 0 θB) (pairAngle a 1 εB 0 θB)) (b i (t, 0)) = x) ∧ x ∉ c '' tubeA s a) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8))) ∧
      ∀ Le : FramedLink (𝓡 3) U,
        (Le : Set U) = O ∪ c '' ((triPic w δ (pairPos s 0 θB) (pairAngle a 1 εB 0 θB) \
          tubeA s a) ∪ capA s w a) →
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
          ((A ^ 8 : Rˣ) : R) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have e1 : -(a / 2) - 3 * a / 8 = -(7 * a / 8) := by ring
  have e2 : -(a / 2) + 3 * a / 8 = -(a / 8) := by ring
  have hA0 : ∀ y, y ∉ Ioo (-a) 0 → exp ((0 : ℝ → ℝ) y * I) = 1 := fun y _ => by simp
  have hAa : ∀ y, y ∉ Ioo (-a) 0 → exp (angA a y * I) = 1 := fun y hy =>
    exp_angA_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have hD := isTripleData_pair hs ha haδ 1 εB contDiff_const hθB hA0 hB
  have hD' := isTripleData_pair hs ha haδ 1 εB (contDiff_angA a) hθB hAa hB
  have hmem : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      -(7 * a / 8) ≤ y ∧ y ≤ -(a / 8) :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hθ1 : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8), exp (θB y * I) = 1 :=
    fun y hy => hB y fun h => by linarith [h.1, (hmem y hy).2]
  have hbA : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8), bumpA a y = 1 :=
    fun y hy => bumpA_of_mem ha (hmem y hy).1 (hmem y hy).2
  have hbB : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8), bumpB a y = 0 :=
    fun y hy => bumpB_of_le ha (by linarith [(hmem y hy).2])
  have hε1 : exp (((1 * (tilt * 1) : ℝ) : ℂ) * I) = exp (tilt * I) := by
    congr 1
    push_cast
    ring
  have hi : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      pairPos s 0 θB 2 y = midA s + exp (tilt * I) * ((5 * s / 2 : ℝ) : ℂ) ∧
        exp (pairAngle a 1 εB 0 θB 2 y * I) = exp (tilt * I) := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [midA_add]
      show turn (midA s) ((0 : ℝ → ℝ) y) (innPos s) + turn (midB s) (θB y) (innPos s) -
        innPos s = innPos s
      rw [turn_of_exp_eq_one (hθ1 y hy)]
      simp
    · rw [exp_pairAngle_two, hbA y hy, hbB y hy, hθ1 y hy, hε1]
      simp
  have hj : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      pairPos s 0 θB 0 y = midA s - exp (tilt * I) * ((5 * s / 2 : ℝ) : ℂ) ∧
        exp (pairAngle a 1 εB 0 θB 0 y * I) = exp (tilt * I) := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [midA_sub]
      show turn (midA s) ((0 : ℝ → ℝ) y) (outPos s) = outPos s
      simp
    · rw [exp_pairAngle_zero, hbA y hy, hε1]
      simp
  have hl : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      7 * s / 2 + w < ‖pairPos s 0 θB 1 y - midA s‖ := fun y hy => by
    show 7 * s / 2 + w < ‖turn (midB s) (θB y) (farPos s) - midA s‖
    rw [turn_of_exp_eq_one (hθ1 y hy)]
    linarith [le_norm_farPos_sub_midA s, hS.w_le]
  have hi' : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      pairPos s (angA a) θB 2 y = midA s + exp (tilt * I) *
          (exp (Surface.twistAngle (a / 8) (y - -(a / 2)) * I) * ((5 * s / 2 : ℝ) : ℂ)) ∧
        exp (pairAngle a 1 εB (angA a) θB 2 y * I) =
          exp (tilt * I) * exp (Surface.twistAngle (a / 8) (y - -(a / 2)) * I) :=
    fun y hy => by
      rw [sub_neg_eq_add]
      refine ⟨?_, ?_⟩
      · show turn (midA s) (angA a y) (innPos s) + turn (midB s) (θB y) (innPos s) -
          innPos s = _
        rw [turn_of_exp_eq_one (hθ1 y hy), turn_midA_innPos, angA]
        ring
      · rw [exp_pairAngle_two, hbA y hy, hbB y hy, hθ1 y hy, hε1, angA]
        simp
  have hj' : ∀ y ∈ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8),
      pairPos s (angA a) θB 0 y = midA s - exp (tilt * I) *
          (exp (Surface.twistAngle (a / 8) (y - -(a / 2)) * I) * ((5 * s / 2 : ℝ) : ℂ)) ∧
        exp (pairAngle a 1 εB (angA a) θB 0 y * I) =
          exp (tilt * I) * exp (Surface.twistAngle (a / 8) (y - -(a / 2)) * I) :=
    fun y hy => by
      rw [sub_neg_eq_add]
      refine ⟨turn_midA_outPos s _, ?_⟩
      rw [exp_pairAngle_zero, hbA y hy, hε1]
      rfl
  have hout : ∀ k y, y ∉ Icc (-(a / 2) - 3 * a / 8) (-(a / 2) + 3 * a / 8) →
      pairPos s 0 θB k y = pairPos s (angA a) θB k y ∧
        exp (pairAngle a 1 εB 0 θB k y * I) = exp (pairAngle a 1 εB (angA a) θB k y * I) :=
    fun k y hy => by
      have h1 : exp ((0 : ℝ → ℝ) y * I) = exp (angA a y * I) := by
        rw [exp_angA_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩]
        simp
      exact ⟨pairPos_congr h1 rfl k, exp_pairAngle_congr a 1 εB h1 rfl k⟩
  obtain ⟨n', b', hpic', hwin, hcores, hrel⟩ := hS.exists_twist R A hA₁ hA₂ hD hD' hL hLT
    (i := 2)
    (j := 0) (l := 1) (by decide) (y₀ := -(a / 2)) (z₀ := midA s) (ε := exp (tilt * I))
    (norm_exp_mul_I tilt) (h := 5 * s / 2) (a' := a / 8) (μ := 2 * w) (δ' := 3 * a / 8)
    (ρ := 7 * s / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl (by linarith) (by linarith)
    (Icc_subset_Icc (by linarith) (by linarith)) (by rw [norm_midA hs.le]; linarith)
    hi hj hl hi' hj' (fun y hy => ⟨rfl, rfl⟩) hout
  rw [e1, e2] at hpic' hcores hrel
  have hfar : ∀ k : Fin 3, ∀ y ∈ Icc (a / 8) (7 * a / 8),
      y ∉ Icc (-(a / 2) - 34 * (2 * w)) (-(a / 2) + 34 * (2 * w)) ∨
        7 * s / 2 + w < ‖pairPos s 0 θB k y - midA s‖ := fun k y hy =>
    Or.inl fun h => by linarith [h.2, hy.1]
  exact ⟨n', b', hpic', hwin 1 _ _ (by linarith) (by linarith) (by linarith) (hfar 1),
    hwin 2 _ _ (by linarith) (by linarith) (by linarith) (hfar 2), hcores, hrel⟩

/-- The part outside the tube about the axis of the picture of the strips `out`, `far` static
and `inn` static (`ι = 0`) or going round the axis (`ι = 1`): the strip `inn`. -/
theorem triPic_axis_sdiff (hs : 0 < s) (hw : 0 < w) (hws : 8 * w ≤ s) (a δ ι : ℝ) :
    triPic w δ (axisPos s a ![0, 0, ι]) (axisAngle a δ ![0, 0, ι] 0) \ tubeAxis s δ =
      StripTube.strip (axisPos s a ![0, 0, ι] 2)
        (fun y => exp (axisAngle a δ ![0, 0, ι] 0 2 y * I) * w) ∩ slab (Icc (-δ) δ) := by
  have hn : ∀ (k : Fin 3) (y : ℝ), ‖axisPos s a ![0, 0, ι] k y - 0‖ = ‖pos s k‖ := fun k y => by
    rw [sub_zero, axisPos, norm_mul, norm_exp_mul_I, one_mul]
  refine triPic_sdiff_eq (i := 0) (j := 1) (l := 2) (by decide)
    (strip_inter_slab_subset_ctube hw.le fun y _ => ?_)
    (strip_inter_slab_subset_ctube hw.le fun y _ => ?_)
    (disjoint_strip_ctube hw.le fun y _ => ?_)
  · rw [hn, pos_zero, norm_outPos hs.le]
    linarith
  · rw [hn, pos_one, norm_farPos hs.le]
    linarith
  · rw [hn, pos_two, norm_innPos hs.le]
    linarith

/-- **The twist of the pair `out`, `far` with `inn` going round the axis.**  The class of the
framed link of the three strips turned rigidly about the axis is `A⁸` times the class of the
framed link in which only `inn` goes round the axis, plus `(A⁶ - A²) (-A³)` times the class
of the framed link in which `out` and `far` are replaced by their turn-backs and `inn` is
static. -/
theorem exists_mk_axis (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwδ : 70 * w ≤ δ) {D₁ KT : FramedLink (𝓡 3) U}
    (hD₁ : (D₁ : Set U) =
      O ∪ c '' triPic w δ (axisPos s a ![0, 0, 1]) (axisAngle a δ ![0, 0, 1] 0))
    (hKT : (KT : Set U) =
      O ∪ c '' triPic w δ (axisPos s a ![1, 1, 1]) (axisAngle a δ ![1, 1, 1] 0)) :
    ∃ K₅ : FramedLink (𝓡 3) U, (K₅ : Set U) = O ∪ c '' picAxis s w δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A KT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A D₁ +
          ((((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) * (((-(A ^ 3)) ^ (1 : ℤ) : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₅ := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hws8 := hS.w_le
  have he : ∀ ι : ℝ, ι = 0 ∨ ι = 1 →
      ∀ k, (![0, 0, ι] : Fin 3 → ℝ) k = 0 ∨ (![0, 0, ι] : Fin 3 → ℝ) k = 1 := by
    intro ι hι k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hι
  have he' : ∀ k, (![1, 1, 0] : Fin 3 → ℝ) k = 0 ∨ (![1, 1, 0] : Fin 3 → ℝ) k = 1 := by
    intro k
    fin_cases k
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- the bands of the picture with the turn-backs and `inn` static
  obtain ⟨L₀, hL₀⟩ := hS.exists_framedLink
    (isTripleData_axis hs ha haδ (he 0 (Or.inl rfl)) rfl 0)
  obtain ⟨LT₀, hLT₀⟩ := hS.exists_framedLink (isTripleData_axis hs ha haδ he' rfl 0)
  obtain ⟨n₅, b₅, hpic₅, hwin₅, -⟩ := hS.exists_axis_twist R A hA₁ hA₂ ha haδ hws hwδ
    (ι := 0) (Or.inl rfl) hL₀ hLT₀
  have hq0 : axisPos s a ![0, 0, 0] 2 = fun _ => innPos s := by
    funext y
    simp [axisPos]
  have hd0 : (fun y => exp (axisAngle a δ ![0, 0, 0] 0 2 y * I) * (w : ℂ)) = fun _ => (w : ℂ) := by
    funext y
    simp [axisAngle]
  rw [triPic_axis_sdiff hs hw hws8, hq0, hd0, union_comm _ (capAxis s w δ)] at hpic₅
  rw [hq0, hd0] at hwin₅
  obtain ⟨K₅, hK₅⟩ := hpic₅.exists_framedLink
  have hstat : triPic w δ (fun k _ => pos s k) (fun _ _ => 0) =
      triPic w δ (axisPos s a ![0, 0, 0]) (axisAngle a δ ![0, 0, 0] 0) :=
    triPic_congr (fun k y => by fin_cases k <;> simp [axisPos])
      fun k y => by fin_cases k <;> simp [axisAngle]
  have hK₅' : (K₅ : Set U) = O ∪ c '' picAxis s w δ := by
    rw [hK₅, picAxis, hstat, triPic_axis_sdiff hs hw hws8, hq0, hd0, union_comm (capAxis s w δ)]
  -- the twist with `inn` going round the axis
  obtain ⟨n₂, b₂, hpic₂, -, hrel⟩ := hS.exists_axis_twist R A hA₁ hA₂ ha haδ hws hwδ
    (ι := 1) (Or.inr rfl) hD₁ hKT
  obtain ⟨P₂, hP₂⟩ := hpic₂.exists_framedLink
  have hrel₂ := hrel P₂ hP₂
  rw [triPic_axis_sdiff hs hw hws8, union_comm _ (capAxis s w δ)] at hP₂
  have hE : ∀ p ∈ capAxis s w δ, 16 * w < |p 0| ∧ ∃ r : ℝ, |r| ≤ 3 * s + w ∧ cx p = r := by
    intro p hp
    obtain ⟨⟨r, hr, hpr⟩, h0, -⟩ := mem_aff_image_turnBacks (y₀ := 0) (z₀ := 0) (ε := 1)
      (by linarith : (0 : ℝ) < 2 * w) le_rfl (by linarith) hp
    rw [sub_zero] at h0
    exact ⟨by linarith, r, hr, by rw [hpr]; ring⟩
  have hturn := hS.mk_cap_turn R A ha haδ (a₁ := 16 * w) (by linarith) (by linarith) hE hpic₅
    hwin₅ hP₂ hK₅
  refine ⟨K₅, hK₅', ?_⟩
  rw [hrel₂, hturn, smul_smul]

/-- **The full twist of three strands.**  In the setting of three strips `out`, `far`, `inn` in
a cylinder of a chart, let the framed link `KT` show the static triple turned rigidly about
the axis by the angle of a full twist, and `K` the static triple.  Then there are framed links
`K₂`, `K₃`, `K₄`, `K₅` showing the pictures with the turn-backs of `out` and `inn`
(`Skein.TripleTwist.picA`), of `far` and `inn` (`picB`), of both pairs (`picAB`) and of `out`
and `far` (`picAxis`), and with `α = A⁸`, `β = A⁶ - A²`, `μ = -A³`
`[KT] = μ⁻³ α³ [K] + μ⁻³ α² β ([K₂] + [K₃]) + μ⁻³ α β² [K₄] + β μ [K₅]`. -/
theorem exists_mk_tripleTwist (hS : IsTripleSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) {K KT : FramedLink (𝓡 3) U}
    (hK : (K : Set U) = O ∪ c '' triPic w δ (fun k _ => pos s k) fun _ _ => 0)
    (hKT : (KT : Set U) = O ∪ c '' (Surface.axisTwist (Surface.twistAngle a) ''
      triPic w δ (fun k _ => pos s k) fun _ _ => 0)) :
    ∃ K₂ K₃ K₄ K₅ : FramedLink (𝓡 3) U,
      (K₂ : Set U) = O ∪ c '' picA s w a δ ∧ (K₃ : Set U) = O ∪ c '' picB s w a δ ∧
      (K₄ : Set U) = O ∪ c '' picAB s w a δ ∧ (K₅ : Set U) = O ∪ c '' picAxis s w δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A KT =
        ((((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * ((A ^ 8 : Rˣ) : R) ^ 3) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K +
          ((((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * ((A ^ 8 : Rˣ) : R) ^ 2 *
              (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R))) •
            (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₂ +
              SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₃) +
          ((((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * ((A ^ 8 : Rˣ) : R) *
              (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) ^ 2) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₄ +
          ((((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) * ((-(A ^ 3) : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₅ := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hwδ : 70 * w ≤ δ := by linarith
  have he : ∀ k, (![0, 0, 1] : Fin 3 → ℝ) k = 0 ∨ (![0, 0, 1] : Fin 3 → ℝ) k = 1 := by
    intro k
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hA0 : ∀ y, y ∉ Ioo (-a) 0 → exp ((0 : ℝ → ℝ) y * I) = 1 := fun y _ => by simp
  have hB0 : ∀ y, y ∉ Ioo 0 a → exp ((0 : ℝ → ℝ) y * I) = 1 := fun y _ => by simp
  have hAa : ∀ y, y ∉ Ioo (-a) 0 → exp (angA a y * I) = 1 := fun y hy =>
    exp_angA_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have hBa : ∀ y, y ∉ Ioo 0 a → exp (angB a y * I) = 1 := fun y hy =>
    exp_angB_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have c0 : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
  -- the twisted link in the strip data
  have hKT' : (KT : Set U) =
      O ∪ c '' triPic w δ (axisPos s a ![1, 1, 1]) (axisAngle a δ ![1, 1, 1] 0) := by
    rw [hKT, axisTwist_image_triPic]
    congr 2
    exact triPic_congr (fun k y => by fin_cases k <;> simp [axisPos])
      fun k y => by fin_cases k <;> simp [axisAngle]
  -- the links of the strip data
  obtain ⟨D₁, hD₁⟩ := hS.exists_framedLink (isTripleData_axis hs ha haδ he rfl 0)
  obtain ⟨D₁', hD₁'⟩ := hS.exists_framedLink (isTripleData_axis hs ha haδ he rfl fun _ => 1)
  obtain ⟨DQ, hDQ⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 (contDiff_angA a) (contDiff_angB a) hAa hBa)
  obtain ⟨LA, hLA⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 c0 (contDiff_angB a) hA0 hBa)
  obtain ⟨LA', hLA'⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 0 1 c0 (contDiff_angB a) hA0 hBa)
  obtain ⟨LB, hLB⟩ := hS.exists_framedLink (isTripleData_pair hs ha haδ 0 1 c0 c0 hA0 hB0)
  obtain ⟨M, hM⟩ := hS.exists_framedLink (isTripleData_pair hs ha haδ 1 1 c0 c0 hA0 hB0)
  obtain ⟨MT, hMT⟩ := hS.exists_framedLink
    (isTripleData_pair hs ha haδ 1 1 (contDiff_angA a) c0 hAa hB0)
  -- the twist about the axis and the three turns
  obtain ⟨K₅, hK₅, r1⟩ := hS.exists_mk_axis R A hA₁ hA₂ ha haδ hws hwδ hD₁ hKT'
  have r3 := hS.mk_axis_turns R A ha haδ hD₁ hD₁'
  have r4 := hS.mk_axis_eq_mk_pair R A ha haδ hD₁' hDQ
  -- the twist over the zone `A`
  obtain ⟨n₂, b₂, hpic₂, -, -, -, r5⟩ := hS.exists_zoneA_twist R A hA₁ hA₂ ha haδ hws hwa 1
    (contDiff_angB a) hBa hLA hDQ
  obtain ⟨K₂', hK₂'⟩ := hpic₂.exists_framedLink
  have r5' := r5 K₂' hK₂'
  -- the twist over the zone `B`
  have r6a := hS.mk_pair_tilt R A ha haδ c0 (contDiff_angB a) hA0 hBa 1 1 0 1 hLA hLA'
  obtain ⟨hpicB, hwinB⟩ := hS.isPicture_move (isTripleData_pair hs ha haδ 0 1 c0 c0 hA0 hB0)
  have hempty : ∀ Q : Set (EuclideanSpace ℝ (Fin 3)), (Q \ ∅) ∪ ∅ = Q := fun Q => by
    rw [sdiff_empty, union_empty]
  obtain ⟨n₆, b₆, hpic₆, -, r6b'⟩ := hS.exists_zoneB_twist R A hA₁ hA₂ ha haδ hws hwa 0 c0 hA0
    (S := ∅) (E := ∅) subset_rfl (empty_disjoint _) (empty_subset _)
    (hpicB.congr (hempty _).symm)
    ((hwinB 1).mono (by linarith) (by linarith) (by linarith))
    ((hwinB 2).mono (by linarith) (by linarith) (by linarith))
    (hLB.trans (by rw [hempty])) (hLA'.trans (by rw [hempty]))
  obtain ⟨K₃, hK₃⟩ := hpic₆.exists_framedLink
  have r6b := r6b' K₃ hK₃
  rw [hempty] at hK₃
  have hK' : (K : Set U) = O ∪ c '' triPic w δ (pairPos s 0 0) (pairAngle a 0 0 0 0) := by
    rw [hK]
    congr 2
    exact triPic_congr (fun k y => (pairPos_zero s k y).symm)
      fun k y => by fin_cases k <;> simp [pairAngle]
  have r6c := hS.mk_pair_tilt R A ha haδ c0 c0 hA0 hB0 0 1 0 0 hLB hK'
  -- the twist over the zone `B` beside the turn-backs of the zone `A`
  obtain ⟨n₃, b₃, hpic₃, hw₁, hw₂, -, -⟩ := hS.exists_zoneA_twist R A hA₁ hA₂ ha haδ hws hwa 1
    c0 hB0 hM hMT
  obtain ⟨K₂, hK₂⟩ := hpic₃.exists_framedLink
  have hAB : Disjoint (tubeA s a) (tubeB s a) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, -⟩ ⟨hp', -⟩
    have h1 : p 0 ≤ -(a / 8) := hp.2
    have h2 : a / 8 ≤ p 0 := hp'.1
    linarith
  obtain ⟨n₄, b₄, hpic₄, -, r7'⟩ := hS.exists_zoneB_twist R A hA₁ hA₂ ha haδ hws hwa 1 c0 hA0
    (capA_subset_tubeA hw hws) hAB
    ((capA_subset_tubeA hw hws).trans (tubeA_subset_cyl hs.le ha.le haδ.le)) hpic₃ hw₁ hw₂
    hK₂ hK₂'
  obtain ⟨K₄, hK₄⟩ := hpic₄.exists_framedLink
  have r7 := r7' K₄ hK₄
  refine ⟨K₂, K₃, K₄, K₅, hK₂, hK₃, hK₄, hK₅, ?_⟩
  have hν : (((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * (((-(A ^ 3)) ^ (3 : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add]
    norm_num
  have hμ : (((-(A ^ 3)) ^ (1 : ℤ) : Rˣ) : R) = ((-(A ^ 3) : Rˣ) : R) := by rw [zpow_one]
  have hD : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A D₁ =
      (((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A D₁' := by
    rw [r3, smul_smul, hν, one_smul]
  rw [r1, hD, r4, r5', r6a, r6b, r6c, r7, hμ]
  module

end IsTripleSetting

end Skein.TripleTwist
