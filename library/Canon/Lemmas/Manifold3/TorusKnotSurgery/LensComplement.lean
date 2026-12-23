/-
The complement of an axis of the 3-sphere inside a surgery on a torus knot.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensPhase
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumModel

/-!
# The complement of an axis inside a surgery on a torus knot

Surgery on the torus knot `T(s, r)` of coefficient `1 / m` in the tube of its orbit coordinate has
no exceptional fibre at the new core.  So the complement of the axis `b = 0` of the 3-sphere is
carried into the new manifold, onto the complement of that axis: each point is moved along its
orbit by the power `m` of a phase of its orbit coordinate, which is constant near the axis `a = 0`
and turns around the knot as the new solid torus does.

## Main definitions

* `Manifold3.TorusKnotLens.turn`: the motion along the orbits.

## Main results

* `Manifold3.TorusKnotLens.exists_complementMap`: the map of the complement of the axis.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Manifold3.TorusKnotSum Knot

noncomputable section

namespace Manifold3.TorusKnotLens

variable {u v r s : ℤ}

/-- The point `x`, moved along its orbit by the power `m` of the phase of its orbit coordinate. -/
def turn (u v r s m : ℤ) (P : ℂ → ℂ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  point u v r s (fibreCoord u v x * P (orbitCoord r s x) ^ m) (orbitCoord r s x)

variable {m : ℤ} {P : ℂ → ℂ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The orbit coordinate of the moved point is that of `x`, and its fibre coordinate is turned by
the phase. -/
theorem coord_turn (huv : u * r + v * s = 1) (ha : fstCoord x ≠ 0) (hb : sndCoord x ≠ 0)
    (hP : ‖P (orbitCoord r s x)‖ = 1) :
    fstCoord (turn u v r s m P x) ≠ 0 ∧ sndCoord (turn u v r s m P x) ≠ 0 ∧
      orbitCoord r s (turn u v r s m P x) = orbitCoord r s x ∧
      fibreCoord u v (turn u v r s m P x) = fibreCoord u v x * P (orbitCoord r s x) ^ m := by
  have hζ := orbitCoord_ne_zero (r := r) (s := s) ha hb
  have hn : ‖fibreCoord u v x * P (orbitCoord r s x) ^ m‖ = 1 := by
    rw [norm_mul, norm_fibreCoord ha hb, norm_zpow, hP, one_zpow, one_mul]
  have hf : fibreCoord u v x * P (orbitCoord r s x) ^ m ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact ⟨point_fst_ne_zero hf hζ, point_snd_ne_zero hf hζ, orbitCoord_point huv hf hζ,
    (fibreCoord_point huv hf hζ).trans (dir_of_norm_eq_one hn)⟩

/-- The motion with the opposite power moves the point back. -/
theorem turn_turn (huv : u * r + v * s = 1) (ha : fstCoord x ≠ 0) (hb : sndCoord x ≠ 0)
    (hP : ‖P (orbitCoord r s x)‖ = 1) {m' : ℤ} (hm : m + m' = 0) :
    turn u v r s m' P (turn u v r s m P x) = x := by
  obtain ⟨-, -, h1, h2⟩ := coord_turn (m := m) huv ha hb hP
  have h0 : P (orbitCoord r s x) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hP
    exact zero_ne_one hP
  rw [turn, h1, h2, mul_assoc, ← zpow_add₀ h0, hm, zpow_zero, mul_one, point_coord huv ha hb]

/-- Off the axes and the knot, the motion is a local diffeomorphism. -/
theorem regular_turn (huv : u * r + v * s = 1)
    (hP : ∀ ζ, ζ ≠ 0 → ζ ≠ 1 → ContDiffAt ℝ ∞ P ζ ∧ ‖P ζ‖ = 1)
    (ha : fstCoord x ≠ 0) (hb : sndCoord x ≠ 0) (h1 : orbitCoord r s x ≠ 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (turn u v r s m P) x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (turn u v r s m P) x) := by
  have key : ∀ (k : ℤ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), fstCoord y ≠ 0 →
      sndCoord y ≠ 0 → orbitCoord r s y ≠ 1 →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ (turn u v r s k P) y := by
    intro k y ha hb h1
    obtain ⟨hPs, hPn⟩ := hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hb) h1
    have h0 : P (orbitCoord r s y) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hPn
      exact zero_ne_one hPn
    have hζ := contMDiffAt_orbitCoord r s ha hb
    have hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun y => fibreCoord u v y * P (orbitCoord r s y) ^ k) y := by
      have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 * P p.2 ^ k)
          (fibreCoord u v y, orbitCoord r s y) :=
        contDiffAt_fst.mul (contDiffAt_zpow (hPs.comp (fibreCoord u v y, orbitCoord r s y)
          contDiffAt_snd) h0 k)
      exact ContDiffAt.comp_contMDiffAt (f := fun y => (fibreCoord u v y, orbitCoord r s y)) h2
        ((contMDiffAt_fibreCoord u v ha hb).prodMk_space hζ)
    exact contMDiffAt_point u v r s hf hζ
      (mul_ne_zero (fibreCoord_ne_zero ha hb) (zpow_ne_zero _ h0)) (orbitCoord_ne_zero ha hb)
  obtain ⟨c1, c2, c3, -⟩ := coord_turn (m := m) huv ha hb
    (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hb) h1).2
  refine ⟨key m x ha hb h1, Manifold.bijective_mfderiv_of_leftInverse (g := turn u v r s (-m) P)
    ((key m x ha hb h1).mdifferentiableAt (by simp))
    ((key (-m) _ c1 c2 (by rwa [c3])).mdifferentiableAt (by simp)) ?_ rfl⟩
  filter_upwards [(isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds ha,
    (isOpen_ne_fun continuous_sndCoord continuous_const).mem_nhds hb,
    (contMDiffAt_orbitCoord r s ha hb).continuousAt.eventually_ne h1] with y h2 h3 h4
  exact turn_turn huv h2 h3 (hP _ (orbitCoord_ne_zero h2 h3) h4).2 (add_neg_cancel m)


variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : ℝ × ℂ → M}

/-- **The complement of the axis inside the surgered manifold.**  Let `g` and `k` exhibit `M` as the
surgery of coefficient `1 / m` on the torus knot.  A map `E` carries the complement of the axis
`b = 0` into `M`, injectively and as a local diffeomorphism that preserves orientation; near the
axis it is `g` after the motion along the orbits by the inverse power `m` of the direction of the
orbit coordinate, and what it misses is the image of the axis under `g`. -/
theorem exists_complementMap (h : Int.gcd s r = 1) (huv : u * r + v * s = 1)
    (hg : ∀ y ∈ (Knot.torusKnot s r h).complement,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ (Manifold.sphereOrientation 3).PreservesAt oM g y)
    (hinj : InjOn g ((Knot.torusKnot s r h).complement : Set _))
    (hks : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k)
    (hko : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM k)
    (hcov : ∀ z, (∃ y ∈ (Knot.torusKnot s r h).complement, g y = z) ∨ ∃ t, k (t, 0) = z)
    (hglue : ∀ t a θ : ℝ, g (sumTubeFun u v r s ((m : ℝ) * θ + t,
      Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) =
        k (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)))
    (hkinj : ∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ n : ℤ, t - t' = n * (2 * Real.pi))
    (havoid : ∀ t, ∀ y ∈ (Knot.torusKnot s r h).complement, g y ≠ k (t, 0)) :
    ∃ (E : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (N : ℝ), 0 < N ∧ N ≤ 1 ∧
      (∀ x, sndCoord x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ E x ∧
        (Manifold.sphereOrientation 3).PreservesAt oM E x) ∧
      InjOn E {x | sndCoord x ≠ 0} ∧
      (∀ x, fstCoord x ≠ 0 → sndCoord x ≠ 0 → ‖orbitCoord r s x‖ < N →
        E x = g (point u v r s (fibreCoord u v x * dir (orbitCoord r s x) ^ (-m))
          (orbitCoord r s x))) ∧
      ∀ z, (∃ x, sndCoord x ≠ 0 ∧ E x = z) ∨ ∃ y, sndCoord y = 0 ∧ g y = z := by
  classical
  set T := sumTube h huv with hT
  obtain ⟨P, N, hN, hP, hP1, hP0, hPi⟩ := exists_phase (sumRadius_pos r s) (sumRadius_lt_one r s)
  -- the parametrization of the new solid torus is periodic
  have hper : ∀ (t : ℝ) (w : ℂ) (n : ℤ), k (t + n * (2 * Real.pi), w) = k (t, w) := by
    intro t w n
    have hne : ∀ w : ℂ, w ≠ 0 → k (t + n * (2 * Real.pi), w) = k (t, w) := by
      intro w hw
      obtain ⟨a, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
      rw [← hglue, ← hglue, ← add_assoc]
      refine congrArg g ?_
      exact (Function.Periodic.int_mul (f := fun τ => T 0 (τ, _)) (fun τ => T.periodic 0 τ _) n) _
    rcases eq_or_ne w 0 with rfl | hw
    · have lim : ∀ τ : ℝ, Tendsto (fun z : ℂ => k (τ, z)) (𝓝[≠] (0 : ℂ)) (𝓝 (k (τ, 0))) := fun τ =>
        ((hks.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhds_unique ((lim _).congr' ?_) (lim t)
      filter_upwards [self_mem_nhdsWithin] with z hz using hne z hz
    · exact hne w hw
  set E : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := fun x =>
    if hx : ∃ z, sumTubeFun u v r s z = x then k hx.choose else
      if fstCoord x = 0 then g x else g (turn u v r s m P x) with hE
  have hET : ∀ z, E (sumTubeFun u v r s z) = k z := by
    intro z
    have hx : ∃ z', sumTubeFun u v r s z' = sumTubeFun u v r s z := ⟨z, rfl⟩
    rw [hE]
    simp only [dif_pos hx]
    obtain ⟨-, h2, n, hn⟩ := T.injective (i := 0) (j := 0) (s := hx.choose.1) (t := z.1)
      (w := hx.choose.2) (w' := z.2) hx.choose_spec
    rw [show hx.choose = (z.1 + n * (2 * Real.pi), z.2) from Prod.ext (by linarith) h2, hper]
  have hκ := sumRadius_pos r s
  -- off the axes and the knot
  have hE1 : ∀ x, fstCoord x ≠ 0 → sndCoord x ≠ 0 → orbitCoord r s x ≠ 1 →
      E x = g (turn u v r s m P x) := by
    intro x ha hb h1
    by_cases hx : ∃ z, sumTubeFun u v r s z = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [hET]
      obtain ⟨h2, h3⟩ := coord_sumTubeFun huv (t, w)
      have hw : w ≠ 0 := by
        rintro rfl
        refine h1 ?_
        rw [sumTubeFun, orbitCoord_point huv (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero _)]
        simp [bendDisc_zero]
      have hζ : orbitCoord r s (sumTubeFun u v r s (t, w)) =
          (1 - bendDisc (sumRadius r s) w) / (1 + bendDisc (sumRadius r s) w) := by
        rw [sumTubeFun, orbitCoord_point huv (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero _)]
      have hd0 : bendDisc (sumRadius r s) w ≠ 0 := fun h0 => hw (by
        rw [← unbendDisc_bendDisc hκ w, h0, unbendDisc, mul_zero])
      obtain ⟨a, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
      rw [← hglue, turn, h2, hζ, hP1 _ hd0 (norm_bendDisc_lt hκ _), sumTubeFun]
      refine congrArg g (congrArg₂ (point u v r s) ?_ rfl)
      have h4 : dir (bendDisc (sumRadius r s) (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [bendDisc, dir_ofReal_mul (by positivity), dir_exp_add_mul_I]
      rw [h4, ← Complex.exp_int_mul, ← Complex.exp_add]
      push_cast
      ring_nf
    · rw [hE]
      simp only [dif_neg hx, if_neg ha]
  have hE2 : ∀ x, fstCoord x = 0 → E x = g x := by
    intro x ha
    have hx : ¬ ∃ z, sumTubeFun u v r s z = x := by
      rintro ⟨z, rfl⟩
      exact point_fst_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero _) ha
    rw [hE]
    simp only [dif_neg hx, if_pos ha]
  have hK : ∀ x, fstCoord x = 0 ∨ sndCoord x = 0 ∨ orbitCoord r s x ≠ 1 →
      x ∈ (Knot.torusKnot s r h).complement := fun x => mem_complement_torusKnot h huv
  have hE3 : ∀ x, fstCoord x = 0 → E =ᶠ[𝓝 x] g := by
    intro x ha
    have hb : sndCoord x ≠ 0 := (coord_ne_zero x).resolve_left (not_not.2 ha)
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_fstCoord.norm)
        continuous_sndCoord.norm).mem_nhds (show max N 1 * ‖fstCoord x‖ < ‖sndCoord x‖ by
      rw [ha, norm_zero, mul_zero]
      exact norm_pos_iff.2 hb), (isOpen_ne_fun continuous_sndCoord continuous_const).mem_nhds hb]
      with y hy hyb
    rcases eq_or_ne (fstCoord y) 0 with hya | hya
    · exact hE2 y hya
    · have hζ : max N 1 < ‖orbitCoord r s y‖ := by
        rw [norm_orbitCoord hya hyb, lt_div_iff₀ (norm_pos_iff.2 hya)]
        exact hy
      rw [hE1 y hya hyb fun h1 => by
        rw [h1, norm_one] at hζ
        exact absurd ((le_max_right N 1).trans_lt hζ) (lt_irrefl _), turn,
        hPi _ ((le_max_left N 1).trans hζ.le), one_zpow, mul_one, point_coord huv hya hyb]
  -- the points of the knot
  have hcore : ∀ x, sndCoord x ≠ 0 → orbitCoord r s x = 1 →
      ∃ t : ℝ, sumTubeFun u v r s (t, 0) = x := by
    intro x hb h1
    have ha : fstCoord x ≠ 0 := fun ha => by simp [orbitCoord, ha] at h1
    refine ⟨Complex.arg (fibreCoord u v x), ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (fibreCoord u v x)
    rw [norm_fibreCoord ha hb, Complex.ofReal_one, one_mul] at h2
    rw [sumTubeFun, h2, bendDisc_zero]
    simp only [sub_zero, add_zero, div_one]
    rw [← h1, point_coord huv ha hb]
  -- local behaviour
  have hreg : ∀ x, sndCoord x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ E x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) E x) := by
    intro x hb
    rcases eq_or_ne (fstCoord x) 0 with ha | ha
    · obtain ⟨g1, g2⟩ := hg x (hK x (Or.inl ha))
      refine ⟨g1.congr_of_eventuallyEq (hE3 x ha), ?_⟩
      rw [(hE3 x ha).mfderiv_eq]
      exact SurgeryData.bijective_mfderiv_of_preservesAt g2
    by_cases h1 : orbitCoord r s x = 1
    · obtain ⟨t, ht⟩ := hcore x hb h1
      have hTs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sumTubeFun u v r s) (t, 0) :=
        contMDiff_sumTubeFun _
      have hTo := preservesOrientation_sumTube h huv 0 (t, 0)
      have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ E (sumTubeFun u v r s (t, 0)) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (f' := k) (by simp) hTs
          (bijective_mfderiv_sumTubeFun huv _) (hks _) (Eventually.of_forall hET)
      rw [← ht]
      refine ⟨hsm, SurgeryData.bijective_mfderiv_of_preservesAt (o := Manifold.sphereOrientation 3)
        (o' := oM) ?_⟩
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := sumTubeFun u v r s) hTo ?_
        (hsm.mdifferentiableAt (by simp)) (hTs.mdifferentiableAt (by simp))
      rw [show E ∘ sumTubeFun u v r s = k from funext hET]
      exact hko _
    · obtain ⟨p1, p2⟩ := regular_turn (m := m) huv hP ha hb h1
      obtain ⟨-, -, c3, -⟩ := coord_turn (m := m) huv ha hb
        (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hb) h1).2
      obtain ⟨g1, g2⟩ := hg _ (hK (turn u v r s m P x) (Or.inr (Or.inr (by rwa [c3]))))
      have hev : E =ᶠ[𝓝 x] g ∘ turn u v r s m P := by
        filter_upwards [(isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds ha,
          (isOpen_ne_fun continuous_sndCoord continuous_const).mem_nhds hb,
          (contMDiffAt_orbitCoord r s ha hb).continuousAt.eventually_ne h1] with y h2 h3 h4
          using hE1 y h2 h3 h4
      refine ⟨(g1.comp x p1).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp x (g1.mdifferentiableAt (by simp))
        (p1.mdifferentiableAt (by simp))]
      exact (SurgeryData.bijective_mfderiv_of_preservesAt g2).comp p2
  have hconn : IsPreconnected {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sndCoord x ≠ 0} := by
    simpa using isPreconnected_planeCoord_notMem countable_empty
  have hor : ∀ x, sndCoord x ≠ 0 → (Manifold.sphereOrientation 3).PreservesAt oM E x := by
    have hx₀ := exists_coord_ofPair (a := 0) (b := 1) (Or.inr one_ne_zero)
    obtain ⟨c, hc, e1, e2⟩ := hx₀
    rw [mul_zero] at e1
    have hb₀ : sndCoord (ofPair 0 1) ≠ 0 := by simp [e2, hc.ne']
    exact fun x hx => Manifold.Orientation.PreservesAt.of_isPreconnected hconn
      (fun y hy => (hreg y hy).1.of_le (by simp)) (fun y hy => (hreg y hy).2) hb₀
      ((hg _ (hK _ (Or.inl e1))).2.congr_of_eventuallyEq (hE3 _ e1).symm) hx
  -- the image of a point off the knot
  set σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => if fstCoord x = 0 then x else turn u v r s m P x
  have hσ : ∀ x, sndCoord x ≠ 0 → orbitCoord r s x ≠ 1 → E x = g (σ x) ∧
      σ x ∈ (Knot.torusKnot s r h).complement := by
    intro x hb h1
    by_cases ha : fstCoord x = 0
    · simp only [σ, if_pos ha]
      exact ⟨hE2 x ha, hK x (Or.inl ha)⟩
    · simp only [σ, if_neg ha]
      obtain ⟨-, -, c3, -⟩ := coord_turn (m := m) huv ha hb
        (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hb) h1).2
      exact ⟨hE1 x ha hb h1, hK _ (Or.inr (Or.inr (by rwa [c3])))⟩
  refine ⟨E, N⁻¹, inv_pos.2 (one_pos.trans hN), inv_le_one_of_one_le₀ hN.le,
    fun x hx => ⟨(hreg x hx).1, hor x hx⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases h1 : orbitCoord r s x = 1 <;> by_cases h2 : orbitCoord r s y = 1
    · obtain ⟨t, rfl⟩ := hcore x hx h1
      obtain ⟨t', rfl⟩ := hcore y hy h2
      rw [hET, hET] at hxy
      obtain ⟨n, hn⟩ := hkinj t t' hxy
      rw [show t = t' + n * (2 * Real.pi) by linarith]
      exact (Function.Periodic.int_mul (f := fun τ => T 0 (τ, 0)) (fun τ => T.periodic 0 τ _) n) _
    · obtain ⟨t, rfl⟩ := hcore x hx h1
      rw [hET, (hσ y hy h2).1] at hxy
      exact absurd hxy.symm (havoid t _ (hσ y hy h2).2)
    · obtain ⟨t, rfl⟩ := hcore y hy h2
      rw [hET, (hσ x hx h1).1] at hxy
      exact absurd hxy (havoid t _ (hσ x hx h1).2)
    · rw [(hσ x hx h1).1, (hσ y hy h2).1] at hxy
      have e := hinj (hσ x hx h1).2 (hσ y hy h2).2 hxy
      by_cases ha : fstCoord x = 0 <;> by_cases ha' : fstCoord y = 0
      · simpa only [σ, if_pos ha, if_pos ha'] using e
      · simp only [σ, if_pos ha, if_neg ha'] at e
        exact absurd (e ▸ ha) (coord_turn (m := m) huv ha' hy
          (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha' hy) h2).2).1
      · simp only [σ, if_neg ha, if_pos ha'] at e
        exact absurd (e ▸ ha') (coord_turn (m := m) huv ha hx
          (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hx) h1).2).1
      · simp only [σ, if_neg ha, if_neg ha'] at e
        rw [← turn_turn (m := m) huv ha hx (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hx) h1).2
          (add_neg_cancel m), e, turn_turn huv ha' hy
            (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha' hy) h2).2 (add_neg_cancel m)]
  · intro x ha hb hx
    have h1 : orbitCoord r s x ≠ 1 := fun h1 => by
      rw [h1, norm_one] at hx
      exact absurd hx (inv_le_one_of_one_le₀ hN.le).not_gt
    rw [hE1 x ha hb h1, turn, hP0 _ (orbitCoord_ne_zero ha hb) hx.le, inv_zpow']
  · intro z
    rcases hcov z with ⟨y, hy, rfl⟩ | ⟨t, rfl⟩
    · by_cases hb : sndCoord y = 0
      · exact Or.inr ⟨y, hb, rfl⟩
      · refine Or.inl ?_
        by_cases ha : fstCoord y = 0
        · exact ⟨y, hb, hE2 y ha⟩
        · have h1 : orbitCoord r s y ≠ 1 := fun h1 => by
            obtain ⟨t, ht⟩ := hcore y hb h1
            refine (Knot.Link.mem_complement _ _).1 hy 0 t ?_
            rw [← T.core, ← ht]
            rfl
          have hPy := (hP _ (orbitCoord_ne_zero (r := r) (s := s) ha hb) h1).2
          obtain ⟨c1, c2, c3, -⟩ := coord_turn (m := -m) huv ha hb hPy
          refine ⟨turn u v r s (-m) P y, c2, ?_⟩
          rw [hE1 _ c1 c2 (by rwa [c3]), turn_turn huv ha hb hPy (neg_add_cancel m)]
    · exact Or.inl ⟨_, point_snd_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero _),
        hET (t, 0)⟩

end Manifold3.TorusKnotLens
