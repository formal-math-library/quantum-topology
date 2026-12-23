/-
The twisted strip of a band in a tube adapted to the ball of the twist.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModel
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeTwist
import Canon.Lemmas.Skein.ChebyshevFrobenius.TwistModel
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.TwistSurgery

/-!
# The twisted strip in an adapted tube

Let a band of a family of bands of an oriented three-manifold have a wide flat strip in an
oriented ball (`Skein.StripSurgery.IsWide`), and let `π` be a tube around this band which is
adapted to the ball along the flat strip (`Skein.KCF.IsAdaptedTube` for the frame
`Skein.KCF.alongFirst` of height `0`) and misses the other bands.  In the coordinates of the tube
the band, made thinner, is the flat band `Skein.KCF.flatLift`, and the band with the flat strip
replaced by the twisted strip (`Skein.StripSurgery.strip` for `Skein.twistedStrip`) is the turning
band `Skein.KCF.twistLift`, both reparametrised along the core by the map of the tube.

Threading one polynomial along all the bands sees only the sets swept out, and the bands outside
the tube are carried along by one linear map of skein modules
(`Skein.KCF.exists_linearMap_thread_append`).  So a linear relation between the threadings along
the turning band and along the flat band, valid in every tube of every open subset, gives the
same relation between the threadings along the family with the twisted strip and along the
family itself.

The relation in a tube is the twist formula: threading the Chebyshev polynomial `T_N` along the
image of the turning band is `(-1)^N A^(N² + 2N)` times threading it along the image of the flat
band, when `A^(4N) = 1`.  It follows from the formula for frame bands
(`Skein.KCF.thread_chebyshev_frameBand_of_isAngleSystem_one`): the turning band lies on the side of
the frame of the flat band turned by `Skein.KCF.turnAngle`.

## Main results

* `Skein.KCF.thread_chebyshev_twistLift`: the twist formula for the turning band of a tube.
* `Skein.KCF.thread_strip_twistedStrip_eq_smul_of_isAdaptedTube`: threading along the bands with
  the flat strip replaced by the twisted strip is `μ` times threading along the bands, if this
  holds for the turning band and the flat band of every tube.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

/-- A function of a real variable which grows by `d` when its argument grows by `1` grows by
`k d` when its argument grows by an integer `k`. -/
private theorem apply_add_int_of_shift {S : ℝ → ℝ} {d : ℝ} (h : ∀ x, S (x + 1) = S x + d)
    (k : ℤ) (x : ℝ) : S (x + k) = S x + k * d := by
  have hp : Function.Periodic (fun y => S y - y * d) 1 := fun y => by
    simp only [h y]
    ring
  have := hp.int_mul k x
  simp only [mul_one] at this
  linarith

/-- A continuous function of a real variable which grows by `1` or by `-1` when its argument
grows by `1` takes every value. -/
private theorem surjective_of_shift {S : ℝ → ℝ} (hS : Continuous S) {m : ℤ} (hm : |m| = 1)
    (h : ∀ x, S (x + 1) = S x + m) : Function.Surjective S := by
  intro y
  have hmm : (m : ℝ) * m = 1 := by
    have : m * m = 1 := by rw [← abs_mul_abs_self, hm, mul_one]
    exact_mod_cast this
  have key : ∀ j : ℤ, S ((m * j : ℤ) : ℝ) = S 0 + j := fun j => by
    have := apply_add_int_of_shift h (m * j) 0
    rw [zero_add] at this
    rw [this]
    push_cast
    linear_combination (j : ℝ) * hmm
  have h1 : S ((m * ⌊y - S 0⌋ : ℤ) : ℝ) ≤ y := by
    rw [key]
    have := Int.floor_le (y - S 0)
    linarith
  have h2 : y ≤ S ((m * (⌊y - S 0⌋ + 1) : ℤ) : ℝ) := by
    rw [key]
    have := Int.lt_floor_add_one (y - S 0)
    push_cast
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (f := S) hS.continuousOn
    (Set.mem_uIcc.2 (Or.inl ⟨h1, h2⟩))
  exact ⟨x, hx⟩


/-- Outside the interval `(-1, 1)` the angle of the twisted strip is a multiple of a full turn. -/
private theorem cos_sin_twistAngle {t : ℝ} (ht : 1 ≤ |t|) :
    Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
  rcases le_abs'.1 ht with h | h
  · have : twistAngle t = 0 := by
      unfold twistAngle
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [this]
    simp
  · have : twistAngle t = 2 * Real.pi := by
      unfold twistAngle
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [this]
    simp

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ} {S : ℝ → ℝ} {r : ℝ}
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- In a tube adapted to the flat strip, the flat band of the tube is the band, made thinner and
reparametrised. -/
private theorem apply_flatLift
    (ht : IsAdaptedTube o φ (alongFirst fun _ => 0) (b i₀) S (32 * e) r π) (x : ℝ) {t : ℝ}
    (htt : |t| ≤ 1) : π (flatLift (r / 8) (x, t)) = b i₀ (S x, e * (4 * r * t)) := by
  have hr := ht.radius_pos
  have hu : |r / 8 * t| ≤ r := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / 8)]
    nlinarith [abs_nonneg t]
  have h1 := ht.flat x (r / 8 * t) hu
  have h2 : 32 * e * (r / 8 * t) = e * (4 * r * t) := by ring
  rw [h2] at h1
  exact h1

/-- In a tube adapted to the flat strip of a wide band, the turning band of the tube is the band
with the flat strip replaced by the twisted strip, made thinner and reparametrised. -/
private theorem apply_twistLift (h : IsWide I o b φ i₀ t₀ c e)
    (ht : IsAdaptedTube o φ (alongFirst fun _ => 0) (b i₀) S (32 * e) r π)
    (hS : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S x = t₀ + c * (8 * (x - 1 / 2))) (x : ℝ) {t : ℝ}
    (htt : |t| ≤ 1) :
    π (twistLift (r / 8) (x, t)) =
      StripSurgery.strip b φ i₀ t₀ c e twistedStrip i₀ (S x, e * (4 * r * t)) := by
  have hr := ht.radius_pos
  have hr32 : r ≤ 1 / 32 := by
    have h1 := ht.radius_le
    rw [abs_mul, h.abs_e, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h1
    linarith
  have hend : ∀ t s, 2 ≤ |t| → twistedStrip (t, s) = !₂[t, s / 4, 0] :=
    (isStripOn_twistedStrip Fin.elim0).flat
  obtain ⟨m, hm, hshift⟩ := ht.shift
  -- the period of `x`
  set k : ℤ := round (x - 1 / 2) with hk
  set y : ℝ := x - 1 / 2 - k with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round (x - 1 / 2)
  have hx' : |x - k - 1 / 2| = |y| := by
    rw [hy]
    congr 1
    ring
  -- the parameter across the band
  have hs1 : |e * (4 * r * t)| ≤ 1 := by
    rw [abs_mul, h.abs_e, one_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
    nlinarith [abs_nonneg t]
  -- the angle
  have hcos : Real.cos (turnAngle x) = Real.cos (twistAngle (8 * y)) := by
    rw [turnAngle, ← hk, ← hy, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (turnAngle x) = Real.sin (twistAngle (8 * y)) := by
    rw [turnAngle, ← hk, ← hy, Real.sin_add_int_mul_two_pi]
  -- reduction to the period around `1/2`
  have hlat : π (twistLift (r / 8) (x, t)) =
      π !₂[x - k, r / 8 * t * Real.cos (twistAngle (8 * y)),
        8 * (r / 8) * t * Real.sin (twistAngle (8 * y))] := by
    rw [ht.cover.2.2.2]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    ext j
    fin_cases j <;> simp [twistLift, hcos, hsin]
  have hSk : S x = S (x - k) + ((m * k : ℤ) : ℝ) := by
    have := apply_add_int_of_shift hshift k (x - k)
    rw [sub_add_cancel] at this
    rw [this]
    push_cast
    ring
  have hper : StripSurgery.strip b φ i₀ t₀ c e twistedStrip i₀ (S x, e * (4 * r * t)) =
      StripSurgery.strip b φ i₀ t₀ c e twistedStrip i₀ (S (x - k), e * (4 * r * t)) := by
    rw [hSk]
    exact apply_add_int_of_periodic (fun τ s => strip_add_one h twistedStrip i₀ τ s) _ _ _
  rw [hlat, hper]
  have hu : |r / 8 * t * Real.cos (twistAngle (8 * y))| ≤ r := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / 8)]
    have h1 := Real.abs_cos_le_one (twistAngle (8 * y))
    have h2 : r / 8 * |t| ≤ r / 8 := by nlinarith [abs_nonneg t]
    nlinarith [abs_nonneg t, abs_nonneg (Real.cos (twistAngle (8 * y)))]
  have hz : |8 * (r / 8) * t * Real.sin (twistAngle (8 * y))| ≤ r := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * (r / 8))]
    have h1 := Real.abs_sin_le_one (twistAngle (8 * y))
    have h2 : 8 * (r / 8) * |t| ≤ r := by nlinarith [abs_nonneg t]
    nlinarith [abs_nonneg t, abs_nonneg (Real.sin (twistAngle (8 * y)))]
  rcases le_or_gt |y| (5 / 16) with hwin | hwin
  · -- on the window of the ball
    have hSx : S (x - k) = t₀ + c * (8 * y) := by
      rw [hS (x - k) (by rw [hx']; exact hwin), hy]
      ring
    have hct : |c * (8 * y)| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := h.abs_c_lt
      nlinarith [abs_nonneg c, abs_nonneg y]
    have hco : coord t₀ c (S (x - k)) = 8 * y := by
      have := coord_apply h.c_ne t₀ hct 0
      rw [hSx]
      simpa using this
    have h8 : |8 * y| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hvec : alongFirst (fun _ => 0) (x - k) (r / 8 * t * Real.cos (twistAngle (8 * y)))
        (8 * (r / 8) * t * Real.sin (twistAngle (8 * y))) = twistedStrip (8 * y, 4 * r * t) := by
      have e1 : 8 * (x - k - 1 / 2) = 8 * y := by
        rw [hy]
        ring
      have e2 : 8 * (r / 8 * t * Real.cos (twistAngle (8 * y))) =
          4 * r * t / 4 * Real.cos (twistAngle (8 * y)) := by ring
      have e3 : (0 : ℝ) + 8 * (r / 8) * t * Real.sin (twistAngle (8 * y)) =
          4 * r * t / 4 * Real.sin (twistAngle (8 * y)) := by ring
      simp only [alongFirst, twistedStrip, e1, e2, e3]
    rw [strip_eq_of_le h hend (by rw [hco]; exact h8) hs1, hco,
      ht.adapted (x - k) _ _ (by rw [hx']; exact hwin) hu hz, ← mul_assoc, h.e_mul_e, one_mul,
      hvec]
  · -- off the window
    have h8 : 1 ≤ |8 * y| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    obtain ⟨hc1, hs0⟩ := cos_sin_twistAngle h8
    have hco : 5 / 2 < |coord t₀ c (S (x - k))| := by
      by_contra hle
      have hle' : |coord t₀ c (S (x - k))| ≤ 5 / 2 := not_lt.1 hle
      have h0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
      have h1 := ht.flat (x - k) 0 h0
      rw [mul_zero, h.apply_eq (hle'.trans (by norm_num)) (by simp)] at h1
      refine ht.notMem_innerCube (x - k) 0 0 (by rw [hx']; exact hwin) (by rw [hx']; exact hy2) ?_
      rw [h1]
      refine ⟨_, fun j => ?_, rfl⟩
      fin_cases j
      · simpa using hle'
      · simp
        norm_num
      · simp
        norm_num
    rw [strip_eq_of_gt h hend (by linarith), clamp_of_abs_le (hs1.trans (by norm_num)), hc1, hs0,
      mul_one, mul_zero]
    have hu' : |r / 8 * t| ≤ r := by simpa [hc1] using hu
    have h1 := ht.flat (x - k) (r / 8 * t) hu'
    have h2 : 32 * e * (r / 8 * t) = e * (4 * r * t) := by ring
    rw [h2] at h1
    exact h1


omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A band reparametrised along its core by a map onto the line, and across it by a sign, sweeps
out the same set. -/
private theorem bandSet_eq_of_reparam {g f : ℝ × ℝ → M} {S : ℝ → ℝ} (hS : Function.Surjective S)
    {e ρ : ℝ} (he : |e| = 1) (hgf : ∀ x t, |t| ≤ 1 → g (x, t) = f (S x, e * (ρ * t))) :
    bandSet (fun _ : Fin 1 => g) =
      bandSet fun _ : Fin 1 => fun q : ℝ × ℝ => f (q.1, ρ * q.2) := by
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, mul_one]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, S s, e * t, by rwa [abs_mul, he, one_mul], ?_⟩
    simp only
    rw [hgf s t ht]
    congr 2
    ring
  · rintro ⟨i, τ, t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := hS τ
    have ht' : |e * t| ≤ 1 := by rwa [abs_mul, he, one_mul]
    refine ⟨i, s, e * t, ht', ?_⟩
    simp only
    rw [hgf s (e * t) ht']
    congr 2
    linear_combination (ρ * t) * hee

/-- **The twist formula for the turning band of a tube.**  For an orientation-preserving tube
`π` with fibres the cosets of `ℤ e₀`, threading `T_N` along the image of the turning band is
`(-1)^N A^(N² + 2N)` times threading `T_N` along the image of the flat band, when `A^(4N) = 1` and
`A⁴ - 1` acts injectively on the skein module. -/
theorem thread_chebyshev_twistLift [T2Space M] (o : Manifold.Orientation I M) {R : Type*}
    [CommRing R] (A : Rˣ) {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {a : ℝ} (ha : a ≠ 0) {N : ℕ}
    (hN : (A : R) ^ (4 * N) = 1)
    (hreg : ∀ y : SkeinModule o R A, ((A : R) ^ 4 - 1) • y = 0 → y = 0) :
    threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => π (twistLift a p)) =
      ((-1) ^ N * (A : R) ^ (N ^ 2 + 2 * N)) •
        threadFamily o A (fun _ : Fin 1 => Chebyshev.C R N) (fun _ p => π (flatLift a p)) := by
  have hF := isBandFamilyMod_flatLift (a := a) ha
  have hF' := isBandFamilyMod_twistLift (a := a) ha
  have hθ : IsAngleSystem (fun _ : Fin 1 => turnAngle) fun _ => 1 :=
    ⟨fun _ => contDiff_turnAngle, fun _ τ => by simp [turnAngle_add_one]⟩
  obtain ⟨w, hw, hfb⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hF.isBandGermMod hθ
  have hFθ := hfb w hw le_rfl
  have hiso := hπ.isotopic_link_frameBand_of_inner_pos hF hF'
    (fun _ s => by simp [twistLift, flatLift]) hθ hw hFθ
    (fun i s => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact inner_coreField_twistLift_pos ha s)
  have key := thread_chebyshev_frameBand_of_isAngleSystem_one o A hπ ho hF
    (fun s => by simp [flatLift]) hθ hw hFθ hN hreg
  have e1 := threadLink_eq o A (Chebyshev.C R N) (hπ.isBandFamily hF')
    ((hπ.coe_link hF').trans (bandSet_comp π _).symm)
  have e2 := threadLink_eq o A (Chebyshev.C R N) (hπ.isBandFamily hFθ)
    ((hπ.coe_link hFθ).trans (bandSet_comp π _).symm)
  have e3 : (fun (i : Fin 1) (p : ℝ × ℝ) =>
      π (frameBand (fun _ : Fin 1 => flatLift a) w (fun _ => turnAngle) i p)) =
      fun _ p => π (frameBand (fun _ : Fin 1 => flatLift a) w (fun _ => turnAngle) 0 p) := by
    funext i p
    rw [Subsingleton.elim i 0]
  rw [← e1, threadLink_eq_of_isotopic o A _ hiso, e2, e3, key]

/-- **The twisted strip in an adapted tube.**  Let the band `b i₀` have a wide flat strip in the
ball `φ` and let `π` be a tube around it, adapted to the ball along the flat strip, which misses
the other bands.  If in every tube of every open subset threading `p` along the image of the
turning band is `μ` times threading `p` along the image of the flat band, then threading `p`
along the bands with the flat strip replaced by the twisted strip is `μ` times threading `p`
along the bands `b`. -/
theorem thread_strip_twistedStrip_eq_smul_of_isAdaptedTube [T2Space M] {R : Type*} [CommRing R]
    (A : Rˣ) (p : R[X]) {μ : R}
    (hμ : ∀ (U : TopologicalSpace.Opens M) (π : EuclideanSpace ℝ (Fin 3) → U) (a : ℝ),
      IsLatticeCover I π (AddSubgroup.zmultiples
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) →
      (Manifold.Orientation.euclidean 3).Preserves (o.restrictOpens U) π → a ≠ 0 →
      threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p) (fun _ q => π (twistLift a q)) =
        μ • threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p) (fun _ q => π (flatLift a q)))
    (h : IsWide I o b φ i₀ t₀ c e)
    (ht : IsAdaptedTube o φ (alongFirst fun _ => 0) (b i₀) S (32 * e) r π)
    (hS : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S x = t₀ + c * (8 * (x - 1 / 2)))
    (hπ : ∀ q i s t, i ≠ i₀ → |t| ≤ 1 → π q ≠ b i (s, t)) :
    threadFamily o A (fun _ => p) (StripSurgery.strip b φ i₀ t₀ c e twistedStrip) =
      μ • threadFamily o A (fun _ => p) b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₀.pos; omega⟩
  have hr := ht.radius_pos
  have hr32 : r ≤ 1 / 32 := by
    have h1 := ht.radius_le
    rw [abs_mul, h.abs_e, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h1
    linarith
  have ha : r / 8 ≠ 0 := by positivity
  obtain ⟨k, hk, hshift⟩ := ht.shift
  have hSsurj := surjective_of_shift ht.contDiff.continuous hk hshift
  -- the other bands and their complement
  have hrest : IsBandFamily I fun j => b (i₀.succAbove j) :=
    h.isBandFamily.reindex Fin.succAbove_right_injective
  set Lrest : FramedLink I M := ⟨bandSet fun j => b (i₀.succAbove j), m, _, hrest, rfl⟩
    with hLrest
  set U : TopologicalSpace.Opens M := ⟨(Lrest : Set M)ᶜ, Lrest.isClosed_coe.isOpen_compl⟩ with hU
  have hπU : ∀ q, π q ∈ U := by
    rintro q ⟨j, s, t, ht', hq⟩
    exact hπ q _ s t (Fin.succAbove_ne i₀ j) ht' hq.symm
  have hπUc := CoreTube.isLatticeCover_codRestrict ht.cover U hπU
  have hoU := CoreTube.preserves_codRestrict ht.cover.1 ht.preserves U hπU
  have hrel := hμ U _ (r / 8) hπUc hoU ha
  have hF0 := hπUc.isBandFamily (isBandFamilyMod_flatLift ha)
  have hF1 := hπUc.isBandFamily (isBandFamilyMod_twistLift ha)
  have hsub := contMDiff_subtype_val (n := ∞) (I := I) (U := U)
  have hdisj : Disjoint (range (Subtype.val : U → M)) (bandSet fun j => b (i₀.succAbove j)) := by
    rw [Subtype.range_coe_subtype]
    exact disjoint_left.2 fun x hxU hx => hxU hx
  -- the linear map of the other bands
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_thread_append (o := o.restrictOpens U) (o' := o) (R := R)
    (A := A) hsub Subtype.val_injective (o.restrictOpens_preserves U) hrest hdisj (fun _ => p)
  have hΛ0 := hΛ 1 _ (fun _ => p) hF0
  have hΛ1 := hΛ 1 _ (fun _ => p) hF1
  have hconst : Fin.append (fun _ : Fin 1 => p) (fun _ : Fin m => p) = fun _ => p := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [hconst] at hΛ0 hΛ1
  have hc0 := (hF0.comp_append hsub Subtype.val_injective (o.restrictOpens_preserves U) hrest
    hdisj).1
  have hc1 := (hF1.comp_append hsub Subtype.val_injective (o.restrictOpens_preserves U) hrest
    hdisj).1
  -- the band `i₀` made thinner
  set ρ : Fin (m + 1) → ℝ := fun i => if i = i₀ then 4 * r else 1 with hρ
  have hρpos : ∀ i, 0 < ρ i := fun i => by
    simp only [hρ]
    split_ifs
    · positivity
    · norm_num
  have hρle : ∀ i, ρ i ≤ 1 := fun i => by
    simp only [hρ]
    split_ifs
    · linarith
    · norm_num
  have hρ0 : ρ i₀ = 4 * r := by simp [hρ]
  have hρj : ∀ j, ρ (i₀.succAbove j) = 1 := fun j => by simp [hρ, Fin.succAbove_ne]
  have hstrip : IsBandFamily I (StripSurgery.strip b φ i₀ t₀ c e twistedStrip) := by
    have hs := isBandFamily_surgery h (isStripOn_twistedStrip Fin.elim0)
    have := hs.reindex (σ := Fin.castAdd 0) (Fin.castAdd_injective _ _)
    simpa only [surgery_castAdd] using this
  -- the sets swept out
  have hset0 : bandSet (fun i (q : ℝ × ℝ) => b i (q.1, ρ i * q.2)) =
      bandSet (Fin.append (fun (_ : Fin 1) (q : ℝ × ℝ) =>
        ((⟨π (flatLift (r / 8) q), hπU _⟩ : U) : M)) fun j => b (i₀.succAbove j)) := by
    rw [bandSet_append, bandSet_eq_union_succAbove _ i₀]
    congr 1
    · rw [hρ0]
      exact (bandSet_eq_of_reparam hSsurj h.abs_e fun x t htt => apply_flatLift ht x htt).symm
    · congr 1
      funext j q
      rw [hρj, one_mul]
  have hset1 : bandSet (fun i (q : ℝ × ℝ) =>
        StripSurgery.strip b φ i₀ t₀ c e twistedStrip i (q.1, ρ i * q.2)) =
      bandSet (Fin.append (fun (_ : Fin 1) (q : ℝ × ℝ) =>
        ((⟨π (twistLift (r / 8) q), hπU _⟩ : U) : M)) fun j => b (i₀.succAbove j)) := by
    rw [bandSet_append, bandSet_eq_union_succAbove _ i₀]
    congr 1
    · rw [hρ0]
      exact (bandSet_eq_of_reparam hSsurj h.abs_e
        fun x t htt => apply_twistLift h ht hS x htt).symm
    · ext x
      constructor
      · rintro ⟨j, s, t, ht', rfl⟩
        refine ⟨j, s, t, ht', ?_⟩
        simp only
        rw [hρj, one_mul, strip_eq_of_ne (Fin.succAbove_ne i₀ j),
          clamp_of_abs_le (ht'.trans (by norm_num))]
      · rintro ⟨j, s, t, ht', rfl⟩
        refine ⟨j, s, t, ht', ?_⟩
        simp only
        rw [hρj, one_mul, strip_eq_of_ne (Fin.succAbove_ne i₀ j),
          clamp_of_abs_le (ht'.trans (by norm_num))]
  calc threadFamily o A (fun _ => p) (StripSurgery.strip b φ i₀ t₀ c e twistedStrip)
      = threadFamily o A (fun _ => p) (fun i (q : ℝ × ℝ) =>
          StripSurgery.strip b φ i₀ t₀ c e twistedStrip i (q.1, ρ i * q.2)) :=
        (thread_comp_mul_snd hstrip hρpos hρle _).symm
    _ = Λ (threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p)
          fun _ q => (⟨π (twistLift (r / 8) q), hπU _⟩ : U)) := by
        rw [hΛ1]
        exact thread_const_eq_of_bandSet_eq o A hc1
          (isBandFamily_comp_mul_snd hstrip hρpos hρle) hset1.symm p
    _ = μ • Λ (threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p)
          fun _ q => (⟨π (flatLift (r / 8) q), hπU _⟩ : U)) := by
        rw [hrel, map_smul]
    _ = μ • threadFamily o A (fun _ => p) (fun i (q : ℝ × ℝ) => b i (q.1, ρ i * q.2)) := by
        rw [hΛ0]
        exact congrArg (μ • ·) (thread_const_eq_of_bandSet_eq o A
          (isBandFamily_comp_mul_snd h.isBandFamily hρpos hρle) hc0 hset0 p)
    _ = μ • threadFamily o A (fun _ => p) b := by
        rw [thread_comp_mul_snd h.isBandFamily hρpos hρle]

end Skein.KCF
