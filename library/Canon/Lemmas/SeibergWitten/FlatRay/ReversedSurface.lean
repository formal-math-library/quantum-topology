/-
Solutions near the zeros of a field that the field runs into.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.NearSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# Positions and phases near the zeros of a field, backwards

Half of the zeros of a field have a ray that runs out of them, and half of them one that runs into
them. If the time runs backwards and the frame of the three-manifold is the opposite one, then
solutions stay solutions, and the field runs the other way. So the second zeros are like the first.

## Main results

* `SeibergWitten.VortexSurface.HasZeroLimitOver.reverse`: solutions read backwards.
* `SeibergWitten.MovingField.exists_isNearOver_reversed`,
  `SeibergWitten.MovingField.exists_hasPhaseNear_reversed`: positions and phases.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open FurtherProofs.InstantonKnot (cylinderFrame)
open SeibergWitten.MovingPath SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem contMDiff_neg_time :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
  (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The velocity of a path read backwards. -/
private theorem timeDeriv_reverseField_eq (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) :
    timeDeriv 1 (reverseField z) t = -oppositeField (timeDeriv 1 z (-t)) :=
  (congrFun (timeDeriv_turnPath 1 fun s => z (-s)) t).trans
    (congrArg oppositeField (timeDeriv_comp_neg z t))

variable [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} (h : AreOpposite e e' u u' 0 0)
include h

/-- Solutions over a part of the three-manifold, read backwards. -/
theorem VortexSurface.HasZeroLimitOver.reverse [MeasurableSpace Y] [BorelSpace Y] {O : Set Y}
    {E : ℝ} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : HasZeroLimitOver he u O E r W σ z) :
    HasZeroLimitOver he' u' O E r (fun i t => W i (-t)) (fun t => σ (-t))
      fun i => reverseField (z i) where
  eventually_flow := by
    filter_upwards [hz.eventually_flow] with i hi
    refine ⟨⟨(hi.1.1.comp contMDiff_neg_time).neg, hi.1.2.comp contMDiff_neg_time⟩,
      fun t y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hi.2 (-t) y hy
    rw [timeDeriv_reverseField_eq, reverseField,
      (areOpposite_form h (W i (-t))).gradient he he']
    simp [oppositeField, h1, h2]
  eventually_integral_le := by
    filter_upwards [hz.eventually_integral_le] with i hi S
    have h1 (w : MonopoleFloer.Field Y) (y : Y) :
        ‖extendedSection ((0, -oppositeField w) : Extended Y) y‖ ^ 2 =
          ‖extendedSection ((0, w) : Extended Y) y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_extendedSection,
        inner_extendedSection]
      simp [oppositeField]
    simp only [timeDeriv_reverseField_eq, h1, h.frameVolume he]
    refine (intervalIntegral.integral_comp_neg fun t => ∫ y,
      ‖extendedSection ((0, timeDeriv 1 (z i) t) : Extended Y) y‖ ^ 2 ∂frameVolume e).trans_le ?_
    rw [neg_neg]
    exact hi S
  eventually_isVacuumOff δ hδ :=
    (hz.eventually_isVacuumOff δ hδ).mono fun _ hi t => hi (-t)

/-- Zeros of solutions read backwards. -/
theorem MovingPath.zeroSet_reverseField (W : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    zeroSet he' u' (fun t => W (-t)) (reverseField z) =
      {p | (-p.1, p.2) ∈ zeroSet he u W z} := by
  simp only [zeroSet, alphaField, h.direction he he']
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Distances do not change if the time runs backwards. -/
theorem VortexPosition.IsWithin.reverse {ρ : ℝ} {p q : ℝ × Y} (hp : IsWithin e ρ p q) :
    IsWithin e' ρ (-p.1, p.2) (-q.1, q.2) := fun f hf hd => by
  refine hp (fun t => f (-t)) (hf.comp contMDiff_neg_time) fun t y a => ?_
  rw [pathDeriv_neg_time h.symm, abs_neg]
  exact hd (-t) y a

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives along the frame of the product with the line, if the time runs backwards. -/
private theorem frameDeriv_neg_time {g : ℝ × Y → ℂ} {p : ℝ × Y}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) g (-p.1, p.2)) (k : Fin 4) :
    frameDeriv (cylinderFrame e') k (fun p => g (-p.1, p.2)) p =
      -frameDeriv (cylinderFrame e) k g (-p.1, p.2) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (-p.1, p.2)) p
      ((-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    (hasMFDerivAt_fst p).neg.prodMk (hasMFDerivAt_snd p)
  have h2 := (hg.hasMFDerivAt.comp p h1).mfderiv
  have h3 : ((-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (cylinderFrame e' k p) =
        -(cylinderFrame e k (-p.1, p.2) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    obtain rfl := h.frame
    refine Fin.cases ?_ (fun i => ?_) k
    · exact Prod.ext rfl neg_zero.symm
    · exact Prod.ext rfl rfl
  refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => L (cylinderFrame e' k p))
    h2).trans ?_
  refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) g (-p.1, p.2)) h3).trans ?_
  exact map_neg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) g (-p.1, p.2)) _

/-- Phases between solutions read backwards. -/
theorem VortexPosition.HasPhaseNear.reverse {K X δ s : ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
    {p : ℝ × Y} (hp : HasPhaseNear he u K X δ s z z' p) :
    HasPhaseNear he' u' K X δ s (reverseField z) (reverseField z') (-p.1, p.2) where
  exists_phase := by
    obtain ⟨g, hg⟩ := hp.exists_phase
    refine ⟨fun p => g (-p.1, p.2), fun q hq => ?_⟩
    have h1 := hg (-q.1, q.2) (by simpa using hq.reverse h.symm)
    refine ⟨h1.contMDiffAt.comp q (contMDiff_neg_time q), h1.norm_eq_one, ?_, fun k => ?_⟩
    · rw [h.direction he he']
      exact h1.norm_sub_le
    · have h2 : halfDifference (reverseField z) (reverseField z') k q =
          -halfDifference z z' k (-q.1, q.2) := by
        refine Fin.cases neg_zero.symm (fun i => ?_) k
        show (-(z (-q.1)).1 q.2 i - -(z' (-q.1)).1 q.2 i) / 2 =
          -(((z (-q.1)).1 q.2 i - (z' (-q.1)).1 q.2 i) / 2)
        ring
      rw [frameDeriv_neg_time h (h1.contMDiffAt.mdifferentiableAt (by simp)), h2, ofReal_neg,
        neg_mul, neg_mul, neg_sub_neg, norm_sub_rev]
      exact h1.norm_frameDeriv_sub_le k
  exists_le_norm := by
    obtain ⟨q, hq, h1⟩ := hp.exists_le_norm
    refine ⟨(-q.1, q.2), hq.reverse h, h1.trans_eq ?_⟩
    simp [reverseField, oppositeField]
  norm_le := by
    refine le_trans (le_of_eq ?_) hp.norm_le
    simp [reverseField, oppositeField]

end SeibergWitten

namespace SeibergWitten.MovingField

section Coordinates

variable {Y : Type*} (f : ℝ × ℂ → Y)

/-- Sets in coordinates, if the plane is turned over. -/
private theorem image_conj (P : ℝ → ℝ → Prop) :
    (fun p : ℝ × ℂ => f (p.1, conj p.2)) '' {p | P p.1 ‖p.2‖} = f '' {p | P p.1 ‖p.2‖} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, conj p.2), by simpa using hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, conj p.2), by simpa using hp, by simp⟩

private theorem conj_mem_ball {R : ℝ} {p : ℝ × ℂ} (hp : p ∈ ball 0 R) :
    (p.1, conj p.2) ∈ ball (0 : ℝ × ℂ) R := by
  simpa [Prod.norm_def] using hp

private theorem image_conj_ball_subset (R : ℝ) :
    (fun p : ℝ × ℂ => f (p.1, conj p.2)) '' ball 0 R ⊆ f '' ball 0 R := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, conj_mem_ball hp, rfl⟩

/-- Points near a surface, if the time runs backwards. -/
private theorem isNearOver_neg {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)} {A : Set Y} {H : ℝ}
    {Z S : Set (ℝ × Y)} (h : IsNearOver κ A H Z S) :
    IsNearOver κ A H {p | (-p.1, p.2) ∈ Z} {p | (-p.1, p.2) ∈ S} := fun p hp hA => by
  obtain ⟨q, hq, h1⟩ := h (-p.1, p.2) hp hA
  refine ⟨(-q.1, q.2), by simpa using hq, h1.trans' (le_of_eq ?_)⟩
  simp only [Prod.dist_eq]
  congr 1
  rw [← dist_neg_neg, neg_neg]

end Coordinates

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = -(r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {S : Set (ℝ × Y)} (hS : ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 → ((t, f p) ∈ S ↔ p.2 = 0)) {E : ℝ}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
include hf in
/-- Coordinates in the opposite frame. -/
private theorem isFlatRegion_conj : IsFlatRegion (fun i y => -e i y) (-v) (-m) (ball 0 R)
    fun p => f (p.1, conj p.2) := by
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap conjCLE.toContinuousLinearMap
  have h1 : MapsTo L (ball 0 R) (ball 0 R) := fun p hp => conj_mem_ball hp
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ L := L.contMDiff
  refine ⟨isOpen_ball, hf.contMDiffOn.comp h2.contMDiffOn h1, by simpa using hf.dotProduct_line,
    by simpa using hf.dotProduct_plane, by simpa using hf.dotProduct_eq_zero, fun p hp q => ?_⟩
  have h3 := ((hf.contMDiffAt (h1 hp)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    L.hasMFDerivAt
  refine (congrArg (fun N : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => N q) h3.mfderiv).trans
    ((hf.mfderiv_apply (L p) (h1 hp) (L q)).trans (Finset.sum_congr rfl fun k _ => ?_))
  rw [smul_neg, ← neg_smul]
  refine congrArg (· • e k (f (L p))) ?_
  simp [L]
  ring

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
include hf hi hw hW hσ hS in
/-- In the opposite frame the field runs out of the zero. -/
private theorem reversed :
    InjOn (fun p : ℝ × ℂ => f (p.1, conj p.2)) (ball 0 R) ∧
      IsFlatFrame (-v) n 1 (imQ (-m)) (imQ m * w) ∧
      (∀ i t, ∀ p ∈ ball (0 : ℝ × ℂ) R, W i (-t) (f (p.1, conj p.2)) = (r i * a) •
        ((c * p.1 ^ 3) • -v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • -m - p.2.im • (-v ⨯₃ -m))) ∧
      (∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
        η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ (-t) (f (p.1, conj p.2))‖) ∧
      ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R, 0 < p.1 →
        ((t, f (p.1, conj p.2)) ∈ {p : ℝ × Y | (-p.1, p.2) ∈ S} ↔ p.2 = 0) := by
  have h0 : v ⬝ᵥ m = 0 := hf.dotProduct_eq_zero
  refine ⟨fun p hp q hq h => ?_, ?_, fun i t p hp => ?_, fun η hη => ?_, fun t p hp h1 => ?_⟩
  · have h1 := hi (conj_mem_ball hp) (conj_mem_ball hq) h
    exact Prod.ext (Prod.ext_iff.1 h1).1 ((starRingEnd ℂ).injective (Prod.ext_iff.1 h1).2)
  · refine ⟨by simpa using hw.direction, hw.spinorDirection, norm_one, ?_, ?_, ?_, ?_, ?_⟩
    · rw [imQ_neg, norm_neg, hw.norm_normal]
    · rw [norm_mul, hw.norm_normal, hw.norm_spinor, one_mul]
    · rw [imQ_neg, inner_neg_right, hw.inner_eq, neg_zero]
    · rw [imQ_neg, imQ_neg, neg_mul, inner_neg_neg, hw.inner_mul_eq]
    · have h1 : imQ v * imQ m = -(imQ m * imQ v) := by
        rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, dotProduct_comm m, h0, ← cross_anticomm, imQ_neg]
        simp
      rw [imQ_neg, neg_mul, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc, hw.imQ_mul, mul_assoc]
  · rw [hW i (-t) _ (conj_mem_ball hp)]
    simp
    module
  · obtain ⟨δ, hδ, h1⟩ := hσ η hη
    exact ⟨δ, hδ, fun t p hp h2 => h1 (-t) _ (conj_mem_ball hp) (by simpa using h2)⟩
  · exact (hS (-t) _ (conj_mem_ball hp) h1).trans (by simp)

include hf hR hi hw hu hn ha hc hr hW hσ hκ hS

/-- **Positions near a zero of the field** that the field runs into: the zeros of solutions are as
near to the surface as where they go out, up to a factor. -/
theorem exists_isNearOver_reversed {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ C : ℝ, ∀ A, IsCompact A → f 0 ∉ A → ∀ η > 0,
      ∃ H₀ > 0, ∀ᶠ i in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
        IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) H
          (zeroSet he u (W i) (z i)) S →
        IsNearOver κ (A ∩ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l}) (C * H + η / √(r i))
          (zeroSet he u (W i) (z i)) S := by
  have h : AreOpposite e (fun i y => -e i y) u (fun y => -u y) 0 0 :=
    ⟨rfl, rfl, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  have he' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun he
  have hd := h.direction he he'
  obtain ⟨h1, h2, h3, h4, h5⟩ := reversed hf hi hw hW hσ hS
  obtain ⟨l₀, hl₀, h6⟩ := exists_isNearOver_zero (isFlatRegion_conj hf) hR h1 h2 (by rwa [hd])
    (fun q hq => by rw [hd, hn _ (conj_mem_ball hq)]) ha hc hr h3 h4 hκ h5
    ((hz.reverse h (he' := he')).mono (image_conj_ball_subset f R))
  refine ⟨l₀, hl₀, fun l hl hl' => ?_⟩
  obtain ⟨C, h8⟩ := h6 l hl hl'
  refine ⟨C, fun A hA h0 η hη => ?_⟩
  obtain ⟨H₀, hH₀, h9⟩ := h8 A hA (by simpa [Prod.mk_zero_zero] using h0) η hη
  refine ⟨H₀, hH₀, ?_⟩
  filter_upwards [h9] with i hi H hH hH' hZ
  have h10 := hi H hH hH'
  rw [zeroSet_reverseField h (he := he), image_conj f fun x y => l / 2 ≤ x ∧ x ≤ l ∧ y ≤ 2 * l,
    image_conj f fun x y => |x| ≤ l / 2 ∧ y ≤ l] at h10
  simpa using isNearOver_neg (h10 (isNearOver_neg hZ))

/-- **Phases near a zero of the field** that the field runs into, for two solutions whose zeros go
out near the surface. -/
theorem exists_hasPhaseNear_reversed {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j, HasZeroLimitOver he u (f '' ball 0 R) E r W σ (z j)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ →
      (∀ j, ∀ η > 0, ∀ᶠ i in atTop,
        IsNearOver κ (f '' {p | l / 2 ≤ p.1 ∧ p.1 ≤ l ∧ ‖p.2‖ ≤ 2 * l}) (η / √(r i))
          (zeroSet he u (W i) (z j i)) S) →
      ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ i in atTop, ∀ t,
        ∀ y ∈ f '' {p | |p.1| ≤ l / 2 ∧ ‖p.2‖ ≤ l},
          HasPhaseNear he u K X δ (localScale (W i) (r i) t y) (z 0 i) (z 1 i) (t, y) := by
  have h : AreOpposite e (fun i y => -e i y) u (fun y => -u y) 0 0 :=
    ⟨rfl, rfl, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  have he' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun he
  have hd := h.direction he he'
  obtain ⟨h1, h2, h3, h4, h5⟩ := reversed hf hi hw hW hσ hS
  obtain ⟨l₀, hl₀, h6⟩ := exists_hasPhaseNear_of_isNearOver (isFlatRegion_conj hf) hR h1 h2
    (by rwa [hd]) (fun q hq => by rw [hd, hn _ (conj_mem_ball hq)]) ha hc hr h3 h4 hκ h5
    (z := fun j i => reverseField (z j i))
    (fun j => ((hz j).reverse h (he' := he')).mono (image_conj_ball_subset f R))
  refine ⟨l₀, hl₀, fun l hl hl' hZ => ?_⟩
  obtain ⟨K, h7⟩ := h6 l hl hl' fun j η hη => by
    filter_upwards [hZ j η hη] with i hi
    rw [image_conj f fun x y => l / 2 ≤ x ∧ x ≤ l ∧ y ≤ 2 * l, zeroSet_reverseField h (he := he)]
    exact isNearOver_neg hi
  refine ⟨K, fun δ X hδ hX => ?_⟩
  filter_upwards [h7 δ X hδ hX] with i hi t y hy
  have h8 := (hi (-t) y (by rwa [image_conj f fun x y => |x| ≤ l / 2 ∧ y ≤ l])).reverse h.symm
    (he' := he)
  have h9 (z : ℝ → MonopoleFloer.Field Y) : reverseField (reverseField z) = z :=
    funext fun t => by simp [reverseField]
  simpa [localScale, h9] using h8

end SeibergWitten.MovingField
