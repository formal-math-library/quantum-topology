/-
The band of a sum at two balls.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.BallSum

/-!
# The band of a sum at two balls

Off the link and the two open balls the solid tori of the two points go onto the part of the
complement of the new link that is missed by the rest of the manifold.  It is connected: each
solid torus less its core and the open balls is, and the two spheres have one image.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.BallSum.band`: the solid tori less their cores and the balls.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.mem_image_band_iff`: its image.
* `SeibergWitten.TorsionSide.BallCut.BallSum.isConnected_image_band`: it is connected.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

theorem abs_fst_le_of_sizeSq_le {X : ℝ × ℂ} (h : sizeSq X ≤ 1) : |X.1| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by
    have h' : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := h
    nlinarith [sq_nonneg ‖X.2‖])

theorem norm_snd_le_of_sizeSq_le {X : ℝ × ℂ} (h : sizeSq X ≤ 1) : ‖X.2‖ ≤ 1 := by
  have h' : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := h
  nlinarith [norm_nonneg X.2, sq_nonneg X.1]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

namespace BallSum

variable (S : BallSum T o L' oY)

/-- The two open unit balls. -/
def openBalls : Set M :=
  ⋃ k, ballChart T (S.comp k) (S.base k) S.size '' {X | sizeSq X < 1}

/-- The solid tori of the two points less their cores and the two open balls. -/
def band : Set M :=
  (⋃ k, T (S.comp k) '' {p | p.2 ≠ 0}) \ S.openBalls

/-- The two closed unit balls are disjoint and their coordinates injective. -/
theorem ballChart_inj {k k' : Fin 2} {X X' : ℝ × ℂ} (hX : sizeSq X ≤ 1) (hX' : sizeSq X' ≤ 1)
    (h : ballChart T (S.comp k) (S.base k) S.size X =
      ballChart T (S.comp k') (S.base k') S.size X') : k = k' ∧ X = X' := by
  obtain ⟨hc, h2, z, hz⟩ := T.injective h
  have h1 := abs_le.1 (abs_fst_le_of_sizeSq_le hX)
  have h1' := abs_le.1 (abs_fst_le_of_sizeSq_le hX')
  have hd : |S.size * X'.1 - S.size * X.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [S.size_le, S.size_pos]
  have key : k = k' := by
    by_contra hkk
    fin_cases k <;> fin_cases k' <;> simp at hkk hc hz
    · have h3 := S.apart hc z
      rw [show S.base 1 - S.base 0 + (z : ℝ) * (2 * Real.pi) = S.size * X.1 - S.size * X'.1 by
        linarith, abs_sub_comm] at h3
      linarith
    · have h3 := S.apart hc.symm (-z)
      push_cast at h3
      rw [show S.base 1 - S.base 0 + -(z : ℝ) * (2 * Real.pi) = S.size * X'.1 - S.size * X.1 by
        linarith] at h3
      linarith
  subst key
  refine ⟨rfl, Prod.ext ?_ (smul_right_injective ℂ S.size_pos.ne' h2)⟩
  have hz0 : z = 0 := by
    have hπ := Real.pi_gt_three
    have h3 : |(z : ℝ) * (2 * Real.pi)| ≤ 1 := by
      rw [← hz, show S.base k + S.size * X.1 - (S.base k + S.size * X'.1) =
        S.size * X.1 - S.size * X'.1 by ring, abs_sub_comm]
      exact hd
    have h4 : |(z : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [abs_nonneg (z : ℝ)]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  subst hz0
  rw [Int.cast_zero, zero_mul] at hz
  exact mul_left_cancel₀ S.size_pos.ne' (by linarith)

/-- The exterior of the two closed balls is off the closed first and the open second. -/
theorem outside_subset_domain :
    S.outside ⊆ (ballChart T (S.comp 0) (S.base 0) S.size '' {X | sizeSq X ≤ 1} ∪
      ballChart T (S.comp 1) (S.base 1) S.size '' {X | sizeSq X < 1})ᶜ := by
  rintro x hx (h | ⟨X, hX, rfl⟩)
  · exact hx (mem_iUnion.2 ⟨0, h⟩)
  · exact hx (mem_iUnion.2 ⟨1, X, (show sizeSq X < 1 from hX).le, rfl⟩)

/-- The balls of half the size lie in the open balls. -/
theorem notMem_halfBalls {x : M} (hx : x ∉ S.openBalls) :
    x ∉ ⋃ k, ballChart T (S.comp k) (S.base k) S.size '' {X | sizeSq X ≤ 1 / 4} := fun h => by
  obtain ⟨k, X, hX, rfl⟩ := mem_iUnion.1 h
  exact hx (mem_iUnion.2 ⟨k, X, (show sizeSq X ≤ 1 / 4 from hX).trans_lt (by norm_num), rfl⟩)

/-- Off the solid tori of the two points the balls are missed. -/
theorem compl_tori_subset_outside : (⋃ k, range (T (S.comp k)))ᶜ ⊆ S.outside := fun x hx => by
  by_contra h
  obtain ⟨k, p, -, rfl⟩ := mem_iUnion.1 (S.compl_outside_subset h)
  exact hx (mem_iUnion.2 ⟨k, p, rfl⟩)

/-- The band goes into the complement of the new link. -/
theorem apply_mem_complement_of_mem_band [T2Space M] [T2Space Y] {x : M} (hx : x ∈ S.band) :
    S.toFun x ∈ L'.complement := by
  refine (Link.mem_complement L' _).2 fun i t e => ?_
  obtain ⟨hx, hb⟩ := hx
  obtain ⟨k, ⟨a, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, u, hu⟩ := mem_iUnion.1
    ((S.mem_carrier_iff _ (S.notMem_halfBalls hb)).1 (mem_iUnion.2 ⟨i, t, e⟩))
  rw [← T.core j u] at hu
  exact hw (T.injective hu).2.1.symm

/-- The solid tori less the open balls do not meet the rest of the manifold in the sum. -/
theorem apply_ne_of_notMem_tori {x a : M} (hxT : x ∈ ⋃ k, range (T (S.comp k)))
    (hxB : x ∉ S.openBalls) (ha : a ∉ ⋃ k, range (T (S.comp k))) :
    S.toFun a ≠ S.toFun x := by
  intro e'
  have had := S.outside_subset_domain (S.compl_tori_subset_outside ha)
  obtain ⟨k, p, hp⟩ := mem_iUnion.1 hxT
  by_cases hx : x ∈ ballChart T (S.comp 0) (S.base 0) S.size '' {X | sizeSq X ≤ 1}
  · obtain ⟨X, hX, rfl⟩ := hx
    have hX1 : sizeSq X = 1 := le_antisymm hX (not_lt.1 fun h =>
      hxB (mem_iUnion.2 ⟨0, X, h, rfl⟩))
    have hX' : sizeSq (invertBall X) = 1 := by
      rw [invertBall, hX1, inv_one, one_smul]
      show (-X.1) ^ 2 + ‖X.2‖ ^ 2 = 1
      rw [neg_sq]
      exact hX1
    have e1 := S.apply_invert X (by rw [hX1]; norm_num) (by rw [hX1]; norm_num)
    refine ha (mem_iUnion.2 ⟨1, ?_⟩)
    rw [show a = ballChart T (S.comp 1) (S.base 1) S.size (invertBall X) from S.injOn had ?_
      (e'.trans e1)]
    · exact ⟨_, rfl⟩
    rintro (⟨Z, hZ, hZ'⟩ | ⟨Z, hZ, hZ'⟩)
    · exact absurd (S.ballChart_inj hZ hX'.le hZ').1 (by decide)
    · obtain ⟨-, rfl⟩ := S.ballChart_inj (show sizeSq Z < 1 from hZ).le hX'.le hZ'
      exact absurd hX' (ne_of_lt hZ)
  · refine ha (mem_iUnion.2 ⟨k, p, hp.trans (S.injOn ?_ had e'.symm)⟩)
    rintro (h | ⟨X, hX, hX'⟩)
    · exact hx h
    · exact hxB (mem_iUnion.2 ⟨1, X, hX, hX'⟩)

/-- **The image of the band** is what the complement of the new link has outside the image of the
rest of the manifold. -/
theorem mem_image_band_iff [T2Space M] [T2Space Y] (y : L'.complement) :
    (y : Y) ∈ S.toFun '' S.band ↔ (y : Y) ∉ S.toFun '' (⋃ k, range (T (S.comp k)))ᶜ := by
  constructor
  · rintro ⟨x, ⟨hxT, hxB⟩, e⟩ ⟨a, ha, e'⟩
    exact S.apply_ne_of_notMem_tori (iUnion_mono (fun _ => image_subset_range _ _) hxT) hxB ha
      (e'.trans e.symm)
  · intro hy
    obtain ⟨x, hx, e⟩ := S.surjOn (mem_univ (y : Y))
    have hxB : x ∉ S.openBalls := fun h => by
      obtain ⟨k, X, hX, rfl⟩ := mem_iUnion.1 h
      fin_cases k
      · exact hx (Or.inl ⟨X, (show sizeSq X < 1 from hX).le, rfl⟩)
      · exact hx (Or.inr ⟨X, hX, rfl⟩)
    obtain ⟨k, ⟨a, w⟩, rfl⟩ :=
      mem_iUnion.1 (not_not.1 fun h : x ∉ ⋃ k, range (T (S.comp k)) => hy ⟨x, h, e⟩)
    refine ⟨_, ⟨mem_iUnion.2 ⟨k, (a, w), fun hw : w = 0 => ?_, rfl⟩, hxB⟩, e⟩
    subst hw
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((S.mem_carrier_iff _ (S.notMem_halfBalls hxB)).2
      (mem_iUnion.2 ⟨S.comp k, a, (T.core _ _).symm⟩))
    exact (Link.mem_complement L' _).1 y.2 i t (ht.trans e)

/-- The punctured solid torus of a point less the open balls, in coordinates. -/
private theorem isPreconnected_bandCoord (k : Fin 2) :
    IsPreconnected {p : ℝ × ℂ | p.2 ≠ 0 ∧ T (S.comp k) p ∉ S.openBalls} := by
  set P := {p : ℝ × ℂ | p.2 ≠ 0 ∧ T (S.comp k) p ∉ S.openBalls} with hP
  have hδ := S.size_pos
  -- going outwards misses the balls
  have hout : ∀ (a : ℝ) (w : ℂ), (a, w) ∈ P → ∀ c : ℝ, 1 ≤ c → (a, c • w) ∈ P := by
    intro a w hp c hc
    refine ⟨smul_ne_zero (zero_lt_one.trans_le hc).ne' hp.1, fun h => ?_⟩
    obtain ⟨k', X, hX, hXe⟩ := mem_iUnion.1 h
    obtain ⟨hi, hw, z, hz⟩ := T.injective hXe
    refine hp.2 (mem_iUnion.2 ⟨k', (X.1, c⁻¹ • X.2), ?_, T.apply_eq_iff.2 ⟨hi, ?_, z, hz⟩⟩)
    · have hX' : X.1 ^ 2 + ‖X.2‖ ^ 2 < 1 := hX
      show X.1 ^ 2 + ‖c⁻¹ • X.2‖ ^ 2 < 1
      have : ‖c⁻¹ • X.2‖ ≤ ‖X.2‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hc)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)
      nlinarith [norm_nonneg (c⁻¹ • X.2)]
    · rw [smul_comm, hw, smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hc).ne', one_smul]
  -- far from the core there are no balls
  set Q := {p : ℝ × ℂ | S.size ≤ ‖p.2‖} with hQ
  have hQP : Q ⊆ P := by
    rintro ⟨a, w⟩ (hw : S.size ≤ ‖w‖)
    refine ⟨fun e : w = 0 => ?_, fun h => ?_⟩
    · rw [e, norm_zero] at hw
      linarith
    obtain ⟨k', X, hX, hXe⟩ := mem_iUnion.1 h
    obtain ⟨-, h2, -⟩ := T.injective hXe
    have hX' : X.1 ^ 2 + ‖X.2‖ ^ 2 < 1 := hX
    rw [← h2, norm_smul, Real.norm_of_nonneg hδ.le] at hw
    have : ‖X.2‖ < 1 := by nlinarith [norm_nonneg X.2, sq_nonneg X.1]
    nlinarith
  have hQc : IsPreconnected Q := by
    have e : Q = (fun p : ℝ × (ℝ × ℝ) =>
        (p.1, p.2.1 • Complex.exp (p.2.2 * Complex.I))) '' (univ ×ˢ Ici S.size ×ˢ univ) := by
      ext ⟨a, w⟩
      constructor
      · intro hw
        refine ⟨(a, ‖w‖, Complex.arg w), ⟨mem_univ _, hw, mem_univ _⟩, Prod.ext rfl ?_⟩
        show ‖w‖ • Complex.exp (Complex.arg w * Complex.I) = w
        rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨⟨a', c, θ⟩, ⟨-, hc, -⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        show S.size ≤ ‖_‖
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (hδ.le.trans hc)]
        exact hc
    rw [e]
    exact (isPreconnected_univ.prod (isPreconnected_Ici.prod isPreconnected_univ)).image _
      (by fun_prop)
  refine isPreconnected_of_forall ((0, (S.size : ℂ)) : ℝ × ℂ) fun p hp => ?_
  obtain ⟨a, w⟩ := p
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hp.1
  refine ⟨Q ∪ (fun c : ℝ => (a, c • w)) '' Ici 1,
    union_subset hQP (image_subset_iff.2 fun c hc => hout a w hp c hc), ?_,
    Or.inr ⟨1, mem_Ici.2 le_rfl, by simp⟩, ?_⟩
  · refine Or.inl (show S.size ≤ ‖(S.size : ℂ)‖ from ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  refine hQc.union' ⟨(a, max 1 (S.size / ‖w‖) • w), ?_, _, mem_Ici.2 (le_max_left _ _), rfl⟩
    (isPreconnected_Ici.image _ (by fun_prop))
  show S.size ≤ ‖_ • w‖
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  exact (div_le_iff₀ hwn).1 (le_max_right _ _)

/-- **The band is connected.** -/
theorem isConnected_image_band : IsConnected (S.toFun '' S.band) := by
  set P : Fin 2 → Set M := fun k =>
    T (S.comp k) '' {p : ℝ × ℂ | p.2 ≠ 0 ∧ T (S.comp k) p ∉ S.openBalls} with hP
  have hband : S.band = P 0 ∪ P 1 := by
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      fin_cases k
      · exact Or.inl ⟨p, ⟨hp, hb⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, hb⟩, rfl⟩
    · rintro (⟨p, ⟨hp, hb⟩, rfl⟩ | ⟨p, ⟨hp, hb⟩, rfl⟩)
      · exact ⟨mem_iUnion.2 ⟨0, p, hp, rfl⟩, hb⟩
      · exact ⟨mem_iUnion.2 ⟨1, p, hp, rfl⟩, hb⟩
  have hconn : ∀ k, IsPreconnected (S.toFun '' P k) := fun k =>
    ((S.isPreconnected_bandCoord k).image _ (T.continuous _).continuousOn).image _ (by
      rintro x ⟨p, hp, rfl⟩
      exact (S.isLocalDiffeomorphAt _
        (S.notMem_halfBalls hp.2)).contMDiffAt.continuousAt.continuousWithinAt)
  have hX : sizeSq ((0, 1) : ℝ × ℂ) = 1 := by simp [sizeSq]
  have hmem : ∀ k, ballChart T (S.comp k) (S.base k) S.size (0, 1) ∈ P k := fun k => by
    refine ⟨_, ⟨smul_ne_zero S.size_pos.ne' one_ne_zero, fun h => ?_⟩, rfl⟩
    obtain ⟨k', X, hX', e⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := S.ballChart_inj (show sizeSq X < 1 from hX').le hX.le e
    exact absurd hX (ne_of_lt hX')
  have e1 := S.apply_invert (0, 1) (by rw [hX]; norm_num) (by rw [hX]; norm_num)
  rw [show invertBall ((0, 1) : ℝ × ℂ) = (0, 1) by simp [invertBall, hX]] at e1
  rw [hband, image_union]
  exact ⟨⟨_, Or.inl (mem_image_of_mem _ (hmem 0))⟩, (hconn 0).union' ⟨_,
    mem_image_of_mem _ (hmem 0), e1.symm ▸ mem_image_of_mem _ (hmem 1)⟩ (hconn 1)⟩

end BallSum

end SeibergWitten.TorsionSide.BallCut

end
