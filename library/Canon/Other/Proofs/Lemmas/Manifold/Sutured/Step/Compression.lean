import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelCompression
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.DiscAngle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressEuler

/-!
# Compressing a sheet along a disc in a level

In a simply connected manifold let a disc in the interior of a piece lie in a regular level, with
rim in a sheet that is transversal to the level near the disc. Then the sheet can be compressed
along a disc in the level and relieved of spheres: the class and the map on the edge stay, the
Euler characteristic does not fall, and the new sheet meets the level only in old points, fewer
of them.

Route: an angle `θ` of the map near the disc gives the function `sin (θ / 2)`, whose zeros are the
sheet; a meridian chart of it picks an innermost disc. The compression changes a multiple of the
angle there. It adds two to the Euler characteristic and at most one sphere, unless what is left
after dropping the spheres is part of the old sheet.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_compressed`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ φ₁ : N → ℂ}

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Composing with a function of non-zero derivative keeps differentials non-zero. -/
private theorem mfderiv_comp_ne_zero_iff {θ : N → ℝ} {u : ℝ → ℝ} {c : ℝ} {x : N}
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x) (hu : HasDerivAt u c (θ x)) (hc : c ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => u (θ y)) x ≠ 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x ≠ 0 := by
  let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => u (θ y)) x
      ((ContinuousLinearMap.toSpanSingleton ℝ c).comp B) :=
    hu.hasFDerivAt.hasMFDerivAt.comp x hθ.hasMFDerivAt
  show ¬ _ = 0 ↔ ¬ _ = 0
  rw [h.mfderiv, not_iff_not]
  refine ⟨fun h0 => ContinuousLinearMap.ext fun v => ?_, fun h0 => ?_⟩
  · have h1 : B v * c = 0 := DFunLike.congr_fun h0 v
    exact (mul_eq_zero.1 h1).resolve_right hc
  · ext v
    show B v * c = 0
    rw [show B = 0 from h0]
    exact zero_mul c

/-- Composing with a function of non-zero derivative keeps differentials independent. -/
private theorem surjective_mfderiv_comp_iff {G θ : N → ℝ} {u : ℝ → ℝ} {c : ℝ} {x : N}
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G x) (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x)
    (hu : HasDerivAt u c (θ x)) (hc : c ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, u (θ y))) x) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, θ y)) x) := by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x
  let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, θ y)) x (A.prod B) :=
    ⟨hG.hasMFDerivAt.1.prodMk hθ.hasMFDerivAt.1, hG.hasMFDerivAt.2.prodMk hθ.hasMFDerivAt.2⟩
  have h := hu.hasFDerivAt.hasMFDerivAt.comp x hθ.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, u (θ y))) x
      (A.prod ((ContinuousLinearMap.toSpanSingleton ℝ c).comp B)) :=
    ⟨hG.hasMFDerivAt.1.prodMk h.1, hG.hasMFDerivAt.2.prodMk h.2⟩
  rw [h1.mfderiv, h2.mfderiv]
  refine ⟨fun hs p => ?_, fun hs p => ?_⟩
  · obtain ⟨v, hv⟩ := hs (p.1, p.2 * c)
    exact ⟨v, Prod.ext (congrArg Prod.fst hv :) (mul_right_cancel₀ hc (congrArg Prod.snd hv :))⟩
  · obtain ⟨v, hv⟩ := hs (p.1, p.2 / c)
    refine ⟨v, Prod.ext (congrArg Prod.fst hv :) ?_⟩
    show B v * c = p.2
    rw [show B v = p.2 / c from (congrArg Prod.snd hv :), div_mul_cancel₀ _ hc]

/-- A compression function scaled into the open unit interval is one still. -/
private theorem exists_small_compressionFunction [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {c : OpenPartialHomeomorph (E2 × ℝ) N} {f : N → ℝ}
    (hf : letI := spaceHalfCharts N; IsCompressionFunction c f) :
    ∃ f' : N → ℝ, (letI := spaceHalfCharts N; IsCompressionFunction c f') ∧
      ∀ x, |f' x| < 1 := by
  let := spaceHalfCharts N
  let q : ℝ → ℝ := fun t => t / (2 * (1 + t ^ 2))
  have hq : ContDiff ℝ ∞ q := contDiff_id.div (by fun_prop) fun t => by positivity
  have hq0 : ∀ t, (q t = 0 ↔ t = 0) ∧ (0 < q t ↔ 0 < t) := fun t =>
    ⟨div_eq_zero_iff.trans (or_iff_left (by positivity)),
      div_pos_iff_of_pos_right (by positivity)⟩
  refine ⟨q ∘ f, ⟨hq.contMDiff.comp_contMDiffOn hf.smooth,
    fun p hp => (hq0 _).1.trans (hf.eq_zero_iff p hp),
    fun p hp => (hq0 _).2.trans (hf.pos_iff p hp), fun x hx h0 => ?_⟩, fun x => ?_⟩
  · have hf0 := (hq0 _).1.1 h0
    obtain ⟨v, hv⟩ := hf.regular x hx hf0
    have hd : HasDerivAt q (1 / 2) (f x) := by
      rw [hf0]
      have hden := (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).const_mul (2 : ℝ)
      exact ((hasDerivAt_id (0 : ℝ)).div hden (by simp)).congr_deriv (by norm_num)
    obtain ⟨B, hB⟩ : ∃ B : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x B :=
      ⟨_, ((hf.smooth.contMDiffAt
        (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    refine ⟨v, fun h1 => hv ?_⟩
    rw [(hd.hasFDerivAt.hasMFDerivAt.comp x hB).mfderiv] at h1
    have h2 : B v * (1 / 2) = 0 := h1
    rw [hB.mfderiv]
    exact (mul_eq_zero.1 h2).resolve_right (by norm_num)
  · show |f x / (2 * (1 + f x ^ 2))| < 1
    rw [abs_div, abs_of_pos (show 0 < 2 * (1 + f x ^ 2) by positivity),
      div_lt_one (by positivity)]
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]

/-- An angle that is a whole number of turns on the circle and not inside the disc has, up to
sign and shift, values in `[0, 1)` on the disc and zero exactly on the circle. -/
private theorem exists_turn {u : ℂ → ℝ} (hu : ContinuousOn u (closedBall 0 1))
    (hin : ∀ z ∈ ball (0 : ℂ) 1, ∀ m : ℤ, u z ≠ m)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, ∃ m : ℤ, u z = m) :
    ∃ (n : ℤ) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, s * (u z - n) ∈ Ioo (0 : ℝ) 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, s * (u z - n) = 0 := by
  set k : ℤ := ⌊u 0⌋
  have h0 : (k : ℝ) < u 0 ∧ u 0 < k + 1 :=
    ⟨lt_of_le_of_ne (Int.floor_le _) fun h => hin 0 (mem_ball_self one_pos) k h.symm,
      Int.lt_floor_add_one _⟩
  have hb : ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Ioo (k : ℝ) (k + 1) := fun z hz => by
    have hpc := (convex_ball (0 : ℂ) 1).isPreconnected
    have huc := hu.mono ball_subset_closedBall
    constructor <;> by_contra hle
    · obtain ⟨w, hw, hw'⟩ := hpc.intermediate_value hz (mem_ball_self one_pos) huc
        ⟨not_lt.1 hle, h0.1.le⟩
      exact hin w hw k hw'
    · obtain ⟨w, hw, hw'⟩ := hpc.intermediate_value (mem_ball_self one_pos) hz huc
        (show ((k + 1 : ℤ) : ℝ) ∈ Icc (u 0) (u z) by push_cast; exact ⟨h0.2.le, not_lt.1 hle⟩)
      exact hin w hw (k + 1) hw'
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, u z = k ∨ u z = k + 1 := fun z hz => by
    obtain ⟨m, hm⟩ := hrim z hz
    have hcl : u z ∈ Icc (k : ℝ) (k + 1) := by
      have hzc : z ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hz
      exact closure_minimal (s := u '' ball 0 1)
        (by rintro _ ⟨w, hw, rfl⟩; exact Ioo_subset_Icc_self (hb w hw)) isClosed_Icc
        (((hu z (sphere_subset_closedBall hz)).mono ball_subset_closedBall).mem_closure_image hzc)
    rw [hm] at hcl ⊢
    have h1 : k ≤ m := by exact_mod_cast hcl.1
    have h2 : m ≤ k + 1 := by exact_mod_cast hcl.2
    rcases (show m = k ∨ m = k + 1 by omega) with rfl | rfl
    exacts [.inl rfl, .inr (by push_cast; ring)]
  have hconst : ∀ z ∈ sphere (0 : ℂ) 1, u z = u 1 := fun z hz => by
    by_contra hne
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hpc : IsPreconnected (sphere (0 : ℂ) 1) := isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 1
    have huc := hu.mono sphere_subset_closedBall
    have hmid : ∃ w ∈ sphere (0 : ℂ) 1, u w = k + 1 / 2 := by
      rcases hs z hz with hz' | hz' <;> rcases hs 1 h1 with h1' | h1'
      · exact absurd (hz'.trans h1'.symm) hne
      · obtain ⟨w, hw, hw'⟩ := hpc.intermediate_value hz h1 huc
          (show (k : ℝ) + 1 / 2 ∈ Icc (u z) (u 1) by rw [hz', h1']; constructor <;> linarith)
        exact ⟨w, hw, hw'⟩
      · obtain ⟨w, hw, hw'⟩ := hpc.intermediate_value h1 hz huc
          (show (k : ℝ) + 1 / 2 ∈ Icc (u 1) (u z) by rw [hz', h1']; constructor <;> linarith)
        exact ⟨w, hw, hw'⟩
      · exact absurd (hz'.trans h1'.symm) hne
    obtain ⟨w, hw, hw'⟩ := hmid
    rcases hs w hw with h | h <;> linarith
  rcases hs 1 (by simp) with h | h
  · exact ⟨k, 1, .inl rfl, fun z hz => ⟨by linarith [(hb z hz).1], by linarith [(hb z hz).2]⟩,
      fun z hz => by rw [hconst z hz, h, sub_self, mul_zero]⟩
  · refine ⟨k + 1, -1, .inr rfl, fun z hz => ?_, fun z hz => ?_⟩
    · push_cast
      exact ⟨by linarith [(hb z hz).2], by linarith [(hb z hz).1]⟩
    · push_cast
      rw [hconst z hz, h, sub_self, mul_zero]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The Euler characteristic of two disjoint compact sets together. -/
private theorem hasEulerChar_union {A B : Set N} (hA : IsCompact A) (hB : IsCompact B)
    (hd : Disjoint A B) {a b : ℤ} (ha : HasEulerChar A a) (hb : HasEulerChar B b) :
    HasEulerChar ↥(A ∪ B) (a + b) :=
  let eA : A ≃ₜ (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) :=
    { toFun := fun x => ⟨⟨x.1, .inl x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : B ≃ₜ (Subtype.val ⁻¹' B : Set ↥(A ∪ B)) :=
    { toFun := fun x => ⟨⟨x.1, .inr x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hAB : ∀ x : ↥(A ∪ B), (x : N) ∈ A ↔ (x : N) ∉ B := fun x =>
    ⟨fun h => disjoint_left.1 hd h, x.2.resolve_right⟩
  HasEulerChar.of_disjoint
    (by
      rw [show Subtype.val ⁻¹' A = (Subtype.val ⁻¹' B : Set ↥(A ∪ B))ᶜ from Set.ext hAB]
      exact (hB.isClosed.preimage continuous_subtype_val).isOpen_compl)
    (by
      rw [show Subtype.val ⁻¹' B = (Subtype.val ⁻¹' A : Set ↥(A ∪ B))ᶜ from
        Set.ext fun x => iff_not_comm.1 (hAB x)]
      exact (hA.isClosed.preimage continuous_subtype_val).isOpen_compl)
    (eq_univ_of_forall fun x => x.2) (hd.preimage _) (ha.of_homeomorph eA) (hb.of_homeomorph eB)

/-- A compressed sheet without its spheres has no less Euler characteristic than the sheet. -/
private theorem eulerCharacteristic_le_compressed (hN : IsOrientableManifold 3 N)
    [SimplyConnectedSpace N] (hφ : P.IsSheet φ) (hfree : SphereFree (P.sheet φ))
    (hφ₁ : P.IsSheet φ₁) {c : OpenPartialHomeomorph (E2 × ℝ) N}
    (hc : letI := spaceHalfCharts N; IsCompressionChart (P.sheet φ) c)
    (hsheet : P.sheet φ₁ = compressed (P.sheet φ) c) {K : Set N} (hK : IsCompact K)
    (hKc : K ⊆ c.target) (hKe : Disjoint K P.edge)
    (hKφ : ∀ x ∉ K, (x ∈ P.sheet φ₁ ↔ x ∈ P.sheet φ)) :
    eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ₁ \ {x | x ∈ P.sheet φ₁ ∧
      Nonempty (connectedComponentIn (P.sheet φ₁) x ≃ₜ sphere (0 : E3) 1)}) := by
  set S := P.sheet φ
  set S₁ := P.sheet φ₁
  let p : Set N → Prop := fun Y => Nonempty (Y ≃ₜ sphere (0 : E3) 1)
  set C := {x | x ∈ S₁ ∧ p (connectedComponentIn S₁ x)}
  set R := S₁ \ C
  have hC : IsCompact C := hφ₁.isCompact_setOf_component p
  have hR : IsCompact R := by
    convert hφ₁.isCompact_setOf_component fun Y => ¬ p Y using 1
    ext x
    exact ⟨fun h => ⟨h.1, fun hp => h.2 ⟨h.1, hp⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
  obtain ⟨φ₂, hφ₂, -, hsheet₂, -⟩ := hφ₁.exists_sphereFree
  obtain ⟨r, hr⟩ := hφ₂.exists_hasEulerChar hN
  replace hr : HasEulerChar R r := hr.of_homeomorph (Homeomorph.setCongr hsheet₂)
  obtain ⟨a, ha⟩ := hφ.exists_hasEulerChar hN
  have hCe : Disjoint C P.edge := disjoint_left.2 fun x ⟨hx, ⟨e⟩⟩ he =>
    hφ₁.height_ne_zero_of_sphere (mem_connectedComponentIn hx) e he
  by_cases hRK : Disjoint R K
  · -- what is left is part of the old sheet
    have hRS : R ⊆ S := fun x hx => (hKφ x (disjoint_left.1 hRK hx)).1 hx.1
    have hdiff : S \ R = S ∩ (C ∪ K) := by
      ext x
      refine and_congr_right fun hx => ⟨fun h => ?_, fun h h' => ?_⟩
      · by_contra h'
        rw [mem_union, not_or] at h'
        exact h ⟨(hKφ x h'.2).2 hx, h'.1⟩
      · exact h.elim h'.2 (disjoint_left.1 hRK h')
    have hRR : S \ (S \ R) = R := sdiff_sdiff_cancel_left hRS
    have hle := hφ.eulerCharacteristic_le_sdiff hN hfree (C := S \ R) sdiff_subset
      (hdiff ▸ hφ.isCompact_sheet.inter_right (hC.union hK).isClosed) (hRR.symm ▸ hR)
      (hdiff ▸ (hCe.union_left hKe).mono_left inter_subset_right)
    rwa [hRR] at hle
  -- one of the two discs is left, so at most one sphere has arisen
  obtain ⟨x, hxR, hxK⟩ := not_disjoint_iff.1 hRK
  have hcap : ∀ y ∈ S₁ ∩ c.target, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      y ∈ c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧ s * q.2 < 1} := by
    rintro y ⟨hy, hyt⟩
    have hq := c.map_target hyt
    rw [hsheet, ← c.right_inv hyt, IsCompressionChart.mem_compressed_iff hq] at hy
    let := spaceHalfCharts N
    obtain ⟨h1, h2⟩ := abs_lt.1 (hc.norm_lt_of_mem_source hq).2
    rcases lt_trichotomy (c.symm y).2 0 with h | h | h
    · exact ⟨-1, .inr rfl, _, ⟨hy, by linarith, by linarith⟩, c.right_inv hyt⟩
    · rw [h, compressionProfile.apply_zero] at hy
      nlinarith [norm_nonneg (c.symm y).1]
    · exact ⟨1, .inl rfl, _, ⟨hy, by linarith, by linarith⟩, c.right_inv hyt⟩
  have hsrc : ∀ {q : E2 × ℝ}, ‖q.1‖ ^ 2 = compressionProfile q.2 → |q.2| < 1 →
      q ∈ c.source := fun {q} h1 h2 => by
    let := spaceHalfCharts N
    exact hc.mem_source (by nlinarith [compressionProfile.le_one q.2, norm_nonneg q.1]) h2
  have hcapS : ∀ s : ℝ, s = 1 ∨ s = -1 →
      IsPreconnected (c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧ s * q.2 < 1}) ∧
      c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧ s * q.2 < 1} ⊆ S₁ := by
    intro s hs
    have hm : ∀ q ∈ {q : E2 × ℝ | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧
        s * q.2 < 1}, q ∈ c.source := fun q hq => hsrc hq.1 (by
      rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hq.2.1, hq.2.2])
    refine ⟨(isPreconnected_compressionModel_side hs).image _ (c.continuousOn.mono hm), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [hsheet, IsCompressionChart.mem_compressed_iff (hm q hq)]
    exact hq.1
  have hcapC : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ y, y ∈ S₁ →
      y ∈ c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧ s * q.2 < 1} →
      c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < s * q.2 ∧ s * q.2 < 1} ⊆
        connectedComponentIn S₁ y := fun s hs y _ hy =>
    (hcapS s hs).1.subset_connectedComponentIn hy (hcapS s hs).2
  -- every sphere meets the changed part
  have hmeet : ∀ y ∈ C, ∃ z ∈ connectedComponentIn S₁ y, z ∈ K := by
    intro y hy
    by_contra! hno
    obtain ⟨e⟩ := hy.2
    have := hφ₁.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨y, hy.1⟩ : S₁)))
    have hVY : ∀ z, z ∈ S₁ → (z ∈ V ↔ z ∈ connectedComponentIn S₁ y) := fun z hz => by
      rw [connectedComponentIn_eq_image hy.1]
      constructor
      · exact fun h => ⟨⟨z, hz⟩, hVeq.subset h, rfl⟩
      · rintro ⟨⟨w, hw⟩, h, rfl⟩
        exact hVeq.superset h
    set Y := connectedComponentIn S₁ y
    have hYS₁ : Y ⊆ S₁ := connectedComponentIn_subset _ _
    have hYS : Y ⊆ S := fun z hz => (hKφ z (hno z hz)).1 (hYS₁ hz)
    have hYcl : IsClosed Y := by
      show IsClosed (connectedComponentIn S₁ y)
      rw [connectedComponentIn_eq_image hy.1]
      exact (hφ₁.isCompact_sheet.isClosed.isClosedEmbedding_subtypeVal).isClosedMap _
        isClosed_connectedComponent
    have hDY : connectedComponentIn S y ⊆ Y := fun z hz => by
      by_contra hzY
      have hy' := mem_connectedComponentIn hy.1
      obtain ⟨w, hw, ⟨hwV, hwK⟩, hwY⟩ := isPreconnected_connectedComponentIn
        (V ∩ Kᶜ) Yᶜ (hV.inter hK.isClosed.isOpen_compl) hYcl.isOpen_compl
        (fun w hw => (em (w ∈ Y)).imp (fun h => ⟨(hVY w (hYS₁ h)).2 h, hno w h⟩) id)
        ⟨y, mem_connectedComponentIn (hYS hy'), (hVY y hy.1).2 hy', hno y hy'⟩
        ⟨z, hz, hzY⟩
      exact hwY ((hVY w ((hKφ w hwK).2 (connectedComponentIn_subset _ _ hw))).1 hwV)
    have heq : connectedComponentIn S y = Y := hDY.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) hYS)
    exact (hfree y (hYS (mem_connectedComponentIn hy.1))).false
      ((Homeomorph.setCongr heq).trans e)
  obtain ⟨s, hs, hxs⟩ := hcap x ⟨hxR.1, hKc hxK⟩
  have hother : ∀ y ∈ C,
      c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < -s * q.2 ∧ -s * q.2 < 1} ⊆
        connectedComponentIn S₁ y ∧
      (c '' {q | ‖q.1‖ ^ 2 = compressionProfile q.2 ∧ 0 < -s * q.2 ∧ -s * q.2 < 1}).Nonempty := by
    intro y hy
    obtain ⟨z, hz, hzK⟩ := hmeet y hy
    obtain ⟨t, ht, hzt⟩ := hcap z ⟨connectedComponentIn_subset _ _ hz, hKc hzK⟩
    have hts : t = -s := by
      by_contra hne
      have : t = s := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
      subst this
      refine hxR.2 ⟨hxR.1, ?_⟩
      have hx' := hcapC _ ht z (connectedComponentIn_subset _ _ hz) hzt hxs
      rw [← connectedComponentIn_eq hx', ← connectedComponentIn_eq hz]
      exact hy.2
    subst hts
    refine ⟨fun w hw => ?_, z, hzt⟩
    rw [connectedComponentIn_eq hz]
    exact hcapC _ ht z (connectedComponentIn_subset _ _ hz) hzt hw
  have hχ₁ : HasEulerChar S₁ (a + 2) := by
    let := spaceHalfCharts N
    exact (hc.hasEulerChar_compressed ha).of_homeomorph (Homeomorph.setCongr hsheet.symm)
  show eulerCharacteristic ↥S ≤ eulerCharacteristic ↥R
  rw [ha.eulerCharacteristic_eq, hr.eulerCharacteristic_eq]
  rcases C.eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · have := hχ₁.unique (hr.of_homeomorph (Homeomorph.setCongr (by simp [R, he])))
    linarith
  have hone : C = connectedComponentIn S₁ y₀ := by
    ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨h₀, z, hz⟩ := hother y₀ hy₀
      rw [connectedComponentIn_eq (h₀ hz),
        ← connectedComponentIn_eq ((hother y hy).1 hz)]
      exact mem_connectedComponentIn hy.1
    · exact ⟨connectedComponentIn_subset _ _ hy, connectedComponentIn_eq hy ▸ hy₀.2⟩
  obtain ⟨e⟩ := hy₀.2
  have hC2 : HasEulerChar C 2 :=
    hasEulerChar_spaceSphere.of_homeomorph ((Homeomorph.setCongr hone).trans e).symm
  have hsum := (hasEulerChar_union hR hC disjoint_sdiff_left hr hC2).of_homeomorph
    (Homeomorph.setCongr (sdiff_union_of_subset fun y (hy : y ∈ C) => hy.1))
  have := hχ₁.unique hsum
  linarith

/-- Near a disc in a level the sheet is the zero set of a turn of the angle, which is
non-negative exactly over a disc in the level. -/
private theorem exists_turn_disc (hφ : P.IsSheet φ) {O : Set N} (hO : IsOpen O)
    (hOP : ∀ x ∈ O, 0 < P.height x) {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {g : ℂ → N} (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, φ (g z) = 1)
    (hind : ∀ x ∈ O, G x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, (φ y).im)) x)) :
    ∃ (W : Set N) (H₁ : N → ℝ) (n : ℤ) (s : ℝ) (φ₀ : closedBall (0 : E2) 1 → N),
      IsOpen W ∧ W ⊆ O ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁ ∧ (s = 1 ∨ s = -1) ∧
      (∀ x ∈ W, |H₁ x| < 1) ∧
      (∀ x ∈ W, φ x = (Circle.exp (2 * π * (n + s * H₁ x)) : ℂ)) ∧
      Continuous φ₀ ∧ Injective φ₀ ∧ range φ₀ = {x | x ∈ W ∧ G x = 0 ∧ 0 ≤ H₁ x} ∧
      (∀ q, H₁ (φ₀ q) = 0 ↔ ‖(q : E2)‖ = 1) ∧
      (∀ x ∈ W, H₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ x ≠ 0) ∧
      ∀ x ∈ range φ₀, H₁ x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (G w, H₁ w)) x) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  have hπ := Real.pi_pos
  obtain ⟨θ, U, hU, hUO, hgU, hθs, hθU⟩ := exists_contMDiff_angle_near_disc hφ.contMDiff hO hg
    (fun z hz => (hgO z hz).1) fun x hx => hφ.norm_eq_one x (hOP x hx).le
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x =>
    hθs.mdifferentiableAt (by simp)
  -- the sheet near the disc, read by the angle
  have hone : ∀ x ∈ U, φ x = 1 ↔ ∃ m : ℤ, θ x / (2 * π) = m := fun x hx => by
    rw [← hθU x hx, Circle.coe_eq_one, Circle.exp_eq_one]
    exact exists_congr fun m => (div_eq_iff (by positivity : (2 : ℝ) * π ≠ 0)).symm
  have hsin : ∀ t : ℝ, Real.sin (t / 2) = 0 ↔ ∃ m : ℤ, t / (2 * π) = m := fun t => by
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun m => ?_
    rw [div_eq_iff (by positivity : (2 : ℝ) * π ≠ 0)]
    constructor <;> intro h <;> linarith
  have himθ : ∀ x ∈ U, (fun y => (φ y).im) =ᶠ[𝓝 x] fun y => Real.sin (θ y) := fun x hx => by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← hθU y hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hcos : ∀ x ∈ U, φ x = 1 → Real.cos (θ x) = 1 := fun x hx h => by
    rw [← hθU x hx, Circle.coe_exp] at h
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h
  have hdθ : ∀ x ∈ U, φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x ≠ 0 := fun x hx h => by
    refine (mfderiv_comp_ne_zero_iff (hθd x) (Real.hasDerivAt_sin (θ x))
      (by rw [hcos x hx h]; exact one_ne_zero)).1 ?_
    rw [← (himθ x hx).mfderiv_eq]
    exact hφ.regular x (hOP x (hUO hx)).le h
  let H : N → ℝ := fun x => Real.sin (θ x / 2)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (Real.contDiff_sin.comp (contDiff_id.div_const 2)).contMDiff.comp hθs
  have hH1 : ∀ x ∈ U, H x = 0 ↔ φ x = 1 := fun x hx => (hsin _).trans (hone x hx).symm
  have hindθ : ∀ x ∈ U, G x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, θ y)) x) := fun x hx h0 h1 => by
    rw [← surjective_mfderiv_comp_iff (hG.mdifferentiableAt (by simp)) (hθd x)
      (Real.hasDerivAt_sin _) (by rw [hcos x hx h1]; exact one_ne_zero)]
    rw [← (show (fun y => (G y, (φ y).im)) =ᶠ[𝓝 x] fun y => (G y, Real.sin (θ y)) from
      (himθ x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hind x (hUO hx) h0 h1
  -- an innermost disc
  obtain ⟨σ, e, hσ, he, heU, heG, -⟩ := Chartwise.exists_meridianChart_of_levelDisc hU hG
    (fun x hx h => hdG x (hUO hx) h) hH hg
    (fun z hz => ⟨hgU (mem_image_of_mem g hz), (hgO z hz).2⟩)
    (fun z hz => (hH1 _ (hgU (mem_image_of_mem g (sphere_subset_closedBall hz)))).2 (hrim z hz))
    fun z hz h0 => by
      have hzU := hgU (mem_image_of_mem g hz)
      refine (surjective_mfderiv_comp_iff (u := fun t => Real.sin (t / 2))
        (hG.mdifferentiableAt (by simp)) (hθd _) (((hasDerivAt_id _).div_const 2).sin) ?_).2
        (hindθ _ hzU (hgO z hz).2 ((hH1 _ hzU).1 h0))
      refine mul_ne_zero (fun hc => ?_) (by norm_num)
      have h3 := Real.sin_sq_add_cos_sq (θ (g z) / 2)
      have h0' : Real.sin (θ (g z) / 2) = 0 := h0
      replace hc : Real.cos (θ (g z) / 2) = 0 := hc
      rw [h0', hc] at h3
      norm_num at h3
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdisc : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz =>
    he.disc_subset ⟨hz, rfl⟩
  have hej : ContinuousOn (fun z : ℂ => e (z, (0 : ℝ))) (closedBall 0 1) :=
    e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hdisc
  obtain ⟨n, s, hs, hball, hsphere⟩ := exists_turn
    (u := fun z => θ (e (z, 0)) / (2 * π))
    ((hθs.continuous.comp_continuousOn hej).div_const _)
    (fun z hz m hm => ((he.pos_iff _ (hdisc z (ball_subset_closedBall hz))).2
      (mem_ball_zero_iff.1 hz)).ne' (mul_eq_zero_of_right σ ((hsin _).2 ⟨m, hm⟩)))
    fun z hz => (hsin _).1 ((mul_eq_zero.1 ((he.eq_zero_iff _
      (hdisc z (sphere_subset_closedBall hz))).2 (mem_sphere_zero_iff_norm.1 hz))).resolve_left
        hσne)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the function to compress
  let H₁ : N → ℝ := fun x => s * (θ x / (2 * π) - n)
  have hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁ := (contDiff_const.mul
    ((contDiff_id.div_const (2 * π)).sub contDiff_const)).contMDiff.comp hθs
  set κ := σ * Real.cos (π * n) * s
  have hκ : ∀ x, σ * H x = κ * Real.sin (π * H₁ x) := fun x => by
    have h1 : θ x / 2 = π * n + π * (s * H₁ x) := by
      show _ = π * n + π * (s * (s * (θ x / (2 * π) - n)))
      rw [← mul_assoc s, hss]
      field_simp
      ring
    show σ * Real.sin (θ x / 2) = _
    rw [h1, Real.sin_add, show Real.sin (π * n) = 0 by rw [mul_comm]; exact Real.sin_int_mul_pi n,
      show Real.sin (π * (s * H₁ x)) = s * Real.sin (π * H₁ x) by
        rcases hs with rfl | rfl <;> simp]
    ring
  have hκ0 : 0 < κ := by
    have h1 := (he.pos_iff _ (hdisc 0 (by simp))).2 (by simp)
    rw [hκ] at h1
    obtain ⟨h2, h3⟩ := hball 0 (mem_ball_self one_pos)
    exact pos_of_mul_pos_left h1
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h2) (by nlinarith)).le
  set W : Set N := e.target ∩ {x | |H₁ x| < 1}
  have hW : IsOpen W :=
    e.open_target.inter (isOpen_lt hH₁.continuous.abs continuous_const)
  have hWU : W ⊆ U := fun x hx => heU hx.1
  have hWsign : ∀ x ∈ W, (0 < σ * H x ↔ 0 < H₁ x) ∧ (σ * H x = 0 ↔ H₁ x = 0) := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |H₁ x| < 1 from hx.2)
    rw [hκ x]
    rcases lt_trichotomy (H₁ x) 0 with h | h | h
    · have h3 := Real.sin_neg_of_neg_of_neg_pi_lt (x := π * H₁ x) (by nlinarith) (by nlinarith)
      exact ⟨iff_of_false (by nlinarith) h.not_gt, iff_of_false (by nlinarith) h.ne⟩
    · simp [h]
    · have h3 := Real.sin_pos_of_pos_of_lt_pi (x := π * H₁ x) (by positivity) (by nlinarith)
      exact ⟨iff_of_true (by positivity) h, iff_of_false (by positivity) h.ne'⟩
  have hW1 : ∀ x ∈ W, H₁ x = 0 ↔ φ x = 1 := fun x hx => by
    rw [← hH1 x (hWU hx), ← (hWsign x hx).2, mul_eq_zero, or_iff_right hσne]
  have hWS : ∀ x ∈ W, x ∈ P.sheet φ ↔ H₁ x = 0 := fun x hx =>
    ⟨fun h => (hW1 x hx).2 h.2, fun h => ⟨(hOP x (hUO (hWU hx))).le, (hW1 x hx).1 h⟩⟩
  have hd₁ : ∀ t : ℝ, HasDerivAt (fun t => s * (t / (2 * π) - n)) (s * (1 / (2 * π))) t :=
    fun t => (((hasDerivAt_id t).div_const (2 * π)).sub_const _).const_mul s
  have hsπ : s * (1 / (2 * π)) ≠ 0 :=
    mul_ne_zero (fun h => by simp [h] at hss) (one_div_ne_zero (by positivity))
  have hreg₁ : ∀ x ∈ W, H₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ x ≠ 0 := fun x hx h0 =>
    (mfderiv_comp_ne_zero_iff (hθd x) (hd₁ _) hsπ).2 (hdθ x (hWU hx) ((hW1 x hx).1 h0))
  -- the middle disc
  let L := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] E2)
  let φ₀ : closedBall (0 : E2) 1 → N := fun q => e (L.symm q, 0)
  have hLmem : ∀ q : closedBall (0 : E2) 1, L.symm (q : E2) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 q.2
  have hφ₀ : Continuous φ₀ := hej.comp_continuous
    (L.symm.continuous.comp continuous_subtype_val) hLmem
  have hφ₀i : Injective φ₀ := fun p q h => Subtype.ext (L.symm.injective
    (congrArg Prod.fst (e.injOn (hdisc _ (hLmem p)) (hdisc _ (hLmem q)) h)))
  have hDW : ∀ z ∈ closedBall (0 : ℂ) 1, e (z, 0) ∈ W ∧ 0 ≤ H₁ (e (z, 0)) ∧
      (H₁ (e (z, 0)) = 0 ↔ ‖z‖ = 1) := fun z hz => by
    refine (show _ ∧ _ from ?_)
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := hball z (mem_ball_zero_iff.2 hlt)
      exact ⟨⟨e.map_source (hdisc z hz), abs_lt.2 ⟨by
        show -1 < s * (θ (e (z, 0)) / (2 * π) - n)
        linarith, h2⟩⟩, h1.le, iff_of_false h1.ne' hlt.ne⟩
    · have h1 : H₁ (e (z, 0)) = 0 := hsphere z (mem_sphere_zero_iff_norm.2 heq)
      exact ⟨⟨e.map_source (hdisc z hz), by simp [h1]⟩, h1.ge, iff_of_true h1 heq⟩
  have hrange : range φ₀ = {x | x ∈ W ∧ G x = 0 ∧ 0 ≤ H₁ x} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(hDW _ (hLmem q)).1, (heG _ (hdisc _ (hLmem q))).2 rfl, (hDW _ (hLmem q)).2.1⟩
    · rintro ⟨hxW, hxG, hxH⟩
      have hp := e.map_target hxW.1
      have h2 : (e.symm x).2 = 0 := (heG _ hp).1 (by rwa [e.right_inv hxW.1])
      have h1 : ‖(e.symm x).1‖ ≤ 1 := by
        rcases hxH.lt_or_eq with h | h
        · exact ((he.pos_iff _ hp).1 (by rw [e.right_inv hxW.1]; exact (hWsign x hxW).1.2 h)).le
        · exact ((he.eq_zero_iff _ hp).1
            (by rw [e.right_inv hxW.1]; exact (hWsign x hxW).2.2 h.symm)).le
      refine ⟨⟨L (e.symm x).1, mem_closedBall_zero_iff.2 ((L.norm_map _).trans_le h1)⟩, ?_⟩
      show e (L.symm (L (e.symm x).1), 0) = x
      rw [L.symm_apply_apply, ← h2, Prod.mk.eta, e.right_inv hxW.1]
  have hrim₀ : ∀ q, H₁ (φ₀ q) = 0 ↔ ‖(q : E2)‖ = 1 := fun q =>
    (hDW _ (hLmem q)).2.2.trans (by rw [LinearIsometryEquiv.norm_map])
  have hrW : ∀ y ∈ range φ₀, y ∈ W := fun y hy => (hrange.le hy).1
  have hind₁ : ∀ y ∈ range φ₀, H₁ y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (G w, H₁ w)) y) := by
    intro y hy h0
    obtain ⟨hyW, hyG, -⟩ := hrange.le hy
    exact (surjective_mfderiv_comp_iff (hG.mdifferentiableAt (by simp)) (hθd y)
      (hd₁ (θ y)) hsπ).2 (hindθ y (hWU hyW) hyG ((hW1 y hyW).1 h0))
  refine ⟨W, H₁, n, s, φ₀, hW, fun x hx => hUO (hWU hx), hH₁, hs, fun x hx => hx.2,
    fun x hx => ?_, hφ₀, hφ₀i, hrange, hrim₀, hreg₁, hind₁⟩
  rw [← hθU x (hWU hx)]
  congr 2
  show θ x = 2 * π * (n + s * (s * (θ x / (2 * π) - n)))
  rw [← mul_assoc s, hss]
  field_simp
  ring

/-- A disc in a level on which a function is non-negative, with independent differentials on
the rim, gives a compression chart. -/
private theorem exists_chart_of_turn {W O : Set N} (hW : IsOpen W) (hWO : W ⊆ O) {G H₁ : N → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁) {φ₀ : closedBall (0 : E2) 1 → N}
    (hφ₀ : Continuous φ₀) (hφ₀i : Injective φ₀)
    (hrange : range φ₀ = {x | x ∈ W ∧ G x = 0 ∧ 0 ≤ H₁ x})
    (hrim₀ : ∀ q, H₁ (φ₀ q) = 0 ↔ ‖(q : E2)‖ = 1)
    (hreg₁ : ∀ x ∈ W, H₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ x ≠ 0)
    (hind₁ : ∀ x ∈ range φ₀, H₁ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (G w, H₁ w)) x)) :
    letI := spaceHalfCharts N
    ∃ (c : OpenPartialHomeomorph (E2 × ℝ) N) (f : N → ℝ),
      IsCompressionChart {x | x ∈ W ∧ H₁ x = 0} c ∧ IsCompressionFunction c f ∧
      (∀ q : closedBall (0 : E2) 1, c ((q : E2), 0) = φ₀ q) ∧
      (∀ p ∈ c.source, 0 ≤ H₁ (c p) ↔ ‖p.1‖ ≤ 1) ∧ c.target ⊆ W := by
  have hrW : ∀ y ∈ range φ₀, y ∈ W := fun y hy => (hrange.le hy).1
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior N = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  have hpair : ∀ y, ∀ A B : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) G y A →
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) H₁ y B →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (G w, H₁ w)) y = A.prod B := fun y A B hA hB =>
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (G w, H₁ w)) y (A.prod B) from
      ⟨hA.1.prodMk hB.1, hA.2.prodMk hB.2⟩).mfderiv
  obtain ⟨c, f, hc, hf, hcφ, hcH, hcW⟩ := exists_compressionChart_of_levelDisc
    (S := {x | x ∈ W ∧ H₁ x = 0}) hW (hint ▸ subset_univ _)
    (contMDiffOn_spaceHalfCharts hG.contMDiffOn) (contMDiffOn_spaceHalfCharts hH₁.contMDiffOn)
    (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩) hφ₀ hφ₀i hrange hrim₀
    (fun y hy => by
      obtain ⟨v, hv⟩ : ∃ v : E3, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ) := by
        by_contra! hall
        exact hdG y (hrW y hy |> hWO) (hrange.le hy).2.1 (ContinuousLinearMap.ext hall)
      exact ⟨_, fun h => hv ((mfderiv_spaceHalfCharts_apply hW hG.contMDiffOn (hrW y hy) v).trans
        h)⟩)
    (fun y hy h0 => by
      obtain ⟨v, hv⟩ : ∃ v : E3, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ y v ≠ (0 : ℝ) := by
        by_contra! hall
        exact hreg₁ y (hrW y hy) h0 (ContinuousLinearMap.ext hall)
      exact ⟨_, fun h => hv ((mfderiv_spaceHalfCharts_apply hW hH₁.contMDiffOn (hrW y hy) v).trans
        h)⟩)
    fun y hy h0 => by
      have hs' := hind₁ y hy h0
      rw [hpair y _ _ (hG.mdifferentiableAt (by simp)).hasMFDerivAt
        (hH₁.mdifferentiableAt (by simp)).hasMFDerivAt] at hs'
      obtain ⟨v, hv⟩ := hs' ((1 : ℝ), (0 : ℝ))
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v = (1 : ℝ) := congrArg Prod.fst hv
      have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ y v = (0 : ℝ) := congrArg Prod.snd hv
      exact ⟨_, (mfderiv_spaceHalfCharts_apply hW hH₁.contMDiffOn (hrW y hy) v).symm.trans h2,
        fun h => one_ne_zero (α := ℝ) (h1.symm.trans
          ((mfderiv_spaceHalfCharts_apply hW hG.contMDiffOn (hrW y hy) v).trans h))⟩
  exact ⟨c, f, hc, hf, hcφ, hcH, hcW⟩

/-- The map turned by the change of the compressed function has the compressed sheet. -/
private theorem exists_compressedMap (hφ : P.IsSheet φ) {W : Set N} (hW : IsOpen W)
    (hWP : ∀ x ∈ W, 0 < P.height x) {H₁ : N → ℝ} {n : ℤ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁) (hW1' : ∀ x ∈ W, |H₁ x| < 1)
    (hφW : ∀ x ∈ W, φ x = (Circle.exp (2 * π * (n + s * H₁ x)) : ℂ))
    (hreg₁ : ∀ x ∈ W, H₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H₁ x ≠ 0)
    {c : OpenPartialHomeomorph (E2 × ℝ) N} {f : N → ℝ}
    (hc : letI := spaceHalfCharts N; IsCompressionChart {x | x ∈ W ∧ H₁ x = 0} c)
    (hf : letI := spaceHalfCharts N; IsCompressionFunction c f)
    (hcH : ∀ p ∈ c.source, 0 ≤ H₁ (c p) ↔ ‖p.1‖ ≤ 1) (hcW : c.target ⊆ W) :
    ∃ (φ₁ : N → ℂ) (η : N → ℝ) (K : Set N), P.IsSheet φ₁ ∧ IsCompact K ∧ K ⊆ c.target ∧
      (∀ x, P.height x = 0 → x ∉ K) ∧ (∀ x ∉ K, φ₁ =ᶠ[𝓝 x] φ) ∧ Continuous η ∧
      (∀ x, φ₁ x = φ x * (Circle.exp (η x) : ℂ)) ∧
      P.sheet φ₁ = compressed (P.sheet φ) c ∧
      (letI := spaceHalfCharts N; IsCompressionChart (P.sheet φ) c) := by
  classical
  have hπ := Real.pi_pos
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hturn : ∀ (x : N) (t : ℝ), x ∈ W → |t| < 1 →
      ((Circle.exp (2 * π * (n + s * t)) : ℂ) = 1 ↔ t = 0) := fun x t _ ht => by
    rw [Circle.coe_eq_one, Circle.exp_eq_one]
    constructor
    · rintro ⟨m, hm⟩
      have h1 : (n : ℝ) + s * t = m :=
        mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by rw [hm]; ring)
      have h4 : |((m - n : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [show (m : ℝ) - n = s * t by linarith]
        rcases hs with rfl | rfl <;> simpa using ht
      have h5 : m - n = 0 := by
        by_contra hne
        exact absurd h4 (not_lt.2 (by exact_mod_cast Int.one_le_abs hne))
      obtain rfl : m = n := by omega
      exact (mul_eq_zero.1 (by linarith : s * t = 0)).resolve_left fun h => by simp [h] at hss
    · exact fun h => ⟨n, by rw [h]; ring⟩
  have hWS : ∀ x ∈ W, x ∈ P.sheet φ ↔ H₁ x = 0 := fun x hx => by
    rw [← hturn x _ hx (hW1' x hx), ← hφW x hx]
    exact ⟨fun h => h.2, fun h => ⟨(hWP x hx).le, h⟩⟩
  obtain ⟨f', hf', hf'1⟩ := exists_small_compressionFunction hf
  obtain ⟨H', K, hK, hKc, hKH, hH's, hreg', hzero, huIcc⟩ :=
    hc.exists_compressed_function hW hH₁.contMDiffOn hreg₁ hf' hcW hcH
  have hKW : K ⊆ W := hKc.trans hcW
  have hH'1 : ∀ x ∈ W, |H' x| < 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hW1' x hx)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hf'1 x)
    rw [abs_lt]
    rcases mem_uIcc.1 (huIcc x) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> constructor <;> linarith
  -- the compressed map
  let η : N → ℝ := fun x => if x ∈ W then 2 * π * s * (H' x - H₁ x) else 0
  have hη0 : ∀ x ∉ K, η =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    show (if y ∈ W then _ else _) = (0 : ℝ)
    rw [hKH hy, sub_self, mul_zero, ite_self]
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η := fun x => by
    by_cases hx : x ∈ K
    · refine ((contDiff_const (c := 2 * π * s)).mul contDiff_id).contMDiff.contMDiffAt.comp x
        ((hH's.contMDiffAt (hW.mem_nhds (hKW hx))).sub hH₁.contMDiffAt) |>.congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds (hKW hx)] with y hy
      exact if_pos hy
    · exact contMDiffAt_const.congr_of_eventuallyEq (hη0 x hx)
  let φ₁ : N → ℂ := fun x => φ x * (Circle.exp (η x) : ℂ)
  have hφ₁s : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₁ :=
    contDiff_mul.contMDiff.comp (hφ.contMDiff.prodMk_space
      ((show ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) by
        simp only [Circle.coe_exp]
        exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.comp hηs))
  have hfar : ∀ x ∉ K, φ₁ =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [hη0 x hx] with y hy
    show φ y * _ = φ y
    rw [hy, Circle.exp_zero, Circle.coe_one, mul_one]
  have hφ₁W : ∀ x ∈ W, φ₁ x = (Circle.exp (2 * π * (n + s * H' x)) : ℂ) := fun x hx => by
    show φ x * (Circle.exp (if x ∈ W then _ else _) : ℂ) = _
    rw [if_pos hx, hφW x hx, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring
  have hφ₁1 : ∀ x ∈ W, φ₁ x = 1 ↔ H' x = 0 := fun x hx => by
    rw [hφ₁W x hx]
    exact hturn x _ hx (hH'1 x hx)
  have hedgeK : ∀ x, P.height x = 0 → x ∉ K := fun x hx h =>
    (hWP x (hKW h)).ne' hx
  have hφ₁sheet : P.IsSheet φ₁ := by
    refine ⟨hφ₁s, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx hs' h => ?_,
      fun x hx => ?_⟩
    · rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
    · by_cases hxK : x ∈ K
      · have hxW := hKW hxK
        have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H' x :=
          (hH's.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
        rw [(show (fun y => (φ₁ y).im) =ᶠ[𝓝 x] fun y =>
            Real.sin (2 * π * (n + s * H' y)) from by
          filter_upwards [hW.mem_nhds hxW] with y hy
          rw [hφ₁W y hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]).mfderiv_eq]
        have h0 := (hφ₁1 x hxW).1 h
        refine (mfderiv_comp_ne_zero_iff (u := fun t => Real.sin (2 * π * (n + s * t))) hd
          ((((hasDerivAt_id (H' x)).const_mul s).const_add (n : ℝ)).const_mul (2 * π)).sin
          ?_).2 (hreg' x hxW h0)
        simp only [id, h0, mul_zero, add_zero]
        rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring, Real.cos_int_mul_two_pi]
        rcases hs with rfl | rfl <;> simp [hπ.ne']
      · rw [(show (fun y => (φ₁ y).im) =ᶠ[𝓝 x] fun y => (φ y).im from
          (hfar x hxK).fun_comp Complex.im).mfderiv_eq]
        exact hφ.regular x hx ((hfar x hxK).eq_of_nhds ▸ h)
    · have hxK := hedgeK x hx
      rw [(show (fun y => (P.height y, (φ₁ y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (φ y).im) from
        (hfar x hxK).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact hφ.transverse x hx ((hfar x hxK).eq_of_nhds ▸ h)
    · have hxK := hedgeK x hx
      rw [(show (fun y => (P.height y, P.sign y, (φ₁ y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (φ y).im) from
        (hfar x hxK).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact hφ.transverse_sutures x hx hs' ((hfar x hxK).eq_of_nhds ▸ h)
    · rw [(hfar x (hedgeK x (P.filled_subset hx).1)).eq_of_nhds]
      exact hφ.ne_one_of_filled x hx
  -- the new sheet is the compressed one
  have hzero' : ∀ p ∈ c.source,
      H' (c p) = 0 ↔ ‖p.1‖ ^ 2 = compressionProfile p.2 := fun p hp => by
    rw [← IsCompressionChart.mem_compressed_iff (S := {x | x ∈ W ∧ H₁ x = 0}) hp, ← hzero]
    exact ⟨fun h => ⟨hcW (c.map_source hp), h⟩, fun h => h.2⟩
  have hS₁ : P.sheet φ₁ = compressed (P.sheet φ) c := by
    ext x
    by_cases hxt : x ∈ c.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x :=
        ⟨_, c.map_target hxt, c.right_inv hxt⟩
      rw [IsCompressionChart.mem_compressed_iff hp, ← hzero' p hp, ← hφ₁1 _ (hcW hxt)]
      exact ⟨fun h => h.2, fun h => ⟨(hWP _ (hcW hxt)).le, h⟩⟩
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem hxt]
      have h1 := (hfar x fun h => hxt (hKc h)).eq_of_nhds
      exact ⟨fun h => ⟨h.1, h1 ▸ h.2⟩, fun h => ⟨h.1, h1.trans h.2⟩⟩
  let := spaceHalfCharts N
  have hc' : IsCompressionChart (P.sheet φ) c := ⟨hc.source_eq, hc.target_subset, fun p hp => by
    rw [← hc.mem_iff p hp, hWS _ (hcW (c.map_source hp))]
    exact ⟨fun h => ⟨hcW (c.map_source hp), h⟩, fun h => h.2⟩⟩
  exact ⟨φ₁, η, K, hφ₁sheet, hK, hKc, hedgeK, hfar, hηs.continuous, fun _ => rfl, hS₁, hc'⟩

/-- The sheet compressed along a disc in a regular level, without spheres. -/
theorem IsSheet.exists_compressed (hN : IsOrientableManifold 3 N) [SimplyConnectedSpace N]
    (hφ : P.IsSheet φ) (hfree : SphereFree (P.sheet φ)) {O : Set N} (hO : IsOpen O)
    (hOP : ∀ x ∈ O, 0 < P.height x) {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {g : ℂ → N} (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, φ (g z) = 1)
    (hind : ∀ x ∈ O, G x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, (φ y).im)) x)) :
    ∃ φ' : N → ℂ, P.IsSheet φ' ∧ SphereFree (P.sheet φ') ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', (x ∈ O → G x = 0) → φ' =ᶠ[𝓝 x] φ) ∧
      (∃ x ∈ O, G x = 0 ∧ φ x = 1 ∧ φ' x ≠ 1) ∧
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  classical
  obtain ⟨W, H₁, n, s, φ₀, hW, hWO, hH₁, hs, hW1, hφW, hφ₀, hφ₀i, hrange, hrim₀, hreg₁, hind₁⟩ :=
    exists_turn_disc hφ hO hOP hG hdG hg hgO hrim hind
  obtain ⟨c, f, hc, hf, hcφ, hcH, hcW⟩ :=
    exists_chart_of_turn hW hWO hG hdG hH₁ hφ₀ hφ₀i hrange hrim₀ hreg₁ hind₁
  obtain ⟨φ₁, η, K, hφ₁sheet, hK, hKc, hedgeK, hfar, hη, hφ₁η, hS₁, hc'⟩ :=
    exists_compressedMap hφ hW (fun x hx => hOP x (hWO hx)) hs hH₁ hW1 hφW hreg₁ hc hf hcH hcW
  let := spaceHalfCharts N
  have hKe : Disjoint K P.edge := disjoint_right.2 fun x hx => hedgeK x hx
  have hχ := eulerCharacteristic_le_compressed hN hφ hfree hφ₁sheet hc' hS₁ hK hKc hKe
    fun x hx => by
      have h1 := (hfar x hx).eq_of_nhds
      exact ⟨fun h => ⟨h.1, h1 ▸ h.2⟩, fun h => ⟨h.1, h1.trans h.2⟩⟩
  have hsrc : ∀ q : closedBall (0 : E2) 1, ((q : E2), (0 : ℝ)) ∈ c.source := fun q =>
    hc.mem_source (p := ((q : E2), (0 : ℝ)))
      ((mem_closedBall_zero_iff.1 q.2).trans_lt one_lt_two)
      (show |(0 : ℝ)| < 1 by rw [abs_zero]; exact one_pos)
  -- nothing of the level is left near the disc
  have hlevel : ∀ x ∈ c.target, G x = 0 → φ₁ x ≠ 1 := fun x hxt hxG h => by
    have hp := c.map_target hxt
    have h0 : ‖(c.symm x).1‖ ^ 2 = compressionProfile (c.symm x).2 := by
      rw [← IsCompressionChart.mem_compressed_iff (S := P.sheet φ) hp, c.right_inv hxt, ← hS₁]
      exact ⟨(hOP x (hWO (hcW hxt))).le, h⟩
    have hn := norm_nonneg (c.symm x).1
    rcases lt_or_ge (H₁ x) 0 with hneg | hpos
    · have h1 : ¬ ‖(c.symm x).1‖ ≤ 1 := fun hle =>
        ((hcH _ hp).2 hle).not_gt (by rwa [c.right_inv hxt])
      nlinarith [compressionProfile.le_one (c.symm x).2, not_le.1 h1]
    · obtain ⟨q, hq⟩ := hrange.ge ⟨hcW hxt, hxG, hpos⟩
      rw [← hcφ q] at hq
      have h1 := congrArg c.symm hq
      rw [c.left_inv (hsrc q)] at h1
      rw [← h1] at h0
      simp only [compressionProfile.apply_zero] at h0
      nlinarith
  obtain ⟨φ₂, hφ₂, hfree₂, hsheet₂, hedge₂, hev₂, θ₂, hθ₂c, hθ₂⟩ := hφ₁sheet.exists_sphereFree
  refine ⟨φ₂, hφ₂, hfree₂, ?_, fun x hx => (hedge₂ hx).trans (hfar x (hedgeK x hx)).eq_of_nhds,
    fun x hx hxG => ?_, ?_, fun x => η x + θ₂ x, hη.continuousOn.add hθ₂c,
    fun x hx => ?_⟩
  · rw [hsheet₂]
    exact hχ
  · refine (hev₂ x hx).trans (hfar x fun hxK => ?_)
    have hxt := hKc hxK
    exact hlevel x hxt (hxG (hWO (hcW hxt)))
      ((hev₂ x hx).eq_of_nhds.symm.trans hx.2)
  · let q : closedBall (0 : E2) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨hq1, hq2, -⟩ := hrange.le ⟨q, rfl⟩
    have hqt : φ₀ q ∈ c.target := by
      rw [← hcφ q]
      exact c.map_source (hsrc q)
    refine ⟨φ₀ q, hWO hq1, hq2, ?_, fun h => ?_⟩
    · rw [hφW _ hq1, (hrim₀ q).2 (by simp [q]), mul_zero, add_zero,
        show 2 * π * (n : ℝ) = n * (2 * π) by ring, Circle.exp_int_mul_two_pi, Circle.coe_one]
    have hm : φ₀ q ∈ P.sheet φ₂ := ⟨(hOP _ (hWO hq1)).le, h⟩
    exact hlevel _ hqt hq2 ((hev₂ _ hm).eq_of_nhds.symm.trans h)
  · rw [hθ₂ x hx, hφ₁η x, Circle.exp_add, Circle.coe_mul, mul_assoc]

end Canon.Sutured.Piece

end
