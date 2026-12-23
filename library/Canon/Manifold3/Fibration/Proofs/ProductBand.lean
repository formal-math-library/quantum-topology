import Canon.Manifold3.Fibration.Proofs.ArcCrossing
import Canon.Manifold3.Fibration.Proofs.ProductEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The bands that cutting discs give in the upper end

Discs whose trace near the lower end and the side is the middle lines of strips meet the upper end
in arcs.  A slab of the discs gives bands round these arcs with ends on the upper ends of the
strips, the side of the discs matching that of the height in the strips.

## Main results

* `Manifold3.SmoothProductStrips.exists_upperBand`
-/

noncomputable section

open Set Filter Function Topology Metric Canon
open scoped Manifold ContDiff Real

namespace Manifold3

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X]

/-- The rim of a disc component of a surface as a loop from a given point of it. -/
private theorem exists_rimLoop {D : Set X} (hD : IsSmoothTwoSidedSurface D) {x : X}
    (φ : connectedComponentIn D x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {x₀ : X}
    (hx₀ : x₀ ∈ connectedComponentIn D x ∩ (𝓡∂ 3).boundary X) :
    ∃ Λ : ℝ → X, ContinuousOn Λ (Icc 0 1) ∧ InjOn Λ (Ico 0 1) ∧ Λ 0 = x₀ ∧ Λ 1 = x₀ ∧
      Λ '' Icc 0 1 = connectedComponentIn D x ∩ (𝓡∂ 3).boundary X := by
  obtain ⟨g, hg, -, hgs⟩ := exists_isDiscMap_of_homeomorph_closedBall
    (φ.trans (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun z => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
        LinearIsometryEquiv.norm_map]))
  rw [(hD.component x).boundary_eq, manifoldBoundary_eq_boundary] at hgs
  obtain ⟨z₀, hz₀, rfl⟩ := hgs.ge hx₀
  rw [mem_sphere_zero_iff_norm] at hz₀
  have hne : z₀ ≠ 0 := fun h => by simp [h] at hz₀
  let γ : ℝ → ℂ := fun v => z₀ * Circle.exp (2 * π * v)
  have hγ : ∀ v, γ v ∈ sphere (0 : ℂ) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hz₀, Circle.norm_coe, mul_one]
  refine ⟨g ∘ γ, hg.continuousOn.comp (by fun_prop) fun v _ => sphere_subset_closedBall (hγ v),
    fun a ha b hb e => ?_, by simp [γ], by simp [γ], ?_⟩
  · have h := hg.injOn (sphere_subset_closedBall (hγ a)) (sphere_subset_closedBall (hγ b)) e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (mul_left_cancel₀ hne h))
    have hab : a - b = m := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linarith
    have h1 : (-1 : ℝ) < m := by linarith [ha.1, hb.2]
    have h2 : (m : ℝ) < 1 := by linarith [ha.2, hb.1]
    obtain rfl : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast h1
      have : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    simpa [sub_eq_zero] using hab
  · rw [← hgs, image_comp]
    refine congrArg (g '' ·) (subset_antisymm (image_subset_iff.2 fun v _ => hγ v) fun z hz => ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    let w : Circle := ⟨z / z₀, mem_sphere_zero_iff_norm.2 (by simp [hz, hz₀])⟩
    refine ⟨Int.fract (Complex.arg w / (2 * π)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hw : Circle.exp (2 * π * Int.fract (Complex.arg w / (2 * π))) = w := by
      have e : 2 * π * Int.fract (Complex.arg w / (2 * π)) =
          Complex.arg w + (-⌊Complex.arg w / (2 * π)⌋ : ℤ) * (2 * π) := by
        rw [Int.fract, Int.cast_neg]
        field_simp
        ring
      rw [e, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]
    show z₀ * (Circle.exp _ : ℂ) = z
    rw [hw]
    exact mul_div_cancel₀ z hne

/-- A continuous strictly increasing function on an interval has a continuous inverse. -/
private theorem exists_continuousOn_inverse {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hm : StrictMonoOn F (Icc a b)) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc (F a) (F b)) ∧
      ∀ c ∈ Icc (F a) (F b), G c ∈ Icc a b ∧ F (G c) = c := by
  have hsurj : ∀ c ∈ Icc (F a) (F b), ∃ w ∈ Icc a b, F w = c := fun c hc' =>
    intermediate_value_Icc hab hc hc'
  choose! G hG hFG using hsurj
  refine ⟨G, continuousOn_iff_isClosed.2 fun C hC => ⟨F '' (Icc a b ∩ C),
    ((isCompact_Icc.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
    ?_⟩, fun c hc' => ⟨hG c hc', hFG c hc'⟩⟩
  ext c
  refine ⟨fun ⟨hcC, hc'⟩ => ⟨⟨G c, ⟨hG c hc', hcC⟩, hFG c hc'⟩, hc'⟩, ?_⟩
  rintro ⟨⟨w, ⟨hw, hwC⟩, rfl⟩, hc'⟩
  exact ⟨show G (F w) ∈ C from (hm.injOn (hG _ hc') hw (hFG _ hc')).symm ▸ hwC, hc'⟩

variable {P Q : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q] {k : ℕ} {E : ProductEnds X P Q}
  {β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P}

namespace SmoothProductStrips

variable (S : SmoothProductStrips E β) {D : Set X} {s : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ X] in
/-- The level of a slab of a surface is zero on it. -/
private theorem level_eq_zero (Fr : CutFrame D) {x : X} (hx : x ∈ D) :
    x ∈ range Fr.slab ∧ Fr.level x = 0 := by
  have h := Fr.slab_zero ⟨x, hx⟩
  refine ⟨⟨_, h⟩, ?_⟩
  rw [show x = Fr.slab (⟨x, hx⟩, ⟨0, by norm_num⟩) from h.symm, Fr.level_slab]

omit [IsManifold (𝓡∂ 3) ∞ X] in
/-- Across the middle line of a strip the level of the discs is monotone. -/
private theorem exists_increasing (Fr : CutFrame D) {j : Fin k} (hs : |s| < 1 / 4)
    (hline : ∀ T : ℝ, |T| ≤ 5 / 2 → S.strip j ⟨T, s⟩ ∈ D) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ T ∈ ({-2, 0, 2} : Set ℝ),
      (∀ τ ∈ Icc (-δ) δ, S.strip j ⟨T, s + ε * τ⟩ ∈ range Fr.slab) ∧
      StrictMonoOn (fun τ => Fr.level (S.strip j ⟨T, s + ε * τ⟩)) (Icc (-δ) δ) := by
  set Q := stripDomain (11 / 4) (1 / 2)
  set U : Set ℂ := Q ∩ S.strip j ⁻¹' range Fr.slab
  have hU : IsOpen U := (S.contMDiffOn_strip j).continuousOn.isOpen_inter_preimage
    (isOpen_stripDomain _ _) Fr.isOpenEmbedding.isOpen_range
  set F : ℂ → ℝ := fun z => Fr.level (S.strip j z)
  have hF : ContDiffOn ℝ ∞ F U := contMDiffOn_iff_contDiffOn.1
    (Fr.smooth_level.comp ((S.contMDiffOn_strip j).mono inter_subset_left) fun z hz => hz.2)
  have hQ : ∀ T : ℝ, |T| ≤ 5 / 2 → (⟨T, s⟩ : ℂ) ∈ Q := fun T hT =>
    ⟨show |T| < 11 / 4 by linarith, show |s| < 1 / 2 by linarith⟩
  have hUline : ∀ T : ℝ, |T| ≤ 5 / 2 → (⟨T, s⟩ : ℂ) ∈ U := fun T hT =>
    ⟨hQ T hT, (level_eq_zero Fr (hline T hT)).1⟩
  have hdiff : ∀ z ∈ U, HasFDerivAt F (fderiv ℝ F z) z := fun z hz =>
    ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  -- across the line the derivative is not zero
  have hne : ∀ T : ℝ, |T| < 5 / 2 → fderiv ℝ F ⟨T, s⟩ Complex.I ≠ 0 := by
    intro T hT hI
    set z₀ : ℂ := ⟨T, s⟩
    set x := S.strip j z₀
    have hz₀ : z₀ ∈ U := hUline T hT.le
    have hxB : x ∈ (𝓡∂ 3).boundary X :=
      S.carrier_subset (S.mapsTo_strip j (stripDomain_mono (by norm_num) (by norm_num) hz₀.1))
    let a : manifoldBoundary 3 X := ⟨x, manifoldBoundary_eq_boundary (n := 3) (M := X) ▸ hxB⟩
    have hcol : Fr.collar (a, ⟨0, by simp⟩) = x := Fr.isCollar.apply_zero a
    have hlev := Fr.level_proj (a, ⟨0, by simp⟩) Fr.depth_pos.le hz₀.2
    rw [hcol] at hlev
    have hxc : x ∈ range Fr.collar := ⟨_, hcol⟩
    have hco := Fr.isCollar.isOpenEmbedding.isOpen_range.mem_nhds hxc
    have hpx : Fr.proj x = x := (congrArg Fr.proj hcol.symm).trans (Fr.isCollar.proj_apply _)
    have hproj := Fr.isCollar.smooth_proj.contMDiffAt hco
    have hpn : ∀ᶠ y in 𝓝 x, Fr.proj y ∈ S.nbhd j := hproj.continuousAt.eventually_mem
      ((S.isOpen_nbhd j).mem_nhds (hpx.symm ▸ S.strip_mem_nbhd j z₀ hz₀.1))
    set ψ : X → ℂ := fun y => S.coord j (Fr.proj y)
    have hψx : ψ x = z₀ := (congrArg (S.coord j) hpx).trans (S.coord_strip j z₀ hz₀.1)
    have heq : Fr.level =ᶠ[𝓝 x] F ∘ ψ := by
      filter_upwards [hlev, hco, hpn] with y hy ⟨p, hp⟩ hyn
      have hB : Fr.proj y ∈ (𝓡∂ 3).boundary X := by
        rw [← hp, Fr.isCollar.proj_apply, ← manifoldBoundary_eq_boundary]
        exact p.1.2
      simp only [F, ψ, Function.comp_apply, S.strip_coord j _ hyn hB, hy]
    have hψ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ψ x :=
      (((S.contMDiffOn_coord j).contMDiffAt ((S.isOpen_nbhd j).mem_nhds
        (hpx.symm ▸ S.strip_mem_nbhd j z₀ hz₀.1))).comp x hproj).mdifferentiableAt (by simp)
    -- along the line it is zero
    have h1 : fderiv ℝ F z₀ 1 = 0 := by
      have hγ : HasDerivAt (fun t : ℝ => z₀ + t • (1 : ℂ)) (1 : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z₀
      have hd := (hdiff _ hz₀).comp_hasDerivAt_of_eq 0 hγ (by simp)
      refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have : ∀ᶠ t : ℝ in 𝓝 0, |T + t| ≤ 5 / 2 := by
        have h : ContinuousAt (fun t : ℝ => |T + t|) 0 := by fun_prop
        exact h.eventually (ge_mem_nhds (by simpa using hT))
      filter_upwards [this] with t ht
      show F (z₀ + t • (1 : ℂ)) = 0
      rw [show z₀ + t • (1 : ℂ) = ⟨T + t, s⟩ by apply Complex.ext <;> simp [z₀]]
      exact (level_eq_zero Fr (hline _ ht)).2
    have h0 : fderiv ℝ F z₀ = 0 := ContinuousLinearMap.ext fun w => by
      rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add,
        map_smul, map_smul, h1, show fderiv ℝ F z₀ Complex.I = 0 from hI]
      simp
    obtain ⟨v, hv⟩ := Fr.regular x hz₀.2
    have hd := (HasMFDerivAt.comp x (hψx.symm ▸ (hdiff _ hz₀).hasMFDerivAt)
      hψ.hasMFDerivAt).congr_of_eventuallyEq heq
    refine hv ((congrArg (fun L => L v) hd.mfderiv).trans ?_)
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) ψ x v))
      ((congrArg (fderiv ℝ F) hψx).trans h0)
  set φ : ℝ → ℝ := fun T => fderiv ℝ F ⟨T, s⟩ Complex.I
  have hDc : ContinuousOn (fun z => fderiv ℝ F z Complex.I) U :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hline_c : ∀ T : ℝ, ∀ e : ℝ, Continuous fun τ : ℝ => (⟨T, s + e * τ⟩ : ℂ) := fun T e => by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hφc : ContinuousOn φ (Icc (-2) 2) := hDc.comp
    (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    fun T hT => hUline T (abs_le.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  set ε : ℝ := if 0 < φ 0 then 1 else -1
  have hε : |ε| = 1 := by simp only [ε]; split_ifs <;> simp
  have hpos : ∀ T ∈ Icc (-2 : ℝ) 2, 0 < ε * φ T := by
    have hne' : ∀ T ∈ Icc (-2 : ℝ) 2, φ T ≠ 0 := fun T hT =>
      hne T (abs_lt.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩)
    intro T hT
    have hsame : 0 < φ 0 ↔ 0 < φ T := by
      have hsub : uIcc 0 T ⊆ Icc (-2 : ℝ) 2 := ordConnected_Icc.uIcc_subset (by norm_num) hT
      by_contra h
      obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (hφc.mono hsub)
        (show (0 : ℝ) ∈ uIcc (φ 0) (φ T) by
          rw [mem_uIcc]
          rcases lt_or_gt_of_ne (hne' 0 (by norm_num)) with h0 | h0 <;>
            rcases lt_or_gt_of_ne (hne' T hT) with h1 | h1
          · exact absurd (iff_of_false h0.not_gt h1.not_gt) h
          · exact .inl ⟨h0.le, h1.le⟩
          · exact .inr ⟨h1.le, h0.le⟩
          · exact absurd (iff_of_true h0 h1) h)
      exact hne' t (hsub ht) ht0
    simp only [ε]
    split_ifs with h
    · simpa using hsame.1 h
    · have := lt_of_le_of_ne (not_lt.1 (mt hsame.2 h)) (hne' T hT)
      linarith
  have hev : ∀ T ∈ ({-2, 0, 2} : Set ℝ), ∀ᶠ τ : ℝ in 𝓝 0, (⟨T, s + ε * τ⟩ : ℂ) ∈ U ∧
      0 < ε * fderiv ℝ F ⟨T, s + ε * τ⟩ Complex.I := by
    intro T hT
    have hT2 : T ∈ Icc (-2 : ℝ) 2 := by
      rcases hT with rfl | rfl | rfl <;> norm_num
    have h0 : (⟨T, s + ε * 0⟩ : ℂ) ∈ U := by
      simpa using hUline T (abs_le.2 ⟨by linarith [hT2.1], by linarith [hT2.2]⟩)
    have hc := (hline_c T ε).continuousAt (x := 0)
    refine (hc.eventually_mem (hU.mem_nhds h0)).and ?_
    have hc' : ContinuousAt (fun τ : ℝ => ε * fderiv ℝ F ⟨T, s + ε * τ⟩ Complex.I) 0 :=
      continuousAt_const.mul ((hDc.continuousAt (hU.mem_nhds h0)).comp
        (f := fun τ : ℝ => (⟨T, s + ε * τ⟩ : ℂ)) hc)
    exact hc'.eventually (lt_mem_nhds (by simpa using hpos T hT2))
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1
    ((hev (-2) (by simp)).and ((hev 0 (by simp)).and (hev 2 (by simp))))
  refine ⟨ε, hε, min (d / 2) (1 / 8), lt_min (half_pos hd) (by norm_num), min_le_right _ _,
    fun T hT => ?_⟩
  have hgood : ∀ τ ∈ Icc (-min (d / 2) (1 / 8)) (min (d / 2) (1 / 8)),
      (⟨T, s + ε * τ⟩ : ℂ) ∈ U ∧ 0 < ε * fderiv ℝ F ⟨T, s + ε * τ⟩ Complex.I := by
    intro τ hτ
    have hτd : dist τ 0 < d := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, min_le_left (d / 2) (1 / 8)]
    obtain ⟨h1, h2, h3⟩ := hd' hτd
    rcases hT with rfl | rfl | rfl
    exacts [h1, h2, h3]
  refine ⟨fun τ hτ => (hgood τ hτ).1.2, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hF.continuousOn.comp (hline_c T ε).continuousOn fun τ hτ => (hgood τ hτ).1) fun τ hτ => ?_⟩
  obtain ⟨h1, h2⟩ := hgood τ (interior_subset hτ)
  have hγ : HasDerivAt (fun t : ℝ => (⟨T, s + ε * t⟩ : ℂ)) (ε • Complex.I) τ := by
    have e : (fun t : ℝ => (⟨T, s + ε * t⟩ : ℂ)) =
        fun t : ℝ => (⟨T, s⟩ : ℂ) + t • (ε • Complex.I) :=
      funext fun t => by apply Complex.ext <;> simp [mul_comm]
    rw [e]
    simpa using ((hasDerivAt_id τ).smul_const (ε • Complex.I)).const_add (⟨T, s⟩ : ℂ)
  show 0 < deriv (F ∘ fun t : ℝ => (⟨T, s + ε * t⟩ : ℂ)) τ
  rw [((hdiff _ h1).comp_hasDerivAt τ hγ).deriv, map_smul]
  exact h2

variable [T2Space X] [CompactSpace P] [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace Q]

/-- The band round the arc in the upper end of one disc. -/
private theorem exists_componentBand (hs : |s| < 1 / 4) (hD : IsSmoothTwoSidedSurface D)
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) (j : Fin k)
    (φ : connectedComponentIn D (S.strip j ⟨0, s⟩) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hj : S.strip j ⟨0, s⟩ ∈ D)
    (hcore : D ∩ S.core = ⋃ i, S.strip i '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s})
    (honly : ∀ x ∈ connectedComponentIn D (S.strip j ⟨0, s⟩), x ∈ S.core →
      ∃ z : ℂ, |z.re| ≤ 5 / 2 ∧ z.im = s ∧ S.strip j z = x)
    (Fr : CutFrame D) :
    ∃ η : ℝ, η ≠ 0 ∧ |η| ≤ 1 / 8 ∧ ∃ band : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 → X,
      Continuous band ∧ Injective band ∧ range band ⊆ range E.top ∧
      (∃ O : Set X, IsOpen O ∧ band '' {q | |(q.2 : ℝ)| < 1} = O ∩ range E.top) ∧
      (∀ q, band q ∈ range E.bottom ∪ range E.side ↔ |(q.1 : ℝ)| = 1) ∧
      (∀ a t : Icc (-1 : ℝ) 1, |(a : ℝ)| = 1 → band (a, t) = S.strip j ⟨2 * a, s + η * t⟩) ∧
      range (fun a => band (a, ⟨0, by norm_num⟩)) =
        connectedComponentIn D (S.strip j ⟨0, s⟩) ∩ range E.top ∧
      (∀ q, band q ∈ range Fr.slab ∧
        Fr.retr (band q) ∈ connectedComponentIn D (S.strip j ⟨0, s⟩) ∧
        (0 < (q.2 : ℝ) → 0 < Fr.level (band q)) ∧ ((q.2 : ℝ) < 0 → Fr.level (band q) < 0)) ∧
      ∀ t : Icc (-1 : ℝ) 1, S.strip j ⟨0, s + η * t⟩ ∈ range Fr.slab ∧
        (0 < (t : ℝ) → 0 < Fr.level (S.strip j ⟨0, s + η * t⟩)) ∧
        ((t : ℝ) < 0 → Fr.level (S.strip j ⟨0, s + η * t⟩) < 0) := by
  classical
  set x₀ := S.strip j ⟨0, s⟩
  set C := connectedComponentIn D x₀
  set B := (𝓡∂ 3).boundary X with hBdef
  have hline : ∀ T : ℝ, |T| ≤ 5 / 2 → S.strip j ⟨T, s⟩ ∈ C := by
    have hIcc : ∀ {T : ℝ}, |T| ≤ 5 / 2 → T ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := fun h => abs_le.1 h
    have hpc : IsPreconnected ((fun T : ℝ => S.strip j ⟨T, s⟩) '' Icc (-(5 / 2)) (5 / 2)) :=
      isPreconnected_Icc.image _ ((S.continuousOn_strip j).comp
        (by simp only [Complex.mk_eq_add_mul_I]; fun_prop) fun T hT =>
          ⟨show |T| < 3 by linarith [abs_le.2 hT], show |s| < 1 by linarith⟩)
    exact fun T hT => hpc.subset_connectedComponentIn
      (mem_image_of_mem _ (hIcc (T := 0) (by norm_num)))
      (image_subset_iff.2 fun T hT => (hcore.ge (mem_iUnion.2
        ⟨j, ⟨T, s⟩, ⟨abs_le.2 hT, rfl⟩, rfl⟩)).1) (mem_image_of_mem _ (hIcc hT))
  obtain ⟨ε, hε, δ, hδ, hδ8, hinc⟩ := S.exists_increasing Fr hs fun T hT =>
    connectedComponentIn_subset _ _ (hline T hT)
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hdom : ∀ {T τ : ℝ}, |T| ≤ 5 / 2 → τ ∈ Icc (-δ) δ →
      (⟨T, s + ε * τ⟩ : ℂ) ∈ stripDomain (11 / 4) (1 / 2) := fun {T τ} hT hτ => by
    refine ⟨show |T| < 11 / 4 by linarith, (abs_add_le s (ε * τ)).trans_lt ?_⟩
    rw [abs_mul, hε, one_mul]
    linarith [abs_le.2 hτ]
  have hdom3 : ∀ {z : ℂ}, z ∈ stripDomain (11 / 4) (1 / 2) → z ∈ stripDomain 3 1 :=
    fun h => stripDomain_mono (by norm_num) (by norm_num) h
  have hstripB : ∀ {z : ℂ}, z ∈ stripDomain 3 1 → S.strip j z ∈ B := fun hz =>
    S.carrier_subset (S.mapsTo_strip j hz)
  set Top := range E.top
  set Low := range E.bottom ∪ range E.side
  have hTopLow : ∀ {z : ℂ}, z ∈ stripDomain 3 1 → |z.re| = 2 → S.strip j z ∈ Top ∩ Low := by
    intro z hz h2
    refine ⟨(S.strip_mem_top_iff j z hz).2 h2.ge, .inr ⟨(⟨bandPoint β j z, ?_⟩, 1), ?_⟩⟩
    · rw [bandPoint, hmem]
      rcases (abs_eq zero_le_two).1 h2 with h | h <;> simp [h, coe_projIcc]
    · exact (S.strip_side j z hz _ 1 (by norm_num [h2])).symm
  -- the slab as a map of the product with the line
  let sl : X × ℝ → X := fun p => if h : p.1 ∈ D ∧ p.2 ∈ Ioo (-3 : ℝ) 3 then
    Fr.slab (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else p.1
  have hsl : ∀ p : D × Ioo (-3 : ℝ) 3, sl (p.1, p.2) = Fr.slab p := fun p =>
    dif_pos (⟨p.1.2, p.2.2⟩ : ((p.1 : X), (p.2 : ℝ)).1 ∈ D ∧ _)
  have hslc : ContinuousOn sl (D ×ˢ Ioo (-3) 3) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Fr.isOpenEmbedding.continuous.comp
      ((continuous_subtype_val.fst.subtype_mk fun p => p.2.1).prodMk
        (continuous_subtype_val.snd.subtype_mk fun p => p.2.2) :
        Continuous fun p : ↥(D ×ˢ Ioo (-3 : ℝ) 3) => ((⟨p.1.1, p.2.1⟩ : D),
          (⟨p.1.2, p.2.2⟩ : Ioo (-3 : ℝ) 3)))).congr fun p => ?_
    exact (hsl (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)).symm
  have hsl3 : ∀ {c : ℝ}, c ∈ Icc (-1 : ℝ) 1 → c ∈ Ioo (-3 : ℝ) 3 := fun {c} hc =>
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hretr : ∀ {y : X}, y ∈ range Fr.slab →
      Fr.retr y ∈ D ∧ sl (Fr.retr y, Fr.level y) = y ∧ Fr.level y ∈ Ioo (-3 : ℝ) 3 ∧
        (y ∈ B → Fr.retr y ∈ B) := by
    rintro _ ⟨p, rfl⟩
    rw [Fr.retr_slab, Fr.level_slab]
    refine ⟨p.1.2, hsl p, p.2.2, fun h => ?_⟩
    have h' := (Fr.slab_mem_boundary p).1
    rw [manifoldBoundary_eq_boundary] at h'
    exact h' h
  have hslr : ∀ {x : X} {c : ℝ}, x ∈ D → c ∈ Ioo (-3 : ℝ) 3 →
      sl (x, c) ∈ range Fr.slab ∧ Fr.retr (sl (x, c)) = x ∧ Fr.level (sl (x, c)) = c ∧
        (sl (x, c) ∈ B ↔ x ∈ B) := by
    intro x c hx hc
    rw [show sl (x, c) = _ from hsl (⟨x, hx⟩, ⟨c, hc⟩)]
    refine ⟨mem_range_self _, Fr.retr_slab _, Fr.level_slab _, ?_⟩
    have h := Fr.slab_mem_boundary (⟨x, hx⟩, ⟨c, hc⟩)
    rwa [manifoldBoundary_eq_boundary] at h
  have hx₀ : x₀ ∈ C ∩ B := ⟨mem_connectedComponentIn hj,
    hstripB ⟨by norm_num, show |s| < 1 by linarith⟩⟩
  obtain ⟨Λ, hΛc, hΛi, hΛ0, hΛ1, hΛr⟩ := exists_rimLoop hD φ hx₀
  have hKD : Λ '' Icc 0 1 ⊆ D := hΛr.le.trans fun x hx => connectedComponentIn_subset _ _ hx.1
  -- the crossings
  let T : Bool → ℝ := fun b => if b then 2 else -2
  have hT : ∀ b, T b ∈ ({-2, 0, 2} : Set ℝ) ∧ |T b| = 2 ∧ |T b| ≤ 5 / 2 := fun b => by
    cases b <;> norm_num [T]
  let L : Bool → ℝ → X := fun b τ => S.strip j ⟨T b, s + ε * τ⟩
  have hLc : ∀ b, ContinuousOn (L b) (Icc (-δ) δ) := fun b => (S.continuousOn_strip j).comp
    (by simp only [Complex.mk_eq_add_mul_I]; fun_prop) fun τ hτ => hdom3 (hdom (hT b).2.2 hτ)
  have hL : ∀ b, ∀ τ ∈ Icc (-δ) δ, L b τ ∈ range Fr.slab := fun b => (hinc _ (hT b).1).1
  let F : Bool → ℝ → ℝ := fun b τ => Fr.level (L b τ)
  have hFm : ∀ b, StrictMonoOn (F b) (Icc (-δ) δ) := fun b => (hinc _ (hT b).1).2
  have hFc : ∀ b, ContinuousOn (F b) (Icc (-δ) δ) := fun b =>
    Fr.smooth_level.continuousOn.comp (hLc b) (hL b)
  have h0δ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hL0 : ∀ b, L b 0 ∈ C := fun b => by simpa [L] using hline _ (hT b).2.2
  have hF0 : ∀ b, F b 0 = 0 := fun b =>
    (level_eq_zero Fr (connectedComponentIn_subset _ _ (hL0 b))).2
  choose G hGc hG using fun b =>
    exists_continuousOn_inverse (by linarith : -δ ≤ δ) (hFc b) (hFm b)
  obtain ⟨c₀, hc₀, hc₀1, hc₀F⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ b, Icc (-c₀) c₀ ⊆ Icc (F b (-δ)) (F b δ) := by
    have h : ∀ b, F b (-δ) < 0 ∧ 0 < F b δ := fun b => by
      constructor <;> rw [← hF0 b]
      exacts [hFm b (left_mem_Icc.2 (by linarith)) h0δ (by linarith),
        hFm b h0δ (right_mem_Icc.2 (by linarith)) hδ]
    refine ⟨min 1 (min (min (-F false (-δ)) (F false δ)) (min (-F true (-δ)) (F true δ))),
      lt_min one_pos (lt_min (lt_min (neg_pos.2 (h _).1) (h _).2)
        (lt_min (neg_pos.2 (h _).1) (h _).2)), min_le_left _ _, fun b c hc => ?_⟩
    cases b <;> simp only [mem_Icc, neg_le, le_min_iff] at hc ⊢ <;>
      constructor <;> linarith [hc.1.2.1.1, hc.1.2.1.2, hc.1.2.2.1, hc.1.2.2.2, hc.2.2.1.1,
        hc.2.2.1.2, hc.2.2.2.1, hc.2.2.2.2]
  let r : Bool → X := fun b => L b 0
  let ρ : Bool → ℝ → X := fun b c => Fr.retr (L b (G b c))
  have hρC : ∀ b, ∀ τ ∈ Icc (-δ) δ, Fr.retr (L b τ) ∈ C ∩ B := by
    intro b τ hτ
    have hpc : IsPreconnected ((fun τ => Fr.retr (L b τ)) '' Icc (-δ) δ) :=
      isPreconnected_Icc.image _ (Fr.continuousOn_retr.comp (hLc b) (hL b))
    have h0 : Fr.retr (L b 0) = L b 0 := by
      have h := connectedComponentIn_subset _ _ (hL0 b)
      rw [← show Fr.slab (⟨_, h⟩, ⟨0, by norm_num⟩) = L b 0 from Fr.slab_zero _, Fr.retr_slab]
      exact (Fr.slab_zero ⟨_, h⟩).symm
    refine ⟨?_, (hretr (hL b τ hτ)).2.2.2 (hstripB (hdom3 (hdom (hT b).2.2 hτ)))⟩
    rw [show C = connectedComponentIn D (Fr.retr (L b 0)) from
      connectedComponentIn_eq (h0.symm ▸ hL0 b)]
    exact hpc.subset_connectedComponentIn (mem_image_of_mem _ h0δ)
      (image_subset_iff.2 fun τ hτ => (hretr (hL b τ hτ)).1) (mem_image_of_mem _ hτ)
  have hρ : ∀ b, ∀ c ∈ Icc (-c₀) c₀, ρ b c ∈ C ∩ B ∧ sl (ρ b c, c) = L b (G b c) := by
    intro b c hc
    obtain ⟨hG1, hG2⟩ := hG b c (hc₀F b hc)
    refine ⟨hρC b _ hG1, ?_⟩
    have h := (hretr (hL b _ hG1)).2.1
    rw [show Fr.level (L b (G b c)) = c from hG2] at h
    exact h
  let W : Bool → Set X := fun b =>
    S.nbhd j ∩ S.coord j ⁻¹' {z | |z.re - T b| < 1 / 4 ∧ |z.im - s| < δ}
  have hKC : ∀ {x}, x ∈ Λ '' Icc 0 1 ↔ x ∈ C ∧ x ∈ B := fun {x} => by rw [hΛr]; rfl
  have hstart : Λ 0 ∉ Top := fun h => by
    rw [hΛ0, S.strip_mem_top_iff j _ ⟨by norm_num, show |s| < 1 by linarith⟩] at h
    norm_num at h
  have hp : (⟨9 / 4, s⟩ : ℂ) ∈ stripDomain 3 1 :=
    ⟨show |(9 / 4 : ℝ)| < 3 by norm_num, show |s| < 1 by linarith⟩
  have hpLow : S.strip j ⟨9 / 4, s⟩ ∉ Low := by
    rintro (h | h)
    · have h' := (S.strip_mem_bottom_iff j _ hp).1 h
      norm_num at h'
    · have h' := S.abs_re_le_of_strip_mem_side j _ hp h
      norm_num at h'
  have : CompactSpace ((𝓡∂ 2).boundary P) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := P) (n := ∞) (by simp)).isCompact
  refine Exists.elim
    (exists_band_of_crossings (B := B) (Top := Top) (Low := Low)
      (isCompact_range E.top.continuous).isClosed
      ((isCompact_range E.bottom.continuous).union (isCompact_range
        E.side.continuous (X := _))).isClosed
      (by rw [hBdef, E.boundary_eq, union_comm]) hΛc hΛi (hΛ0.trans hΛ1.symm) hstart
      (hKC.2 ⟨hline (9 / 4) (by norm_num), hstripB hp⟩) hpLow
      (slab := sl) (hslc.mono (prod_mono hKD fun c hc => hsl3 hc))
      (fun a ha b hb e => by
        obtain ⟨-, h1, h2, -⟩ := hslr (hKD ha.1) (hsl3 ha.2)
        obtain ⟨-, h1', h2', -⟩ := hslr (hKD hb.1) (hsl3 hb.2)
        exact Prod.ext (h1.symm.trans ((congrArg Fr.retr e).trans h1'))
          (h2.symm.trans ((congrArg Fr.level e).trans h2')))
      (fun a ha => (hslr (hKD ha.1) (hsl3 ha.2)).2.2.2.2 (hKC.1 ha.1).2)
      (fun x hx => (dif_pos (show x ∈ D ∧ (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 from
        ⟨hKD hx, by norm_num⟩)).trans (Fr.slab_zero ⟨x, hKD hx⟩))
      (fun V hV => ⟨Fr.slab '' {p | (p.1 : X) ∈ C ∧ |(p.2 : ℝ)| < 1 ∧
          ((p.1 : X), (p.2 : ℝ)) ∈ V},
        ?_, ?_⟩)
      (r := r) ?_ ?_ (ρ := ρ) (W := W) hc₀ hc₀1 (fun b => ?_) (fun b c hc => ?_) (fun b => ?_)
      (fun b => ⟨?_, ?_⟩) ?_ (F := F) hδ hFc hFm hF0) fun η h => ?_
  · -- an open part of the slab
    refine Fr.isOpenEmbedding.isOpenMap _ ?_
    have hC : IsOpen (Subtype.val ⁻¹' C : Set D) := by
      have h := ((hD.isClosed_component x₀).2.preimage
        (continuous_subtype_val : Continuous ((↑) : D → X))).isOpen_compl
      convert h using 1
      ext y
      simp [C]
    simp only [ofPred_and]
    exact (hC.preimage continuous_fst).inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (hV.preimage (by fun_prop)))
  · ext y
    constructor
    · rintro ⟨⟨x, c⟩, ⟨⟨hx, hc⟩, hV'⟩, rfl⟩
      have hc3 := hsl3 (Ioo_subset_Icc_self hc)
      exact ⟨⟨(⟨x, hKD hx⟩, ⟨c, hc3⟩), ⟨(hKC.1 hx).1, abs_lt.2 hc, hV'⟩,
        (hsl (⟨x, hKD hx⟩, ⟨c, hc3⟩)).symm⟩,
        (hslr (hKD hx) hc3).2.2.2.2 (hKC.1 hx).2⟩
    · rintro ⟨⟨p, ⟨hpC, hp1, hpV⟩, rfl⟩, hB⟩
      refine ⟨(p.1, p.2), ⟨⟨hKC.2 ⟨hpC, ?_⟩, abs_lt.1 hp1⟩, hpV⟩, hsl p⟩
      rw [← hsl p] at hB
      exact (hslr p.1.2 p.2.2).2.2.2.1 hB
  · -- the two crossings
    intro h
    have h' := S.injOn_strip j (hdom3 (hdom (hT false).2.2 h0δ))
      (hdom3 (hdom (hT true).2.2 h0δ)) h
    have := congrArg Complex.re h'
    norm_num [T] at this
  · refine subset_antisymm ?_ ?_
    · rintro x ⟨hxK, hxT, hxL⟩
      obtain ⟨z, hz, him, rfl⟩ := honly x (hKC.1 hxK).1
        (hxL.elim (fun h => S.bottom_subset h) fun h => S.side_subset h)
      have hz3 : z ∈ stripDomain 3 1 :=
        ⟨by linarith, show |z.im| < 1 by rw [him]; linarith⟩
      have h2 : |z.re| ≤ 2 := hxL.elim
        (fun h => ((S.strip_mem_bottom_iff j z hz3).1 h).trans (by norm_num))
        fun h => S.abs_re_le_of_strip_mem_side j z hz3 h
      have hre := le_antisymm h2 ((S.strip_mem_top_iff j z hz3).1 hxT)
      rcases (abs_eq zero_le_two).1 hre with h | h
      · right
        exact congrArg (S.strip j) (Complex.ext (by simp [T, h]) (by simp [him]))
      · left
        exact congrArg (S.strip j) (Complex.ext (by simp [T, h]) (by simp [him]))
    · rintro x (rfl | rfl)
      · exact ⟨hKC.2 ⟨hL0 false, hstripB (hdom3 (hdom (hT false).2.2 h0δ))⟩,
          hTopLow (hdom3 (hdom (hT false).2.2 h0δ)) (hT false).2.1⟩
      · exact ⟨hKC.2 ⟨hL0 true, hstripB (hdom3 (hdom (hT true).2.2 h0δ))⟩,
          hTopLow (hdom3 (hdom (hT true).2.2 h0δ)) (hT true).2.1⟩
  · exact Fr.continuousOn_retr.comp ((hLc b).comp ((hGc b).mono (hc₀F b))
      fun c hc => (hG b c (hc₀F b hc)).1) fun c hc => hL b _ (hG b c (hc₀F b hc)).1
  · obtain ⟨h1, h2⟩ := hρ b c hc
    exact ⟨hKC.2 h1, h2 ▸ hTopLow (hdom3 (hdom (hT b).2.2 (hG b c (hc₀F b hc)).1)) (hT b).2.1⟩
  · have hI : (0 : ℝ) ∈ Icc (F b (-δ)) (F b δ) := hc₀F b ⟨by linarith, hc₀.le⟩
    have e : G b 0 = 0 :=
      (hFm b).injOn (hG b 0 hI).1 h0δ ((hG b 0 hI).2.trans (hF0 b).symm)
    have h := connectedComponentIn_subset _ _ (hL0 b)
    show Fr.retr (L b (G b 0)) = L b 0
    rw [e, ← show Fr.slab (⟨_, h⟩, ⟨0, by norm_num⟩) = L b 0 from Fr.slab_zero _, Fr.retr_slab]
    exact (Fr.slab_zero ⟨_, h⟩).symm
  · refine (S.contMDiffOn_coord j).continuousOn.isOpen_inter_preimage (S.isOpen_nbhd j) ?_
    exact (isOpen_lt (f := fun z : ℂ => |z.re - T b|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun z : ℂ => |z.im - s|) (by fun_prop) continuous_const)
  · have hz := hdom (hT b).2.2 h0δ
    refine ⟨S.strip_mem_nbhd j _ hz, ?_⟩
    show S.coord j (S.strip j ⟨T b, s + ε * 0⟩) ∈
      {z : ℂ | |z.re - T b| < 1 / 4 ∧ |z.im - s| < δ}
    rw [S.coord_strip j _ hz]
    exact ⟨by simp, by simpa using hδ⟩
  · -- near a crossing there is no other
    rintro b x hx c hc hTL ⟨hn, hre, him⟩
    obtain ⟨hsr, hsretr, hsl', hsB⟩ :=
      hslr (hKD hx) (hsl3 (Icc_subset_Icc (by linarith) hc₀1 hc))
    have hyB : sl (x, c) ∈ B := hsB.2 (hKC.1 hx).2
    have hstrip := S.strip_coord j _ hn hyB
    have hz := hdom3 (S.mapsTo_coord j hn)
    set z := S.coord j (sl (x, c))
    have h2le : 2 ≤ |z.re| := (S.strip_mem_top_iff j z hz).1 (hstrip ▸ hTL.1)
    have hle2 : |z.re| ≤ 2 := by
      rcases (hstrip.symm ▸ hTL.2 : S.strip j z ∈ Low) with h | h
      · exact ((S.strip_mem_bottom_iff j z hz).1 h).trans (by norm_num)
      · exact S.abs_re_le_of_strip_mem_side j z hz h
    have hreT : z.re = T b := by
      rcases (abs_eq zero_le_two).1 (le_antisymm hle2 h2le) with h | h <;> cases b <;>
        simp only [T, h, Bool.false_eq_true, if_false, if_true] at hre ⊢ <;> norm_num at hre
    have hτ : ε * (z.im - s) ∈ Icc (-δ) δ :=
      abs_le.1 (by rw [abs_mul, hε, one_mul]; exact him.le)
    have hy : L b (ε * (z.im - s)) = sl (x, c) := by
      rw [← hstrip]
      exact congrArg (S.strip j) (Complex.ext (by simp [hreT]) (by simp [← mul_assoc, hεε]))
    have hcI := hc₀F b hc
    have e : G b c = ε * (z.im - s) := (hFm b).injOn (hG b c hcI).1 hτ
      ((hG b c hcI).2.trans (by simp only [F, hy, hsl']))
    show x = Fr.retr (L b (G b c))
    rw [e, hy, hsretr]
  -- the band
  obtain ⟨hη, band, hbandc, hbandi, hbandT, hbandO, hbandLow, hbandend, hbandmid, hbandq⟩ := h
  have hη' : ∀ t : Icc (-1 : ℝ) 1, η * (t : ℝ) ∈ Icc (-δ) δ := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2, hη.1, hη.2]
  refine ⟨ε * η, mul_ne_zero (fun h => by simp [h] at hε) hη.1.ne',
    by rw [abs_mul, hε, one_mul, abs_of_pos hη.1]; linarith [hη.2],
    band, hbandc, hbandi, hbandT, hbandO, hbandLow,
    fun a t ha => ?_, ?_, fun q => ?_, fun t => ?_⟩
  · obtain ⟨b, hb, rfl⟩ : ∃ b : Bool, T b = 2 * (a : ℝ) ∧
        a = ⟨if b then 1 else -1, by cases b <;> norm_num⟩ := by
      rcases (abs_eq zero_le_one).1 ha with h | h
      · exact ⟨true, by simp [T, h], Subtype.ext (by simp [h])⟩
      · exact ⟨false, by simp [T, h], Subtype.ext (by simp [h])⟩
    obtain ⟨hF, h⟩ := hbandend b t
    have e : G b (F b (η * t)) = η * t :=
      (hFm b).injOn (hG b _ (hc₀F b hF)).1 (hη' t) (hG b _ (hc₀F b hF)).2
    rw [h, (hρ b _ hF).2, e]
    show S.strip j ⟨T b, _⟩ = _
    rw [hb, mul_assoc]
  · rw [hbandmid, hΛr]
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨h1, h2⟩ =>
      ⟨⟨h1, E.boundary_eq.ge (Or.inr h2)⟩, h2⟩⟩
  · obtain ⟨x, hx, c, hc, e, hpos, hneg⟩ := hbandq q
    obtain ⟨h1, h2, h3, -⟩ := hslr (hKD hx) (hsl3 hc)
    rw [e, h2, h3]
    exact ⟨h1, (hKC.1 hx).1, hpos, hneg⟩
  · obtain ⟨h1, h2⟩ := hinc 0 (by simp)
    have h0 : Fr.level (S.strip j ⟨0, s + ε * 0⟩) = 0 := by
      rw [mul_zero, add_zero]
      exact (level_eq_zero Fr (connectedComponentIn_subset _ _ (hline 0 (by norm_num)))).2
    rw [mul_assoc]
    exact ⟨h1 _ (hη' t),
      fun h => h0.symm.trans_lt (h2 h0δ (hη' t) (mul_pos hη.1 h)),
      fun h => (h2 (hη' t) h0δ (mul_neg_of_pos_of_neg hη.1 h)).trans_eq h0⟩

/-- The discs give bands in the upper end which start and end at the upper ends of the strips. -/
theorem exists_upperBand [T2Space P] [T2Space Q]
    (hs : |s| < 1 / 4) (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1)
    (hD : IsSmoothTwoSidedSurface D)
    (hdisc : ∀ x ∈ D, Nonempty (connectedComponentIn D x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hcover : ∀ x ∈ D, ∃ j, S.strip j ⟨0, s⟩ ∈ connectedComponentIn D x)
    (hstrip : ∀ i, S.strip i ⟨0, s⟩ ∈ D)
    (hdist : ∀ i j, S.strip j ⟨0, s⟩ ∈ connectedComponentIn D (S.strip i ⟨0, s⟩) → i = j)
    (hcore : D ∩ S.core = ⋃ j, S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s})
    (Fr : CutFrame D) :
    ∃ (η : Fin k → ℝ) (β' : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → Q),
      (∀ j, η j ≠ 0 ∧ |η j| ≤ 1 / 8) ∧ IsEmbedding β' ∧
      IsOpen (β' '' {q | |(q.2 : ℝ)| < 1}) ∧
      (∀ q, β' q ∈ (𝓡∂ 2).boundary Q ↔ |(q.1.2 : ℝ)| = 1) ∧
      (∀ j (a t : Icc (-1 : ℝ) 1), |(a : ℝ)| = 1 →
        E.top (β' ((j, a), t)) = S.strip j ⟨2 * a, s + η j * t⟩) ∧
      E.top '' range (fun a => β' (a, ⟨0, by norm_num⟩)) = D ∩ range E.top ∧
      (∀ j a, E.top (β' ((j, a), ⟨0, by norm_num⟩)) ∈
        connectedComponentIn D (S.strip j ⟨0, s⟩)) ∧
      (∀ q, E.top (β' q) ∈ range Fr.slab ∧ (0 < (q.2 : ℝ) → 0 < Fr.level (E.top (β' q))) ∧
        ((q.2 : ℝ) < 0 → Fr.level (E.top (β' q)) < 0)) ∧
      ∀ j (t : Icc (-1 : ℝ) 1), S.strip j ⟨0, s + η j * t⟩ ∈ range Fr.slab ∧
        (0 < (t : ℝ) → 0 < Fr.level (S.strip j ⟨0, s + η j * t⟩)) ∧
        ((t : ℝ) < 0 → Fr.level (S.strip j ⟨0, s + η j * t⟩) < 0) := by
  classical
  have hmine : ∀ j, ∀ x ∈ connectedComponentIn D (S.strip j ⟨0, s⟩), x ∈ S.core →
      ∃ z : ℂ, |z.re| ≤ 5 / 2 ∧ z.im = s ∧ S.strip j z = x := by
    intro j x hx hxc
    obtain ⟨i, z, ⟨hz, him⟩, rfl⟩ :=
      mem_iUnion.1 (hcore.le ⟨connectedComponentIn_subset _ _ hx, hxc⟩)
    have hpc : IsPreconnected (S.strip i '' {w : ℂ | |w.re| ≤ 5 / 2 ∧ w.im = s}) := by
      refine IsPreconnected.image ?_ _ ((S.continuousOn_strip i).mono fun w hw =>
        ⟨by linarith [hw.1], show |w.im| < 1 by rw [hw.2]; linarith⟩)
      rw [show {w : ℂ | |w.re| ≤ 5 / 2 ∧ w.im = s} =
          Complex.reLm ⁻¹' Icc (-(5 / 2) : ℝ) (5 / 2) ∩ Complex.imLm ⁻¹' {s} from
        Set.ext fun w => and_congr_left' abs_le]
      exact (((convex_Icc (-(5 / 2) : ℝ) (5 / 2)).linear_preimage Complex.reLm).inter
        ((convex_singleton s).linear_preimage Complex.imLm)).isPreconnected
    have h0 : S.strip i ⟨0, s⟩ ∈ connectedComponentIn D (S.strip j ⟨0, s⟩) := by
      rw [connectedComponentIn_eq hx]
      exact hpc.subset_connectedComponentIn (mem_image_of_mem _ ⟨hz, him⟩)
        (image_subset_iff.2 fun w hw => (hcore.ge (mem_iUnion.2 ⟨i, w, hw, rfl⟩)).1)
        (mem_image_of_mem _ ⟨by norm_num, rfl⟩)
    obtain rfl := hdist j i h0
    exact ⟨z, hz, him, rfl⟩
  choose η hη hη8 band hbandc hbandi hbandT hbandO hbandLow hbandend hbandmid hbandside hlow using
    fun j =>
    S.exists_componentBand hs hD hmem j (hdisc _ (hstrip j)).some (hstrip j) hcore (hmine j) Fr
  choose β' hβ' using fun q : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 =>
    hbandT q.1.1 (mem_range_self (q.1.2, q.2))
  have hinj : Injective β' := by
    rintro ⟨⟨i, a⟩, t⟩ ⟨⟨j, a'⟩, t'⟩ e
    have e' : band i (a, t) = band j (a', t') :=
      (hβ' ((i, a), t)).symm.trans ((congrArg E.top e).trans (hβ' ((j, a'), t')))
    obtain rfl : i = j := by
      have h1 := (hbandside i (a, t)).2.1
      rw [e'] at h1
      refine hdist i j ?_
      rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq (hbandside j (a', t')).2.1]
      exact mem_connectedComponentIn (hstrip j)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hbandi i e')
    rfl
  have hcont : Continuous β' := E.top_isEmbedding.continuous_iff.2 (by
    rw [show E.top ∘ β' = fun q => band q.1.1 (q.1.2, q.2) from funext hβ',
      continuous_iff_continuousAt]
    rintro ⟨⟨j, a⟩, t⟩
    refine ((hbandc j).comp (by fun_prop : Continuous fun q : (Fin k × Icc (-1 : ℝ) 1) ×
      Icc (-1 : ℝ) 1 => (q.1.2, q.2))).continuousAt.congr ?_
    filter_upwards [((isOpen_discrete {j}).preimage
      (continuous_fst.comp continuous_fst)).mem_nhds
        (show ((j, a), t).1.1 ∈ ({j} : Set _) from rfl)]
      with q hq
    rw [show q.1.1 = j from hq]
    rfl)
  have hside : ∀ p, E.top p ∈ range E.bottom ∪ range E.side ↔ p ∈ (𝓡∂ 2).boundary Q := by
    refine fun p => ⟨?_, fun hp => ?_⟩
    · rintro (⟨p', hp'⟩ | ⟨⟨p', u⟩, hp'⟩)
      · exact (Set.disjoint_left.1 E.disjoint_ends ⟨p', hp'⟩ (mem_range_self p)).elim
      · obtain rfl : u = 1 := E.side_mem_top _ ⟨p, hp'.symm⟩
        obtain ⟨μ, hμ⟩ := E.exists_endMap
        rw [hμ] at hp'
        exact E.top_isEmbedding.injective hp' ▸ (μ p').2
    · obtain ⟨p', hp'⟩ := E.range_side_one.ge (mem_image_of_mem E.top hp)
      exact .inr ⟨_, hp'⟩
  refine ⟨η, β', fun j => ⟨hη j, hη8 j⟩, (hcont.isClosedEmbedding hinj).isEmbedding, ?_,
    fun q => by rw [← hside, hβ', hbandLow], fun j a t ha => (hβ' _).trans (hbandend j a t ha), ?_,
    fun j a => ?_, fun q => ?_, hlow⟩
  · choose O hO hOe using hbandO
    have : β' '' {q | |(q.2 : ℝ)| < 1} = E.top ⁻¹' ⋃ j, O j := by
      refine subset_antisymm (image_subset_iff.2 fun q hq => mem_preimage.2 (mem_iUnion.2
        ⟨q.1.1, hβ' q ▸ ((hOe _).le ⟨(q.1.2, q.2), hq, rfl⟩).1⟩)) fun p hp => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨⟨a, t⟩, ht, e⟩ := (hOe j).ge ⟨hj, mem_range_self p⟩
      exact ⟨((j, a), t), ht, E.top_isEmbedding.injective ((hβ' _).trans e)⟩
    rw [this]
    exact (isOpen_iUnion hO).preimage E.top.continuous
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨_, ⟨⟨j, a⟩, rfl⟩, rfl⟩
      have h := (hbandmid j).le ⟨a, rfl⟩
      rw [hβ']
      exact ⟨connectedComponentIn_subset _ _ h.1, h.2⟩
    · obtain ⟨j, hj⟩ := hcover x hx.1
      obtain ⟨a, ha⟩ := (hbandmid j).ge ⟨by
        rw [← connectedComponentIn_eq hj]
        exact mem_connectedComponentIn hx.1, hx.2⟩
      exact ⟨_, ⟨(j, a), rfl⟩, (hβ' _).trans ha⟩
  · rw [hβ']
    exact ((hbandmid j).le ⟨a, rfl⟩).1
  · rw [hβ']
    exact ⟨(hbandside q.1.1 (q.1.2, q.2)).1, (hbandside q.1.1 (q.1.2, q.2)).2.2⟩

end SmoothProductStrips

end Manifold3

end
