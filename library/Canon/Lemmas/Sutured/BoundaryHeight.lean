/-
A height and a field with the boundary behaviour of a balanced diagram.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.HalfLineField
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The height and the field near the boundary

A sutured manifold without tori has a smooth height that is `-1` on `R₋`, `1` on `R₊`, `0` on the
sutures and strictly between `-1` and `1` in the interior, and a smooth field with the boundary
behaviour of a balanced diagram, along which the height increases near the boundary off the edges
of the annuli.  This is the first step in the existence of balanced diagrams.

## Main results

* `Sutured.SuturedManifold.exists_boundaryHeight_collar`
* `Sutured.SuturedManifold.exists_boundaryHeight`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

open Manifold (halfLineCoord halfLineMk halfLineInward)

/-- The real function `rise t - x * slope t` of the two collar coordinates. -/
def collarHeight (a : ℝ × ℝ) : ℝ := Profile.rise a.2 - a.1 * Profile.slope a.2

theorem contDiff_collarHeight : ContDiff ℝ ∞ collarHeight :=
  (Profile.contDiff_rise.comp contDiff_snd).sub
    (contDiff_fst.mul (Profile.contDiff_slope.comp contDiff_snd))

/-- The derivative of the height in the collar coordinates. -/
theorem fderiv_collarHeight_apply (a u : ℝ × ℝ) :
    fderiv ℝ collarHeight a u = u.2 * deriv Profile.rise a.2 -
      (u.1 * Profile.slope a.2 + a.1 * (u.2 * deriv Profile.slope a.2)) := by
  have hr : HasFDerivAt (fun b : ℝ × ℝ => Profile.rise b.2) _ a :=
    ((Profile.contDiff_rise.differentiable (by simp)) a.2).hasDerivAt.hasFDerivAt.comp a
      hasFDerivAt_snd
  have hs : HasFDerivAt (fun b : ℝ × ℝ => Profile.slope b.2) _ a :=
    ((Profile.contDiff_slope.differentiable (by simp)) a.2).hasDerivAt.hasFDerivAt.comp a
      hasFDerivAt_snd
  have h : HasFDerivAt collarHeight _ a := hr.sub ((hasFDerivAt_fst (p := a)).mul hs)
  rw [h.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- The collar coordinate of a point of the boundary is zero, and the inward speed of a collar has
positive first coordinate. -/
theorem apply_zero_collar_velocity_pos {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (h0 : ∀ x, c (halfLineMk 0, x) = x) (y : (𝓡∂ 3).boundary M) :
    0 < (@id (EuclideanSpace ℝ (Fin 3)) (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
        ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) 0 ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), (@id (EuclideanSpace ℝ (Fin 3))
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
          ((0, u) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) 0 = 0 := by
  set p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := (halfLineMk 0, y)
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p
  show 0 < (D (halfLineInward, 0)) 0 ∧ ∀ u, (D (0, u)) 0 = 0
  have hzero : ∀ u, (D (0, u)) 0 = 0 := fun u => by
    have hv : ((c ∘ fun z => (halfLineMk 0, z)) : (𝓡∂ 3).boundary M → M) = Subtype.val :=
      funext h0
    have h := mfderiv_comp_apply y ((hc.contMDiff p).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := halfLineMk 0)).prodMk
        (mdifferentiableAt_id (I := 𝓡 2) (x := y))) u
    rw [hv, mfderiv_prod_right] at h
    have hD : (D (0, u) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : (𝓡∂ 3).boundary M → M) y u := h.symm
    rw [hD]
    exact Manifold.mfderiv_apply_zero_eq_zero
      ((contMDiff_boundary_subtypeVal y).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint y.2 u
  refine ⟨lt_of_le_of_ne ?_ fun he => ?_, hzero⟩
  · have hp : (extChartAt (𝓡∂ 3) (c p) (c p)) 0 = 0 := by
      have hb : (𝓡∂ 3).IsBoundaryPoint (c p) := by rw [h0]; exact y.2
      rw [ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace] at hb
      exact hb.symm
    have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt ((𝓡∂ 1).prod (𝓡 2)) p p +
        t • ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ∈
          range ((𝓡∂ 1).prod (𝓡 2)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
      rw [modelWithCorners_prod_coe, range_prodMap, range_modelWithCornersEuclideanHalfSpace]
      refine ⟨?_, by simp⟩
      have h1 : (0 : ℝ) ≤ ((extChartAt ((𝓡∂ 1).prod (𝓡 2)) p p).1) 0 := by
        rw [extChartAt_prod]
        exact (halfLineMk 0).2
      show 0 ≤ ((extChartAt ((𝓡∂ 1).prod (𝓡 2)) p p).1 + t • halfLineInward) 0
      rw [PiLp.add_apply, PiLp.smul_apply, Manifold.halfLineInward_apply, smul_eq_mul, mul_one]
      linarith
    obtain ⟨hmem, hlim⟩ := Manifold.tendsto_slope_writtenInExtChartAt
      ((hc.contMDiff p).mdifferentiableAt (by simp)) _ hu
    have hlim0 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hlim
    refine ge_of_tendsto hlim0 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    have h := hmem t
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    simp only [Function.comp_apply, PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply, hp,
      sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) h
  · have hsurj : Surjective D := ((hc p).mfderivToContinuousLinearEquiv (by simp)).surjective
    obtain ⟨⟨v₁, v₂⟩, hv⟩ := hsurj (EuclideanSpace.single 0 1)
    have hv₁ : v₁ = v₁ 0 • halfLineInward := by
      ext k
      fin_cases k
      simp [halfLineInward]
    rw [show ((v₁, v₂) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        v₁ 0 • (halfLineInward, 0) + (0, v₂) by simpa using hv₁, map_add, map_smul] at hv
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
    simp [← he, hzero] at this

namespace SuturedManifold

variable {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- The edges of the annuli. -/
def edges : Set M := {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)}

/-- The velocity across an annulus is not zero. -/
theorem mfderiv_collar_vertical_ne_zero (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ) ≠ 0 := by
  have h := mfderiv_comp_apply t (((γ.collar i).contMDiff (z, t)).mdifferentiableAt (by simp))
    ((mdifferentiableAt_const (c := z)).prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := t)))
    (1 : ℝ)
  rw [mfderiv_prod_right] at h
  intro h'
  have h'' : ((0, 1) : EuclideanSpace ℝ (Fin 1) × ℝ) = 0 :=
    γ.injective_mfderiv_collar i (z, t) ((h.symm.trans h').trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h'')

/-- A sutured manifold without tori has a height and a field with the boundary behaviour of a
balanced diagram, given on a collar `c` of depth `δ` by the collar depth and a coordinate `T` of
the boundary that is the saturated collar coordinate near the annuli: there the height is
`collarHeight (depth, T)`, the field has no zero, the height has no critical point and it
increases along the field off the edges of the annuli. -/
theorem exists_boundaryHeight_collar (hT : γ.tori = ∅) :
    ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
      (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (T : (𝓡∂ 3).boundary M → ℝ) (δ : ℝ),
      0 < δ ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧
      Topology.IsOpenEmbedding c ∧
      (∀ x, c (halfLineMk 0, x) = x) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T ∧
      (∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1) ∧
      (∀ r y, halfLineCoord r < δ → f (c (r, y)) = collarHeight (halfLineCoord r, T y)) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧ ∀ i z, f (γ.suture i z) = 0) ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      (∀ q ∈ c '' {p | halfLineCoord p.1 < δ},
        w q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q ≠ 0) ∧
      ∀ q ∈ c '' {p | halfLineCoord p.1 < δ}, q ∉ γ.edges →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
  obtain ⟨T, τ, hTs, hτs, hTc, hTp, hTm, hTp', hTm', hTe, hTτ, hτc⟩ :=
    γ.exists_boundaryCoordinate hT
  obtain ⟨c, hc, hco, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  change IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c at hc
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨ε₀, hε₀, hincr⟩ := Profile.exists_pos_increase
  set ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  let P := EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M
  let τ₂ : (𝓡∂ 3).boundary M → EuclideanSpace ℝ (Fin 2) := τ
  let X : P → ℝ := fun p => halfLineCoord p.1
  have hX : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ X :=
    Manifold.contMDiff_halfLineCoord.comp contMDiff_fst
  have hX0 : ∀ p : P, 0 ≤ X p := fun p => Manifold.halfLineCoord_nonneg _
  have hTP : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun p : P => T p.2 := hTs.comp contMDiff_snd
  let ρ : ℝ → ℝ := fun x => 1 - Real.smoothTransition (2 * x / ε - 1)
  have hρs : ContDiff ℝ ∞ ρ := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const))
  have hρ01 : ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hρ1 : ∀ x, x ≤ ε / 2 → ρ x = 1 := fun x hx => by
    have : 2 * x / ε ≤ 1 := (div_le_one hε).2 (by linarith)
    simp only [ρ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hρ0 : ∀ x, ε ≤ x → ρ x = 0 := fun x hx => by
    have : 2 ≤ 2 * x / ε := (le_div_iff₀ hε).2 (by linarith)
    simp only [ρ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  let K : Set P := (halfLineMk '' Icc 0 ε) ×ˢ univ
  have hK : IsCompact K :=
    (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ
  have hKρ : ∀ p ∉ K, ρ (X p) = 0 := fun p hp => hρ0 _ (le_of_lt (not_le.1 fun h =>
    hp ⟨⟨X p, ⟨hX0 p, h⟩, Manifold.halfLineMk_coord _⟩, mem_univ _⟩))
  let G : P → ℝ := fun p => ρ (X p) * collarHeight (X p, T p.2)
  have hG : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ G :=
    (hρs.contMDiff.comp hX).mul (contDiff_collarHeight.contMDiff.comp (hX.prodMk_space hTP))
  let V : ∀ p : P, TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p := fun p =>
    ρ (X p) • ((show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) from
      (-Profile.outward (T p.2)) • (halfLineInward, 0) + (0, τ₂ p.2)) :
        TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p)
  have hV : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)).tangent ∞
      fun p => (⟨p, V p⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 2)) P) :=
    (hρs.contMDiff.comp hX).smul_section
      (((Profile.contDiff_outward.contMDiff.comp hTP).neg.smul_section
        Manifold.contMDiff_halfLineInward_prod).add_section (Manifold.contMDiff_snd_prod hτs))
  let f : M → ℝ := extend c G 0
  let w : ∀ q : M, TangentSpace (𝓡∂ 3) q := Manifold.pushFieldZero c V
  let O : Set P := {p | X p < ε / 2}
  have hO : IsOpen O := isOpen_lt hX.continuous continuous_const
  have hfc : ∀ p, f (c p) = G p := fun p => hco.injective.extend_apply _ _ _
  have hwc : ∀ p, w (c p) = mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p (V p) := fun p =>
    hco.injective.extend_apply _ _ p
  have hfs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f :=
    Manifold.contMDiff_extend_zero hc hco.injective hG hK fun p hp => by simp [G, hKρ p hp]
  have hbd : ∀ y : (𝓡∂ 3).boundary M, f y = Profile.rise (T y) := fun y => by
    have hX00 : X (halfLineMk 0, y) = 0 := by simp [X]
    rw [← hc0 y, hfc]
    simp only [G, hX00, hρ1 0 (by linarith)]
    simp [collarHeight]
  have hGb : ∀ p, |G p| ≤ 1 ∧ (0 < X p → |G p| < 1) := fun p => by
    obtain ⟨h0, h1⟩ := hρ01 (X p)
    have habs : |G p| = ρ (X p) * |collarHeight (X p, T p.2)| := by
      rw [abs_mul, abs_of_nonneg h0]
    rcases eq_or_lt_of_le (hX0 p) with hx | hx
    · refine ⟨?_, fun h => absurd hx.symm h.ne'⟩
      rw [habs, ← hx]
      simpa [collarHeight] using mul_le_one₀ (hρ01 0).2 (abs_nonneg _) (Profile.abs_rise_le _)
    · rcases le_or_gt ε (X p) with h | h
      · simp [habs, hρ0 _ h]
      · have hF : |collarHeight (X p, T p.2)| < 1 :=
          Profile.abs_height_lt_one hx (h.trans_le (min_le_right _ _))
        have : |G p| < 1 := by
          rw [habs]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h1) hF
        exact ⟨this.le, fun _ => this⟩
  have hbv : ∀ q, γ.IsBoundaryVector q (w q) := by
    intro q
    by_cases hqb : q ∈ (𝓡∂ 3).boundary M
    swap
    · refine ⟨fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h.1)))) hqb,
        fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h.1)))) hqb,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hqb⟩
    obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 3).boundary M, (y : M) = q := ⟨⟨q, hqb⟩, rfl⟩
    obtain ⟨hA, hB⟩ := apply_zero_collar_velocity_pos hc hc0 y
    let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
    have hw : @id (EuclideanSpace ℝ (Fin 3)) (w y) =
        D ((-Profile.outward (T y)) • (halfLineInward, 0) + (0, τ₂ y)) := by
      have hX00 : X (halfLineMk 0, y) = 0 := by simp [X]
      have h : V (halfLineMk 0, y) =
          (((-Profile.outward (T y)) • (halfLineInward, 0) + (0, τ₂ y)) :
            EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by
        simp only [V, hX00, hρ1 0 (by linarith), one_smul]
        rfl
      have h' := hwc (halfLineMk 0, y)
      rw [h, hc0] at h'
      exact h'
    have hw0 : @id (EuclideanSpace ℝ (Fin 3)) (w y) 0 =
        -Profile.outward (T y) * (D (halfLineInward, 0)) 0 := by
      rw [hw, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        show (D (0, τ₂ y)) 0 = 0 from hB _, add_zero]
    refine ⟨fun h => ?_, fun h => ?_, fun i z t ht h => ?_⟩
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨y.2, ?_⟩
      show @id (EuclideanSpace ℝ (Fin 3)) (w y) 0 < 0
      rw [hw0]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (Profile.outward_pos (hTp y h))) hA
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨y.2, ?_⟩
      show -(@id (EuclideanSpace ℝ (Fin 3)) (w y) 0) < 0
      rw [hw0, neg_lt_zero]
      exact mul_pos (neg_pos.2 (Profile.outward_neg (hTm y h))) hA
    · obtain rfl : γ.collarToBoundary i (z, t) = y := Subtype.ext h
      refine ⟨1, one_pos, ?_⟩
      have hts : |t| ≤ 3 / 2 := (abs_le.2 ht).trans (by norm_num)
      rw [hTc, Profile.saturate_of_abs_le hts, Profile.outward_of_abs_le (abs_le.2 ht), neg_zero,
        zero_smul, zero_add, show τ₂ (γ.collarToBoundary i (z, t)) = _ from hτc i z t ht] at hw
      rw [one_smul]
      refine hw.trans ?_
      have hcomp : (fun s : ℝ => γ.collar i (z, s)) =
          c ∘ fun s : ℝ => ((halfLineMk 0, γ.collarToBoundary i (z, s)) : P) :=
        funext fun s => (hc0 (γ.collarToBoundary i (z, s))).symm
      have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => γ.collarToBoundary i (z, s)) t :=
        ((γ.contMDiff_collarToBoundary i (z, t)).mdifferentiableAt (by simp)).comp t
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have hj' := mfderiv_comp_apply t
        ((γ.contMDiff_collarToBoundary i (z, t)).mdifferentiableAt (by simp))
        ((mdifferentiableAt_const (c := z)).prodMk
          (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := t))) (1 : ℝ)
      rw [mfderiv_prod_right] at hj'
      have h' := mfderiv_comp_apply t ((hc.contMDiff _).mdifferentiableAt (by simp))
        ((mdifferentiableAt_const (c := halfLineMk 0)).prodMk hj) (1 : ℝ)
      rw [← hcomp, mdifferentiableAt_const.mfderiv_prod hj, mfderiv_const] at h'
      refine (h'.trans ?_).symm
      exact congrArg D (Prod.ext rfl hj')
  refine ⟨f, w, c, T, ε / 2, half_pos hε, hc, hco, hc0, hTs, hTc, hTp, hTm, fun r y hr => by
      simp only [hfc, G, hρ1 _ (le_of_lt (show X (r, y) < ε / 2 from hr)), one_mul]
      rfl,
    hfs, Manifold.contMDiff_pushFieldZero hc hco.injective hV hK (fun p hp => by
      simp only [V, hKρ p hp, zero_smul]
      rfl),
    ⟨fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩, fun q => ?_, fun q hq => ?_, hbv,
    ?_⟩
  · have hb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))
    rw [show f q = _ from hbd ⟨q, hb⟩, Profile.rise_of_le (hTm' ⟨q, hb⟩ hq)]
  · have hb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq)))
    rw [show f q = _ from hbd ⟨q, hb⟩, Profile.rise_of_ge (hTp' ⟨q, hb⟩ hq)]
  · rw [show f (γ.suture i z) = _ from hbd (γ.collarToBoundary i (z, 0)), hTc,
      Profile.saturate_of_abs_le (by norm_num), Profile.rise_zero]
  · by_cases h : q ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hfc]
      exact abs_le.1 (hGb p).1
    · simp [f, extend_apply' _ _ _ h]
  · by_cases h : q ∈ range c
    · obtain ⟨⟨x, y⟩, rfl⟩ := h
      rw [hfc]
      refine abs_lt.1 ((hGb _).2 (lt_of_le_of_ne (hX0 _) fun hx => ?_))
      have hx0 : x = halfLineMk 0 := Manifold.halfLine_ext
        ((show X (x, y) = halfLineCoord x from rfl) ▸ by simpa using hx.symm)
      rw [hx0, hc0] at hq
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (y : M)).1 hq y.2
    · simp [f, extend_apply' _ _ _ h]
  have hder : ∀ p ∈ O, ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u)) =
        fderiv ℝ collarHeight (X p, T p.2)
          (u.1 0, show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T p.2 u.2) := by
    intro p hp u
    have hev : f ∘ c =ᶠ[𝓝 p] fun p => collarHeight (X p, T p.2) := by
      filter_upwards [hO.mem_nhds hp] with r hr
      simp only [Function.comp_apply, hfc, G, hρ1 _ (le_of_lt (show X r < ε / 2 from hr)), one_mul]
    have hfst : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 1) (Prod.fst : P → EuclideanHalfSpace 1) p
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
      hasMFDerivAt_fst p
    have hsnd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) (Prod.snd : P → (𝓡∂ 3).boundary M) p
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
      hasMFDerivAt_snd p
    have hdX : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) X p
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin 2)))) :=
      (Manifold.hasMFDerivAt_halfLineCoord p.1).comp p hfst
    have hdT := ((hTs p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hsnd
    have hchain := mfderiv_comp_apply p ((hfs (c p)).mdifferentiableAt (by simp))
      ((hc.contMDiff p).mdifferentiableAt (by simp)) u
    rw [hev.mfderiv_eq] at hchain
    refine hchain.symm.trans ?_
    have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) collarHeight (X p, T p.2) :=
      (contDiff_collarHeight.differentiable (by simp) _).mdifferentiableAt
    have hXT : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun r : P => (X r, T r.2)) p := ((hX.prodMk_space hTP) p).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply p (g := collarHeight) hF hXT u
    rw [mfderiv_eq_fderiv] at h
    refine h.trans (congrArg (fderiv ℝ collarHeight (X p, T p.2)) ?_)
    have hXT' : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) (fun r : P => (X r, T r.2)) p _ :=
      ⟨hdX.1.prodMk hdT.1, hdX.2.prodMk hdT.2⟩
    rw [hXT'.mfderiv]
    rfl
  have hd : ∀ p ∈ O, c p ∉ γ.edges →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c p) (w (c p))) := by
    intro p hp he
    have hV' : V p = (((-Profile.outward (T p.2)) • (halfLineInward, 0) + (0, τ₂ p.2)) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by
      simp only [V, hρ1 _ (le_of_lt (show X p < ε / 2 from hp)), one_smul]
      rfl
    rw [hwc, hV']
    have h₁ : ((-Profile.outward (T p.2)) • halfLineInward + 0 : EuclideanSpace ℝ (Fin 1)) 0 =
        -Profile.outward (T p.2) := by simp [Manifold.halfLineInward_apply]
    have h₂ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T p.2
        (((-Profile.outward (T p.2)) • (0 : EuclideanSpace ℝ (Fin 2)) + τ₂ p.2)) =
          Profile.band (T p.2) := by
      rw [smul_zero, zero_add]
      exact hTτ p.2
    refine lt_of_lt_of_eq ?_ ((hder p hp _).trans
      (congrArg (fderiv ℝ collarHeight (X p, T p.2))
        (show (_ : ℝ × ℝ) = (-Profile.outward (T p.2), Profile.band (T p.2)) from
          Prod.ext h₁ h₂))).symm
    rw [fderiv_collarHeight_apply]
    refine lt_of_lt_of_eq (hincr (X p) (T p.2) (hX0 p)
      (lt_of_lt_of_le (lt_trans (show X p < ε / 2 from hp) (half_lt_self hε)) (min_le_left _ _))
      ?_) (by ring)
    by_contra h
    push Not at h
    obtain ⟨hx, ht⟩ := h
    refine he ?_
    obtain ⟨x, y⟩ := p
    have hx0 : x = halfLineMk 0 := Manifold.halfLine_ext (by simpa [X] using hx)
    rw [hx0, hc0]
    exact hTe y ht
  have hedge : ∀ p ∈ O, ∀ i z t, |t| = 1 → c p = γ.collar i (z, t) →
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c p) ≠ 0 := by
    rintro ⟨x, y⟩ hp i z t ht h h0
    have hb : (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, t)) :=
      γ.collar_subset i (mem_range_self _)
    have hx : halfLineCoord x = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (Manifold.halfLineCoord_nonneg x)
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hcint x y hlt) (h ▸ hb)
    obtain rfl : x = halfLineMk 0 := Manifold.halfLine_ext (by simpa using hx)
    obtain rfl : γ.collarToBoundary i (z, t) = y :=
      Subtype.ext ((hc0 y).symm.trans h).symm
    have hu : fderiv ℝ collarHeight
        (X (halfLineMk 0, γ.collarToBoundary i (z, t)), T (γ.collarToBoundary i (z, t)))
        ((1 : ℝ), (0 : ℝ)) = 0 := by
      refine Eq.trans (congrArg _ (Prod.ext Manifold.halfLineInward_apply.symm (map_zero _).symm))
        ((hder _ hp (halfLineInward, 0)).symm.trans ?_)
      rw [h0]
      rfl
    rw [fderiv_collarHeight_apply, hTc, Profile.saturate_of_abs_le (by rw [ht]; norm_num)] at hu
    rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl <;> norm_num [X, Profile.slope] at hu
  refine ⟨fun q hq => ?_, fun q hq he => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hq
    by_cases he : c p ∈ γ.edges
    · obtain ⟨i, z, t, ht, h⟩ : ∃ i z, ∃ t : ℝ, |t| = 1 ∧ c p = γ.collar i (z, t) := by
        obtain ⟨i, z, h | h⟩ := he
        exacts [⟨i, z, -1, by norm_num, h⟩, ⟨i, z, 1, by norm_num, h⟩]
      refine ⟨?_, hedge p hp i z t ht h⟩
      rw [h]
      obtain ⟨r, hr, hreq⟩ := (hbv _).2.2 i z t (abs_le.1 ht.le) rfl
      exact fun h0' => γ.mfderiv_collar_vertical_ne_zero i z t
        ((smul_eq_zero.1 (hreq.symm.trans h0')).resolve_left hr.ne')
    · have := hd p hp he
      constructor
      · intro h
        rw [h, map_zero] at this
        exact lt_irrefl _ this
      · intro h
        rw [h] at this
        exact lt_irrefl _ this
  · obtain ⟨p, hp, rfl⟩ := hq
    exact hd p hp he

/-- A sutured manifold without tori has a height and a field with the boundary behaviour of a
balanced diagram: the height is `∓1` on `R∓`, `0` on the sutures and strictly between in the
interior, the field satisfies the boundary condition, and on a neighbourhood `U` of the boundary
it has no zero, the height has no critical point and it increases along the field off the edges of
the annuli. -/
theorem exists_boundaryHeight (hT : γ.tori = ∅) :
    ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (U : Set M),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧ ∀ i z, f (γ.suture i z) = 0) ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      (∀ q ∈ U, w q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q ≠ 0) ∧
      ∀ q ∈ U, q ∉ γ.edges → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
  obtain ⟨f, w, c, -, δ, hδ, -, hco, hc0, -, -, -, -, -, hrest⟩ := γ.exists_boundaryHeight_collar hT
  refine ⟨f, w, c '' {p | halfLineCoord p.1 < δ}, hco.isOpenMap _ (isOpen_lt
    (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const),
    fun q hq => ⟨(halfLineMk 0, ⟨q, hq⟩), ?_, hc0 ⟨q, hq⟩⟩, hrest⟩
  show halfLineCoord (halfLineMk 0) < δ
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact hδ

end SuturedManifold

end Sutured
