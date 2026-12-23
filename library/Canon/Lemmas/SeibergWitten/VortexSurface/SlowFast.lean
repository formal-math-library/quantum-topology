/-
Slow and fast fields are nearly orthogonal for the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianSquare
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowProduct

/-!
# Slow and fast fields are nearly orthogonal

If the connection and the spinor change slowly along planes, then the square of the linearised
Seiberg-Witten equations takes slow variations to nearly slow ones. So the linearised equations take
slow and fast variations to values that are nearly orthogonal in mean square.

## Main results

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_abs_inner_le`: the square on slow variations.
* `SeibergWitten.VortexSurface.IsSlowAlong.exists_abs_integral_le`: the values are nearly
  orthogonal.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The quaternions of `sides` depend linearly on the vectors. -/
def sidesMap (s : ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun p := sides s p.1 p.2.1 p.2.2
      map_add' p q := by
        simp only [sides, ← imQCLM_apply, Prod.fst_add, Prod.snd_add, map_add, smul_add,
          Prod.mk_add_mk]
        refine Prod.ext (by dsimp only; abel) (Prod.ext (by dsimp only; abel) rfl)
      map_smul' c p := by
        simp only [sides, ← imQCLM_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_comm c,
          Prod.smul_mk, smul_add, RingHom.id_apply] }

/-- The sum of the bounds of all terms of the square. -/
private theorem sum_bounds_le {C₁ C₂ C₃ K ρ a f x S : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (ha : a ≤ K * ρ) (hf : f ≤ K * ρ) (hx : 0 ≤ x) (hS : 0 ≤ S) :
    4 * a * (C₂ * K * x) + 20 * (C₃ * K * ρ) * x + 2 * (2 * K) * (K * ρ) * x +
      C₂ * K * (4 * (ρ * x) + S) + C₁ * ((1 + (a + f)) * x + S) ≤
        (3 * C₁ + 8 * C₂ + 20 * C₃ + 4) * K ^ 2 * (ρ * x + S) := by
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK1 : 1 ≤ K ^ 2 := hK.trans hK2
  have hr : 0 ≤ ρ * x := by positivity
  have i1 : 4 * a * (C₂ * K * x) ≤ 4 * C₂ * (K ^ 2 * (ρ * x)) := by
    have := mul_le_mul_of_nonneg_right ha (show 0 ≤ C₂ * K * x by positivity)
    linarith
  have i2 : 20 * (C₃ * K * ρ) * x ≤ 20 * C₃ * (K ^ 2 * (ρ * x)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hr) h3
    linarith
  have i3 : C₂ * K * (4 * (ρ * x) + S) ≤ 4 * C₂ * (K ^ 2 * (ρ * x)) + C₂ * (K ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2
      (show 0 ≤ 4 * (ρ * x) + S by positivity)) h2
    linarith
  have i4 : C₁ * ((1 + (a + f)) * x + S) ≤ 3 * C₁ * (K ^ 2 * (ρ * x)) + C₁ * (K ^ 2 * S) := by
    have i5 : 1 + (a + f) ≤ 3 * (K ^ 2 * ρ) := by nlinarith
    have i6 := mul_le_mul_of_nonneg_right i5 hx
    have i7 := le_mul_of_one_le_left hS hK1
    have := mul_le_mul_of_nonneg_left (add_le_add i6 i7) h1
    linarith
  have i5 : 0 ≤ C₁ * (K ^ 2 * S) := by positivity
  have i6 : 0 ≤ C₂ * (K ^ 2 * S) := by positivity
  have i7 : 0 ≤ C₃ * (K ^ 2 * S) := by positivity
  have i8 : 0 ≤ K ^ 2 * S := by positivity
  linarith

/-- The products with the units `v` and `n` agree up to the second part of the spinor. -/
theorem imQ_mul_sub_mul_imQ {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : ℍ[ℝ]) :
    imQ v * φ - φ * imQ n = (2 : ℝ) • (imQ v * betaPart v n φ) := by
  rw [betaPart, mul_smul_comm, smul_smul, mul_add, mul_assoc, ← mul_assoc (imQ v) (imQ v),
    imQ_mul_self_of_dotProduct_self hv]
  simp [sub_eq_add_neg]

/-- Bilinear maps are bounded. -/
private theorem exists_norm_bilin_le {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) : ∃ C, 0 ≤ C ∧ ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  ⟨‖B‖, norm_nonneg B, B.le_opNorm₂⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of a spinor and of its second part. -/
theorem imQ_mul_pathDeriv_sub {v n : ℝ → Y → Fin 3 → ℝ} {φ : ℝ → Y → ℍ[ℝ]}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    imQ (v t y) * pathDeriv e φ t y h - pathDeriv e φ t y h * imQ (n t y) =
      (2 : ℝ) • (imQ (v t y) *
          pathDeriv e (fun t y => betaPart (v t y) (n t y) (φ t y)) t y h +
        imQ (pathDeriv e v t y h) * betaPart (v t y) (n t y) (φ t y)) -
        imQ (pathDeriv e v t y h) * φ t y + φ t y * imQ (pathDeriv e n t y h) := by
  have hP {v : ℝ → Y → Fin 3 → ℝ}
      (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2) :
      IsSmoothFunctionFamily fun t y => imQ (v t y) :=
    IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM
  have hP' {v : ℝ → Y → Fin 3 → ℝ}
      (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2) :
      pathDeriv e (fun t y => imQ (v t y)) t y h = imQ (pathDeriv e v t y h) := by
    have h1 := pathDeriv_comp (e := e) (hv.mdifferentiableAt (by simp) (x := (t, y)))
      imQCLM.differentiableAt h
    rwa [ContinuousLinearMap.fderiv] at h1
  have hβ : IsSmoothFunctionFamily fun t y => betaPart (v t y) (n t y) (φ t y) := by
    have h1 : IsSmoothFunctionFamily fun t y => imQ (v t y) * φ t y * imQ (n t y) :=
      isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
        (hP hv) hφ) (hP hn)
    have h2 : IsSmoothFunctionFamily φ := hφ
    exact (h2.add h1).const_smul (1 / 2)
  have d1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (v p.1 p.2)) (t, y) := (hP hv).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (n p.1 p.2)) (t, y) := (hP hn).mdifferentiableAt (by simp)
  have d3 := hφ.mdifferentiableAt (by simp) (x := (t, y))
  have d4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => betaPart (v p.1 p.2) (n p.1 p.2) (φ p.1 p.2)) (t, y) :=
    hβ.mdifferentiableAt (by simp)
  obtain ⟨B, hB⟩ : ∃ B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ a b, B a b = (2 : ℝ) • (a * b) :=
    ⟨(2 : ℝ) • .mul ℝ ℍ[ℝ], fun _ _ => rfl⟩
  have h1 := pathDeriv_bilin (e := e) (f := fun t y => imQ (v t y)) (.mul ℝ ℍ[ℝ]) d1 d3 h
  have h2 := pathDeriv_bilin (e := e) (g := fun t y => imQ (n t y)) (.mul ℝ ℍ[ℝ]) d3 d2 h
  have h3 := pathDeriv_bilin (e := e) (f := fun t y => imQ (v t y))
    (g := fun t y => betaPart (v t y) (n t y) (φ t y)) B d1 d4 h
  have h4 : (fun t y => imQ (v t y) * φ t y) = fun t y => φ t y * imQ (n t y) +
      B (imQ (v t y)) (betaPart (v t y) (n t y) (φ t y)) := by
    funext t y
    have h5 := imQ_mul_sub_mul_imQ (n := n t y) (hv1 t y) (φ t y)
    rw [hB]
    exact (eq_add_of_sub_eq h5).trans (add_comm _ _)
  have h5 := congrArg (fun F : ℝ → Y → ℍ[ℝ] => pathDeriv e F t y h) h4
  have h6 := pathDeriv_add (e := e) (t := t) (y := y) (f := fun t y => φ t y * imQ (n t y))
    (g := fun t y => B (imQ (v t y)) (betaPart (v t y) (n t y) (φ t y)))
    (ContMDiff.mdifferentiableAt (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hφ (hP hn)) (by simp))
    (ContMDiff.mdifferentiableAt (isSmoothFunctionFamily_bilin B (hP hv) hβ) (by simp)) h
  have h7 := h1.symm.trans (h5.trans (h6.trans (congrArg₂ (· + ·) h2 h3)))
  simp only [hP' hv, hP' hn, ContinuousLinearMap.mul_apply', hB] at h7
  linear_combination (norm := module) h7

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

/-- The derivatives of slow fields are nearly slow. -/
theorem IsSlowAlong.exists_norm_defectMap_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω V →
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (V t y) = V t y) →
      ∀ t y, (t, y) ∈ Ω → ∀ k,
        ‖defectMap (sides s (m t y) (v t y) (direction he u y)) (pathDeriv e V t y (unit k))‖ ≤
          C * K * ‖V t y‖ ∧
        ‖defectMap (sides s (m t y) (v t y) (direction he u y)) (pathDerivs e V [k, k] t y)‖ ≤
          C * K * (ρ * ‖V t y‖ + ‖pathDeriv e V t y (unit k)‖) := by
  have hn := contMDiff_direction he u hu hu0
  choose B₁ h1 using hvl
  choose B₂ h2 using exists_norm_pathDerivs_const_le he hn
  set B := 1 + ∑ k : Fin 4, (|B₁ [k]| + |B₁ [k, k]| + |B₂ [k]| + |B₂ [k, k]|)
  obtain ⟨M₁, hM₁, hM1⟩ := exists_norm_bilin_le (defectMap.comp (sidesMap 1))
  obtain ⟨M₂, hM₂, hM2⟩ := exists_norm_bilin_le (defectMap.comp (sidesMap (-1)))
  set M := M₁ + M₂
  have hM : 0 ≤ M := by positivity
  refine ⟨2 * (M * B), by positivity, fun K ρ s Ω m A φ V hK hρ hs hm hs1 hV hsV t y hp k => ?_⟩
  set g : ℝ → Y → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun t y =>
    (m t y, v t y, direction he u y)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞
      fun p : ℝ × Y => g p.1 p.2 := hm.prodMk_space (hv.prodMk_space (hn.comp contMDiff_snd))
  have h3 (t : ℝ) (y : Y) : defectMap.comp (sidesMap s) (g t y) (V t y) = 0 := by
    by_cases h : (t, y) ∈ Ω
    · exact defectMap_sides_eq_zero hs (hs1.dotProduct_plane t y h) (hv1 t y)
        (dotProduct_direction_self he u (hu0 y)) (hsV t y)
    · have h4 : V t y = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => V p.1 p.2)
        fun h5 => h (hV.2.2 h5)
      rw [h4, map_zero]
  obtain ⟨h4, h5⟩ := bilin_pathDerivs_eq he (defectMap.comp (sidesMap s)) hg hV.1 h3 t y k
  have hB (k : Fin 4) : |B₁ [k]| + |B₁ [k, k]| + |B₂ [k]| + |B₂ [k, k]| ≤ B - 1 := by
    rw [add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun k => |B₁ [k]| + |B₁ [k, k]| + |B₂ [k]| + |B₂ [k, k]|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have hB1 : 1 ≤ B := by
    have h6 : 0 ≤ |B₁ [k]| + |B₁ [k, k]| + |B₂ [k]| + |B₂ [k, k]| := by positivity
    linarith [hB k]
  have h10 (l : List (Fin 4)) : pathDerivs e g l t y = (pathDerivs e m l t y, pathDerivs e v l t y,
      pathDerivs e (fun _ => direction he u) l t y) := by
    rw [pathDerivs_prodMk he hm (g := fun t y => (v t y, direction he u y))
      (hv.prodMk_space (hn.comp contMDiff_snd)), pathDerivs_prodMk he hv
        (g := fun _ y => direction he u y) (hn.comp contMDiff_snd)]
  have h6 : ‖pathDeriv e g t y (unit k)‖ ≤ B * K := by
    have h12 : B ≤ B * K := le_mul_of_one_le_right (by positivity) hK
    refine (congrArg norm (h10 [k])).trans_le (max_le ?_ (max_le ?_ ?_))
    · exact ((hs1.norm_plane_le t y k k hp).1).trans (le_mul_of_one_le_left (by positivity) hB1)
    · refine (h1 [k] t y).trans ?_
      have h13 := le_abs_self (B₁ [k])
      linarith [hB k, abs_nonneg (B₁ [k, k]), abs_nonneg (B₂ [k]), abs_nonneg (B₂ [k, k])]
    · refine (h2 [k] t y).trans ?_
      have h13 := le_abs_self (B₂ [k])
      linarith [hB k, abs_nonneg (B₁ [k, k]), abs_nonneg (B₁ [k]), abs_nonneg (B₂ [k, k])]
  have h7 : ‖pathDerivs e g [k, k] t y‖ ≤ B * K * ρ := by
    have h12 : B ≤ B * (K * ρ) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hK hρ)
    rw [mul_assoc]
    refine (congrArg norm (h10 [k, k])).trans_le (max_le ?_ (max_le ?_ ?_))
    · exact ((hs1.norm_plane_le t y k k hp).2).trans (le_mul_of_one_le_left (by positivity) hB1)
    · refine (h1 [k, k] t y).trans ?_
      have h13 := le_abs_self (B₁ [k, k])
      linarith [hB k, abs_nonneg (B₁ [k]), abs_nonneg (B₂ [k]), abs_nonneg (B₂ [k, k])]
    · refine (h2 [k, k] t y).trans ?_
      have h13 := le_abs_self (B₂ [k, k])
      linarith [hB k, abs_nonneg (B₁ [k, k]), abs_nonneg (B₁ [k]), abs_nonneg (B₂ [k])]
  have h8 (x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) (W : SpinorPair) :
      ‖defectMap.comp (sidesMap s) x W‖ ≤ M * ‖x‖ * ‖W‖ := by
    rcases hs with rfl | rfl
    · refine (hM1 x W).trans ?_
      gcongr
      exact le_add_of_nonneg_right hM₂
    · refine (hM2 x W).trans ?_
      gcongr
      exact le_add_of_nonneg_left hM₁
  have h9 : 0 ≤ M * B := by positivity
  refine ⟨?_, ?_⟩
  · refine (congrArg norm h4).trans_le ?_
    rw [norm_neg]
    refine (h8 _ _).trans ?_
    have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hM) (norm_nonneg (V t y))
    have h11 : 0 ≤ M * B * K * ‖V t y‖ := by positivity
    linarith
  · refine (congrArg norm h5).trans_le ((norm_sub_le _ _).trans ?_)
    rw [norm_neg, norm_smul]
    have h10 := (h8 (pathDerivs e g [k, k] t y) (V t y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hM) (norm_nonneg (V t y)))
    have h11 := (h8 (pathDeriv e g t y (unit k)) (pathDeriv e V t y (unit k))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hM) (norm_nonneg _))
    have h12 : 0 ≤ M * B * K * ρ * ‖V t y‖ := by positivity
    have h13 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h13]
    linarith

/-- The derivatives of the spinor are nearly in the line bundle. -/
theorem IsSlowAlong.exists_norm_imQ_mul_sub_le : ∃ C, 1 ≤ C ∧ ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ K → 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → ∀ t y, (t, y) ∈ Ω → ∀ k,
        ‖imQ (v t y) * pathDeriv e φ t y (unit k) -
          pathDeriv e φ t y (unit k) * imQ (direction he u y)‖ ≤ C * K * ρ := by
  have hn := contMDiff_direction he u hu hu0
  choose B₁ h1 using hvl
  choose B₂ h2 using exists_norm_pathDerivs_const_le he hn
  set B := ∑ k : Fin 4, (|B₁ [k]| + |B₂ [k]|)
  refine ⟨2 + 4 * (‖imQCLM‖ * B), by linarith [show 0 ≤ ‖imQCLM‖ * B by positivity],
    fun K ρ Ω m A φ hK hρ hφ hs t y hp k => ?_⟩
  rw [imQ_mul_pathDeriv_sub (n := fun _ => direction he u) hv (hn.comp contMDiff_snd) hφ hv1]
  have hB : |B₁ [k]| + |B₂ [k]| ≤ B := Finset.single_le_sum (f := fun k => |B₁ [k]| + |B₂ [k]|)
    (fun _ _ => by positivity) (Finset.mem_univ k)
  have h3 : ‖imQ (pathDeriv e v t y (unit k))‖ ≤ ‖imQCLM‖ * B := by
    refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (h1 [k] t y).trans ((le_abs_self _).trans ((le_add_of_nonneg_right ?_).trans hB))
    exact abs_nonneg _
  have h4 : ‖imQ (pathDeriv e (fun _ => direction he u) t y (unit k))‖ ≤ ‖imQCLM‖ * B := by
    refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (h2 [k] t y).trans ((le_abs_self _).trans ((le_add_of_nonneg_left ?_).trans hB))
    exact abs_nonneg _
  obtain ⟨h5, h6⟩ := hs.norm_betaPart_le t y k hp
  have h7 := (hs.norm_le t y hp).2
  set D := ‖imQCLM‖ * B
  have hD : 0 ≤ D := by positivity
  have h8 : ‖imQ (v t y)‖ = 1 := norm_imQ (hv1 t y)
  refine (norm_add_le_of_le (norm_sub_le_of_le (r₁ := 2 * (K * ρ + D * (K * ρ)))
    (r₂ := D * (K * ρ)) ?_ ?_) (r₂ := D * (K * ρ)) ?_).trans (le_of_eq (by ring))
  · rw [norm_smul, Real.norm_eq_abs, abs_two]
    refine mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ?_) zero_le_two
    · rwa [norm_mul, h8, one_mul]
    · rw [norm_mul]
      exact mul_le_mul h3 (h5.trans (le_mul_of_one_le_right (by positivity) hρ)) (norm_nonneg _) hD
  · rw [norm_mul]
    exact mul_le_mul h3 h7 (norm_nonneg _) hD
  · rw [norm_mul, mul_comm]
    exact mul_le_mul h4 h7 (norm_nonneg _) hD

/-- **The square of the linearised equations** takes slow fields to nearly slow ones. -/
theorem IsSlowAlong.exists_abs_inner_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω V →
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (V t y) = V t y) →
      ∀ t y, (t, y) ∈ Ω → ∀ W, slowHalf s (v t y) (m t y) (direction he u y) W = 0 →
        |⟪pathHessian he u (-s) A φ (pathHessian he u s A φ V) t y, W⟫| ≤
          C * K ^ 2 * (ρ * ‖V t y‖ + ∑ k, ‖pathDeriv e V t y (unit k)‖) * ‖W‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pathHessian_pathHessian_sub_le (he := he) hu hu0
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_defectMap_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_imQ_mul_sub_le (he := he) hu hu0 hv hvl hv1
  refine ⟨3 * C₁ + 8 * C₂ + 20 * C₃ + 4, by positivity,
    fun K ρ s Ω m A φ V hK hρ hs hm hA hφ hsl hV hsV t y hp W hW => ?_⟩
  have hn1 := dotProduct_direction_self he u (hu0 y)
  have hm1 := hsl.dotProduct_plane t y hp
  obtain ⟨hA1, hφ1⟩ := hsl.norm_le t y hp
  have h4 := h1 s A φ V hs hA hφ hV.1 t y
  have h5 := h2 K ρ s Ω m A φ V hK hρ hs hm hsl hV hsV t y hp
  have h6 := defectMap_sides_eq_zero hs hm1 (hv1 t y) hn1 (hsV t y)
  have h7 := norm_defectMap_sum_le hs (m := m t y) (v := v t y) hn1 (A := A t y) (φ := φ t y)
    fun k => (h5 k).1
  have h8 := norm_defectMap_deriv_le hs hm1 (hv1 t y) hn1
    (A := (isLinearMap_pathDeriv (e := e) A t y).mk')
    (φ := (isLinearMap_pathDeriv (e := e) φ t y).mk') (b := C₃ * K * ρ) (by positivity) h6
    (fun h hh => by
      obtain ⟨-, i1, i2, i3⟩ := hsl.along_le t y h hp hh
      have i4 : K * ρ * ‖h‖ ≤ C₃ * K * ρ * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hC₃
      exact ⟨i1.trans i4, i2.trans i4, fun i => (i3 i).trans i4⟩)
    fun k => h3 K ρ Ω m A φ hK hρ hφ hsl t y hp k
  have h9 := norm_defectMap_square_le hs hm1 (hv1 t y) hn1 (K := 2 * K) (b := K * ρ) (by positivity)
    h6 hA1 hφ1 (fun h hh => (hsl.along_le t y h hp hh).1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (by
        rw [imQ_mul_sub_mul_imQ (hv1 t y), norm_smul, norm_mul, norm_imQ (hv1 t y), one_mul,
          Real.norm_eq_abs, abs_two]
        exact mul_le_mul_of_nonneg_left (hsl.norm_betaPart_le t y 0 hp).1 zero_le_two)
  have h10 : ‖defectMap (sides s (m t y) (v t y) (direction he u y))
      (∑ k, pathDerivs e V [k, k] t y)‖ ≤
        C₂ * K * (4 * (ρ * ‖V t y‖) + ∑ k, ‖pathDeriv e V t y (unit k)‖) := by
    rw [map_sum]
    refine (norm_sum_le_of_le _ fun k _ => (h5 k).2).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  refine (abs_inner_le_of_norm_defectMap_le hs hm1 (hv1 t y) hn1 hW h7 h8 h9 h10 h4).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact sum_bounds_le hC₁ hC₂ (by linarith) hK hρ hA1 hφ1 (norm_nonneg _) (by positivity)

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Slow and fast fields are nearly orthogonal** for the linearised equations. -/
theorem IsSlowAlong.exists_abs_integral_le : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V W : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω V → IsTestField Ω W →
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (V t y) = V t y) →
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (W t y) = 0) →
      |∫ p : ℝ × Y, ⟪pathHessian he u s A φ V p.1 p.2, pathHessian he u s A φ W p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
        C * K ^ N * (pathMeanOne e V + ρ * pathMean e V) * pathMean e W := by
  obtain ⟨C, hC, h1⟩ := exists_abs_inner_le (he := he) hu hu0 hv hvl hv1
  refine ⟨C, 2, fun K ρ s Ω m A φ V W hK hρ hs hm hA hφ hsl hV hW hsV hsW => ?_⟩
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  have hU {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) : IsTestField Set.univ V :=
    ⟨hV.1, hV.2.1, Set.subset_univ _⟩
  have h2 := integral_inner_pathHessian (he := he) hu hu0 hA hφ (hU hW) (hU hL) s
  have h3 (p : ℝ × Y) :
      |⟪W p.1 p.2, pathHessian he u (-s) A φ (pathHessian he u s A φ V) p.1 p.2⟫| ≤
        C * K ^ 2 * (ρ * (‖V p.1 p.2‖ * ‖W p.1 p.2‖) +
          ∑ k, ‖pathDeriv e V p.1 p.2 (unit k)‖ * ‖W p.1 p.2‖) := by
    by_cases hp : p ∈ Ω
    · rw [real_inner_comm]
      refine (h1 K ρ s Ω m A φ V hK hρ hs hm hA hφ hsl hV hsV p.1 p.2 hp _ (hsW _ _)).trans
        (le_of_eq ?_)
      rw [mul_assoc, add_mul, Finset.sum_mul, mul_assoc ρ]
    · have h4 : W p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun p : ℝ × Y => W p.1 p.2) fun h5 => hp (hW.2.2 h5)
      simp [h4]
  have i1 := hV.integrable_norm_mul_norm he hW.1.continuous
  have i2 (k : Fin 4) := (hV.pathDeriv he (unit k)).integrable_norm_mul_norm he hW.1.continuous
  have i3 := integrable_finsetSum Finset.univ fun k _ => i2 k
  have h4 := (integral_add (i1.const_mul ρ) i3).trans (congrArg₂ (· + ·) (integral_const_mul _ _)
    (integral_finsetSum Finset.univ fun k _ => i2 k))
  simp only [real_inner_comm (pathHessian he u s A φ W _ _)]
  rw [h2]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (((i1.const_mul ρ).add i3).const_mul (C * K ^ 2))
      (ae_of_all _ h3)).trans ?_)
  rw [integral_const_mul, mul_assoc (C * K ^ 2)]
  refine mul_le_mul_of_nonneg_left (h4.trans_le ?_) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (hV.integral_norm_mul_norm_le he hW) (by positivity : 0 ≤ ρ)
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    (hV.pathDeriv he (unit k)).integral_norm_mul_norm_le he hW
  have h7 : 0 ≤ pathMean e V * pathMean e W := mul_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  rw [← Finset.sum_mul] at h6
  rw [pathMeanOne]
  linarith

end SeibergWitten.VortexSurface
