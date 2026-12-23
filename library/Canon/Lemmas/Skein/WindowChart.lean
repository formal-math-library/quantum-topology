/-
A flat strip chart along a window in which a band is straight in given coordinates.
-/
import Canon.Lemmas.Skein.WindowGerm

/-!
# The straight tube of a window

For a function `κ` with positive derivative and a field `N` without zeros, the straight tube
(`Skein.AxisWindow.straightTube`) sends `(x, y, z)` to the point over `κ x` of the normal vector
`y N x + z J (N x)`, `J` the quarter turn.  When a band is `ψ` of the plane `z = 0` of the tube
over a window, the tube scaled gives an oriented ball through which the thin band runs as the
flat strip (`Skein.AxisWindow.exists_isWide_straight`), and in which turning the strip by an
angle turns the normal vector by this angle.

## Main results

* `Skein.AxisWindow.exists_isWide_straight`: the flat strip chart, with its formula.
* `Skein.AxisWindow.straightTube_turn`: turned strips in the tube.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.AxisWindow

open StripSurgery

/-- The tube of the first axis with the normal frame `N, J N`. -/
def straightTube (κ : ℝ → ℝ) (N : ℝ → ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[κ (q 0), q 1 * (N (q 0)).1 - q 2 * (N (q 0)).2, q 1 * (N (q 0)).2 + q 2 * (N (q 0)).1]

variable {κ : ℝ → ℝ} {N : ℝ → ℝ × ℝ}

theorem contDiff_straightTube (hκ : ContDiff ℝ ∞ κ) (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (straightTube κ N) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact hκ.comp (hp 0)
  · exact ((hp 1).mul (hN.comp (hp 0)).fst).sub ((hp 2).mul (hN.comp (hp 0)).snd)
  · exact ((hp 1).mul (hN.comp (hp 0)).snd).add ((hp 2).mul (hN.comp (hp 0)).fst)

/-- Turned points of the plane `z = 0` are turned normal vectors. -/
theorem straightTube_turn (κ : ℝ → ℝ) (N : ℝ → ℝ × ℝ) (x s θ : ℝ) :
    straightTube κ N !₂[x, s * Real.cos θ, s * Real.sin θ] =
      !₂[κ x, s * (turnVec θ (N x)).1, s * (turnVec θ (N x)).2] := by
  ext k
  fin_cases k <;> simp [straightTube, turnVec] <;> ring

/-- The plane `z = 0` of the tube. -/
theorem straightTube_plane (κ : ℝ → ℝ) (N : ℝ → ℝ × ℝ) (x s : ℝ) :
    straightTube κ N !₂[x, s, 0] = !₂[κ x, s * (N x).1, s * (N x).2] := by
  ext k
  fin_cases k <;> simp [straightTube]

/-- Over an interval on which `κ` increases and `N` has no zero the tube is injective. -/
theorem injOn_straightTube {l : ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, |x| < l → 0 < deriv κ x)
    (hN : ∀ x, |x| < l → N x ≠ 0) :
    InjOn (straightTube κ N) {q | |q 0| < l} := by
  have hmono : StrictMonoOn κ (Ioo (-l) l) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hκ.continuous.continuousOn fun x hx => ?_
    rw [interior_Ioo] at hx
    exact hκ' x (abs_lt.2 hx)
  intro q hq q' hq' h
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [straightTube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at e0 e1 e2
  have h00 : q 0 = q' 0 := hmono.injOn (abs_lt.1 hq) (abs_lt.1 hq') e0
  rw [← h00] at e1 e2
  set a := (N (q 0)).1
  set b := (N (q 0)).2
  have hab : 0 < a ^ 2 + b ^ 2 := by
    rcases not_and_or.1 (fun hz => hN _ hq (Prod.mk_eq_zero.2 hz : (a, b) = 0)) with hz | hz
    · positivity
    · positivity
  have f1 : q 1 = q' 1 := mul_right_cancel₀ hab.ne' (by linear_combination a * e1 + b * e2)
  have f2 : q 2 = q' 2 := mul_right_cancel₀ hab.ne' (by linear_combination a * e2 - b * e1)
  ext k
  fin_cases k
  exacts [h00, f1, f2]

/-- The tube preserves the orientation of space. -/
theorem det_straightTube_pos {l : ℝ} (hκ : ContDiff ℝ ∞ κ) (hNs : ContDiff ℝ ∞ N)
    (hκ' : ∀ x, |x| < l → 0 < deriv κ x) (hN : ∀ x, |x| < l → N x ≠ 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 0| < l) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (straightTube κ N) q (EuclideanSpace.single j (1 : ℝ)) := by
  have hT := contDiff_straightTube hκ hNs
  have hline : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => straightTube κ N (q + t • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ (straightTube κ N) q (EuclideanSpace.single j (1 : ℝ))) 0 := by
    intro j
    have h := (hT.differentiable (by simp) q).hasFDerivAt
    have hc := ((hasDerivAt_id' (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).const_add q
    rw [one_smul] at hc
    exact h.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have hcoord : ∀ j k : Fin 3, HasDerivAt
      (fun t : ℝ => straightTube κ N (q + t • EuclideanSpace.single j (1 : ℝ)) k)
      (fderiv ℝ (straightTube κ N) q (EuclideanSpace.single j (1 : ℝ)) k) 0 := fun j k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hline j)
  have hlin : ∀ A B : ℝ, HasDerivAt (fun t : ℝ => A + t * B) B 0 := fun A B => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const B).const_add A
  have a00 : fderiv ℝ (straightTube κ N) q (EuclideanSpace.single 0 (1 : ℝ)) 0 =
      deriv κ (q 0) := by
    refine (hcoord 0 0).unique ?_
    have h := (hκ.differentiable (by simp) (q 0)).hasDerivAt.comp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (q 0)) (by simp)
    simpa [straightTube, Function.comp_def] using h
  have a01 : ∀ j : Fin 3, j ≠ 0 →
      fderiv ℝ (straightTube κ N) q (EuclideanSpace.single j (1 : ℝ)) 0 = 0 := fun j hj =>
    (hcoord j 0).unique ((hlin (κ (q 0)) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [straightTube, hj.symm]))
  have a11 : fderiv ℝ (straightTube κ N) q (EuclideanSpace.single 1 (1 : ℝ)) 1 = (N (q 0)).1 :=
    (hcoord 1 1).unique ((hlin (q 1 * (N (q 0)).1 - q 2 * (N (q 0)).2) _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [straightTube]; ring))
  have a12 : fderiv ℝ (straightTube κ N) q (EuclideanSpace.single 2 (1 : ℝ)) 1 = -(N (q 0)).2 :=
    (hcoord 2 1).unique ((hlin (q 1 * (N (q 0)).1 - q 2 * (N (q 0)).2) _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [straightTube]; ring))
  have a21 : fderiv ℝ (straightTube κ N) q (EuclideanSpace.single 1 (1 : ℝ)) 2 = (N (q 0)).2 :=
    (hcoord 1 2).unique ((hlin (q 1 * (N (q 0)).2 + q 2 * (N (q 0)).1) _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [straightTube]; ring))
  have a22 : fderiv ℝ (straightTube κ N) q (EuclideanSpace.single 2 (1 : ℝ)) 2 = (N (q 0)).1 :=
    (hcoord 2 2).unique ((hlin (q 1 * (N (q 0)).2 + q 2 * (N (q 0)).1) _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [straightTube]; ring))
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [a00, a01 1 (by decide), a01 2 (by decide), a11, a12, a21, a22]
  have hab : 0 < (N (q 0)).1 ^ 2 + (N (q 0)).2 ^ 2 := by
    rcases not_and_or.1 (fun hz => hN _ hq (Prod.mk_eq_zero.2 hz :
      ((N (q 0)).1, (N (q 0)).2) = 0)) with hz | hz
    · positivity
    · positivity
  nlinarith [mul_pos (hκ' _ hq) hab]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {h : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {m c l : ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {o : Manifold.Orientation I M}

/-- **Flat strip charts where a band is straight.**  If over `|x| < l` the band is the plane
`z = 0` of a straight tube in the coordinates of `ψ`, then for `3 c < l` and some width the thin
band runs through an oriented ball as the flat strip with window of speed `c`, and on the
standard ball the ball is the scaled tube. -/
theorem exists_isWide_straight [T2Space M] (hh : IsBandGerm I h)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (hc : 0 < c) (hcl : 3 * c < l)
    (hl : l ≤ 1 / 2) (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, |x| < l → 0 < deriv κ x)
    (hNs : ContDiff ℝ ∞ N) (hN : ∀ x, |x| < l → N x ≠ 0)
    (hflat : ∀ x, |x| < l → ∀ s, h i₀ (m + x, s) = ψ (straightTube κ N !₂[x, s, 0])) :
    ∃ w : ℝ, 0 < w ∧ ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      IsWide I o (thinBand w h) φ i₀ m c 1 ∧
      ∀ p ∈ standardBall,
        φ p = ψ (straightTube κ N !₂[c * p 0, 4 * w * p 1, 4 * w * p 2]) := by
  set T := straightTube κ N
  have hT : ContDiff ℝ ∞ T := contDiff_straightTube hκ hNs
  have hTinj := injOn_straightTube hκ hκ' hN
  obtain ⟨U, V, hU, -, hUV, hCU, δ, hδ, hVfar⟩ := hh.exists_separation i₀ m hcl
  obtain ⟨δ₂, hδ₂, hboxU⟩ := exists_pos_tubeBox_subset (a := -(3 * c)) (b := 3 * c)
    (U := (fun q => ψ (T q)) ⁻¹' U) (hU.preimage (hψ.continuous.comp hT.continuous))
    (fun x hx => by
      have hx' := abs_le.2 hx
      show ψ (T !₂[x, 0, 0]) ∈ U
      rw [← hflat x (hx'.trans_lt hcl) 0]
      exact hCU x hx')
  obtain ⟨εb, hεb, hband⟩ := hh.exists_pos_isBandFamily_thinBand
  set w : ℝ := min εb (min (δ₂ / 12) δ)
  have hw : 0 < w := lt_min hεb (lt_min (by positivity) hδ)
  have hw1 : 12 * w ≤ δ₂ := by
    have : w ≤ δ₂ / 12 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hw2 : w ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := min 1 ((l - 3 * c) / c)
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) hc)
  have hεc : c * (3 + ε) ≤ l := by
    have h1 : ε * c ≤ l - 3 * c := (le_div_iff₀ hc).1 (min_le_right _ _)
    linarith
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun p => ψ (T (tubeScale c w (ballCompress ε p)))
  have hφs : ∀ p ∈ standardBall,
      φ p = ψ (T !₂[c * p 0, 4 * w * p 1, 4 * w * p 2]) := fun p hp => by
    show ψ (T (tubeScale c w (ballCompress ε p))) = _
    rw [ballCompress_of_mem_standardBall hε hp, tubeScale_apply]
  have hslab : ∀ p : EuclideanSpace ℝ (Fin 3), |tubeScale c w (ballCompress ε p) 0| < l := by
    intro p
    rw [tubeScale_apply]
    simp only [Matrix.cons_val_zero]
    rw [abs_mul, abs_of_pos hc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (abs_ballCompress_lt hε p 0) hc) hεc
  have hball : ∀ t s : ℝ, |t| ≤ 3 → |s| ≤ 2 →
      thinBand w h i₀ (m + c * t, 1 * s) = φ !₂[t, s / 4, 0] := by
    intro t s ht hs
    have hct : |c * t| < l := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left ht hc.le).trans_lt (by linarith)
    rw [hφs _ (fun k => by
      fin_cases k
      · simpa using ht
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · simp), thinBand_apply, one_mul, hflat _ hct]
    congr 2
    ext k
    fin_cases k <;> simp
    ring
  refine ⟨w, hw, φ, ⟨hband w hw (min_le_left _ _), ⟨?_, ?_, ?_⟩, hc.ne', abs_one,
    fun t ht s hs => hball t s (by linarith [abs_le.2 ht]) (abs_le.2 hs),
    fun t ht s hs => hball t s (abs_le.2 ht) (by linarith [abs_le.2 hs]), ?_⟩, hφs⟩
  · exact hψ.comp (hT.comp ((tubeScale c w).contDiff.comp (contDiff_ballCompress ε))).contMDiff
  · intro x
    have hS : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => T (tubeScale c w p) :=
      hT.comp (tubeScale c w).contDiff
    have h1 := preservesAt_comp_tubeScale hT hc hw (y := ballCompress ε x)
      (det_straightTube_pos hκ hNs hκ' hN (hslab x))
    have h2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p => T (tubeScale c w (ballCompress ε p))) x :=
      Manifold.Orientation.PreservesAt.comp (f := ballCompress ε)
        (g := fun p => T (tubeScale c w p)) (x := x) h1 (preserves_ballCompress hε x)
        (hS.contMDiff.mdifferentiableAt (by simp))
        ((contDiff_ballCompress ε).contMDiff.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p => T (tubeScale c w (ballCompress ε p))) (g := ψ) (x := x)
      (hψo _) h2 (hψ.mdifferentiableAt (by simp))
      ((hS.comp (contDiff_ballCompress ε)).contMDiff.mdifferentiableAt (by simp))
  · intro p hp p' hp' hpp'
    have e := hTinj (hslab p) (hslab p') (hψi hpp')
    rw [ballCompress_of_mem_standardBall hε hp, ballCompress_of_mem_standardBall hε hp',
      tubeScale_apply, tubeScale_apply] at e
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    ext j
    fin_cases j
    · exact mul_left_cancel₀ hc.ne' h0
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h1
    · exact mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0) h2
  · apply Subset.antisymm
    · rintro x ⟨⟨i, τ, s, hs, rfl⟩, p, hp, hpx⟩
      rw [hφs p hp, thinBand_apply] at hpx
      have hcp : |c * p 0| ≤ 3 * c := by
        rw [abs_mul, abs_of_pos hc, mul_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hp 0) hc.le
      have hws : |w * s| ≤ δ := by
        rw [abs_mul, abs_of_pos hw]
        exact (mul_le_of_le_one_right hw.le hs).trans hw2
      have hpU : ψ (T !₂[c * p 0, 4 * w * p 1, 4 * w * p 2]) ∈ U := by
        have h12 : ∀ k, |4 * w * p k| ≤ δ₂ := fun k => by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
          have : 4 * w * |p k| ≤ 4 * w * 3 := mul_le_mul_of_nonneg_left (hp k) (by positivity)
          linarith
        refine hboxU ⟨?_, ?_, ?_⟩
        · simpa using abs_le.1 hcp
        · simpa using h12 1
        · simpa using h12 2
      have hnear : i = i₀ ∧ ∃ k : ℤ, |τ - k - m| < l := by
        by_contra hcon
        refine Set.disjoint_left.1 hUV hpU (hpx ▸ hVfar i τ (w * s) hws ?_)
        by_cases hi : i = i₀
        · exact Or.inr fun k => not_lt.1 fun hk => hcon ⟨hi, k, hk⟩
        · exact Or.inl hi
      obtain ⟨rfl, k, hk⟩ := hnear
      have e1 : h i (τ, w * s) = ψ (T !₂[τ - k - m, w * s, 0]) := by
        rw [← hflat _ hk]
        have e := apply_add_int_of_periodic (hh.2.1 i) k (m + (τ - k - m)) (w * s)
        rw [← e]
        congr 2
        ring
      rw [e1] at hpx
      have e := hTinj (show |(!₂[c * p 0, 4 * w * p 1, 4 * w * p 2] :
          EuclideanSpace ℝ (Fin 3)) 0| < l by simpa using hcp.trans_lt hcl)
        (show |(!₂[τ - k - m, w * s, 0] : EuclideanSpace ℝ (Fin 3)) 0| < l by simpa using hk)
        (hψi hpx)
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at h1 h2
      have hp1 : p 1 = s / 4 := mul_left_cancel₀ (by positivity : (4 * w : ℝ) ≠ 0)
        (by rw [h1]; ring)
      have hp2 : p 2 = 0 := (mul_eq_zero.1 h2).resolve_left (by positivity)
      have hpe : (!₂[p 0, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) = p := by
        ext j
        fin_cases j
        · simp
        · simpa using hp1.symm
        · simpa using hp2.symm
      exact ⟨p, ⟨(p 0, s), ⟨abs_le.1 (hp 0), abs_le.1 hs⟩, hpe⟩,
        by rw [hφs p hp, thinBand_apply, e1, hpx]⟩
    · rintro _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      refine ⟨⟨i₀, m + c * t, 1 * s, by rw [one_mul]; exact abs_le.2 hs,
        hball t s (abs_le.2 ht) (by linarith [abs_le.2 hs])⟩, _, ?_, rfl⟩
      exact StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)

end Skein.AxisWindow

end
