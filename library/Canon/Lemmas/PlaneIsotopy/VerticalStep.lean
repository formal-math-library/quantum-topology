/-
Vertical steps of the plane: the maps `(x, y) ↦ (x, y + V (t, x, y) / N)` as plane isotopies.
-/
import Canon.Lemmas.PlaneIsotopy.Linearize
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Vertical steps of the plane

Let `V (t, x, y)` be a smooth function which vanishes unless `(x, y)` lies in a compact subset
`K` of the plane.  For `N` large the vertical steps `(x, y) ↦ (x, y + V (t, x, y) / N)`, for the
times `t` of `[0, 1]`, are the time-one maps of isotopies of the plane which are the identity
outside `K`, preserve the first coordinate and are increasing in the second coordinate:
`PlaneIsotopy.exists_vertical_steps`.
-/

open Set
open scoped Manifold ContDiff Topology NNReal

namespace PlaneIsotopy

/-- A point of the plane is the point with its two coordinates. -/
theorem eq_mk_apply (z : EuclideanSpace ℝ (Fin 2)) : z = !₂[z 0, z 1] := by
  ext i
  fin_cases i <;> simp

/-- **Small multiples of a compactly supported vertical field are contractions.**  Let
`V (t, x, y)` be a smooth function which vanishes unless `(x, y)` lies in the compact set `K`.
For all small `c` and all times `t` of `[0, 1]` the vertical field `(x, y) ↦ (0, c * V (t, x, y))`
has Lipschitz constant `1 / 2`. -/
theorem exists_forall_lipschitzWith_vertical {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVK : ∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0) :
    ∃ δ > 0, ∀ c : ℝ, |c| < δ → ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith (1 / 2)
      fun z : EuclideanSpace ℝ (Fin 2) =>
        (c * V (t, z 0, z 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  -- a cut-off function of the time equal to one on `[0, 1]`
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ1 : ∀ t ∈ Icc (0 : ℝ) 1, χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2])
  let H : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ × EuclideanSpace ℝ (Fin 2) := fun q =>
    (0, (q.1 * χ q.2.1 * V (q.2.1, q.2.2 0, q.2.2 1)) •
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have ht : ContDiff ℝ ∞ fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => q.2.1 :=
    contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => q.2.2 :=
    contDiff_snd.comp contDiff_snd
  have hf : ContDiff ℝ ∞ fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      q.1 * χ q.2.1 * V (q.2.1, q.2.2 0, q.2.2 1) :=
    (contDiff_fst.mul (χ.contDiff.comp ht)).mul (hV.comp (ht.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hz).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hz))))
  have hH : ContDiff ℝ ∞ H := contDiff_const.prodMk (hf.smul contDiff_const)
  have hsupp : ∀ c (q : ℝ × EuclideanSpace ℝ (Fin 2)),
      q ∉ Metric.closedBall (1 / 2 : ℝ) 1 ×ˢ K → H (c, q) = 0 := by
    intro c q hq
    have h0 : χ q.1 * V (q.1, q.2 0, q.2 1) = 0 := by
      by_cases h1 : q.1 ∈ Metric.closedBall (1 / 2 : ℝ) 1
      · have h2 : q.2 ∉ K := fun h2 => hq ⟨h1, h2⟩
        rw [eq_mk_apply q.2] at h2
        rw [hVK _ _ _ h2, mul_zero]
      · have h2 : χ q.1 = 0 :=
          χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => h1 (Metric.mem_closedBall.mpr h)))
        rw [h2, zero_mul]
    simp only [H]
    rw [mul_assoc, h0, mul_zero, zero_smul]
    rfl
  obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
    ((isCompact_closedBall (1 / 2 : ℝ) 1).prod hK) hsupp (u₀ := 0)
    (fun q => by simp only [H]; rw [zero_mul, zero_mul, zero_smul]; rfl) (c := 1 / 2)
    (by norm_num)
  refine ⟨δ, hδ, fun c hc t ht => LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  have h1 := (hLip c (by simpa using hc)).dist_le_mul (t, z) (t, z')
  simp only [H, hχ1 t ht, mul_one] at h1
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self] at h1
  simpa using h1

/-- The distance of two multiples of the second basis vector of the plane. -/
theorem dist_smul_single_one (a b : ℝ) :
    dist (a • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (b • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  simp

/-- The distance of two points of the plane on the same vertical line. -/
theorem dist_mk_mk_of_eq (x y y' : ℝ) :
    dist (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) !₂[x, y'] = |y - y'| := by
  have h : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[x, y'] =
      (y - y') • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs]
  simp

/-- **Vertical steps are time-one maps of plane isotopies.**  Let `V (t, x, y)` be a smooth
function which vanishes unless `(x, y)` lies in the compact set `K`.  For every large `N` and
every time `t` of `[0, 1]` there is an isotopy `G` of the plane, written as a diffeomorphism of
`ℝ × ℝ²` preserving the time coordinate, which starts at the identity, is the identity outside
`K`, ends at the vertical step `(x, y) ↦ (x, y + V (t, x, y) / N)`, and at all times preserves
the first coordinate and is strictly increasing in the second coordinate. -/
theorem exists_vertical_steps {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVK : ∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
          (ℝ × EuclideanSpace ℝ (Fin 2)),
        (∀ q, (G q).1 = q.1) ∧ (∀ z, G (0, z) = (0, z)) ∧ (∀ s, ∀ z ∉ K, G (s, z) = (s, z)) ∧
        (∀ z, (G (1, z)).2 = !₂[z 0, z 1 + V (t, z 0, z 1) / N]) ∧
        (∀ s z, (G (s, z)).2 0 = z 0) ∧ ∀ s x, StrictMono fun y => (G (s, !₂[x, y])).2 1 := by
  obtain ⟨δ, hδ, hLip⟩ := exists_forall_lipschitzWith_vertical hK hV hVK
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (lt_trans (one_div_pos.2 hδ) hN₀) hN'
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [one_div_lt hNpos hδ]
    exact lt_of_lt_of_le hN₀ hN'
  refine ⟨by exact_mod_cast hNpos, fun t ht => ?_⟩
  -- the coefficient of the field at the time `s` of the isotopy
  set κ : ℝ → ℝ := fun s => Real.smoothTransition s / N with hκ
  have hκ0 : ∀ s, 0 ≤ κ s := fun s => div_nonneg (Real.smoothTransition.nonneg s) hNpos.le
  have hκδ : ∀ s, |κ s| < δ := by
    intro s
    rw [abs_of_nonneg (hκ0 s)]
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (Real.smoothTransition.le_one s) hNpos.le) hNδ
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hWsm : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (κ q.1 * V (t, q.2 0, q.2 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => κ q.1 :=
      (Real.smoothTransition.contDiff.div_const _).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => V (t, q.2 0, q.2 1) :=
      hV.comp (contDiff_const.prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)))
    exact (h1.mul h2).smul contDiff_const
  have hdiff : ∀ s, Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 2) =>
      (κ s * V (t, z 0, z 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := fun s =>
    (hWsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective (E' := EuclideanSpace ℝ (Fin 2))
    (h := fun s z => z + (κ s * V (t, z 0, z 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    (contDiff_snd.add hWsm)
    (fun s => bijective_id_add_of_lipschitzWith hc (hLip (κ s) (hκδ s) t ht))
    (fun s z => exists_equiv_hasFDerivAt_id_add hc (hLip (κ s) (hκδ s) t ht) (hdiff s) z)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, z⟩
    rw [hG]
  · intro z
    rw [hG]
    simp [hκ, Real.smoothTransition.zero]
  · intro s z hz
    rw [hG]
    rw [eq_mk_apply z] at hz
    rw [hVK _ _ _ hz, mul_zero, zero_smul, add_zero]
  · intro z
    rw [hG]
    ext i
    fin_cases i
    · simp
    · simp [hκ, Real.smoothTransition.one, div_eq_inv_mul]
  · intro s z
    rw [hG]
    simp
  · intro s x y y' hyy'
    have hval : ∀ y : ℝ, (G (s, !₂[x, y])).2 1 = y + κ s * V (t, x, y) := by
      intro y
      rw [hG]
      simp
    show (G (s, !₂[x, y])).2 1 < (G (s, !₂[x, y'])).2 1
    rw [hval, hval]
    have h1 := (hLip (κ s) (hκδ s) t ht).dist_le_mul !₂[x, y] !₂[x, y']
    simp only [dist_smul_single_one, dist_mk_mk_of_eq] at h1
    have h2 : |y - y'| = y' - y := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hyy')]
    have h3 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have h4 : κ s * V (t, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0,
        (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1) = κ s * V (t, x, y) := by simp
    have h5 : κ s * V (t, (!₂[x, y'] : EuclideanSpace ℝ (Fin 2)) 0,
        (!₂[x, y'] : EuclideanSpace ℝ (Fin 2)) 1) = κ s * V (t, x, y') := by simp
    rw [h2, h3, h4, h5] at h1
    have h6 := (abs_le.1 h1).2
    linarith

end PlaneIsotopy
