import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.LevelShift

/-!
# The column over the open unit disc, and moves along the vertical axis

The open column over the horizontal unit disc has coordinates in which the level comes first and
the disc is the whole plane, squeezed radially; a square of the plane then covers any smaller
disc. Moves along the vertical axis by an increasing function of the height, cut off at a radius,
are isotopic to the identity: one kind shifts a level by a small amount, the other stretches a
thin layer over a tall one.

## Main definitions

* `Canon.discColumn`

## Main results

* `Canon.exists_isIsotopicToIdIn_verticalMove`
* `Canon.exists_layerStretch`, `Canon.exists_smoothLevelShift`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The coordinates of the column over the open unit disc: the first coordinate is the height and
the other two, scaled by `k`, are squeezed radially into the disc. -/
def discColumn (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k * p 1 / √(1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2)), k * p 2 / √(1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2)),
    p 0]

variable {k : ℝ}

/-- The height in the coordinates of the column. -/
@[simp] lemma discColumn_apply_two (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    discColumn k p 2 = p 0 := by simp [discColumn]

/-- The radius in the coordinates of the column. -/
lemma discColumn_radius (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    discColumn k p 0 ^ 2 + discColumn k p 1 ^ 2 =
      k ^ 2 * (p 1 ^ 2 + p 2 ^ 2) / (1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) := by
  simp [discColumn, div_pow, Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2) by positivity)]
  ring

/-- The column is inside the unit cylinder. -/
lemma discColumn_radius_lt_one (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    discColumn k p 0 ^ 2 + discColumn k p 1 ^ 2 < 1 := by
  rw [discColumn_radius, div_lt_one (by positivity)]
  linarith

/-- The coordinates of the column are smooth. -/
lemma contDiff_discColumn (k : ℝ) : ContDiff ℝ ∞ (discColumn k) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hs : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      √(1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) :=
    (contDiff_const.add (contDiff_const.mul (((hc 1).pow 2).add ((hc 2).pow 2)))).sqrt
      fun p => ne_of_gt (by positivity)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [discColumn, Pi.div_def] using
      (contDiff_const.mul (hc 1)).div hs fun p => by positivity
  · simpa [discColumn, Pi.div_def] using
      (contDiff_const.mul (hc 2)).div hs fun p => by positivity
  · simpa [discColumn] using hc 0

/-- A point of the open unit cylinder has exactly one place in the column. -/
lemma exists_discColumn_inverse (hk : k ≠ 0) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ x, x 0 ^ 2 + x 1 ^ 2 < 1 → ContDiffAt ℝ ∞ G x) ∧ (∀ p, G (discColumn k p) = p) ∧
      ∀ x, x 0 ^ 2 + x 1 ^ 2 < 1 → discColumn k (G x) = x ∧
        G x 1 ^ 2 + G x 2 ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / (k ^ 2 * (1 - (x 0 ^ 2 + x 1 ^ 2))) := by
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    !₂[x 2, x 0 / (k * √(1 - (x 0 ^ 2 + x 1 ^ 2))), x 1 / (k * √(1 - (x 0 ^ 2 + x 1 ^ 2)))]
    with hG
  refine ⟨G, fun x hx => ?_, fun p => ?_, fun x hx => ?_⟩
  · have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) x := fun i =>
      (contDiff_piLp_apply (p := 2)).contDiffAt
    have h0 : 0 < 1 - (x 0 ^ 2 + x 1 ^ 2) := by linarith
    have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
        k * √(1 - (p 0 ^ 2 + p 1 ^ 2))) x :=
      contDiffAt_const.mul ((contDiffAt_const.sub (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt
        h0.ne')
    have hne : k * √(1 - (x 0 ^ 2 + x 1 ^ 2)) ≠ 0 := mul_ne_zero hk (Real.sqrt_pos.2 h0).ne'
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [hG] using hc 2
    · simpa [hG, Pi.div_def] using (hc 0).div hs hne
    · simpa [hG, Pi.div_def] using (hc 1).div hs hne
  · set S := √(1 + k ^ 2 * (p 1 ^ 2 + p 2 ^ 2))
    have hS : 0 < S := by positivity
    have h1 : √(1 - (discColumn k p 0 ^ 2 + discColumn k p 1 ^ 2)) = 1 / S := by
      rw [discColumn_radius, one_div, ← Real.sqrt_inv]
      congr 1
      field_simp
      ring
    ext i
    fin_cases i
    · simp [hG]
    all_goals
      simp only [hG, h1]
      simp [discColumn]
      field_simp
      rfl
  · have h0 : 0 < 1 - (x 0 ^ 2 + x 1 ^ 2) := by linarith
    have hsq := Real.sq_sqrt h0.le
    have hrad : G x 1 ^ 2 + G x 2 ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2) / (k ^ 2 * (1 - (x 0 ^ 2 + x 1 ^ 2))) := by
      simp [hG, div_pow, mul_pow, hsq]
      ring
    refine ⟨?_, hrad⟩
    have hS : √(1 + k ^ 2 * (G x 1 ^ 2 + G x 2 ^ 2)) = 1 / √(1 - (x 0 ^ 2 + x 1 ^ 2)) := by
      rw [hrad, one_div, ← Real.sqrt_inv]
      congr 1
      field_simp
      ring
    ext i
    fin_cases i
    · simp only [discColumn, hS]; simp [hG]; field_simp
    · simp only [discColumn, hS]; simp [hG]; field_simp
    · simp [hG]

/-- The coordinates of the column are an open embedding with invertible derivative, onto the open
unit cylinder. -/
lemma isOpenEmbedding_discColumn (hk : k ≠ 0) :
    Topology.IsOpenEmbedding (discColumn k) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (discColumn k) ∧
      (∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) (discColumn k) p)) ∧
      range (discColumn k) = {x | x 0 ^ 2 + x 1 ^ 2 < 1} := by
  obtain ⟨G, hGs, hGE, hEG⟩ := exists_discColumn_inverse hk
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) (discColumn k) p) := fun p => by
    rw [mfderiv_eq_fderiv]
    have h := ((hGs _ (discColumn_radius_lt_one k p)).differentiableAt (by simp)).hasFDerivAt.comp
      p ((contDiff_discColumn k).differentiable (by simp) p).hasFDerivAt
    rw [show G ∘ discColumn k = id from funext hGE] at h
    have hid := h.unique (hasFDerivAt_id p)
    have hi : Injective (fderiv ℝ (discColumn k) p) :=
      LeftInverse.injective (g := fderiv ℝ G (discColumn k p)) fun v => DFunLike.congr_fun hid v
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ _ p).toLinearMap) hi⟩
  have hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (discColumn k) := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_discColumn k).contMDiff.contMDiffOn (mem_univ p) (hbij p)
  refine ⟨.of_continuous_injective_isOpenMap (contDiff_discColumn k).continuous
    (LeftInverse.injective hGE) hld.isOpenMap, hld, hbij, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨p, rfl⟩
    exact discColumn_radius_lt_one k p
  · exact ⟨G x, (hEG x hx).1⟩

/-- The derivative of the coordinates of the column at a point of the plane of the drawing takes
the level direction to the vertical one, and the first plane direction to a positive multiple of
the first horizontal one. -/
lemma fderiv_discColumn_axis (hk : 0 < k) (r u : ℝ) :
    fderiv ℝ (discColumn k) !₂[r, u, 0] (EuclideanSpace.single 0 1) = EuclideanSpace.single 2 1 ∧
      ∃ c : ℝ, 0 < c ∧ fderiv ℝ (discColumn k) !₂[r, u, 0] (EuclideanSpace.single 1 1) =
        c • EuclideanSpace.single 0 1 := by
  set p : EuclideanSpace ℝ (Fin 3) := !₂[r, u, 0]
  have hd := ((contDiff_discColumn k).differentiable (by simp) p).hasFDerivAt
  constructor
  · refine (hd.hasLineDerivAt (EuclideanSpace.single 0 1)).lineDeriv.symm.trans
      (HasDerivAt.deriv ?_)
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ).const_add (discColumn k p)
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    ext i
    fin_cases i <;> simp [discColumn, p]
  set S := √(1 + k ^ 2 * u ^ 2)
  have hS : 0 < S := by positivity
  refine ⟨k / (S * (1 + k ^ 2 * u ^ 2)), by positivity,
    (hd.hasLineDerivAt (EuclideanSpace.single 1 1)).lineDeriv.symm.trans (HasDerivAt.deriv ?_)⟩
  have h1 : HasDerivAt (fun s : ℝ => k * (u + s)) k 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul k
  have h2 : HasDerivAt (fun s : ℝ => √(1 + k ^ 2 * (u + s) ^ 2)) (k ^ 2 * u / S) 0 := by
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_add u).pow 2).const_mul (k ^ 2)).const_add
      1).sqrt (ne_of_gt (by simp; positivity))
    refine h.congr_deriv ?_
    simp [S]
    field_simp
  have h3 : HasDerivAt (fun s : ℝ => k * (u + s) / √(1 + k ^ 2 * (u + s) ^ 2))
      (k / (S * (1 + k ^ 2 * u ^ 2))) 0 := by
    refine (h1.div h2 (by simp; positivity)).congr_deriv ?_
    simp only [add_zero, S]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h := (h3.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
    (r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  ext i
  fin_cases i <;> simp [discColumn, p]

/-- An increasing change of the height, fixed outside an interval and cut off at a radius, is
isotopic to the identity inside any set containing the part of the cylinder over the interval. -/
theorem exists_isIsotopicToIdIn_verticalMove {β g : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ01 : ∀ u, β u ∈ Icc (0 : ℝ) 1) {R : ℝ} (hβR : ∀ u, R ≤ u → β u = 0)
    (hg : ContDiff ℝ ∞ g) (hgd : ∀ z, 0 < deriv g z) {S : Set ℝ} (hS : IsCompact S)
    (hgS : ∀ z ∉ S, g z = z) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ R → x 2 ∈ S → x ∈ U) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) U h ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
      h x = x + (β (x 0 ^ 2 + x 1 ^ 2) * (g (x 2) - x 2)) • EuclideanSpace.single 2 1 := by
  set w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => β (x 0 ^ 2 + x 1 ^ 2) * (g (x 2) - x 2)
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hw : ContDiff ℝ ∞ w :=
    (hβ.comp (((hc 0).pow 2).add ((hc 1).pow 2))).mul ((hg.comp (hc 2)).sub (hc 2))
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun z => g z - z)
    (hg.continuous.sub continuous_id).continuousOn
  have hwB : ∀ x, |w x| ≤ max B 0 := fun x => by
    rw [abs_mul, abs_of_nonneg (hβ01 _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hβ01 _).2).trans ?_
    by_cases hx : x 2 ∈ S
    · exact (hB _ hx).trans (le_max_left _ _)
    · simp [hgS _ hx]
  have hpos : ∀ x, 0 < 1 + fderiv ℝ w x v := fun x => by
    have hl : HasDerivAt (fun r : ℝ => w (x + r • v))
        (β (x 0 ^ 2 + x 1 ^ 2) * (deriv g (x 2) - 1)) 0 := by
      have hb : HasDerivAt (fun r : ℝ => g (x 2 + r)) (deriv g (x 2)) 0 :=
        HasDerivAt.comp_const_add (x 2) 0 (by
          rw [add_zero]; exact (hg.differentiable (by simp) _).hasDerivAt)
      refine ((hb.sub ((hasDerivAt_id' (0 : ℝ)).const_add (x 2))).const_mul _
        ).congr_of_eventuallyEq (.of_forall fun r => ?_)
      simp [w, v]
    rw [((hw.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).unique hl]
    have := hβ01 (x 0 ^ 2 + x 1 ^ 2)
    rcases this.2.lt_or_eq with h | h
    · nlinarith [hgd (x 2), this.1]
    · rw [h]; linarith [hgd (x 2)]
  obtain ⟨T, V, hT, hV, hVT, hTV, hT0, hT1, hTv⟩ := exists_isotopy_along hw hwB v hpos
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ∧ x 2 ∈ S}
  have hK : IsCompact K := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hS.isBounded
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)).continuous continuous_const).inter
        (hS.isClosed.preimage (hc 2).continuous)
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
        (r := √(max R 0 + max C 0 ^ 2))).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine Real.sqrt_le_sqrt ?_
      have h2 : |x 2| ≤ max C 0 := by
        have := hC hx.2
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      simp only [Real.norm_eq_abs, sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at this
      linarith [hx.1, le_max_left R 0]
  have hfix : ∀ τ, ∀ x ∉ K, T τ x = x := fun τ x hx => by
    obtain ⟨c, hc'⟩ := hTv τ
    have : w x = 0 := by
      rcases not_and_or.1 hx with h | h
      · simp [w, hβR _ (not_le.1 h).le]
      · simp [w, hgS _ h]
    rw [hc', this, zero_smul, smul_zero, add_zero]
  let D : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) := fun τ =>
    { toFun := T τ
      invFun := V τ
      left_inv := hVT τ
      right_inv := hTV τ
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hV.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨T 1, ⟨D, ?_, ?_, hT0, rfl, K, hK, fun x hx => hU x hx.1 hx.2, hfix⟩, hT1⟩
  · rw [← contMDiff_iff_contDiff] at hT
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hT
    exact hT
  · rw [← contMDiff_iff_contDiff] at hV
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hV
    exact hV

/-- Every small amount is the shift near zero of an increasing change of the height which moves
nothing outside a given interval. -/
theorem exists_smoothLevelShift {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      (∀ z, η ≤ |z| → g z = z) ∧ ∀ z, |z| ≤ η / 2 → g z = z - t := by
  set χ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_deriv (by simp)
    ).bounded_above_of_compact_support χ.hasCompactSupport.deriv
  refine ⟨1 / (|C| + 1), by positivity, fun t ht => ⟨fun z => z - t * χ z,
    contDiff_id.sub (contDiff_const.mul χ.contDiff), fun z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩⟩
  · have h : HasDerivAt (fun y => y - t * χ y) (1 - t * deriv χ z) z := (hasDerivAt_id' z).sub
      ((((χ.contDiff (n := ⊤)).differentiable (by simp)) z).hasDerivAt.const_mul t)
    rw [h.deriv]
    have h1 : |t * deriv χ z| ≤ 1 / (|C| + 1) * |C| := by
      rw [abs_mul]
      exact mul_le_mul ht ((hC z).trans (le_abs_self C)) (abs_nonneg _) (by positivity)
    have h2 : 1 / (|C| + 1) * |C| < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    linarith [(abs_le.1 h1).2]
  · simp [χ.zero_of_le_dist (show χ.rOut ≤ dist z 0 by simpa [Real.dist_eq] using hz)]
  · simp [χ.one_of_mem_closedBall (show z ∈ Metric.closedBall 0 χ.rIn by
      simpa [Real.dist_eq] using hz)]

/-- An increasing change of the height, fixed on a layer and far away, takes a thicker layer over
a tall one. -/
theorem exists_layerStretch {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (g : ℝ → ℝ) (R : ℝ), d ≤ R ∧ ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      (∀ z, |z| ≤ c ∨ R ≤ |z| → g z = z) ∧ T ≤ g d ∧ g (-d) ≤ -T := by
  set σ := Real.smoothTransition
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set W := 2 * T * C + 1
  have hW : 0 < W := by positivity
  set R := d + W
  set u : ℝ → ℝ := fun z => σ ((z - c) / (d - c))
  set v : ℝ → ℝ := fun z => σ ((R - z) / W)
  set g : ℝ → ℝ := fun z => z + T * (u z * v z - u (-z) * v (-z))
  have hu0 : ∀ z, z ≤ c → u z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hv0 : ∀ z, R ≤ z → v z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)
  have hσd : ∀ y, HasDerivAt σ (deriv σ y) y := fun y =>
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) y).hasDerivAt
  have hud : ∀ z, HasDerivAt u (deriv σ ((z - c) / (d - c)) * (1 / (d - c))) z := fun z =>
    (hσd _).comp z (((hasDerivAt_id' z).sub_const c).div_const (d - c))
  have hvd : ∀ z, HasDerivAt v (deriv σ ((R - z) / W) * (-1 / W)) z := fun z =>
    (hσd _).comp z (((hasDerivAt_id' z).const_sub R).div_const W)
  have hlow : ∀ z, -(C / W) ≤ deriv (fun y => u y * v y) z := fun z => by
    have h : HasDerivAt (fun y => u y * v y)
        (deriv σ ((z - c) / (d - c)) * (1 / (d - c)) * v z +
          u z * (deriv σ ((R - z) / W) * (-1 / W))) z := (hud z).mul (hvd z)
    rw [h.deriv]
    have h1 : 0 ≤ deriv σ ((z - c) / (d - c)) * (1 / (d - c)) * v z :=
      mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
        (one_div_nonneg.2 (by linarith))) (Real.smoothTransition.nonneg _)
    have h2 : |u z * (deriv σ ((R - z) / W) * (-1 / W))| ≤ C / W := by
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hW, abs_of_nonneg
        (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hC _) hW.le
    linarith [(abs_le.1 h2).1]
  have huvs : ContDiff ℝ ∞ fun z => u z * v z :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine ⟨g, R, by linarith, contDiff_id.add (contDiff_const.mul
    (huvs.sub (huvs.comp contDiff_neg))), fun z => ?_, fun z hz => ?_, ?_, ?_⟩
  · have h1 := (huvs.differentiable (by simp) z).hasDerivAt
    have h2 := ((huvs.differentiable (by simp) (-z)).hasDerivAt.comp z (hasDerivAt_neg z))
    have h : HasDerivAt g (1 + T * (deriv (fun y => u y * v y) z -
        deriv (fun y => u y * v y) (-z) * -1)) z := (hasDerivAt_id' z).add ((h1.sub h2).const_mul T)
    rw [h.deriv]
    have hTW : T * (C / W) * 2 < 1 := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hW]; linarith
    nlinarith [hlow z, hlow (-z)]
  · have : u z * v z = 0 ∧ u (-z) * v (-z) = 0 := by
      rcases hz with h | h
      · obtain ⟨h1, h2⟩ := abs_le.1 h
        simp [hu0 z h2, hu0 (-z) (by linarith)]
      · rcases le_abs'.1 h with h | h
        · simp [hu0 z (by linarith), hv0 (-z) (by linarith)]
        · simp [hv0 z h, hu0 (-z) (by linarith)]
    simp [g, this.1, this.2]
  all_goals
    have hu1 : u d = 1 := Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hv1 : v d = 1 := Real.smoothTransition.one_of_one_le
      (by rw [le_div_iff₀ hW]; linarith)
  · simp [g, hu1, hv1, hu0 (-d) (by linarith)]; linarith
  · simp [g, hu1, hv1, hu0 (-d) (by linarith)]; linarith

end Canon
