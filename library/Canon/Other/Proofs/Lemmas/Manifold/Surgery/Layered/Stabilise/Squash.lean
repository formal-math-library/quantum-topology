import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.ModelFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.SideIsotopy

/-!
# Discs moved off a ball astride the frontier

In an embedded copy of `ℝ² × ℝ` in which a side is a half space, squashing a ball towards the
plane, and undoing it elsewhere, moves discs of that side with rims off the ball out of the ball.

## Main results

* `exists_diffeomorph_avoiding`: the diffeomorphism;
* `BoundDisjointDiscsIn.exists_avoiding`, `BoundsSmoothDiscIn.exists_avoiding`: discs in a side
  changed inside the ball only.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The factor of the vertical coordinate, `ε` on the ball and one far out. -/
private def squashFactor (B ε : ℝ) (z : PlaneLine) : ℝ :=
  ε + (1 - ε) * Real.smoothTransition (planeLineSq z - B)

/-- The squash of the vertical coordinate. -/
private def squashMap (B ε : ℝ) (z : PlaneLine) : PlaneLine := (z.1, z.2 * squashFactor B ε z)

private theorem squashFactor_pos (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : PlaneLine) :
    0 < squashFactor B ε z :=
  add_pos_of_pos_of_nonneg hε
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

private theorem contDiff_squashFactor (B ε : ℝ) : ContDiff ℝ ∞ (squashFactor B ε) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_planeLineSq.sub contDiff_const)))

private theorem contDiff_squashMap (B ε : ℝ) : ContDiff ℝ ∞ (squashMap B ε) :=
  contDiff_fst.prodMk (contDiff_snd.mul (contDiff_squashFactor B ε))

private theorem squashFactor_eq_one (B ε : ℝ) {z : PlaneLine} (hz : B + 1 ≤ planeLineSq z) :
    squashFactor B ε z = 1 := by
  simp [squashFactor, Real.smoothTransition.one_of_one_le (show 1 ≤ planeLineSq z - B by linarith)]

/-- The squash increases along every vertical line. -/
private theorem exists_hasDerivAt_squash (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (z : PlaneLine) : ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun t => t * squashFactor B ε (z.1, t)) d z.2 := by
  have hsq : HasDerivAt (fun t => planeLineSq (z.1, t) - B) (2 * z.2) z.2 := by
    simpa [planeLineSq] using ((hasDerivAt_pow 2 z.2).const_add (‖z.1‖ ^ 2)).sub_const B
  set σ := deriv Real.smoothTransition (planeLineSq z - B)
  have hσ : 0 ≤ σ := Real.smoothTransition.monotone.deriv_nonneg
  have hst : HasDerivAt Real.smoothTransition σ (planeLineSq (z.1, z.2) - B) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine ⟨_, ?_, (hasDerivAt_id' z.2).mul (((hst.comp z.2 hsq).const_mul (1 - ε)).const_add ε)⟩
  have h0 := squashFactor_pos B hε hε1 z
  rw [squashFactor] at h0
  simp only [one_mul, squashFactor, Prod.eta]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hε1) hσ) (sq_nonneg z.2)]

private theorem strictMono_squash (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : StrictMono fun t => t * squashFactor B ε (x, t) :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squash B hε hε1 (x, t)
    rwa [h.deriv]

/-- The squash is a diffeomorphism. -/
private theorem exists_squashDiffeomorph (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : PlaneLine ≃ₘ⟮𝓘(ℝ, PlaneLine), 𝓘(ℝ, PlaneLine)⟯ PlaneLine,
      ⇑G = squashMap B ε := by
  have hinj : Injective (squashMap B ε) := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [squashMap] at h1 h2
    obtain ⟨q1, q2⟩ := q
    subst h1
    exact Prod.ext rfl ((strictMono_squash B hε hε1 p.1).injective h2)
  have hsurj : Surjective (squashMap B ε) := fun w => by
    have hc : Continuous fun t => t * squashFactor B ε (w.1, t) :=
      continuous_id.mul ((contDiff_squashFactor B ε).continuous.comp
        (continuous_const.prodMk continuous_id))
    have hbig : ∀ t : ℝ, |B| + 2 ≤ |t| → t * squashFactor B ε (w.1, t) = t := fun t ht => by
      rw [squashFactor_eq_one B ε, mul_one]
      simp only [planeLineSq]
      nlinarith [sq_abs t, abs_nonneg B, le_abs_self B, sq_nonneg ‖w.1‖]
    set R := max (|B| + 2) |w.2|
    have hR : |B| + 2 ≤ R := le_max_left _ _
    have hR' : |w.2| ≤ R := le_max_right _ _
    have hR0 : 0 ≤ R := (abs_nonneg _).trans hR'
    have hmem : w.2 ∈ Icc ((fun t => t * squashFactor B ε (w.1, t)) (-R))
        ((fun t => t * squashFactor B ε (w.1, t)) R) := by
      simp only [hbig R (by rwa [abs_of_nonneg hR0]),
        hbig (-R) (by rwa [abs_neg, abs_of_nonneg hR0])]
      exact abs_le.1 hR'
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hc.continuousOn hmem
    exact ⟨(w.1, t), Prod.ext rfl ht⟩
  have hs : ContMDiff 𝓘(ℝ, PlaneLine) 𝓘(ℝ, PlaneLine) ∞ (squashMap B ε) :=
    (contDiff_squashMap B ε).contMDiff
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) 𝓘(ℝ, PlaneLine) ∞ (squashMap B ε) := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hs.contMDiffOn ?_
    rw [mfderiv_eq_fderiv]
    set L : PlaneLine →L[ℝ] PlaneLine := fderiv ℝ (squashMap B ε) p
    have hL : HasFDerivAt (squashMap B ε) L p :=
      ((contDiff_squashMap B ε).differentiable (by simp) p).hasFDerivAt
    have hinjL : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 : ∀ v, (L v).1 = v.1 := fun v => by
        have := (hasFDerivAt_fst (𝕜 := ℝ) (p := squashMap B ε p)).comp p hL
        exact (ContinuousLinearMap.ext_iff.1 (this.unique (hasFDerivAt_fst (p := p))) v)
      have hv1 : v.1 = 0 := by rw [← h1, hv]; rfl
      obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_squash B hε hε1 p
      have h2 : (L (0, 1)).2 = d := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := squashMap B ε p)).comp_hasDerivAt p.2
          (hL.comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)))
        exact h.unique hd'
      have hv' : v = v.2 • ((0, 1) : PlaneLine) := Prod.ext (by simp [hv1]) (by simp)
      rw [hv', map_smul] at hv
      have := congrArg Prod.snd hv
      rw [Prod.smul_snd, h2, smul_eq_mul] at this
      rw [hv', (mul_eq_zero.1 this).resolve_right hd.ne', zero_smul]
    exact ⟨hinjL,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).1 hinjL⟩
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [T2Space X] {e : PlaneLine → X} {B : ℝ}

/-- In an embedded copy of `ℝ² × ℝ` a diffeomorphism moving nothing on the plane, keeping each of
the two sides, carries a compact set meeting the ball off the plane only out of the ball. -/
theorem exists_diffeomorph_avoiding (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e)
    (hi : Injective e) {K : Set X} (hK : IsCompact K)
    (hK0 : ∀ z, planeLineSq z ≤ B → e z ∈ K → z.2 ≠ 0) :
    ∃ D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X, (∀ x ∉ range e, D x = x) ∧
      (∀ z, ∃ z' : PlaneLine, D (e z) = e z' ∧ (z'.2 < 0 ↔ z.2 < 0) ∧ (0 < z'.2 ↔ 0 < z.2) ∧
        (z.2 = 0 → z' = z)) ∧
      ∀ x ∈ K, ∀ z, planeLineSq z ≤ B → D x ≠ e z := by
  have hball := isCompact_planeLineSq_le B
  have hS : IsCompact {z : PlaneLine | planeLineSq z ≤ B ∧ e z ∈ K} :=
    hball.inter_right (hK.isClosed.preimage he.contMDiff.continuous)
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ {z : PlaneLine | planeLineSq z ≤ B ∧ e z ∈ K},
      δ ≤ |z.2| := by
    obtain ⟨δ, hδ, h⟩ := hS.exists_forall_le' (continuous_abs.comp continuous_snd).continuousOn
      (a := (0 : ℝ)) fun z hz => abs_pos.2 (hK0 z hz.1 hz.2)
    exact ⟨δ, hδ, h⟩
  set ε := min 1 (δ / (|B| + 2)) with hεd
  have hB0 : (0 : ℝ) < |B| + 2 := by positivity
  have hε : 0 < ε := lt_min one_pos (div_pos hδ hB0)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨G, hG⟩ := exists_squashDiffeomorph B hε hε1
  have hf : ∀ z, z ∉ {z : PlaneLine | planeLineSq z ≤ B + 1} → G z = z := fun z hz => by
    rw [hG, squashMap, squashFactor_eq_one B ε (not_le.1 hz).le, mul_one]
  have hf' : ∀ z, z ∉ {z : PlaneLine | planeLineSq z ≤ B + 1} → G.symm z = z := fun z hz => by
    conv_lhs => rw [← hf z hz]
    exact G.symm_apply_apply z
  have hC := isCompact_planeLineSq_le (B + 1)
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, PlaneLine) (𝓡 3) e q) := fun q => by
    have h : Bijective (differential 𝓘(ℝ, PlaneLine) (𝓡 3) e q) :=
      bijective_differential (I := 𝓘(ℝ, PlaneLine)) (J := 𝓡 3) (he q) (by simp)
    exact h
  have hemb : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap he.contMDiff.continuous hi he.isLocalHomeomorph.isOpenMap
  have hsm : ∀ f : PlaneLine ≃ₘ⟮𝓘(ℝ, PlaneLine), 𝓘(ℝ, PlaneLine)⟯ PlaneLine,
      (∀ z, z ∉ {z : PlaneLine | planeLineSq z ≤ B + 1} → f z = z) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (extendById e f) := fun f hf0 =>
    (contMDiff_extendById (g := fun _ : ℝ => ⇑f) he.contMDiff hemb hbij
      ((f.contMDiff.contDiff).comp contDiff_snd) hC (fun _ q hq => hf0 q hq)).comp
        (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  have hinv : ∀ f g : PlaneLine → PlaneLine, (∀ z, f (g z) = z) →
      ∀ x, extendById e f (extendById e g x) = x := fun f g hfg x => by
    by_cases hx : x ∈ range e
    · obtain ⟨z, rfl⟩ := hx
      rw [extendById_apply hi, extendById_apply hi, hfg]
    · rw [show extendById e g x = x from extend_apply' _ _ _ hx]
      exact extend_apply' _ _ _ hx
  let D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X :=
    { toFun := extendById e G.symm
      invFun := extendById e G
      left_inv := hinv _ _ G.apply_symm_apply
      right_inv := hinv _ _ G.symm_apply_apply
      contMDiff_toFun := hsm G.symm hf'
      contMDiff_invFun := hsm G hf }
  have hpos : ∀ w, 0 < squashFactor B ε w := squashFactor_pos B hε hε1
  refine ⟨D, fun x hx => extend_apply' _ _ _ hx, fun z => ?_, fun x hx z hz hxz => ?_⟩
  · refine ⟨G.symm z, extendById_apply hi _ z, ?_⟩
    set w := G.symm z with hw
    have hz : z = squashMap B ε w := by rw [← hG, hw, G.apply_symm_apply]
    rw [hz]
    simp only [squashMap]
    refine ⟨⟨fun h => mul_neg_of_neg_of_pos h (hpos w), fun h => by nlinarith [hpos w]⟩,
      ⟨fun h => mul_pos h (hpos w), fun h => by nlinarith [hpos w]⟩, fun h => ?_⟩
    rcases mul_eq_zero.1 h with h | h
    · exact Prod.ext rfl (by simp [h])
    · exact absurd h (hpos w).ne'
  · have hxG : x = e (G z) := by
      rw [show x = D.symm (D x) from (D.symm_apply_apply x).symm, hxz]
      exact extendById_apply hi _ z
    have hGz : G z = (z.1, z.2 * ε) := by
      rw [hG, squashMap, squashFactor,
        Real.smoothTransition.zero_of_nonpos (show planeLineSq z - B ≤ 0 by linarith)]
      simp
    have hle : planeLineSq (G z) ≤ B := by
      rw [hGz]
      simp only [planeLineSq] at hz ⊢
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hε.le hε1) (sq_nonneg z.2)]
    have h := hδS (G z) ⟨hle, hxG ▸ hx⟩
    rw [hGz, abs_mul, abs_of_pos hε] at h
    have h2 : |z.2| < |B| + 2 := by
      simp only [planeLineSq] at hz
      nlinarith [sq_abs z.2, sq_nonneg ‖z.1‖, le_abs_self B, abs_nonneg B,
        sq_nonneg (|z.2| - 1), abs_nonneg z.2]
    have h3 : ε * (|B| + 2) ≤ δ := (le_div_iff₀ hB0).1 (hεd ▸ min_le_right _ _)
    nlinarith

variable [IsManifold (𝓡 3) ∞ X] {U V : Set X}

omit [T2Space X] in
/-- A set is a rim of a disc in a side as a family of one. -/
theorem BoundsSmoothDiscIn.boundDisjointDiscsIn {S : Set X} (h : BoundsSmoothDiscIn U S) :
    BoundDisjointDiscsIn U fun _ : Fin 1 => S := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := h
  exact ⟨fun _ => univ, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => ⟨subset_univ _, d, hd, himm, hinj, hrim, fun x hx => ⟨hin hx, mem_univ x⟩⟩⟩

/-- Disjoint discs in a side whose rims are off the ball can be found outside the ball, so in any
set agreeing with the side there. -/
theorem BoundDisjointDiscsIn.exists_avoiding (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e)
    (hi : Injective e)
    (hside : (∀ z, e z ∈ U ↔ z.2 < 0) ∨ ∀ z : PlaneLine, e z ∈ U ↔ 0 < z.2)
    (hV : ∀ x ∈ U, (∀ z, planeLineSq z ≤ B → x ≠ e z) → x ∈ V) {n : ℕ} {S : Fin n → Set X}
    (hS : ∀ i z, e z ∈ S i → z.2 = 0 ∧ B < planeLineSq z) (h : BoundDisjointDiscsIn U S) :
    BoundDisjointDiscsIn (V \ e '' {z | planeLineSq z ≤ B}) S := by
  obtain ⟨W, hW, hd⟩ := h
  choose hSW d hd himm hinj hrim hin using hd
  set K := ⋃ i, d i '' Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_closedBall 0 1).image (hd i).continuous
  obtain ⟨D, hfix, hkeep, havoid⟩ := exists_diffeomorph_avoiding
    (B := B) he hi hK fun z hz hzK => by
    obtain ⟨i, w, hw, hwz⟩ := mem_iUnion.1 hzK
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw | hw
    · have hzU : e z ∈ U := hwz ▸ (hin i ⟨w, mem_ball_zero_iff.2 hw, rfl⟩).1
      rcases hside with hs | hs
      · exact ((hs z).1 hzU).ne
      · exact ((hs z).1 hzU).ne'
    · exact absurd hz (not_le.2 (hS i z (hrim i ▸ ⟨w, mem_sphere_zero_iff_norm.2 hw, hwz⟩)).2)
  have hDS : ∀ i, D '' S i = S i := fun i => by
    refine (image_congr fun x hx => ?_).trans (image_id' _)
    by_cases hxe : x ∈ range e
    · obtain ⟨z, rfl⟩ := hxe
      obtain ⟨z', hz', -, -, h0⟩ := hkeep z
      rw [hz', h0 (hS i z hx).1]
    · exact hfix x hxe
  have hDU : ∀ x ∈ U, D x ∈ U := fun x hx => by
    by_cases hxe : x ∈ range e
    · obtain ⟨z, rfl⟩ := hxe
      obtain ⟨z', hz', hn, hp, -⟩ := hkeep z
      rw [hz']
      rcases hside with hs | hs
      · exact (hs z').2 (hn.2 ((hs z).1 hx))
      · exact (hs z').2 (hp.2 ((hs z).1 hx))
    · rwa [hfix x hxe]
  refine ⟨fun i => D '' W i, fun i j hij => (disjoint_image_iff D.injective).2 (hW hij),
    fun i => ⟨(hDS i).symm.trans_subset (image_mono (hSW i)), ?_⟩⟩
  have hin' : d i '' Metric.ball 0 1 ⊆ U ∩ W i ∩ K := fun x hx =>
    ⟨hin i hx, mem_iUnion.2 ⟨i, image_mono Metric.ball_subset_closedBall hx⟩⟩
  obtain ⟨d', hd', himm', hinj', hrim', hins⟩ :=
    BoundsSmoothDiscIn.image_of_isLocalDiffeomorph
      (U := U ∩ W i ∩ K) D.isLocalDiffeomorph D.injective
      ⟨d i, hd i, himm i, hinj i, hrim i, hin'⟩
  refine ⟨d', hd', himm', hinj', hrim'.trans (hDS i), fun x hx => ?_⟩
  obtain ⟨y, ⟨⟨hyU, hyW⟩, hyK⟩, rfl⟩ := hins hx
  refine ⟨⟨hV _ (hDU y hyU) (havoid y hyK), ?_⟩, y, hyW, rfl⟩
  rintro ⟨z, hz, hzy⟩
  exact havoid y hyK z hz hzy.symm

/-- A disc in a side whose rim is off the ball can be found outside the ball. -/
theorem BoundsSmoothDiscIn.exists_avoiding (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e)
    (hi : Injective e)
    (hside : (∀ z, e z ∈ U ↔ z.2 < 0) ∨ ∀ z : PlaneLine, e z ∈ U ↔ 0 < z.2)
    (hV : ∀ x ∈ U, (∀ z, planeLineSq z ≤ B → x ≠ e z) → x ∈ V) {S : Set X}
    (hS : ∀ z, e z ∈ S → z.2 = 0 ∧ B < planeLineSq z) (h : BoundsSmoothDiscIn U S) :
    BoundsSmoothDiscIn V S := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ :=
    (h.boundDisjointDiscsIn.exists_avoiding he hi hside hV fun _ => hS).boundsDiscIn 0
  exact ⟨d, hd, himm, hinj, hrim, hin.trans sdiff_subset⟩

end Canon
