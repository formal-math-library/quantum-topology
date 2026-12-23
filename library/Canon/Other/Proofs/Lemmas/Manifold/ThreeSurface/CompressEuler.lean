import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressionBand
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Compress
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdTwo

/-!
# The Euler characteristic of a compressed surface

A compression replaces the band round the rim by two discs, so it raises the Euler characteristic
by two.

## Main results

* `Canon.hasEulerChar_compressionModel`: the two discs of the model;
* `Canon.isPreconnected_compressionModel_side`: each of them is connected;
* `Canon.IsCompressionChart.hasEulerChar_compressed`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The disc of the model at positive heights, flattened on a round disc. -/
private def upperDisc :
    ↥{p : E2 × ℝ | ‖p.1‖ ^ 2 = compressionProfile p.2 ∧ 0 < p.2 ∧ p.2 < 1} ≃ₜ
      ↥(ball (0 : E2) (5 / 4)) where
  toFun p := ⟨(1 + max (p.1.2 - 3 / 4) 0) • p.1.1, by
    obtain ⟨h, -, h1⟩ := p.2
    have hm : max (p.1.2 - 3 / 4) 0 < 1 / 4 := max_lt (by linarith) (by norm_num)
    have hn : ‖p.1.1‖ ≤ 1 := by
      nlinarith [norm_nonneg p.1.1, compressionProfile.le_one p.1.2]
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right (p.1.2 - 3 / 4) 0])]
    nlinarith [norm_nonneg p.1.1, le_max_right (p.1.2 - 3 / 4) 0]⟩
  invFun q := ⟨((max 1 ‖(q : E2)‖)⁻¹ • (q : E2),
    compressionHeight (min 1 ‖(q : E2)‖ ^ 2) + max (‖(q : E2)‖ - 1) 0), by
    have hq := mem_ball_zero_iff.1 q.2
    have hn := norm_nonneg (q : E2)
    have hs : min 1 ‖(q : E2)‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
      nlinarith [min_le_left 1 ‖(q : E2)‖, le_min zero_le_one hn]⟩
    obtain ⟨hI, he⟩ := compressionHeight.spec hs
    have hnorm : ‖(max 1 ‖(q : E2)‖)⁻¹ • (q : E2)‖ = min 1 ‖(q : E2)‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_left one_pos)]
      rcases le_total ‖(q : E2)‖ 1 with h | h
      · simp [max_eq_left h, min_eq_right h]
      · simp [max_eq_right h, min_eq_left h, (zero_lt_one.trans_le h).ne']
    refine ⟨?_, add_pos_of_pos_of_nonneg (compressionHeight.pos hs) (le_max_right _ _), ?_⟩
    · show ‖(max 1 ‖(q : E2)‖)⁻¹ • (q : E2)‖ ^ 2 = _
      rw [hnorm]
      rcases le_total ‖(q : E2)‖ 1 with h | h
      · rw [max_eq_right (sub_nonpos.2 h), add_zero, he]
      · rw [min_eq_left h, one_pow, compressionHeight.apply_one, max_eq_left (sub_nonneg.2 h),
          compressionProfile.eq_one (by rw [abs_of_pos (by linarith)]; linarith)]
    · show compressionHeight _ + _ < 1
      linarith [hI.2, max_lt (show ‖(q : E2)‖ - 1 < 1 / 4 by linarith)
        (by norm_num : (0 : ℝ) < 1 / 4)]⟩
  left_inv p := by
    obtain ⟨h, h0, h1⟩ := p.2
    refine Subtype.ext ?_
    rcases le_total p.1.2 (3 / 4) with ht | ht
    · have hs : ‖p.1.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, h ▸ compressionProfile.le_one _⟩
      have hn : ‖p.1.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1.1, hs.2]
      simp only [max_eq_right (sub_nonpos.2 ht), add_zero, one_smul, max_eq_left hn,
        min_eq_right hn, inv_one, max_eq_right (sub_nonpos.2 hn)]
      exact Prod.ext rfl (compressionHeight.eq_of_apply hs ⟨h0.le, ht⟩ h.symm)
    · have hn : ‖p.1.1‖ = 1 := by
        have : ‖p.1.1‖ ^ 2 = 1 := h.trans (compressionProfile.eq_one (by rwa [abs_of_pos h0]))
        nlinarith [norm_nonneg p.1.1]
      simp only [max_eq_left (sub_nonneg.2 ht), norm_smul, hn, mul_one, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 + (p.1.2 - 3 / 4) by linarith)]
      rw [max_eq_right (by linarith), min_eq_left (by linarith), smul_smul,
        inv_mul_cancel₀ (by linarith), one_smul, one_pow, compressionHeight.apply_one,
        max_eq_left (by linarith)]
      exact Prod.ext rfl (by simp)
  right_inv q := by
    refine Subtype.ext ?_
    have hn := norm_nonneg (q : E2)
    show (1 + max (compressionHeight (min 1 ‖(q : E2)‖ ^ 2) + max (‖(q : E2)‖ - 1) 0 - 3 / 4) 0) •
      (max 1 ‖(q : E2)‖)⁻¹ • (q : E2) = q
    rcases le_total ‖(q : E2)‖ 1 with h | h
    · have hs : ‖(q : E2)‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith⟩
      rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), add_zero,
        max_eq_right (sub_nonpos.2 (compressionHeight.spec hs).1.2), max_eq_left h, add_zero,
        one_smul, inv_one, one_smul]
    · rw [min_eq_left h, one_pow, compressionHeight.apply_one, max_eq_left (sub_nonneg.2 h),
        add_sub_cancel_left, max_eq_left (sub_nonneg.2 h), max_eq_right h, add_sub_cancel,
        smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hc : Continuous fun q : ball (0 : E2) (5 / 4) => min 1 ‖(q : E2)‖ ^ 2 := by fun_prop
    refine Continuous.subtype_mk ((Continuous.smul (Continuous.inv₀
      (continuous_const.max continuous_subtype_val.norm) fun q =>
      (lt_max_of_lt_left one_pos).ne') continuous_subtype_val).prodMk
      ((compressionHeight.continuousOn.comp_continuous hc fun q => ⟨sq_nonneg _, ?_⟩).add
        ((continuous_subtype_val.norm.sub continuous_const).max continuous_const))) _
    nlinarith [min_le_left 1 ‖(q : E2)‖, le_min zero_le_one (norm_nonneg (q : E2))]

/-- The disc of the model at heights of one sign is connected. -/
theorem isPreconnected_compressionModel_side {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsPreconnected {p : E2 × ℝ |
      ‖p.1‖ ^ 2 = compressionProfile p.2 ∧ 0 < s * p.2 ∧ s * p.2 < 1} := by
  have : PreconnectedSpace ↥(ball (0 : E2) (5 / 4)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
  set up := {p : E2 × ℝ | ‖p.1‖ ^ 2 = compressionProfile p.2 ∧ 0 < p.2 ∧ p.2 < 1}
  have hup : IsPreconnected up := by
    rw [isPreconnected_iff_preconnectedSpace]
    exact upperDisc.symm.surjective.denseRange.preconnectedSpace upperDisc.symm.continuous
  rcases hs with rfl | rfl
  · simpa [up] using hup
  · convert hup.image (fun p : E2 × ℝ => (p.1, -p.2)) (by fun_prop) using 1
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq, neg_one_mul, up]
    constructor
    · exact fun h => ⟨(x, -t), ⟨by rw [compressionProfile.apply_neg]; exact h.1, h.2⟩, rfl,
        neg_neg t⟩
    · rintro ⟨p, h, rfl, rfl⟩
      exact ⟨by rw [compressionProfile.apply_neg]; exact h.1, by simpa using h.2⟩

/-- The model of a compressed surface is two discs. -/
theorem hasEulerChar_compressionModel :
    HasEulerChar ↥(ball (0 : E2) 2 ×ˢ Ioo (-1 : ℝ) 1 ∩ compressionModel) 2 := by
  have : ContractibleSpace ↥(ball (0 : E2) (5 / 4)) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 (by norm_num))
  have h1 : HasEulerChar ↥(ball (0 : E2) (5 / 4)) 1 := hasEulerChar_of_contractible
  have hmem : ∀ p : E2 × ℝ, p ∈ ball (0 : E2) 2 ×ˢ Ioo (-1 : ℝ) 1 ∩ compressionModel ↔
      ‖p.1‖ ^ 2 = compressionProfile p.2 ∧ |p.2| < 1 := fun p =>
    ⟨fun h => ⟨h.2, abs_lt.2 h.1.2⟩, fun h => ⟨⟨mem_ball_zero_iff.2 (by
      nlinarith [norm_nonneg p.1, compressionProfile.le_one p.2, h.1]), abs_lt.1 h.2⟩, h.1⟩⟩
  have hne : ∀ p : E2 × ℝ, ‖p.1‖ ^ 2 = compressionProfile p.2 → p.2 ≠ 0 := fun p h h0 => by
    rw [h0, compressionProfile.apply_zero] at h
    nlinarith
  rw [show (2 : ℤ) = 1 + 1 from rfl]
  refine HasEulerChar.of_disjoint
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
    (eq_univ_of_forall fun p => (hne _ ((hmem _).1 p.2).1).lt_or_gt.symm)
    (disjoint_left.2 fun p (h : 0 < p.1.2) (h' : p.1.2 < 0) => lt_asymm h h')
    (h1.of_homeomorph (upperDisc.symm.trans ?_)) (h1.of_homeomorph (upperDisc.symm.trans ?_))
  · exact {
      toFun := fun p => ⟨⟨p.1, (hmem _).2 ⟨p.2.1, abs_lt.2 ⟨by linarith [p.2.2.1], p.2.2.2⟩⟩⟩,
        p.2.2.1⟩
      invFun := fun p => ⟨p.1.1, ((hmem _).1 p.1.2).1, p.2, (abs_lt.1 ((hmem _).1 p.1.2).2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · exact {
      toFun := fun p => ⟨⟨(p.1.1, -p.1.2), (hmem _).2 ⟨by
        rw [compressionProfile.apply_neg]; exact p.2.1, by
        rw [abs_neg]; exact abs_lt.2 ⟨by linarith [p.2.2.1], p.2.2.2⟩⟩⟩,
          show -p.1.2 < 0 from neg_lt_zero.2 p.2.2.1⟩
      invFun := fun p => ⟨(p.1.1.1, -p.1.1.2), by
        obtain ⟨h, h'⟩ := (hmem _).1 p.1.2
        exact ⟨by rw [compressionProfile.apply_neg]; exact h, neg_pos.2 p.2,
          by linarith [(abs_lt.1 h').1]⟩⟩
      left_inv := fun _ => Subtype.ext (Prod.ext rfl (neg_neg _))
      right_inv := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {S : Set M} {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- A compression raises the Euler characteristic by two. -/
theorem IsCompressionChart.hasEulerChar_compressed (he : IsCompressionChart S e) {a : ℤ}
    (ha : HasEulerChar S a) : HasEulerChar ↥(compressed S e) (a + 2) := by
  set K₁ : Set (E2 × ℝ) := closedBall 0 (3 / 2) ×ˢ Icc (-(7 / 8)) (7 / 8)
  have hK₁ : K₁ ⊆ e.source := fun p hp => he.mem_source
    ((mem_closedBall_zero_iff.1 hp.1).trans_lt (by norm_num))
    ((abs_le.2 hp.2).trans_lt (by norm_num))
  set V : Set M := (e '' K₁)ᶜ
  have hV : IsOpen V := (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono hK₁)).isClosed.isOpen_compl
  have hcov : ∀ X : Set M, X ⊆ e.target ∪ V := fun X x _ =>
    (em (x ∈ e '' K₁)).imp (fun ⟨p, hp, hx⟩ => hx ▸ e.map_source (hK₁ hp)) id
  have hback : ∀ (X : Set M) (A : Set (E2 × ℝ)), (∀ p ∈ e.source, e p ∈ X ↔ p ∈ A) →
      A ⊆ e.source → ∀ k, HasEulerChar A k → HasEulerChar ↥(X ∩ e.target) k :=
    fun X A hX hA k hk => hk.of_homeomorph {
      toFun := fun p => ⟨e p.1, (hX _ (hA p.2)).2 p.2, e.map_source (hA p.2)⟩
      invFun := fun x => ⟨e.symm x.1, (hX _ (e.map_target x.2.2)).1 (by
        rw [e.right_inv x.2.2]; exact x.2.1)⟩
      left_inv := fun p => Subtype.ext (e.left_inv (hA p.2))
      right_inv := fun x => Subtype.ext (e.right_inv x.2.2)
      continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
        fun p => hA p.2).subtype_mk _
      continuous_invFun := (e.symm.continuousOn.comp_continuous continuous_subtype_val
        fun x => x.2.2).subtype_mk _ }
  -- the band, and its two ends
  let r : Circle ≃ₜ sphere (0 : E2) 1 :=
    { toFun := fun u => ⟨Complex.orthonormalBasisOneI.repr u, mem_sphere_zero_iff_norm.2
        ((Complex.orthonormalBasisOneI.repr.norm_map _).trans (Circle.norm_coe u))⟩
      invFun := fun v => ⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.2
        ((Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans
          (mem_sphere_zero_iff_norm.1 v.2))⟩
      left_inv := fun u => Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcirc : HasEulerChar ↥(sphere (0 : E2) 1) 0 := hasEulerChar_circle.of_homeomorph r
  have hsrc : ∀ {p : E2 × ℝ}, p ∈ e.source ↔ ‖p.1‖ < 2 ∧ |p.2| < 1 := fun {p} =>
    ⟨he.norm_lt_of_mem_source, fun h => he.mem_source h.1 h.2⟩
  have hband : HasEulerChar ↥(S ∩ e.target) 0 := by
    have : ContractibleSpace ↥(Ioo (-1 : ℝ) 1) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
    refine hback S (sphere 0 1 ×ˢ Ioo (-1) 1) (fun p hp => ?_) (fun p hp => ?_) _
      ((hcirc.prod_contractible (Y := ↥(Ioo (-1 : ℝ) 1))).of_homeomorph
        (Homeomorph.Set.prod _ _).symm)
    · rw [he.mem_iff p hp, mem_prod, mem_sphere_zero_iff_norm, mem_Ioo,
        and_iff_left (abs_lt.1 (hsrc.1 hp).2)]
    · exact hsrc.2 ⟨(mem_sphere_zero_iff_norm.1 hp.1).trans_lt one_lt_two, abs_lt.2 hp.2⟩
  set J : Set ℝ := Ioo (7 / 8) 1 ∪ Ioo (-1) (-(7 / 8))
  have hJ : ∀ {p : E2 × ℝ}, p ∈ e.source → ‖p.1‖ ≤ 1 → (e p ∈ V ↔ p.2 ∈ J) := fun {p} hp hn => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hsrc.1 hp).2
    rw [show e p ∈ V ↔ p ∉ K₁ from not_congr
      ⟨fun ⟨q, hq, hqp⟩ => e.injOn (hK₁ hq) hp hqp ▸ hq, fun h => ⟨p, h, rfl⟩⟩]
    simp only [K₁, J, mem_prod, mem_closedBall_zero_iff, mem_Icc, mem_union, mem_Ioo,
      not_and_or, not_le]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact .inr ⟨h1, h⟩
      · exact .inl ⟨h, h2⟩
    · rintro (h | h)
      · exact .inr (.inr h.1)
      · exact .inr (.inl h.2)
  have : ContractibleSpace ↥(Ioo (7 / 8 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  have : ContractibleSpace ↥(Ioo (-1 : ℝ) (-(7 / 8))) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  have hends : HasEulerChar ↥(sphere (0 : E2) 1 ×ˢ J) (2 * 0) :=
    (hcirc.prod_two rfl (isOpen_Ioi (a := (0 : ℝ))) isOpen_Iio
      (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
      (fun t ht => show t < 0 by linarith [ht.2])
      (disjoint_left.2 fun t (h : 0 < t) (h' : t < 0) => lt_asymm h h')).of_homeomorph
      (Homeomorph.Set.prod _ _).symm
  have hJ1 : ∀ {t : ℝ}, t ∈ J → |t| < 1 ∧ compressionProfile t = 1 := fun {t} ht => by
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨abs_lt.2 ⟨by linarith, h'⟩, compressionProfile.eq_one (by
        rw [abs_of_pos (by linarith)]; linarith)⟩
    · exact ⟨abs_lt.2 ⟨h, by linarith⟩, compressionProfile.eq_one (by
        rw [abs_of_neg (by linarith)]; linarith)⟩
  have hendsS : ∀ X : Set M, (∀ p ∈ e.source, e p ∈ X → ‖p.1‖ ≤ 1) →
      (∀ p ∈ e.source, p.2 ∈ J → (e p ∈ X ↔ ‖p.1‖ = 1)) →
      HasEulerChar ↥(X ∩ (e.target ∩ V)) 0 := fun X h1 h2 => by
    rw [show X ∩ (e.target ∩ V) = X ∩ V ∩ e.target by
      rw [← inter_assoc, inter_right_comm]]
    refine hback (X ∩ V) _ (fun p hp => ?_) (fun p hp => hsrc.2
      ⟨(mem_sphere_zero_iff_norm.1 hp.1).trans_lt one_lt_two, (hJ1 hp.2).1⟩) _
      (mul_zero (2 : ℤ) ▸ hends)
    rw [mem_prod, mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨hX, hpV⟩ => ?_, fun ⟨hn, ht⟩ => ?_⟩
    · have ht := (hJ hp (h1 p hp hX)).1 hpV
      exact ⟨(h2 p hp ht).1 hX, ht⟩
    · exact ⟨(h2 p hp ht).2 hn, (hJ hp hn.le).2 ht⟩
  have hS₁₂ : HasEulerChar ↥(S ∩ (e.target ∩ V)) 0 :=
    hendsS S (fun p hp h => ((he.mem_iff p hp).1 h).le) fun p hp _ => he.mem_iff p hp
  have hC₁₂ : HasEulerChar ↥(compressed S e ∩ (e.target ∩ V)) 0 := by
    refine hendsS _ (fun p hp h => ?_) fun p hp ht => ?_
    · have := (IsCompressionChart.mem_compressed_iff hp).1 h
      nlinarith [norm_nonneg p.1, compressionProfile.le_one p.2]
    · rw [IsCompressionChart.mem_compressed_iff hp, (hJ1 ht).2,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  obtain ⟨u, v, hu, hv, hsum⟩ := ha.exists_split e.open_target hV (hcov S) hS₁₂
  obtain rfl := hu.unique hband
  have hC₁ : HasEulerChar ↥(compressed S e ∩ e.target) 2 := by
    refine hback _ (e.source ∩ compressionModel) (fun p hp => ?_) inter_subset_left _
      (he.source_eq ▸ hasEulerChar_compressionModel)
    rw [IsCompressionChart.mem_compressed_iff hp]
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  have hC₂ : compressed S e ∩ V = S ∩ V := by
    ext x
    refine and_congr_left fun hxV => ?_
    by_cases hxt : x ∈ e.target
    · have hp := e.map_target hxt
      rw [← e.right_inv hxt, he.mem_iff _ hp, IsCompressionChart.mem_compressed_iff hp]
      rw [← e.right_inv hxt] at hxV
      constructor
      · intro h
        have hn : ‖(e.symm x).1‖ ≤ 1 := by
          nlinarith [norm_nonneg (e.symm x).1, compressionProfile.le_one (e.symm x).2]
        rw [(hJ1 ((hJ hp hn).1 hxV)).2] at h
        nlinarith [norm_nonneg (e.symm x).1]
      · intro h
        rw [h, one_pow, (hJ1 ((hJ hp h.le).1 hxV)).2]
    · exact IsCompressionChart.mem_compressed_iff_of_notMem hxt
  have := HasEulerChar.of_split e.open_target hV (hcov _) hC₁ (hC₂.symm ▸ hv) hC₁₂
  rwa [show a + 2 = 2 + v - 0 by linarith]

end Canon
