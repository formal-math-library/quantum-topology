/-
The finger move of a window and the skew of the fibres are diffeomorphisms.
-/
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Port.Manifold.Surface.Twists.Germs
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Window

/-!
# Shear and skew

A compactly supported diffeomorphism of the coordinates of a window which keeps the depth gives a
diffeomorphism of the manifold.  So the shear of a bend is one, and so is its skew, the horizontal
motion of the points next to the levels by `skew u` times their height above the level, which
leaves the levels, their product neighbourhoods and the division of the boundary as they are.

## Main results

* `Sutured.GoodSurface.Window.exists_diffeomorph_coords`: coordinate maps extend.
* `Sutured.GoodSurface.Window.Bend.exists_diffeomorph_shear`,
  `Sutured.GoodSurface.Window.Bend.exists_diffeomorph_skewing`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- The coordinate `i` as a continuous linear form. -/
private abbrev coord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

namespace Window

variable (W : Window S)

/-- A map of coordinates which keeps the depth, is injective with injective differentials and is
the identity off a compact set, extends to a diffeomorphism of the manifold. -/
theorem exists_diffeomorph_coords {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ ∞ P)
    (h0 : ∀ y, P y 0 = y 0) (hinj : Injective P) (hd : ∀ y, Injective (fderiv ℝ P y))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hPK : ∀ y ∉ K, P y = y) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      (∀ x, Φ (W.chart x) = W.chart ((𝓡∂ 3).symm (P x.1))) ∧
        ∀ p ∉ W.chart '' (Subtype.val ⁻¹' K), Φ p = p := by
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  set g : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := (𝓡∂ 3).symm ∘ P ∘ Subtype.val with hg
  have hpos : ∀ x : EuclideanHalfSpace 3, 0 ≤ P x.1 0 := fun x => (h0 x.1).symm ▸ x.2
  have hgv : ∀ x, (g x).1 = P x.1 := fun x => Manifold.HalfSpace.val_symm (hpos x)
  have hgs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ g :=
    Manifold.HalfSpace.contMDiff_symm_comp (hP.contMDiff.comp (𝓡∂ 3).contMDiff) hpos
  have hgd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) g x) := fun x => by
    have h := Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
      ((((hP.differentiable (by simp)) x.1).hasFDerivAt.hasMFDerivAt).comp x
        ((𝓡∂ 3).hasMFDerivAt (x := x))).hasMFDerivWithinAt (hpos x) fun y _ => hpos y
    rw [show mfderiv (𝓡∂ 3) (𝓡∂ 3) g x = _ from (h.hasMFDerivAt Filter.univ_mem).mfderiv]
    exact ⟨hd x.1, (fderiv ℝ P x.1).toLinearMap.injective_iff_surjective.1 (hd x.1)⟩
  have hgb : Bijective g := by
    refine ⟨fun x y h => Subtype.ext (hinj ?_), fun x => ?_⟩
    · rw [← hgv, ← hgv, h]
    · obtain ⟨y, hy⟩ := Port.surjective_of_eq_id_outside hP hd hK hPK x.1
      have hy0 : 0 ≤ y 0 := by rw [← h0 y, hy]; exact x.2
      exact ⟨⟨y, hy0⟩, Subtype.ext ((hgv _).trans hy)⟩
  have hC : IsCompact (Subtype.val ⁻¹' K : Set (EuclideanHalfSpace 3)) :=
    (isClosed_Ici.preimage (coord 0).continuous).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  obtain ⟨Φ, -, hΦ, -, hΦC⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ)
    W.isOpenEmbedding W.contMDiff W.bijective_mfderiv (g := fun _ => g)
    (hgs.comp contMDiff_snd) (fun _ => hgb) (fun _ => hgd) hC
    (fun _ x hx => Subtype.ext ((hgv x).trans (hPK _ hx)))
  exact ⟨Φ 0, hΦ 0, hΦC 0⟩

end Window

/-- A motion of one coordinate which increases along each of its lines is injective and has
injective differentials. -/
theorem injective_shift {k : EuclideanSpace ℝ (Fin 3) → ℝ} (hk : ContDiff ℝ ∞ k) (i : Fin 3)
    (hmono : ∀ y, ∃ D, HasDerivAt (fun t : ℝ => t + k (y + t • EuclideanSpace.single i 1)) D 0 ∧
      0 < D) :
    Injective (fun y : (EuclideanSpace ℝ (Fin 3)) => y + k y • EuclideanSpace.single i 1) ∧
      ∀ y, Injective (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        y + k y • EuclideanSpace.single i 1) y) := by
  set e : (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.single i 1 with he
  have hline : ∀ (y : EuclideanSpace ℝ (Fin 3)) (t : ℝ), HasDerivAt (fun t => t + k (y + t • e))
      (1 + fderiv ℝ k (y + t • e) e) t := fun y t =>
    (hasDerivAt_id t).add ((hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const e).const_add y))
  have hpos : ∀ y : (EuclideanSpace ℝ (Fin 3)), 0 < 1 + fderiv ℝ k y e := fun y => by
    obtain ⟨D, hD, hD0⟩ := hmono y
    have h := hline y 0
    rw [zero_smul, add_zero] at h
    exact (hD.unique h) ▸ hD0
  refine ⟨fun y z h => ?_, fun y => ?_⟩
  · have hz : z = y + (k y - k z) • e := by
      rw [sub_smul, add_sub, eq_sub_iff_add_eq]
      exact h.symm
    have hm : StrictMono fun t : ℝ => t + k (y + t • e) :=
      strictMono_of_deriv_pos fun t => by rw [(hline y t).deriv]; exact hpos _
    have h0 : k y - k z = 0 := hm.injective (by
      show _ + k (y + _ • e) = 0 + k (y + (0 : ℝ) • e)
      rw [← hz, zero_smul, add_zero]
      ring)
    rw [h0, zero_smul, add_zero] at hz
    exact hz.symm
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hd : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => y + k y • e)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + (fderiv ℝ k y).smulRight e) y :=
      (hasFDerivAt_id y).add ((hk.differentiable (by simp) y).hasFDerivAt.smul_const _)
    rw [hd.fderiv] at hw
    have hw' : w = -fderiv ℝ k y w • e := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact hw
    have h := congrArg (fderiv ℝ k y) hw'
    rw [map_smul, smul_eq_mul] at h
    have : fderiv ℝ k y w = 0 := (mul_eq_zero.1
      (by linear_combination h : fderiv ℝ k y w * (1 + fderiv ℝ k y e) = 0)).resolve_right
        (hpos y).ne'
    rw [hw', this, neg_zero, zero_smul]

/-- The points of coordinates at most `a`. -/
theorem isCompact_coords_le (a : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin 3) | ∀ i, |y i| ≤ a} := by
  have h : IsCompact ((EuclideanSpace.equiv (Fin 3) ℝ).symm ''
      univ.pi fun _ : Fin 3 => Icc (-a) a) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  convert h using 1
  ext y
  constructor
  · exact fun hy => ⟨EuclideanSpace.equiv (Fin 3) ℝ y, fun i _ => abs_le.1 (hy i), by simp⟩
  · rintro ⟨z, hz, rfl⟩ i
    exact abs_le.2 (by simpa using hz i trivial)

/-- A coordinate motion by a function of compact support gives a diffeomorphism of the manifold. -/
theorem Window.exists_diffeomorph_shift (W : Window S) {k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hk : ContDiff ℝ ∞ k)
    {i : Fin 3} (hi : i ≠ 0)
    (hmono : ∀ y, ∃ D, HasDerivAt (fun t : ℝ => t + k (y + t • EuclideanSpace.single i 1)) D 0 ∧
      0 < D)
    {a : ℝ} (hsupp : ∀ y, ∀ j, a < |y j| → k y = 0) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      (∀ x, Φ (W.chart x) = W.chart ((𝓡∂ 3).symm (x.1 + k x.1 • EuclideanSpace.single i 1))) ∧
        ∀ p ∉ range W.chart, Φ p = p := by
  obtain ⟨hinj, hd⟩ := injective_shift hk i hmono
  obtain ⟨Φ, hΦ, hΦ'⟩ := W.exists_diffeomorph_coords (contDiff_id.add (hk.smul contDiff_const))
    (fun y => by simp [hi.symm]) hinj hd (isCompact_coords_le a) fun y hy => by
      simp only [mem_ofPred_eq, not_forall, not_le] at hy
      obtain ⟨j, hj⟩ := hy
      simp [hsupp y j hj]
  exact ⟨Φ, hΦ, fun p hp => hΦ' p fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩⟩

namespace Window.Bend

variable {W : Window S} (B : W.Bend)

/-- The shear is a diffeomorphism, the identity off the range of the window. -/
theorem exists_diffeomorph_shear : ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M, ⇑Φ = B.shear := by
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    cutoff (3 * y 0) * B.height (y 1) * cutoff (y 2 / reach) with hk
  have hks : ContDiff ℝ ∞ k :=
    ((contDiff_cutoff.comp (contDiff_const.mul (coord 0).contDiff)).mul
      (B.contDiff_height.comp (coord 1).contDiff)).mul
        (contDiff_cutoff.comp ((coord 2).contDiff.div_const _))
  have hR : 0 < reach := lt_of_lt_of_le (by norm_num) ten_le_reach
  obtain ⟨Φ, hΦ, hΦ'⟩ := W.exists_diffeomorph_shift hks (i := 2) (by decide) (fun y => by
    obtain ⟨D, hD, hDpos⟩ := B.exists_hasDerivAt_newHeight (y 0) (y 1) (y 2)
    rw [← add_zero (y 2)] at hD
    refine ⟨D, ?_, hDpos⟩
    refine ((hD.comp_const_add (y 2) (0 : ℝ)).sub_const (y 2)).congr_of_eventuallyEq ?_
    filter_upwards with t
    simp [hk, newHeight]
    ring) (a := max 1 (2 * reach)) fun y j hj => by
      fin_cases j
      · refine mul_eq_zero_of_left (mul_eq_zero_of_left (cutoff_eq_zero ?_) _) _
        have : (1 : ℝ) < |y 0| := lt_of_le_of_lt (le_max_left _ _) hj
        rw [abs_mul, abs_of_pos (three_pos (α := ℝ))]
        linarith
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _
          (B.height_eq_zero _ ((le_max_left _ _).trans hj.le))) _
      · refine mul_eq_zero_of_right _ (cutoff_eq_zero ?_)
        rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
        exact (le_max_right _ _).trans hj.le
  refine ⟨Φ, funext fun p => ?_⟩
  by_cases hp : p ∈ range W.chart
  · obtain ⟨x, rfl⟩ := hp
    rw [hΦ, B.shear_chart, shearMap]
    congr 1
    refine Subtype.ext ?_
    rw [Manifold.HalfSpace.val_symm (by simpa using x.2), val_point]
    ext i
    fin_cases i <;> simp [hk, newHeight, max_eq_left x.2]
  · rw [B.shear_of_notMem hp, hΦ' p hp]

/-- The height of a point next to a level above that level, cut off. -/
def offset (W : Window S) (v : ℝ) : ℝ :=
  ∑ c ∈ W.levels, (v - c) * cutoff ((v - c) / W.width)

/-- The skew in the coordinates of the window. -/
def skewMap (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  point (x.1 0) (x.1 1 - cutoff (3 * x.1 0) * B.skew (x.1 1) * offset W (x.1 2)) (x.1 2)

/-- The skew of the fibres: horizontal in the window, the identity elsewhere. -/
def skewing : M → M :=
  extend W.chart (W.chart ∘ B.skewMap) id

theorem skewing_chart (x : EuclideanHalfSpace 3) :
    B.skewing (W.chart x) = W.chart (B.skewMap x) :=
  W.isOpenEmbedding.injective.extend_apply _ _ x

theorem skewing_of_notMem {p : M} (h : p ∉ range W.chart) : B.skewing p = p :=
  extend_apply' _ _ _ h

theorem eq_of_abs_sub_le {c c' v : ℝ} (hc : c ∈ W.levels) (hc' : c' ∈ W.levels)
    (h : |v - c| ≤ 2 * W.width) (h' : |v - c'| ≤ 2 * W.width) : c = c' := by
  by_contra hne
  have hsep := W.separated hc hc' hne
  have := W.width_pos
  have h1 := abs_sub_le c v c'
  rw [abs_sub_comm c v] at h1
  nlinarith [W.one_lt_margin]

theorem offset_eq {v c : ℝ} (hc : c ∈ W.levels) (h : |v - c| ≤ 2 * W.width) :
    offset W v = (v - c) * cutoff ((v - c) / W.width) := by
  refine Finset.sum_eq_single c (fun c' hc' hne => mul_eq_zero_of_right _ (cutoff_eq_zero ?_))
    fun h' => absurd hc h'
  rw [abs_div, abs_of_pos W.width_pos, le_div_iff₀ W.width_pos]
  exact (not_le.1 fun h' => hne (eq_of_abs_sub_le hc' hc h' h)).le

theorem offset_eq_sub {v c : ℝ} (hc : c ∈ W.levels) (h : |v - c| ≤ W.width) :
    offset W v = v - c := by
  rw [offset_eq hc (h.trans (by linarith [W.width_pos])), cutoff_eq_one, mul_one]
  rw [abs_div, abs_of_pos W.width_pos, div_le_one W.width_pos]
  exact h

theorem abs_offset_le (v : ℝ) : |offset W v| ≤ 2 * W.width := by
  by_cases h : ∃ c ∈ W.levels, |v - c| ≤ 2 * W.width
  · obtain ⟨c, hc, h⟩ := h
    rw [offset_eq hc h, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one _)).trans h
  · simp only [not_exists, not_and, not_le] at h
    rw [offset, Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ (cutoff_eq_zero ?_), abs_zero]
    · linarith [W.width_pos]
    · rw [abs_div, abs_of_pos W.width_pos, le_div_iff₀ W.width_pos]
      exact (h c hc).le

/-- The skew is a diffeomorphism. -/
theorem exists_diffeomorph_skewing : ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M, ⇑Φ = B.skewing := by
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    -(cutoff (3 * y 0) * B.skew (y 1) * offset W (y 2)) with hk
  have hks : ContDiff ℝ ∞ k :=
    (((contDiff_cutoff.comp (contDiff_const.mul (coord 0).contDiff)).mul
      (B.contDiff_skew.comp (coord 1).contDiff)).mul
        (ContDiff.sum fun c _ => ((coord 2).contDiff.sub contDiff_const).mul
          (contDiff_cutoff.comp (((coord 2).contDiff.sub contDiff_const).div_const _)))).neg
  obtain ⟨Φ, hΦ, hΦ'⟩ := W.exists_diffeomorph_shift hks (i := 1) (by decide) (fun y => by
    refine ⟨1 - cutoff (3 * y 0) * deriv B.skew (y 1) * offset W (y 2), ?_, ?_⟩
    · have hs : HasDerivAt (fun t => B.skew (y 1 + t)) (deriv B.skew (y 1)) 0 := by
        have h := (B.contDiff_skew.differentiable (by simp) (y 1 + 0)).hasDerivAt.comp_const_add
          (y 1) (0 : ℝ)
        simpa using h
      refine ((hasDerivAt_id (0 : ℝ)).sub
        ((hs.const_mul (cutoff (3 * y 0))).mul_const (offset W (y 2)))).congr_of_eventuallyEq ?_
      filter_upwards with t
      simp [hk, sub_eq_add_neg]
    · have h := B.skew_small (y 1)
      have h' : |cutoff (3 * y 0) * deriv B.skew (y 1) * offset W (y 2)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
        calc cutoff (3 * y 0) * |deriv B.skew (y 1)| * |offset W (y 2)|
            ≤ 1 * |deriv B.skew (y 1)| * (2 * W.width) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (cutoff_le_one _) (abs_nonneg _))
                (abs_offset_le _) (abs_nonneg _) (by positivity)
          _ < 1 := by linarith
      linarith [(abs_lt.1 h').2]) (a := max 1 (|W.width| * 2 + 3)) fun y j hj => by
      fin_cases j
      · refine neg_eq_zero.2 (mul_eq_zero_of_left (mul_eq_zero_of_left (cutoff_eq_zero ?_) _) _)
        have : (1 : ℝ) < |y 0| := lt_of_le_of_lt (le_max_left _ _) hj
        rw [abs_mul, abs_of_pos (three_pos (α := ℝ))]
        linarith
      · exact neg_eq_zero.2 (mul_eq_zero_of_left (mul_eq_zero_of_right _
          (B.skew_eq_zero _ ((le_max_left _ _).trans hj.le))) _)
      · refine neg_eq_zero.2 (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c hc =>
          mul_eq_zero_of_right _ (cutoff_eq_zero ?_)))
        rw [abs_div, abs_of_pos W.width_pos, le_div_iff₀ W.width_pos]
        have h3 := W.abs_level_le c hc
        have h1 : |W.width| * 2 + 3 < |y 2| := lt_of_le_of_lt (le_max_right _ _) hj
        rw [abs_of_pos W.width_pos] at h1
        linarith [abs_sub_abs_le_abs_sub (y 2) c]
  refine ⟨Φ, funext fun p => ?_⟩
  by_cases hp : p ∈ range W.chart
  · obtain ⟨x, rfl⟩ := hp
    rw [hΦ, B.skewing_chart, skewMap]
    congr 1
    refine Subtype.ext ?_
    rw [Manifold.HalfSpace.val_symm (by simpa using x.2), val_point]
    ext i
    fin_cases i <;> simp [hk, max_eq_left x.2, sub_eq_add_neg]
  · rw [B.skewing_of_notMem hp, hΦ' p hp]

end Window.Bend

/-- The surface moved by a map, when the moved product neighbourhood is one of a decomposing
surface. -/
abbrev moved (S : DecomposingSurface γ) (f : M → M) (h : IsDecomposingTube γ (f ∘ S.tube)) :
    DecomposingSurface γ :=
  { Surface := S.Surface, tube := f ∘ S.tube, isDecomposingTube := h }

variable (S) in
theorem carrier_moved {f : M → M} (h : IsDecomposingTube γ (f ∘ S.tube)) :
    (moved S f h).carrier = f '' S.carrier :=
  image_comp f S.tube {p | p.2 = 0}

variable (S) in
theorem side_moved {f : M → M} (h : IsDecomposingTube γ (f ∘ S.tube)) (σ : ℤˣ) :
    (moved S f h).side σ = f '' S.side σ :=
  image_comp f S.tube {p | p.2 = -((σ : ℤ) : ℝ)}

variable (S) in
theorem cut_moved {f : M → M} (hf : Bijective f) (h : IsDecomposingTube γ (f ∘ S.tube)) :
    (moved S f h).cut = f '' S.cut := by
  rw [DecomposingSurface.cut, DecomposingSurface.cut, image_compl_eq hf]
  exact congrArg compl (image_comp f S.tube {p | p.2 ∈ Ioo (-1 : ℝ) 1})

end Sutured.GoodSurface
