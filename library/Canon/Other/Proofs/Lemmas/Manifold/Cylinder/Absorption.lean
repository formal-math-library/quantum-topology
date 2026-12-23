import Canon.Other.Proofs.Lemmas.Manifold.Cylinder

/-!
# Absorbing a cylinder into a collar

Let `c` be a collar in `W` and let `Z` be a manifold obtained from `W` by gluing `Y × [0, 1]` on
along `c` and the bottom collar of the cylinder: `j : W → Z` and `k : Y × [0, 1] → Z` are local
diffeomorphisms off the seam, `σ : Y × ℝ → Z` is the seam chart, negative numbers lying on the
side of `W`. Then `absorbMap` is a diffeomorphism `W → Z` which is `j` outside the part
`c (Y × [0, 5])` and sends the collar `c` near `Y × 0` to the top collar of the cylinder.

A cylinder glued on at its top is covered by taking `σ (y, -r)` and `k (y, 1 - t)`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

/-! ### Open embeddings and neighbourhoods of compact sets -/

section Basic

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- A bijective local diffeomorphism, as a diffeomorphism with the given underlying map. -/
def diffeomorphOfBijectiveLocal (f : M → N) (hf : IsLocalDiffeomorph I J n f)
    (hb : Bijective f) : M ≃ₘ^n⟮I, J⟯ N where
  toEquiv := Equiv.ofBijective f hb
  contMDiff_toFun := hf.contMDiff
  contMDiff_invFun := by
    refine hb.2.forall.2 fun x => ?_
    refine (hf x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hf x).localInverse.open_source.mem_nhds (hf x).localInverse_mem_source]
      with z hz
    apply hb.1
    rw [(hf x).localInverse_right_inv hz]
    exact Equiv.ofBijective_apply_symm_apply f hb z

@[simp]
theorem coe_diffeomorphOfBijectiveLocal (f : M → N) (hf : IsLocalDiffeomorph I J n f)
    (hb : Bijective f) : ⇑(diffeomorphOfBijectiveLocal f hf hb) = f := rfl

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- An open set containing the zero section of a collar of a compact manifold contains a uniform
collar. -/
theorem exists_collar_subset [CompactSpace M] {c : M × EuclideanHalfSpace 1 → N}
    (hc : Continuous c) {U : Set N} (hU : IsOpen U) (h₀ : ∀ x, c (x, 0) ∈ U) :
    ∃ ε > 0, ∀ x s, halfLineCoord s < ε → c (x, s) ∈ U := by
  have hsub : (univ : Set M) ×ˢ ({0} : Set (EuclideanHalfSpace 1)) ⊆ c ⁻¹' U := by
    rintro ⟨x, s⟩ ⟨-, rfl⟩
    exact h₀ x
  obtain ⟨u, v, -, hv, hu, h₀v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hU.preimage hc) hsub
  have hv' : halfLineMk ⁻¹' v ∈ 𝓝 (0 : ℝ) := by
    refine (hv.preimage continuous_halfLineMk).mem_nhds ?_
    rw [mem_preimage, halfLineMk_of_nonpos le_rfl]
    exact h₀v rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hv'
  refine ⟨ε, hε, fun x s hs => huv (mk_mem_prod (hu (mem_univ x)) ?_)⟩
  have hmem : halfLineCoord s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg s)]
    exact hs
  simpa using hball hmem

end Basic

/-! ### The coordinate change near the absorbed cylinder -/

/-- The seam coordinate of the point at distance `s` in the enlarged collar, for `1 / 2 < s`. -/
def absorbCoord (s : ℝ) : ℝ := collarProfileInv (-stretchDiffeomorph.symm s)

theorem neg_stretch_symm_lt_half {s : ℝ} (hs : 1 / 2 < s) :
    -stretchDiffeomorph.symm s < 1 / 2 := by
  by_contra hcon
  have h := strictMono_stretch.monotone
    (show stretchDiffeomorph.symm s ≤ -(1 / 2) by linarith [not_lt.1 hcon])
  rw [← coe_stretchDiffeomorph, stretchDiffeomorph.apply_symm_apply, coe_stretchDiffeomorph,
    stretch_of_le (by norm_num)] at h
  linarith

theorem absorbCoord_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    absorbCoord s = -stretchDiffeomorph.symm s := by
  have h₀ : 0 ≤ stretchDiffeomorph.symm s := by
    by_contra hcon
    have h := strictMono_stretch (not_le.1 hcon)
    rw [← coe_stretchDiffeomorph, stretchDiffeomorph.apply_symm_apply, coe_stretchDiffeomorph,
      stretch_of_le zero_le_one] at h
    linarith
  conv_lhs => rw [absorbCoord, ← collarProfile_of_le
    (show -stretchDiffeomorph.symm s ≤ 1 / 16 by linarith), collarProfileInv_profile]

theorem stretch_symm_pos {s : ℝ} (hs : 1 < s) : 0 < stretchDiffeomorph.symm s := by
  by_contra hcon
  have h := strictMono_stretch.monotone (not_lt.1 hcon)
  rw [← coe_stretchDiffeomorph, stretchDiffeomorph.apply_symm_apply, coe_stretchDiffeomorph,
    stretch_of_le zero_le_one] at h
  linarith

theorem absorbCoord_one : absorbCoord 1 = 0 := by
  rw [absorbCoord_of_one_le le_rfl, stretchDiffeomorph_symm_of_le one_le_two]
  simp

theorem collarProfile_absorbCoord {s : ℝ} (hs : 1 / 2 < s) (hs' : s ≤ 2) :
    collarProfile (absorbCoord s) = 1 - s := by
  rw [absorbCoord, collarProfile_profileInv (neg_stretch_symm_lt_half hs),
    stretchDiffeomorph_symm_of_le hs']
  ring

theorem absorbCoord_pos {s : ℝ} (hs : 1 / 2 < s) (hs' : s < 1) : 0 < absorbCoord s := by
  rw [← strictMono_collarProfile.lt_iff_lt, collarProfile_absorbCoord hs (by linarith),
    collarProfile_zero]
  linarith

/-- The inverse of `absorbCoord`. -/
def absorbCoordInv (r : ℝ) : ℝ := stretch (-collarProfile r)

theorem half_lt_absorbCoordInv (r : ℝ) : 1 / 2 < absorbCoordInv r :=
  calc (1 : ℝ) / 2 = stretch (-(1 / 2)) := by rw [stretch_of_le (by norm_num)]; norm_num
    _ < absorbCoordInv r := strictMono_stretch (neg_lt_neg (collarProfile_lt_half r))

@[simp]
theorem absorbCoord_inv (r : ℝ) : absorbCoord (absorbCoordInv r) = r := by
  rw [absorbCoord, absorbCoordInv, ← coe_stretchDiffeomorph,
    stretchDiffeomorph.symm_apply_apply, neg_neg, collarProfileInv_profile]

theorem absorbCoordInv_coord {s : ℝ} (hs : 1 / 2 < s) : absorbCoordInv (absorbCoord s) = s := by
  rw [absorbCoordInv, absorbCoord, collarProfile_profileInv (neg_stretch_symm_lt_half hs),
    neg_neg, ← coe_stretchDiffeomorph, stretchDiffeomorph.apply_symm_apply]

theorem contDiffOn_absorbCoord : ContDiffOn ℝ ∞ absorbCoord (Ioi (1 / 2)) :=
  contDiffOn_collarProfileInv.comp
    (stretchDiffeomorph.symm.contMDiff.contDiff.neg.contDiffOn)
    fun _ hs => neg_stretch_symm_lt_half hs

theorem contDiff_absorbCoordInv : ContDiff ℝ ∞ absorbCoordInv :=
  contDiff_stretch.comp contDiff_collarProfile.neg

/-- `s ↦ absorbCoord s` on the part `1 / 2 < s` of the half line, as a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_absorbCoord {z : EuclideanHalfSpace 1}
    (hz : 1 / 2 < halfLineCoord z) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (absorbCoord ∘ halfLineCoord) z :=
  ⟨{ toFun := absorbCoord ∘ halfLineCoord
     invFun := halfLineMk ∘ absorbCoordInv
     source := {w | 1 / 2 < halfLineCoord w}
     target := univ
     map_source' := fun _ _ => mem_univ _
     map_target' := fun r _ => by
       rw [mem_ofPred_eq, Function.comp_apply, halfLineCoord_mk,
         max_eq_left (by linarith [half_lt_absorbCoordInv r])]
       exact half_lt_absorbCoordInv r
     left_inv' := fun w hw => by simp [absorbCoordInv_coord hw]
     right_inv' := fun r _ => by
       simp [max_eq_left (show (0 : ℝ) ≤ absorbCoordInv r by linarith [half_lt_absorbCoordInv r])]
     open_source := isOpen_lt continuous_const continuous_halfLineCoord
     open_target := isOpen_univ
     contMDiffOn_toFun := contDiffOn_absorbCoord.contMDiffOn.comp
       contMDiff_halfLineCoord.contMDiffOn fun _ hw => hw
     contMDiffOn_invFun := contMDiffOn_halfLineMk.comp
       contDiff_absorbCoordInv.contMDiff.contMDiffOn fun r _ => by
         simp only [mem_preimage, mem_Ici]; linarith [half_lt_absorbCoordInv r] },
    hz, fun _ _ => rfl⟩

/-- The point of the interval with the coordinate of a point of the half line, capped at `1`. -/
def intervalMk (z : EuclideanHalfSpace 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (halfLineCoord z)

theorem coe_intervalMk {z : EuclideanHalfSpace 1} (hz : halfLineCoord z ≤ 1) :
    (intervalMk z : ℝ) = halfLineCoord z :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨halfLineCoord_nonneg z, hz⟩)

theorem isLocalDiffeomorphAt_intervalMk {z : EuclideanHalfSpace 1} (hz : halfLineCoord z < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ intervalMk z :=
  ⟨{ toFun := intervalMk
     invFun := fun t => halfLineMk t
     source := {w | halfLineCoord w < 1}
     target := {t | (t : ℝ) < 1}
     map_source' := fun w hw => by
       rw [mem_ofPred_eq, coe_intervalMk (le_of_lt hw)]
       exact hw
     map_target' := fun t ht => by simpa [max_eq_left t.2.1] using ht
     left_inv' := fun w hw => by simp [coe_intervalMk (le_of_lt hw)]
     right_inv' := fun t _ => by simp [intervalMk, max_eq_left t.2.1]
     open_source := isOpen_lt continuous_halfLineCoord continuous_const
     open_target := isOpen_lt continuous_subtype_val continuous_const
     contMDiffOn_toFun := contMDiffOn_projIcc.comp contMDiff_halfLineCoord.contMDiffOn
       fun w hw => ⟨halfLineCoord_nonneg w, le_of_lt hw⟩
     contMDiffOn_invFun := contMDiffOn_halfLineMk.comp contMDiff_subtypeVal_Icc.contMDiffOn
       fun t _ => t.2.1 },
    hz, fun _ _ => rfl⟩

/-! ### Absorption -/

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {Y W Z : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace W] [ChartedSpace H' W] [TopologicalSpace Z] [ChartedSpace H' Z]

/-- The data and properties of a cylinder glued onto a collar `c`: `j` and `k` are local
diffeomorphisms off the seam, `σ` is the seam chart, and `Z` is the disjoint union of the images
of `W` off the seam, of the seam, and of the cylinder off the seam. -/
structure IsCylinderGluing (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (c : Y × EuclideanHalfSpace 1 → W) (j : W → Z) (σ : Y × ℝ → Z)
    (k : Y × Icc (0 : ℝ) 1 → Z) : Prop where
  collar_injective : Injective c
  isLocalDiffeomorph_collar : IsLocalDiffeomorph (I.prod (𝓡∂ 1)) J ∞ c
  isLocalDiffeomorphAt_left : ∀ x, (∀ y, c (y, 0) ≠ x) → IsLocalDiffeomorphAt J J ∞ j x
  isLocalDiffeomorphAt_cylinder :
    ∀ p, 0 < (p.2 : ℝ) → IsLocalDiffeomorphAt (I.prod (𝓡∂ 1)) J ∞ k p
  isLocalDiffeomorph_seam : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) J ∞ σ
  seam_neg : ∀ y r, 0 < r → σ (y, -r) = j (c (y, halfLineMk r))
  seam_pos : ∀ y r, 0 < r → σ (y, r) = k (y, intervalCollar (halfLineMk r))
  cover : ∀ z, (∃ x, (∀ y, c (y, 0) ≠ x) ∧ j x = z) ∨ (∃ y, σ (y, 0) = z) ∨
    ∃ p, 0 < (p.2 : ℝ) ∧ k p = z
  left_injOn : InjOn j {x | ∀ y, c (y, 0) ≠ x}
  cylinder_injOn : InjOn k {p | 0 < (p.2 : ℝ)}
  seam_injective : Injective fun y => σ (y, 0)
  left_ne_seam : ∀ x y, (∀ y', c (y', 0) ≠ x) → j x ≠ σ (y, 0)
  left_ne_cylinder : ∀ x p, (∀ y', c (y', 0) ≠ x) → 0 < (p.2 : ℝ) → j x ≠ k p
  seam_ne_cylinder : ∀ y p, 0 < (p.2 : ℝ) → σ (y, 0) ≠ k p

/-- The map on the collar: the cylinder turned over for `s ≤ 1 / 2`, the stretched seam chart
for larger `s`. -/
def absorbCollar (σ : Y × ℝ → Z) (k : Y × Icc (0 : ℝ) 1 → Z) (p : Y × EuclideanHalfSpace 1) : Z :=
  if 1 / 2 < halfLineCoord p.2 then σ (p.1, absorbCoord (halfLineCoord p.2))
  else k (p.1, intervalFlip (intervalMk p.2))

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem absorbCollar_of_eq_one {σ : Y × ℝ → Z} {k : Y × Icc (0 : ℝ) 1 → Z}
    {p : Y × EuclideanHalfSpace 1} (hp : halfLineCoord p.2 = 1) :
    absorbCollar σ k p = σ (p.1, 0) := by
  rw [absorbCollar, if_pos (by rw [hp]; norm_num), hp, absorbCoord_one]

/-- The map `W → Z` absorbing the cylinder: `absorbCollar` on the collar and `j` elsewhere. -/
def absorbMap (c : Y × EuclideanHalfSpace 1 → W) (j : W → Z) (σ : Y × ℝ → Z)
    (k : Y × Icc (0 : ℝ) 1 → Z) : W → Z :=
  Function.extend c (absorbCollar σ k) j

namespace IsCylinderGluing

variable {c : Y × EuclideanHalfSpace 1 → W} {j : W → Z} {σ : Y × ℝ → Z}
  {k : Y × Icc (0 : ℝ) 1 → Z} (h : IsCylinderGluing I J c j σ k)
include h

theorem collar_ne_zero {y : Y} {s : EuclideanHalfSpace 1} (hs : 0 < halfLineCoord s) (y' : Y) :
    c (y', 0) ≠ c (y, s) := fun he => by
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (h.collar_injective he)
  simp at hs

theorem absorbCollar_of_lt_one {p : Y × EuclideanHalfSpace 1} (hp : halfLineCoord p.2 < 1) :
    absorbCollar σ k p = k (p.1, intervalFlip (intervalMk p.2)) := by
  rw [absorbCollar]
  split_ifs with hp'
  · rw [h.seam_pos _ _ (absorbCoord_pos hp' hp)]
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [coe_intervalMk hp.le, max_eq_left (absorbCoord_pos hp' hp).le,
      collarProfile_absorbCoord hp' (by linarith)]
  · rfl

theorem absorbCollar_of_one_lt {p : Y × EuclideanHalfSpace 1} (hp : 1 < halfLineCoord p.2) :
    absorbCollar σ k p =
      j (c (p.1, halfLineMk (stretchDiffeomorph.symm (halfLineCoord p.2)))) := by
  rw [absorbCollar, if_pos (by linarith), absorbCoord_of_one_le hp.le,
    h.seam_neg _ _ (stretch_symm_pos hp)]

theorem absorbMap_collar (p : Y × EuclideanHalfSpace 1) :
    absorbMap c j σ k (c p) = absorbCollar σ k p :=
  h.collar_injective.extend_apply _ _ _

theorem absorbMap_eq_left {x : W} (hx : x ∉ c '' {p | halfLineCoord p.2 ≤ 5}) :
    absorbMap c j σ k x = j x := by
  by_cases hr : ∃ p, c p = x
  · obtain ⟨p, rfl⟩ := hr
    have hp : 5 < halfLineCoord p.2 := not_le.1 fun hle => hx ⟨p, hle, rfl⟩
    rw [h.absorbMap_collar, h.absorbCollar_of_one_lt (by linarith),
      stretchDiffeomorph_symm_of_ge hp.le, halfLineMk_coord]
  · exact Function.extend_apply' _ _ _ hr

/-- Near the glued end, the absorbing map carries `c` to the top collar of the cylinder. -/
theorem absorbMap_collar_eq_top {y : Y} {s : EuclideanHalfSpace 1}
    (hs : halfLineCoord s ≤ 1 / 16) :
    absorbMap c j σ k (c (y, s)) = k (cylinderCollarTop Y (y, s)) := by
  rw [h.absorbMap_collar,
    h.absorbCollar_of_lt_one (p := (y, s)) (show halfLineCoord s < 1 by linarith),
    cylinderCollarTop_apply]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [coe_intervalMk (z := s) (by linarith), collarProfile_of_le hs]

theorem absorbCollar_injective : Injective (absorbCollar σ k) := by
  have hpos : ∀ s : EuclideanHalfSpace 1, halfLineCoord s < 1 →
      0 < (intervalFlip (intervalMk s) : ℝ) := fun s hs => by
    rw [coe_intervalFlip_apply, coe_intervalMk hs.le]
    linarith
  have hleft : ∀ (y : Y) (s : EuclideanHalfSpace 1), 1 < halfLineCoord s →
      ∀ y', c (y', 0) ≠ c (y, halfLineMk (stretchDiffeomorph.symm (halfLineCoord s))) :=
    fun y s hs => h.collar_ne_zero <| by
      rw [halfLineCoord_mk, max_eq_left (stretch_symm_pos hs).le]
      exact stretch_symm_pos hs
  rintro ⟨y, s⟩ ⟨y', s'⟩ he
  rcases lt_trichotomy (halfLineCoord s) 1 with hs | hs | hs <;>
    rcases lt_trichotomy (halfLineCoord s') 1 with hs' | hs' | hs' <;>
    first
      | rw [h.absorbCollar_of_lt_one (p := (y, s)) hs] at he
      | rw [absorbCollar_of_eq_one (p := (y, s)) hs] at he
      | rw [h.absorbCollar_of_one_lt (p := (y, s)) hs] at he
  all_goals first
    | rw [h.absorbCollar_of_lt_one (p := (y', s')) hs'] at he
    | rw [absorbCollar_of_eq_one (p := (y', s')) hs'] at he
    | rw [h.absorbCollar_of_one_lt (p := (y', s')) hs'] at he
  · obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (h.cylinder_injOn (hpos s hs) (hpos s' hs') he)
    have hval := congrArg Subtype.val (intervalFlip.injective h')
    rw [coe_intervalMk hs.le, coe_intervalMk hs'.le] at hval
    exact Prod.ext rfl (halfLineCoord_injective hval)
  · exact absurd he.symm (h.seam_ne_cylinder _ _ (hpos s hs))
  · exact absurd he.symm (h.left_ne_cylinder _ _ (hleft y' s' hs') (hpos s hs))
  · exact absurd he (h.seam_ne_cylinder _ _ (hpos s' hs'))
  · exact Prod.ext (h.seam_injective he) (halfLineCoord_injective (hs.trans hs'.symm))
  · exact absurd he.symm (h.left_ne_seam _ _ (hleft y' s' hs'))
  · exact absurd he (h.left_ne_cylinder _ _ (hleft y s hs) (hpos s' hs'))
  · exact absurd he (h.left_ne_seam _ _ (hleft y s hs))
  · obtain ⟨rfl, h'⟩ :=
      Prod.ext_iff.1 (h.collar_injective (h.left_injOn (hleft y s hs) (hleft y' s' hs') he))
    have hval := congrArg halfLineCoord h'
    simp only [halfLineCoord_mk, max_eq_left (stretch_symm_pos hs).le,
      max_eq_left (stretch_symm_pos hs').le] at hval
    exact Prod.ext rfl (halfLineCoord_injective (stretchDiffeomorph.symm.injective hval))

theorem isLocalDiffeomorph_absorbCollar :
    IsLocalDiffeomorph (I.prod (𝓡∂ 1)) J ∞ (absorbCollar σ k) := by
  rintro ⟨y, s⟩
  have hid : IsLocalDiffeomorph I I ∞ (id : Y → Y) := (Diffeomorph.refl I Y ∞).isLocalDiffeomorph
  rcases lt_or_ge (halfLineCoord s) 1 with hs | hs
  · have hpos : 0 < (intervalFlip (intervalMk s) : ℝ) := by
      rw [coe_intervalFlip_apply, coe_intervalMk hs.le]; linarith
    have hf : IsLocalDiffeomorphAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞
        (Prod.map id (intervalFlip ∘ intervalMk)) (y, s) :=
      (hid y).prodMap (IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Icc (0 : ℝ) 1)
        (isLocalDiffeomorphAt_intervalMk hs) (intervalFlip.isLocalDiffeomorph _))
    refine (IsLocalDiffeomorphAt.comp J Z hf
      (h.isLocalDiffeomorphAt_cylinder _ hpos)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_snd)
      continuous_const).mem_nhds (show halfLineCoord (y, s).2 < 1 from hs)] with q hq
    exact h.absorbCollar_of_lt_one hq
  · have hf : IsLocalDiffeomorphAt (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) ∞
        (Prod.map id (absorbCoord ∘ halfLineCoord)) (y, s) :=
      (hid y).prodMap (isLocalDiffeomorphAt_absorbCoord (by linarith))
    refine (IsLocalDiffeomorphAt.comp J Z hf
      (h.isLocalDiffeomorph_seam _)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_snd)
      ).mem_nhds (show 1 / 2 < halfLineCoord (y, s).2 by linarith)] with q hq
    simp only [absorbCollar, Function.comp_apply] at hq ⊢
    rw [if_pos hq]
    rfl

theorem absorbMap_injective : Injective (absorbMap c j σ k) := by
  have key : ∀ p x, (¬∃ q, c q = x) → absorbCollar σ k p ≠ j x := by
    intro p x hx he
    have hx' : ∀ y, c (y, 0) ≠ x := fun y hy => hx ⟨_, hy⟩
    rcases lt_trichotomy (halfLineCoord p.2) 1 with hp | hp | hp
    · rw [h.absorbCollar_of_lt_one hp] at he
      refine h.left_ne_cylinder _ _ hx' ?_ he.symm
      simp only [coe_intervalFlip_apply, coe_intervalMk hp.le]
      linarith
    · exact h.left_ne_seam _ _ hx' (absorbCollar_of_eq_one hp ▸ he).symm
    · rw [h.absorbCollar_of_one_lt hp] at he
      refine hx ⟨_, h.left_injOn (h.collar_ne_zero ?_) hx' he⟩
      rw [halfLineCoord_mk, max_eq_left (stretch_symm_pos hp).le]
      exact stretch_symm_pos hp
  intro x x' he
  by_cases hx : ∃ p, c p = x <;> by_cases hx' : ∃ p, c p = x'
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨p', rfl⟩ := hx'
    rw [h.absorbMap_collar, h.absorbMap_collar] at he
    rw [h.absorbCollar_injective he]
  · obtain ⟨p, rfl⟩ := hx
    rw [h.absorbMap_collar, absorbMap, Function.extend_apply' _ _ _ hx'] at he
    exact absurd he (key p x' hx')
  · obtain ⟨p', rfl⟩ := hx'
    rw [h.absorbMap_collar, absorbMap, Function.extend_apply' _ _ _ hx] at he
    exact absurd he.symm (key p' x hx)
  · rw [absorbMap, Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx'] at he
    exact h.left_injOn (fun y hy => hx ⟨_, hy⟩) (fun y hy => hx' ⟨_, hy⟩) he

theorem absorbMap_surjective : Surjective (absorbMap c j σ k) := by
  have hσ : ∀ y r, ∃ x, absorbMap c j σ k x = σ (y, r) := fun y r => by
    refine ⟨c (y, halfLineMk (absorbCoordInv r)), ?_⟩
    have hr := half_lt_absorbCoordInv r
    rw [h.absorbMap_collar, absorbCollar]
    simp only [halfLineCoord_mk, max_eq_left (show 0 ≤ absorbCoordInv r by linarith), if_pos hr,
      absorbCoord_inv]
  intro z
  rcases h.cover z with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩
  · by_cases hr : ∃ p, c p = x
    · obtain ⟨⟨y, s⟩, rfl⟩ := hr
      have hs : 0 < halfLineCoord s := (halfLineCoord_nonneg s).lt_of_ne fun h0 =>
        hx y (by rw [halfLineCoord_eq_zero.1 h0.symm])
      obtain ⟨x', hx'⟩ := hσ y (-halfLineCoord s)
      exact ⟨x', by rw [hx', h.seam_neg _ _ hs, halfLineMk_coord]⟩
    · exact ⟨x, Function.extend_apply' _ _ _ hr⟩
  · exact hσ y 0
  · rcases lt_or_ge (t : ℝ) (1 / 2) with ht' | ht'
    · obtain ⟨x', hx'⟩ := hσ y (collarProfileInv t)
      have hr : 0 < collarProfileInv t := by
        rw [← strictMono_collarProfile.lt_iff_lt, collarProfile_profileInv ht', collarProfile_zero]
        exact ht
      refine ⟨x', ?_⟩
      rw [hx', h.seam_pos _ _ hr]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      simp [max_eq_left hr.le, collarProfile_profileInv ht']
    · refine ⟨c (y, halfLineMk (1 - t)), ?_⟩
      have ht₀ : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
      have ht₁ : halfLineCoord (halfLineMk (1 - (t : ℝ))) < 1 := by
        rw [halfLineCoord_mk, max_eq_left ht₀]
        linarith [show (0 : ℝ) < t from ht]
      rw [h.absorbMap_collar, h.absorbCollar_of_lt_one (p := (y, halfLineMk (1 - t))) ht₁]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      simp [coe_intervalMk ht₁.le, max_eq_left ht₀]

theorem isLocalDiffeomorph_absorbMap [CompactSpace Y] [T2Space W] :
    IsLocalDiffeomorph J J ∞ (absorbMap c j σ k) := by
  intro x
  by_cases hr : ∃ p, c p = x
  · obtain ⟨p, rfl⟩ := hr
    have hc := h.isLocalDiffeomorph_collar p
    have h' : IsLocalDiffeomorphAt (I.prod (𝓡∂ 1)) J ∞ (absorbCollar σ k)
        (hc.localInverse (c p)) := h.isLocalDiffeomorph_absorbCollar _
    refine (IsLocalDiffeomorphAt.comp J Z hc.localInverse_isLocalDiffeomorphAt
      h').congr_of_eventuallyEq ?_
    filter_upwards [hc.localInverse.open_source.mem_nhds hc.localInverse_mem_source] with w hw
    conv_lhs => rw [← hc.localInverse_right_inv hw]
    exact h.absorbMap_collar _
  · refine (h.isLocalDiffeomorphAt_left x fun y hy => hr ⟨_, hy⟩).congr_of_eventuallyEq ?_
    have hcpt : IsCompact {s : EuclideanHalfSpace 1 | halfLineCoord s ≤ 5} := by
      refine (isCompact_Icc (a := (0 : ℝ))
        (b := 5)).image continuous_halfLineMk |>.of_isClosed_subset
        (isClosed_le continuous_halfLineCoord continuous_const) fun s hs =>
        ⟨_, ⟨halfLineCoord_nonneg s, hs⟩, halfLineMk_coord s⟩
    have hclosed : IsClosed (c '' {p | halfLineCoord p.2 ≤ 5}) := by
      refine IsCompact.isClosed ?_
      refine IsCompact.image ?_ h.isLocalDiffeomorph_collar.isLocalHomeomorph.continuous
      convert (isCompact_univ (X := Y)).prod hcpt using 1
      ext p
      simp
    filter_upwards [hclosed.isOpen_compl.mem_nhds fun hx => hr ⟨_, hx.choose_spec.2⟩] with w hw
    exact h.absorbMap_eq_left hw

/-- The absorption diffeomorphism. -/
def absorbDiffeomorph [CompactSpace Y] [T2Space W] : W ≃ₘ⟮J, J⟯ Z :=
  diffeomorphOfBijectiveLocal (absorbMap c j σ k) h.isLocalDiffeomorph_absorbMap
    ⟨h.absorbMap_injective, h.absorbMap_surjective⟩

@[simp]
theorem coe_absorbDiffeomorph [CompactSpace Y] [T2Space W] :
    ⇑h.absorbDiffeomorph = absorbMap c j σ k := rfl

end IsCylinderGluing

end Canon.Manifold
