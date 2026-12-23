import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Moving a side along its interval

An increasing diffeomorphism of `[0, 1]` which is the identity near both ends, applied fibrewise
in a collar `(Z × [0, 1]) × [0, ∞) → M` of a side and faded out away from the side, is a
diffeomorphism of `M`, preserving orientations and supported away from the ends.

## Main definitions

* `Canon.Manifold.IntervalShift`;
* `Canon.Manifold.IntervalShift.along`: the diffeomorphism of `M`.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter

noncomputable section

namespace Canon.Manifold

/-- An increasing diffeomorphism of the line which is the identity outside a closed interval in
`(0, 1)`. -/
structure IntervalShift where
  /-- The function. -/
  toFun : ℝ → ℝ
  /-- The distance to the ends of `[0, 1]` within which nothing moves. -/
  margin : ℝ
  contDiff : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ t, 0 < deriv toFun t
  margin_pos : 0 < margin
  fixed : ∀ t, t ≤ margin ∨ 1 - margin ≤ t → toFun t = t

namespace IntervalShift

variable (g : IntervalShift)

/-- The weight with which the shift is faded out at height `s`. -/
def fade (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

/-- The shift, faded out between the heights `1 / 2` and `1`. -/
def shear (p : ℝ × ℝ) : ℝ := g.toFun p.1 + fade p.2 * (p.1 - g.toFun p.1)

theorem shear_of_le_half {p : ℝ × ℝ} (h : p.2 ≤ 1 / 2) : g.shear p = g.toFun p.1 := by
  simp [shear, fade, Real.smoothTransition.zero_of_nonpos (show 2 * p.2 - 1 ≤ 0 by linarith)]

theorem shear_fixed {p : ℝ × ℝ} (h : p.1 ≤ g.margin ∨ 1 - g.margin ≤ p.1 ∨ 1 ≤ p.2) :
    g.shear p = p.1 := by
  rcases h with h | h | h
  · simp [shear, g.fixed _ (.inl h)]
  · simp [shear, g.fixed _ (.inr h)]
  · simp [shear, fade, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * p.2 - 1 by linarith)]

theorem shear_zero (s : ℝ) : g.shear (0, s) = 0 := g.shear_fixed (.inl g.margin_pos.le)

theorem shear_one (s : ℝ) : g.shear (1, s) = 1 :=
  g.shear_fixed (.inr (.inl (sub_le_self 1 g.margin_pos.le)))

theorem contDiff_shear : ContDiff ℝ ∞ g.shear := by
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ fade p.2 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (g.contDiff.comp contDiff_fst).add
    (hf.mul (contDiff_fst.sub (g.contDiff.comp contDiff_fst)))

theorem hasDerivAt_shear (u s : ℝ) : HasDerivAt (fun v ↦ g.shear (v, s))
    (deriv g.toFun u + fade s * (1 - deriv g.toFun u)) u := by
  have h : HasDerivAt g.toFun (deriv g.toFun u) u :=
    (g.contDiff.differentiable (by simp) u).hasDerivAt
  exact h.add (((hasDerivAt_id u).sub h).const_mul (fade s))

theorem slope_shear_pos (u s : ℝ) : 0 < deriv g.toFun u + fade s * (1 - deriv g.toFun u) := by
  have h₀ : 0 ≤ fade s := Real.smoothTransition.nonneg _
  rcases (show fade s ≤ 1 from Real.smoothTransition.le_one _).eq_or_lt with h | h
  · simp [h]
  · nlinarith [mul_pos (sub_pos.2 h) (g.deriv_pos u)]

theorem strictMono_shear (s : ℝ) : StrictMono fun v ↦ g.shear (v, s) :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(g.hasDerivAt_shear u s).deriv]
    exact g.slope_shear_pos u s

/-- The faded shift of the plane. -/
def planeMap (p : ℝ × ℝ) : ℝ × ℝ := (g.shear p, p.2)

theorem contDiff_planeMap : ContDiff ℝ ∞ g.planeMap := g.contDiff_shear.prodMk contDiff_snd

theorem bijective_planeMap : Bijective g.planeMap := by
  refine ⟨fun ⟨u, s⟩ ⟨v, t⟩ h ↦ ?_, fun ⟨v, s⟩ ↦ ?_⟩
  · simp only [planeMap, Prod.mk.injEq] at h
    obtain rfl : s = t := h.2
    exact Prod.ext ((g.strictMono_shear s).injective h.1) rfl
  · by_cases hv : v ∈ Icc 0 1
    · obtain ⟨u, -, hu⟩ := intermediate_value_Icc zero_le_one
        ((g.contDiff_shear.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
        (show v ∈ Icc (g.shear (0, s)) (g.shear (1, s)) by rwa [g.shear_zero, g.shear_one])
      exact ⟨(u, s), Prod.ext hu rfl⟩
    · refine ⟨(v, s), Prod.ext (g.shear_fixed ?_) rfl⟩
      rcases not_and_or.1 hv with h | h
      · exact .inl (le_trans (not_le.1 h).le g.margin_pos.le)
      · exact .inr (.inl ((sub_le_self 1 g.margin_pos.le).trans (not_le.1 h).le))

/-- The inverse of the faded shift of the plane. -/
def planeInv : ℝ × ℝ → ℝ × ℝ := (Equiv.ofBijective _ g.bijective_planeMap).symm

theorem planeMap_planeInv (p : ℝ × ℝ) : g.planeMap (g.planeInv p) = p :=
  Equiv.ofBijective_apply_symm_apply _ g.bijective_planeMap p

theorem planeInv_planeMap (p : ℝ × ℝ) : g.planeInv (g.planeMap p) = p :=
  (Equiv.ofBijective _ g.bijective_planeMap).symm_apply_apply p

theorem injective_fderiv_planeMap (p : ℝ × ℝ) : Injective (fderiv ℝ g.planeMap p) := by
  have hd : HasFDerivAt g.planeMap (fderiv ℝ g.planeMap p) p :=
    (g.contDiff_planeMap.differentiable (by simp) p).hasFDerivAt
  set D := fderiv ℝ g.planeMap p with hD
  set c := deriv g.toFun p.1 + fade p.2 * (1 - deriv g.toFun p.1) with hc
  have h₁ : D (1, 0) = (c, 0) :=
    (HasFDerivAt.comp_hasDerivAt_of_eq p.1 hd
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)) rfl).unique
      ((g.hasDerivAt_shear p.1 p.2).prodMk (hasDerivAt_const p.1 p.2))
  have h₂ : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp D = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ((hasFDerivAt_snd (p := g.planeMap p)).comp p hd).unique hasFDerivAt_snd
  refine (injective_iff_map_eq_zero D).2 fun v hv ↦ ?_
  have hv₂ : v.2 = 0 := by
    have := DFunLike.congr_fun h₂ v
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
    exact this.symm
  have hv₁ : v.1 • D (1, 0) = 0 := by
    rw [← map_smul, ← hv]
    congr 1
    exact Prod.ext (by simp) (by simp [hv₂])
  rw [h₁] at hv₁
  have : v.1 * c = 0 := by simpa using congrArg Prod.fst hv₁
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right (g.slope_shear_pos _ _).ne') hv₂

theorem contDiff_planeInv : ContDiff ℝ ∞ g.planeInv := contDiff_iff_contDiffAt.2 fun q ↦ by
  obtain ⟨p, rfl⟩ := g.bijective_planeMap.2 q
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g.planeMap p) := by
    rw [mfderiv_eq_fderiv]
    exact ⟨g.injective_fderiv_planeMap p,
      LinearMap.surjective_of_injective (f := (fderiv ℝ g.planeMap p).toLinearMap)
        (g.injective_fderiv_planeMap p)⟩
  have h := (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
    g.contDiff_planeMap.contMDiff.contMDiffOn g.bijective_planeMap.1.injOn (mem_univ p) hbij).2
  refine (contMDiffAt_iff_contDiffAt.1 h).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := g.bijective_planeMap.2 z
  rw [g.planeInv_planeMap]
  exact (g.bijective_planeMap.1.injOn.leftInvOn_invFunOn (mem_univ w)).symm

theorem shear_mem_Icc {p : ℝ × ℝ} (h : p.1 ∈ Icc 0 1) : g.shear p ∈ Icc (0 : ℝ) 1 :=
  ⟨(g.shear_zero p.2).symm.le.trans ((g.strictMono_shear p.2).monotone h.1),
    ((g.strictMono_shear p.2).monotone h.2).trans (g.shear_one p.2).le⟩

theorem planeInv_snd (p : ℝ × ℝ) : (g.planeInv p).2 = p.2 :=
  (congrArg Prod.snd (g.planeMap_planeInv p) :)

theorem planeInv_mem_Icc {p : ℝ × ℝ} (h : p.1 ∈ Icc 0 1) : (g.planeInv p).1 ∈ Icc (0 : ℝ) 1 := by
  have hs : g.shear ((g.planeInv p).1, p.2) = p.1 := by
    rw [← g.planeInv_snd p]
    exact congrArg Prod.fst (g.planeMap_planeInv p)
  constructor
  · refine (g.strictMono_shear p.2).le_iff_le.1 ?_
    rw [g.shear_zero, hs]; exact h.1
  · refine (g.strictMono_shear p.2).le_iff_le.1 ?_
    rw [g.shear_one, hs]; exact h.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]

/-- A function of the two coordinates, applied to the interval coordinate of a side collar. -/
def stripMap (f : ℝ × ℝ → ℝ) (q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1) :
    (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 :=
  ((q.1.1, projIcc 0 1 zero_le_one (f ((q.1.2 : ℝ), halfLineCoord q.2))), q.2)

theorem contMDiff_stripMap {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hI : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → f p ∈ Icc (0 : ℝ) 1) :
    ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞
      (stripMap f : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 → _) := by
  have hu : ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 ↦ (q.1.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_fst)
  have hs : ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 ↦ halfLineCoord q.2 :=
    contMDiff_halfLineCoord.comp contMDiff_snd
  have hfs : ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 ↦
        f ((q.1.2 : ℝ), halfLineCoord q.2) :=
    hf.contMDiff.comp (hu.prodMk_space hs)
  exact ((contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiffOn_projIcc.comp_contMDiff hfs fun q ↦ hI _ q.1.2.2)).prodMk contMDiff_snd

/-- The faded shift on a side collar. -/
def strip : ((Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1) ≃ₘ^∞⟮(J.prod (𝓡∂ 1)).prod (𝓡∂ 1),
    (J.prod (𝓡∂ 1)).prod (𝓡∂ 1)⟯ ((Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1) where
  toFun := stripMap g.shear
  invFun := stripMap (Prod.fst ∘ g.planeInv)
  left_inv q := by
    obtain ⟨⟨z, u⟩, s⟩ := q
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
    simp only [stripMap, projIcc_of_mem zero_le_one (g.shear_mem_Icc (p := (_, _)) u.2),
      comp_apply]
    change ((projIcc 0 1 zero_le_one (g.planeInv (g.planeMap (u, halfLineCoord s))).1 :
      Icc (0 : ℝ) 1) : ℝ) = u
    rw [g.planeInv_planeMap, projIcc_of_mem zero_le_one u.2]
  right_inv q := by
    obtain ⟨⟨z, u⟩, s⟩ := q
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
    simp only [stripMap, comp_apply,
      projIcc_of_mem zero_le_one (g.planeInv_mem_Icc (p := (_, _)) u.2)]
    have h := congrArg Prod.fst (g.planeMap_planeInv (u, halfLineCoord s))
    simp only [planeMap] at h
    rw [show ((g.planeInv (u, halfLineCoord s)).1, halfLineCoord s) =
      g.planeInv (u, halfLineCoord s) from Prod.ext rfl (g.planeInv_snd (u, halfLineCoord s)).symm,
        h,
      projIcc_of_mem zero_le_one u.2]
  contMDiff_toFun := contMDiff_stripMap g.contDiff_shear fun _ h ↦ g.shear_mem_Icc h
  contMDiff_invFun := contMDiff_stripMap (contDiff_fst.comp g.contDiff_planeInv)
    fun _ h ↦ g.planeInv_mem_Icc h

/-- The points the faded shift moves. -/
def support : Set ((Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1) :=
  {q | g.margin ≤ q.1.2 ∧ (q.1.2 : ℝ) ≤ 1 - g.margin ∧ halfLineCoord q.2 ≤ 1}

theorem isCompact_support [CompactSpace Z] :
    IsCompact (g.support : Set ((Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1)) := by
  refine ((isCompact_univ (X := Z × Icc (0 : ℝ) 1)).prod ((isCompact_Icc (a := (0 : ℝ))
    (b := 1)).image continuous_halfLineMk)).of_isClosed_subset ?_
    fun q hq ↦ ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hq.2.2⟩, halfLineMk_coord _⟩
  have hu : Continuous fun q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 ↦ (q.1.2 : ℝ) := by
    fun_prop
  exact (isClosed_le continuous_const hu).inter
    ((isClosed_le hu continuous_const).inter
      (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const))

theorem strip_of_notMem {q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1} (h : q ∉ g.support) :
    g.strip (J := J) q = q := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change projIcc 0 1 zero_le_one (g.shear _) = q.1.2
  rw [g.shear_fixed ?_, projIcc_val]
  simp only [support, mem_ofPred_eq, not_and_or, not_le] at h
  rcases h with h | h | h
  exacts [.inl h.le, .inr (.inl h.le), .inr (.inr h.le)]

/-- The shift of the interval. -/
def onIcc (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one (g.toFun u)

theorem coe_onIcc (u : Icc (0 : ℝ) 1) : (g.onIcc u : ℝ) = g.toFun u := by
  have h := g.shear_mem_Icc (p := ((u : ℝ), (0 : ℝ))) u.2
  rw [g.shear_of_le_half (by norm_num)] at h
  rw [onIcc, projIcc_of_mem zero_le_one h]

theorem strip_of_le_half {q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1}
    (h : halfLineCoord q.2 ≤ 1 / 2) : g.strip (J := J) q = ((q.1.1, g.onIcc q.1.2), q.2) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change projIcc 0 1 zero_le_one (g.shear _) = g.onIcc q.1.2
  rw [g.shear_of_le_half h, onIcc]

end IntervalShift

/-! ### Diffeomorphisms supported in an open piece -/

section Extend

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {P M : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace H' M]
  [T2Space M] {S : P → M}

omit [TopologicalSpace P] [TopologicalSpace M] [T2Space M] in
theorem extend_comp_id_of_notMem (hS : Injective S) {f : P → P} {K : Set P}
    (hf : ∀ p ∉ K, f p = p) {x : M} (hx : x ∉ S '' K) : extend S (S ∘ f) id x = x := by
  by_cases h : ∃ p, S p = x
  · obtain ⟨p, rfl⟩ := h
    rw [hS.extend_apply, comp_apply, hf p fun hp ↦ hx ⟨p, hp, rfl⟩]
  · exact extend_apply' _ _ _ h

theorem contMDiff_extend_comp_id (hS : Injective S) (hS' : IsLocalDiffeomorph I J ∞ S)
    {f : P → P} (hfs : ContMDiff I I ∞ f) {K : Set P} (hK : IsCompact K)
    (hf : ∀ p ∉ K, f p = p) : ContMDiff J J ∞ (extend S (S ∘ f) id) := fun x ↦ by
  by_cases h : ∃ p, S p = x
  · obtain ⟨p, rfl⟩ := h
    refine (hS' p).contMDiffAt_comp_iff_o.1 ?_
    exact ((hS'.contMDiff.comp hfs) p).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ hS.extend_apply _ _ q)
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [((hK.image hS'.contMDiff.continuous).isClosed.isOpen_compl).mem_nhds
      fun hx ↦ h ⟨hx.choose, hx.choose_spec.2⟩] with y hy
    exact extend_comp_id_of_notMem hS hf hy

/-- A diffeomorphism of `P` which is the identity off a compact set, extended by the identity
along an embedding of `P`. -/
def extendDiffeomorph (hS : Injective S) (hS' : IsLocalDiffeomorph I J ∞ S)
    (f : P ≃ₘ^∞⟮I, I⟯ P) {K : Set P} (hK : IsCompact K) (hf : ∀ p ∉ K, f p = p) :
    M ≃ₘ^∞⟮J, J⟯ M where
  toFun := extend S (S ∘ f) id
  invFun := extend S (S ∘ f.symm) id
  left_inv x := by
    by_cases h : ∃ p, S p = x
    · obtain ⟨p, rfl⟩ := h
      simp only [hS.extend_apply, comp_apply, f.symm_apply_apply]
    · simp only [extend_apply' _ _ _ h, id]
  right_inv x := by
    by_cases h : ∃ p, S p = x
    · obtain ⟨p, rfl⟩ := h
      simp only [hS.extend_apply, comp_apply, f.apply_symm_apply]
    · simp only [extend_apply' _ _ _ h, id]
  contMDiff_toFun := contMDiff_extend_comp_id hS hS' f.contMDiff hK hf
  contMDiff_invFun := contMDiff_extend_comp_id hS hS' f.symm.contMDiff hK
    fun p hp ↦ f.symm_apply_eq.2 (hf p hp).symm

theorem extendDiffeomorph_apply (hS : Injective S) (hS' : IsLocalDiffeomorph I J ∞ S)
    (f : P ≃ₘ^∞⟮I, I⟯ P) {K : Set P} (hK : IsCompact K) (hf : ∀ p ∉ K, f p = p) (p : P) :
    extendDiffeomorph hS hS' f hK hf (S p) = S (f p) :=
  hS.extend_apply _ _ p

end Extend

namespace IntervalShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [CompactSpace Z]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  {S : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 → M}
  (g : IntervalShift) (hS : Injective S)
  (hS' : IsLocalDiffeomorph ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) I ∞ S)

/-- The shift applied along a side collar. -/
def along : M ≃ₘ^∞⟮I, I⟯ M :=
  extendDiffeomorph hS hS' g.strip g.isCompact_support fun _ h ↦ g.strip_of_notMem h

theorem along_apply {q : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1}
    (h : halfLineCoord q.2 ≤ 1 / 2) :
    g.along hS hS' (S q) = S ((q.1.1, g.onIcc q.1.2), q.2) := by
  rw [along, extendDiffeomorph_apply, g.strip_of_le_half h]

theorem along_eventuallyEq_id {x : M} (hx : x ∉ S '' g.support) :
    g.along hS hS' =ᶠ[𝓝 x] id := by
  filter_upwards [((g.isCompact_support.image hS'.contMDiff.continuous).isClosed.isOpen_compl
    ).mem_nhds hx] with y hy
  exact extend_comp_id_of_notMem hS (fun _ h ↦ g.strip_of_notMem h) hy

theorem isOrientationPreserving_along [FiniteDimensional ℝ E'] [IsManifold I 1 M]
    (o : ManifoldOrientation I M) : IsOrientationPreserving o o (g.along hS hS') := by
  have hout : ∀ x, x ∉ S '' g.support → PreservesOrientationAt o o (g.along hS hS') x :=
    fun x hx ↦ (preservesOrientationAt_id x).congr (g.along_eventuallyEq_id hS hS' hx)
  intro x
  by_cases hx : x ∈ S '' g.support
  · obtain ⟨⟨⟨z, u⟩, s⟩, -, rfl⟩ := hx
    have hc : Continuous fun v : Icc (0 : ℝ) 1 ↦ S ((z, v), s) :=
      hS'.contMDiff.continuous.comp (by fun_prop)
    refine PreservesOrientationAt.of_isPreconnected (isPreconnected_range hc)
      (fun y _ ↦ ((g.along hS hS').contMDiff y).of_le (by simp))
      (fun y _ ↦ bijective_differential ((g.along hS hS').isLocalDiffeomorph y) (by simp))
      (mem_range_self (0 : Icc (0 : ℝ) 1)) (hout _ ?_) (mem_range_self u)
    rintro ⟨q, hq, he⟩
    obtain rfl := hS he
    exact g.margin_pos.not_ge hq.1
  · exact hout x hx

end IntervalShift

end Canon.Manifold
