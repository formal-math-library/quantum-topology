/-
The direction into which a tube pushes its core off.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SameBand
import Canon.Lemmas.Links5.Proofs.Cerf.CoreFamily
import Canon.Lemmas.Links5.Proofs.Cerf.ProofIsotopies

/-!
# Framed cores

What matters of a tube up to isotopy is its core and, along it, the side to which the tube pushes
the core off.  A vector at a point of the core points to this side if it is, up to a vector along
the core, a positive multiple of the derivative of the tube in the direction `1` of the normal
plane.

## Main definitions

* `Links5.Cerf.coreVec T t`, `Links5.Cerf.frameVec T t`: the derivatives of the tube `T` at the
  point `(t, 0)` of its core.
* `Links5.Cerf.IsFramed T t v`: the vector `v` points to the side of the framing.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_isFramed`: tubes with the same framed cores are isotopic.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The velocity of the core of a tube. -/
def coreVec (T : ℝ × ℂ → M) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) ((1 : ℝ), (0 : ℂ))

/-- The direction into which a tube pushes its core off. -/
def frameVec (T : ℝ × ℂ → M) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) ((0 : ℝ), (1 : ℂ))

/-- The vector `v` at the point `(t, 0)` of the core points to the side to which the tube pushes the
core off. -/
def IsFramed (T : ℝ × ℂ → M) (t : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ v = a • frameVec T t + b • coreVec T t

section Vectors

variable {T T' : ℝ × ℂ → M} {t : ℝ} {v : EuclideanSpace ℝ (Fin 4)}

/-- A tube pushes its core off to the side of its framing. -/
theorem isFramed_frameVec (T : ℝ × ℂ → M) (t : ℝ) : IsFramed T t (frameVec T t) :=
  ⟨1, 0, one_pos, by simp⟩

/-- Tubes with one velocity of the core at a point which push it off to the same side have the same
framed directions. -/
theorem IsFramed.trans (h : IsFramed T t (frameVec T' t)) (hc : coreVec T' t = coreVec T t)
    (hv : IsFramed T' t v) : IsFramed T t v := by
  obtain ⟨a, b, ha, h⟩ := h
  obtain ⟨c, d, hc', rfl⟩ := hv
  refine ⟨c * a, c * b + d, mul_pos hc' ha, ?_⟩
  rw [h, hc]
  module

/-- The framed directions depend on the tube near the point only. -/
theorem isFramed_congr (h : T' =ᶠ[𝓝 (t, 0)] T) : IsFramed T' t v ↔ IsFramed T t v := by
  have h1 : frameVec T' t = frameVec T t := DFunLike.congr_fun h.mfderiv_eq _
  have h2 : coreVec T' t = coreVec T t := DFunLike.congr_fun h.mfderiv_eq _
  rw [IsFramed, IsFramed, h1, h2]

/-- Tubes which agree near a point of the core are framed in the same way there. -/
theorem isFramed_frameVec_of_eventuallyEq (h : T' =ᶠ[𝓝 (t, 0)] T) :
    T' (t, 0) = T (t, 0) ∧ IsFramed T' t (frameVec T t) :=
  ⟨h.self_of_nhds, (isFramed_congr h).2 (isFramed_frameVec T t)⟩

/-- The framed directions form a convex set. -/
theorem convex_isFramed (T : ℝ × ℂ → M) (t : ℝ) : Convex ℝ {v | IsFramed T t v} := by
  rintro v ⟨a, b, ha, rfl⟩ w ⟨a', b', ha', rfl⟩ r s hr hs h
  refine ⟨r * a + s * a', r * b + s * b', ?_, by module⟩
  rcases hr.eq_or_lt with rfl | hr
  · have : s = 1 := by simpa using h
    simpa [this] using ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos hr ha) (mul_nonneg hs ha'.le)

/-- Positive multiples of framed directions are framed. -/
theorem IsFramed.smul {r : ℝ} (hr : 0 < r) (h : IsFramed T t v) : IsFramed T t (r • v) := by
  obtain ⟨a, b, ha, rfl⟩ := h
  exact ⟨r * a, r * b, mul_pos hr ha, by module⟩

/-- A map which is smooth on a set carries framed directions along curves in this set. -/
theorem IsFramed.comp {g : M → M} {S : Set M} (hg : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g S)
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) (hTS : ∀ p, T p ∈ S) {κ κ' : ℝ → M}
    (h0 : κ 0 = T (t, 0)) {D D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hD : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) κ 0 D) (hD' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) κ' 0 D')
    (hS : ∀ᶠ s in 𝓝 0, κ s ∈ S ∧ g (κ s) = κ' s) (h : IsFramed T t (D 1)) :
    IsFramed (g ∘ T) t (D' 1) := by
  obtain ⟨a, b, ha, h⟩ := h
  have hg' := ((hg _ (hTS (t, 0))).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 := (hg'.comp (t, 0) (hT.mdifferentiable (by simp) (t, 0)).hasMFDerivAt.hasMFDerivWithinAt
    (s := univ) fun p _ => hTS p).hasMFDerivAt univ_mem
  rw [← h0] at hg'
  have h2 := (hg'.comp (0 : ℝ) hD.hasMFDerivWithinAt (s := κ ⁻¹' S) Subset.rfl).hasMFDerivAt
    (hS.mono fun s hs => hs.1)
  have h3 := hasMFDerivAt_unique (hD'.congr_of_eventuallyEq (hS.mono fun s hs => hs.2)) h2
  let G : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin (𝓡 4) (𝓡 4) g S (κ 0)
  have h4 : ∀ z : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (g ∘ T) (t, 0) z =
      G (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) z) := fun z => by
    rw [h1.mfderiv]
    show _ = mfderivWithin (𝓡 4) (𝓡 4) g S (κ 0) _
    rw [h0]
    rfl
  refine ⟨a, b, ha, ?_⟩
  rw [show D' 1 = G (D 1) from DFunLike.congr_fun h3 1, h, map_add, map_smul, map_smul]
  exact congrArg₂ (fun x y => a • x + b • y) (h4 _).symm (h4 _).symm

/-- The derivative of a tube in the direction of `z` points to the side of the framing if and only
if the normal part of `z` is a positive number. -/
theorem isFramed_mfderiv_iff
    (hT : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0))) (z : ℝ × ℂ) :
    IsFramed T t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) z) ↔
      0 < z.2.re ∧ z.2.im = 0 := by
  have key : ∀ a b : ℝ, a • frameVec T t + b • coreVec T t =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) (b, (a : ℂ)) := fun a b => by
    have e : ((b, (a : ℂ)) : ℝ × ℂ) = a • ((0 : ℝ), (1 : ℂ)) + b • ((1 : ℝ), (0 : ℂ)) := by simp
    rw [e]
    exact (((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0)).map_add _ _).trans (congrArg₂ _
      (ContinuousLinearMap.map_smul _ _ _) (ContinuousLinearMap.map_smul _ _ _))).symm
  constructor
  · rintro ⟨a, b, ha, h⟩
    rw [key] at h
    rw [hT h]
    exact ⟨by simpa using ha, by simp⟩
  · rintro ⟨h, h'⟩
    refine ⟨z.2.re, z.1, h, ?_⟩
    rw [key]
    exact congrArg _ (Prod.ext rfl (Complex.ext rfl h'))

end Vectors

/-- The derivative of a tube in other coordinates. -/
theorem mfderiv_tube_eq {T T' : ℝ × ℂ → M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) {Γ : ℝ × ℂ → ℝ × ℂ} (hΓs : ContDiff ℝ ∞ Γ)
    {r : ℝ} (hr : 0 < r) (hΓ0 : ∀ t, Γ (t, 0) = (t, 0))
    (hΓ : ∀ t w, ‖w‖ < r → T (Γ (t, w)) = T' (t, w)) (t : ℝ) :
    ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T' (t, 0)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (t, 0) ∘ fderiv ℝ Γ (t, 0) := by
  have he : T' =ᶠ[𝓝 (t, 0)] T ∘ Γ := by
    filter_upwards [(continuous_snd.norm.tendsto ((t, 0) : ℝ × ℂ)).eventually
      (eventually_lt_nhds (show ‖((t, 0) : ℝ × ℂ).2‖ < r by simpa using hr))] with y hy
    exact (hΓ y.1 y.2 hy).symm
  rw [he.mfderiv_eq, mfderiv_comp (t, 0) (hT.mdifferentiable (by simp) _)
    ((contMDiff_prod_of_contDiff hΓs).mdifferentiable (by simp) _), hΓ0, mfderiv_prod_eq_fderiv]
  rfl

variable [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ}

/-- A linear map of the line times the plane is injective when it fixes the line, pushes `1` to
the positive side and `I` off the real line. -/
theorem injective_of_triangular {D : ℝ × ℂ →L[ℝ] ℝ × ℂ} (h1 : D (1, 0) = (1, 0)) {b : ℝ}
    (hb : b ≠ 0) (h2 : (D (0, 1)).2 = b) (h3 : (D (0, Complex.I)).2.im ≠ 0) : Injective D := by
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  obtain ⟨x, w⟩ := v
  have e : ((x, w) : ℝ × ℂ) = x • (1, 0) + w.re • (0, 1) + w.im • (0, Complex.I) := by
    refine Prod.ext (by simp) ?_
    simp [Complex.real_smul]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, h1] at hv
  have hs := congrArg Prod.snd hv
  simp only [Prod.snd_add, Prod.smul_snd, h2, smul_zero, zero_add, Prod.snd_zero] at hs
  have him := congrArg Complex.im hs
  simp [h3] at him
  have hre := congrArg Complex.re hs
  simp [him, hb] at hre
  have hf := congrArg Prod.fst hv
  simp [him, hre] at hf
  exact Prod.ext hf (Complex.ext hre him)

/-- Near the common core one tube in a regular level is the other after a smooth map which commutes
with the period and fixes the line. -/
theorem exists_tube_coordinates (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T') {i : Fin m}
    (hcore : ∀ t, T' i (t, 0) = T i (t, 0)) :
    ∃ Γ : ℝ × ℂ → ℝ × ℂ, ∃ r > (0 : ℝ), ContDiff ℝ ∞ Γ ∧
      (∀ t w, Γ (t + 2 * π, w) = Γ (t, w) + (2 * π, 0)) ∧ (∀ t, Γ (t, 0) = (t, 0)) ∧
      ∀ t w, ‖w‖ < r → T i (Γ (t, w)) = T' i (t, w) := by
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  obtain ⟨τ, hτ, rfl⟩ := exists_isTubes_of_isTubeSystem hZ (K := T) hT
  obtain ⟨τ', hτ', rfl⟩ := exists_isTubes_of_isTubeSystem hZ (K := T') hT'
  obtain ⟨Γ, r, hr, h1, h2, h3, h4⟩ := HandleCalculus.exists_coreCoord hτ' hτ (i := i)
    fun t => Subtype.ext (hcore t)
  exact ⟨Γ, r, hr, h1, h2, h3, fun t w hw => congrArg Subtype.val (h4 t w hw)⟩

/-- **Tubes with the same framed cores are isotopic**, up to reflections of the normal planes. -/
theorem exists_areIsotopicTubes_of_isFramed [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T')
    (hcore : ∀ i t, T' i (t, 0) = T i (t, 0))
    (hframe : ∀ i t, IsFramed (T i) t (frameVec (T' i) t)) :
    ∃ σ : Fin m → Bool,
      AreIsotopicTubes {x | h x = 0} T' fun i p => T i (p.1, reflection (σ i) p.2) := by
  choose Γ r hr hΓs hΓper hΓ0 hΓ using fun i => exists_tube_coordinates hh hreg hT hT' (hcore i)
  set D : Fin m → ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun i t => fderiv ℝ (Γ i) (t, 0)
  have hD : ∀ i t, HasFDerivAt (Γ i) (D i t) (t, 0) := fun i t =>
    ((hΓs i).differentiable (by simp) _).hasFDerivAt
  -- the differentials of the coordinates along the core
  have hTD : ∀ i t, ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T' i) (t, 0)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) ∘ D i t := fun i =>
    mfderiv_tube_eq (hT.contMDiff i) (hΓs i) (hr i) (hΓ0 i) (hΓ i)
  have hD1 : ∀ i t, D i t (1, 0) = (1, 0) := fun i t => by
    have h1 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
    have h2 : HasDerivAt (fun s : ℝ => Γ i (s, 0)) (D i t (1, 0)) t :=
      (hD i t).comp_hasDerivAt t h1
    exact h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => hΓ0 i s))
  have hDi : ∀ i t, Injective (D i t) := fun i t =>
    Injective.of_comp (hTD i t ▸ hT'.mfderiv_injective i (t, 0))
  have hD2 : ∀ i t, ∃ b : ℝ, 0 < b ∧ (D i t (0, 1)).2 = b := fun i t => by
    have h1 : IsFramed (T i) t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0)
        (D i t (0, 1))) := by
      rw [show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (t, 0) (D i t (0, 1)) =
        frameVec (T' i) t from (congrFun (hTD i t) (0, 1)).symm]
      exact hframe i t
    have h2 := (isFramed_mfderiv_iff (hT.mfderiv_injective i (t, 0)) _).1 h1
    exact ⟨_, h2.1, Complex.ext rfl h2.2⟩
  have hD3 : ∀ i t, (D i t (0, Complex.I)).2.im ≠ 0 := fun i t h0 => by
    obtain ⟨b, hb, e⟩ := hD2 i t
    set z := D i t (0, Complex.I)
    have h1 : D i t (0, Complex.I) = D i t ((z.2.re / b) • (0, 1) +
        (z.1 - (z.2.re / b) * (D i t (0, 1)).1) • (1, 0)) := by
      rw [map_add, map_smul, map_smul, hD1]
      refine Prod.ext ?_ (Complex.ext ?_ ?_)
      · simp [z]
      · simp [z, e, hb.ne']
      · simpa [e] using h0
    have h2 := congrArg (fun q : ℝ × ℂ => q.2.im) (hDi i t h1)
    simp at h2
  -- the sign of the second normal direction is constant
  set σ : Fin m → Bool := fun i => decide ((D i 0 (0, Complex.I)).2.im < 0)
  have hσ : ∀ i t, 0 < sign (σ i) * (D i t (0, Complex.I)).2.im := fun i t => by
    have h0 : 0 < sign (σ i) * (D i 0 (0, Complex.I)).2.im := by
      by_cases h : (D i 0 (0, Complex.I)).2.im < 0
      · simp [σ, sign, h]
      · simpa [σ, sign, h] using lt_of_le_of_ne (not_lt.1 h) (hD3 i 0).symm
    have hc : Continuous fun t => sign (σ i) * (D i t (0, Complex.I)).2.im := by
      refine continuous_const.mul (Complex.continuous_im.comp (continuous_snd.comp ?_))
      exact (((hΓs i).continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    by_contra h
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 h⟩ ⟨0, h0.le⟩
    exact hD3 i y ((mul_eq_zero.1 hy).resolve_left (by cases σ i <;> simp [sign]))
  obtain ⟨l, hl, hl2, hlr⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 / 2 ∧ ∀ i, 2 * l < r i := by
    have h1 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ i, 2 * l < r i := eventually_all.2 fun i => by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (hr i))] with l hl
      linarith [hl.2]
    obtain ⟨l, h, h'⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨l, h'.1, h'.2.le, h⟩
  have hl1 : l ≤ 1 := hl2.trans (by norm_num)
  have hlw : ∀ i w, ‖shrinkDisc l w‖ < r i := fun i w =>
    (norm_shrinkDisc_le hl hl2 w).trans_lt (hlr i)
  set χ := Real.smoothTransition
  set Ψ : Fin m → ℝ × ℝ × ℂ → ℝ × ℂ := fun i q => (1 - χ q.1) • Γ i (q.2.1, shrinkDisc l q.2.2) +
    χ q.1 • (q.2.1, reflection (σ i) (shrinkDisc l q.2.2))
  have hsd : ContDiff ℝ ∞ (shrinkDisc l) := contDiff_shrinkDisc hl.le hl1
  have hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1, shrinkDisc l q.2.2) :=
      contDiff_snd.fst.prodMk (hsd.comp contDiff_snd.snd)
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => χ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h3).smul ((hΓs i).comp h1)).add (h3.smul (contDiff_snd.fst.prodMk
      ((reflection (σ i)).contDiff.comp (hsd.comp contDiff_snd.snd))))
  have hsd0 : shrinkDisc l 0 = 0 := smul_zero _
  have hΨ0 : ∀ i u s, Ψ i (u, s, 0) = (s, 0) := fun i u s => by
    simp only [Ψ, hsd0, hΓ0, map_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hTr : IsTubeSystem {x | h x = 0} fun i p => T i (p.1, reflection (σ i) p.2) := by
    have := hT.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
      (fun i => (reflection (σ i)).contDiff) (fun i => (reflection (σ i)).injective) fun i w => by
        rw [ContinuousLinearEquiv.fderiv]
        exact (reflection _).injective
    simpa only [zero_add, one_mul] using this
  have hIoc : ∀ _ : Fin m, l ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨hl, hl1⟩
  have e0 : (fun i p => T i (Ψ i (0, p))) = shrinkTubes (fun _ => l) T' :=
    funext fun i => funext fun p => by
      simp only [Ψ, χ, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hΓ i p.1 _ (hlw i _)
  have e1 : (fun i p => T i (Ψ i (1, p))) =
      shrinkTubes (fun _ => l) fun i p => T i (p.1, reflection (σ i) p.2) :=
    funext fun i => funext fun p => by
      simp [Ψ, χ, shrinkTubes]
  have key := areIsotopicTubes_of_family hh hreg (K := fun u i p => T i (Ψ i (u, p)))
    (fun i => (hT.contMDiff i).comp (contMDiff_triple_of_contDiff (hΨ i))) (fun u i t w => ?_)
    (fun u i p => hT.mem i _) (fun u hu i s => ?_) (fun u _ i j s t e => ?_)
    (by rw [e0]; exact hT'.shrinkTubes hIoc) (by rw [e1]; exact hTr.shrinkTubes hIoc)
  · rw [e0, e1] at key
    exact ⟨σ, ((hT'.areIsotopicTubes_shrinkTubes hIoc).trans key).trans
      (hTr.areIsotopicTubes_shrinkTubes hIoc).symm⟩
  · have e : Ψ i (u, t + 2 * π, w) = ((Ψ i (u, t, w)).1 + 2 * π, (Ψ i (u, t, w)).2) := by
      simp only [Ψ, hΓper]
      refine Prod.ext ?_ ?_
      · simp
        ring
      · simp
    rw [e, hT.periodic]
  · have hΨu : ContDiff ℝ ∞ fun p => Ψ i (u, p) := (hΨ i).comp (contDiff_const.prodMk contDiff_id)
    have hc := mfderiv_comp (s, 0) ((hT.contMDiff i).mdifferentiable (by simp) (Ψ i (u, s, 0)))
      ((contMDiff_prod_of_contDiff hΨu).mdifferentiable (by simp) (s, 0))
    rw [show (fun p => T i (Ψ i (u, p))) = T i ∘ fun p => Ψ i (u, p) from rfl, hc]
    refine (hT.mfderiv_injective i _).comp ?_
    rw [mfderiv_prod_eq_fderiv]
    have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, shrinkDisc l q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((l • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (s, 0) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := shrinkDisc l) ((s, 0) : ℝ × ℂ)
        (hasFDerivAt_shrinkDisc_zero l) hasFDerivAt_snd)
    have h2 : HasFDerivAt (fun q : ℝ × ℂ => Γ i (q.1, shrinkDisc l q.2)) _ (s, 0) :=
      HasFDerivAt.comp (g := Γ i) (s, 0) (by simpa only [hsd0] using hD i s) h1
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => reflection (σ i) (shrinkDisc l q.2)) _ (s, 0) :=
      HasFDerivAt.comp (g := reflection (σ i)) (s, 0) (reflection (σ i)).hasFDerivAt h1.snd
    have h4 : HasFDerivAt (fun p => Ψ i (u, p)) _ (s, 0) :=
      (h2.const_smul (1 - χ u)).add ((hasFDerivAt_fst.prodMk h3).const_smul (χ u))
    show Injective (fderiv ℝ (fun p => Ψ i (u, p)) (s, 0))
    rw [h4.fderiv]
    obtain ⟨b, hb, e⟩ := hD2 i s
    have hχ : χ u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hpos : ∀ x : ℝ, 0 < x → 0 < (1 - χ u) * (l * x) + χ u * l := fun x hx => by
      rcases hχ.1.eq_or_lt with h | h
      · rw [← h]
        simpa using mul_pos hl hx
      · have := mul_pos h hl
        have := mul_nonneg (sub_nonneg.2 hχ.2) (mul_pos hl hx).le
        linarith
    refine injective_of_triangular (b := (1 - χ u) * (l * b) + χ u * l) ?_ (hpos b hb).ne' ?_ ?_
    · simp [hD1]
    · have e1 : D i s (0, (l : ℂ)) = l • D i s (0, 1) := by
        rw [← map_smul]
        simp
      simp [e1, e, reflection_apply]
    · have e1 : D i s (0, (l : ℂ) * Complex.I) = l • D i s (0, Complex.I) := by
        rw [← map_smul]
        simp
      have e2 : (reflection (σ i) Complex.I).im = sign (σ i) := by
        cases σ i <;> simp [reflection_apply, sign]
      have e3 : sign (σ i) * sign (σ i) = 1 := by cases σ i <;> simp [sign]
      have h := hpos _ (hσ i s)
      intro h0
      simp [e1, e2] at h0
      have h5 := congrArg (sign (σ i) * ·) h0
      simp only [mul_zero] at h5
      refine h.ne' ?_
      linear_combination h5 - χ u * l * e3
  · rw [hΨ0, hΨ0] at e
    exact ⟨(hT.injective i j s t 0 0 e).1, (hT.injective i j s t 0 0 e).2.2⟩

end Links5.Cerf
