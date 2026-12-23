/-
Functions that increase in a common direction.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.IntersectionIsotopy
import Canon.Lemmas.Manifold.IsotopyClocks
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.VectorFieldThrough

/-!
# Functions that increase in a common direction

Two domains of a closed manifold, each given by an inequality for a smooth function, are isotopic
if at every point that lies between their boundaries the two functions increase in a common
direction: the functions on the segment between them have zero as a regular value.

## Main definitions

* `Manifold.rate I f x v`: the rate at which the function `f` changes along the vector `v`.
* `Manifold.IncreaseTogether I s x`: the functions of the set `s` increase in a common direction at
  the point `x`.
* `Manifold.IsotopicSets I A B`: an isotopy carries the set `A` to `B`.

## Main results

* `Manifold.isOpen_increaseTogether`: this is an open condition on the point.
* `Manifold.rate_nonneg_of_sign_eq`: two functions of a domain do not change in opposite directions
  at the boundary.
* `Manifold.increaseTogether_of_sign_eq`: functions with regular zeros and the same sign increase
  together at their zeros.
* `Manifold.isotopicSets_of_increaseTogether`: the isotopy.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The rate at which the function `f` changes along the tangent vector `v`. -/
def rate (f : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ := mfderiv I 𝓘(ℝ, ℝ) f x v

/-- The functions of the set `s` increase in a common direction at the point `x`. -/
def IncreaseTogether (s : Set (M → ℝ)) (x : M) : Prop :=
  ∃ v : TangentSpace I x, ∀ f ∈ s, 0 < rate I f x v

/-- An isotopy with compact support carries the set `A` to the set `B`. -/
def IsotopicSets (A B : Set M) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧ ψ 1 '' A = B

variable {I}

/-- A multiple of a function changes at a multiple of the rate. -/
theorem rate_const_mul {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (c : ℝ)
    (v : TangentSpace I x) : rate I (fun y => c * f y) x v = c * rate I f x v :=
  congrArg (fun L : E →L[ℝ] ℝ => L v) (hf.hasMFDerivAt.const_smul c).mfderiv

/-- The rate does not change when a constant is subtracted from the function. -/
theorem rate_sub_const {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (c : ℝ)
    (v : TangentSpace I x) : rate I (fun y => f y - c) x v = rate I f x v := by
  let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  have h : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => f y - c) x (A - 0 : E →L[ℝ] ℝ) :=
    hf.hasMFDerivAt.sub (hasMFDerivAt_const c x)
  exact (DFunLike.congr_fun h.mfderiv v).trans (sub_zero (A v))

/-- The rate is linear in the direction. -/
theorem rate_add_smul (f : M → ℝ) (x : M) (v w : TangentSpace I x) (c : ℝ) :
    rate I f x (v + c • w) = rate I f x v + c * rate I f x w :=
  ((mfderiv I 𝓘(ℝ, ℝ) f x).map_add v (c • w)).trans
    (congrArg (rate I f x v + ·) ((mfderiv I 𝓘(ℝ, ℝ) f x).map_smul c w))

/-- The differential of a function is not zero if the function changes along some vector. -/
theorem mfderiv_ne_zero_iff {f : M → ℝ} {x : M} :
    mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 ↔ ∃ v, rate I f x v ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    exact h (ContinuousLinearMap.ext h0)
  · rintro ⟨v, hv⟩ h
    exact hv (DFunLike.congr_fun h v)

/-- If two functions vanish at a point and are positive at the same points nearby, then the second
does not decrease in a direction in which the first increases. -/
private theorem nonneg_of_pos {f g : E → ℝ} {A B : E →L[ℝ] ℝ} {z v : E} (hf : HasFDerivAt f A z)
    (hg : HasFDerivAt g B z) (hf0 : f z = 0) (hg0 : g z = 0)
    (h : ∀ᶠ y in 𝓝 z, g y ≤ 0 → f y ≤ 0) (hv : 0 < A v) : 0 ≤ B v := by
  by_contra! hB
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have key : ∀ {k : ℝ → ℝ} {a : ℝ}, HasDerivAt k a 0 → k 0 = 0 → 0 < a →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < k t := fun {k a} hk hk0 ha => by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hk).eventually (eventually_gt_nhds ha)
    filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1, self_mem_nhdsWithin]
      with t ht (ht0 : 0 < t)
    rw [slope_def_field, hk0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  have h1 := key (hf.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) (by simp [hf0]) hv
  have h2 := key (hg.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).neg (by simp [hg0])
    (neg_pos.2 hB)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (z + t • v) ≤ 0 → f (z + t • v) ≤ 0 :=
    (hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using h)
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  exact (ht3 (neg_pos.1 ht2).le).not_gt ht1

/-- A function of non-zero derivative increases in some direction. -/
private theorem exists_pos_of_ne_zero {A : E →L[ℝ] ℝ} (hA : A ≠ 0) : ∃ v, 0 < A v := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  rcases hv.lt_or_gt with h | h
  · exact ⟨-v, by simpa using h⟩
  · exact ⟨v, h⟩

variable [I.Boundaryless] {f g : M → ℝ} {x : M}

/-- The derivative of a function in the chart at a point is its differential there. -/
private theorem hasFDerivAt_comp_extChartAt_symm (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    HasFDerivAt (f ∘ (extChartAt I x).symm) (mfderiv I 𝓘(ℝ, ℝ) f x : E →L[ℝ] ℝ)
      (extChartAt I x x) := by
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt I x).symm)
    (mfderiv I 𝓘(ℝ, ℝ) f x : E →L[ℝ] ℝ) (range I) (extChartAt I x x) := hf.hasMFDerivAt.2
  exact h1.hasFDerivAt (by rw [I.range_eq_univ]; exact univ_mem)

/-- At a regular zero of a function each function that is positive at the same points vanishes. -/
theorem eq_zero_of_sign_eq (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hg : ContinuousAt g x)
    (hf0 : f x = 0) (hf' : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0) :
    g x = 0 := by
  refine (h.self_of_nhds.1 hf0.le).antisymm (not_lt.1 fun hlt => hf' ?_)
  refine IsLocalMax.hasFDerivAt_eq_zero (E := E) ?_ (hasFDerivAt_comp_extChartAt_symm hf)
  have h1 : ∀ᶠ y in 𝓝 x, f y ≤ 0 := by
    filter_upwards [h, hg.eventually (gt_mem_nhds hlt)] with y h1 h2 using h1.2 h2.le
  have h2 := (continuousAt_extChartAt_symm (I := I) x).eventually (by rwa [extChartAt_to_inv])
  filter_upwards [h2] with z hz
  rw [comp_apply, comp_apply, extChartAt_to_inv, hf0]
  exact hz

/-- **Two functions of a domain do not change in opposite directions** at the boundary: if the first
has a regular zero and does not decrease along a vector, neither does the second. -/
theorem rate_nonneg_of_sign_eq (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hf0 : f x = 0) (hf' : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0) {v : TangentSpace I x} (hv : 0 ≤ rate I f x v) :
    0 ≤ rate I g x v := by
  have hg0 := eq_zero_of_sign_eq hf hg.continuousAt hf0 hf' h
  have hs : ∀ᶠ z in 𝓝 (extChartAt I x x), (g ∘ (extChartAt I x).symm) z ≤ 0 →
      (f ∘ (extChartAt I x).symm) z ≤ 0 :=
    ((continuousAt_extChartAt_symm (I := I) x).eventually (by rwa [extChartAt_to_inv])).mono
      fun _ => Iff.mpr
  have hz : ∀ k : M → ℝ, (k ∘ (extChartAt I x).symm) (extChartAt I x x) = k x :=
    fun k => by rw [comp_apply, extChartAt_to_inv]
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace I x, 0 < rate I f x w := exists_pos_of_ne_zero (E := E) hf'
  have hlim : Tendsto (fun c : ℝ => rate I g x v + c * rate I g x w) (𝓝[>] 0)
      (𝓝 (rate I g x v)) := tendsto_nhdsWithin_of_tendsto_nhds <|
    (by fun_prop : Continuous fun c : ℝ => rate I g x v + c * rate I g x w).tendsto' _ _ (by simp)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have h1 : 0 < rate I f x (v + c • w) := by
    rw [rate_add_smul]
    exact add_pos_of_nonneg_of_pos hv (mul_pos hc hw)
  have h2 : 0 ≤ rate I g x (v + c • w) := nonneg_of_pos (E := E)
    (hasFDerivAt_comp_extChartAt_symm hf) (hasFDerivAt_comp_extChartAt_symm hg)
    ((hz f).trans hf0) ((hz g).trans hg0) hs h1
  rwa [rate_add_smul] at h2

/-- A vector along which one function of a domain increases at the boundary is one along which every
other function of the domain with regular zeros does. -/
theorem rate_pos_of_sign_eq (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hf0 : f x = 0) (hf' : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hg' : mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0) (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0)
    {v : TangentSpace I x} (hv : 0 < rate I f x v) : 0 < rate I g x v := by
  have hneg : ∀ k : M → ℝ, rate I k x ((-1 : ℝ) • v) = -rate I k x v := fun k =>
    ((mfderiv I 𝓘(ℝ, ℝ) k x).map_smul (-1 : ℝ) v).trans (neg_one_mul (rate I k x v))
  refine (rate_nonneg_of_sign_eq hf hg hf0 hf' h hv.le).lt_of_ne fun h0 => ?_
  have h1 := rate_nonneg_of_sign_eq hg hf (eq_zero_of_sign_eq hf hg.continuousAt hf0 hf' h) hg'
    (h.mono fun _ => Iff.symm) (v := (-1 : ℝ) • v) (by rw [hneg, ← h0, neg_zero])
  rw [hneg] at h1
  linarith

/-- Two functions with regular zeros that are positive at the same points near a given point vanish
there unless both are positive or both are negative. -/
theorem eq_zero_and_eq_zero_of_sign_eq (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (h0 : f x * g x ≤ 0)
    (hf' : f x = 0 → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (hg' : g x = 0 → mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0) : f x = 0 ∧ g x = 0 := by
  have hx := h.self_of_nhds
  rcases lt_trichotomy (f x) 0 with h1 | h1 | h1
  · have h2 : g x = 0 := le_antisymm (hx.1 h1.le) (by nlinarith)
    exact ⟨eq_zero_of_sign_eq hg hf.continuousAt h2 (hg' h2) (h.mono fun _ => Iff.symm), h2⟩
  · exact ⟨h1, eq_zero_of_sign_eq hf hg.continuousAt h1 (hf' h1) h⟩
  · exact ((hx.2 (by nlinarith)).not_gt h1).elim

/-- **Two functions with regular zeros that are positive at the same points** near a given point
increase together there unless both are positive or both are negative. -/
theorem increaseTogether_of_sign_eq (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (h0 : f x * g x ≤ 0)
    (hf' : f x = 0 → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (hg' : g x = 0 → mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0) : IncreaseTogether I {f, g} x := by
  obtain ⟨hf0, hg0⟩ := eq_zero_and_eq_zero_of_sign_eq hf hg h0 hf' hg' h
  obtain ⟨v, hv⟩ := exists_pos_of_ne_zero (E := E) (hf' hf0)
  obtain ⟨w, hw⟩ := exists_pos_of_ne_zero (E := E) (hg' hg0)
  have h1 := rate_nonneg_of_sign_eq hf hg hf0 (hf' hf0) h (v := v) (le_of_lt hv)
  have h2 := rate_nonneg_of_sign_eq hg hf hg0 (hg' hg0) (h.mono fun _ => Iff.symm) (v := w)
    (le_of_lt hw)
  refine ⟨(v + w : E), ?_⟩
  rintro k (rfl | rfl)
  · exact (add_pos_of_pos_of_nonneg hv h2).trans_eq (map_add (mfderiv I 𝓘(ℝ, ℝ) k x) v w).symm
  · exact (add_pos_of_nonneg_of_pos h1 hw).trans_eq (map_add (mfderiv I 𝓘(ℝ, ℝ) k x) v w).symm

omit [I.Boundaryless] in
/-- Sets carried to each other one after another. -/
theorem IsotopicSets.trans {A B C : Set M} (h : IsotopicSets I A B) (h' : IsotopicSets I B C) :
    IsotopicSets I A C := by
  obtain ⟨ψ, hψ, rfl⟩ := h
  obtain ⟨φ, hφ, rfl⟩ := h'
  exact ⟨_, hψ.trans hφ contDiff_id contDiff_id rfl rfl, image_comp (φ 1) (ψ 1) A⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- The points at which finitely many smooth functions increase together form an open set. -/
theorem isOpen_increaseTogether {s : Set (M → ℝ)} (hs : s.Finite)
    (h : ∀ f ∈ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : IsOpen {x | IncreaseTogether I s x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨v, hv⟩ => ?_
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq x v
  have h1 : ∀ᶠ y in 𝓝 x, ∀ f ∈ s, 0 < rate I f y (X y) :=
    (eventually_all_finite hs).2 fun f hf =>
      (contMDiffAt_mfderiv_apply (h f hf x) (hX x)).continuousAt.eventually (lt_mem_nhds (hv f hf))
  exact h1.mono fun y hy => ⟨X y, hy⟩

/-- Isotopies can be reversed. -/
theorem IsotopicSets.symm {A B : Set M} (h : IsotopicSets I A B) : IsotopicSets I B A := by
  obtain ⟨ψ, hψ, rfl⟩ := h
  exact ⟨fun t => (ψ t).symm, hψ.symm, (ψ 1).toEquiv.symm_image_image A⟩

/-- **Domains of functions that increase together are isotopic**: it is enough that two functions
increase in a common direction at each point at which they do not have the same sign. -/
theorem isotopicSets_of_increaseTogether [CompactSpace M] (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (h : ∀ x, f x * g x ≤ 0 → IncreaseTogether I {f, g} x) :
    IsotopicSets I {x | f x ≤ 0} {x | g x ≤ 0} := by
  let F : ℝ → M → ℝ := fun t x => (1 - t) * f x + t * g x
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F) :=
    ((contMDiff_const.sub contMDiff_fst).mul (hf.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hg.comp contMDiff_snd))
  obtain ⟨ψ, hψ, h0, -, hψF⟩ := exists_diffeomorph_family_keeping_levels (I := I) hF
    (isClosed_singleton (x := (0 : ℝ))) (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
    fun t ht x hx h0 => by
      have hx' : (1 - t) * f x + t * g x = 0 := hx
      obtain ⟨v, hv⟩ := h x (by
        rcases ht.1.eq_or_lt with rfl | h3
        · simp [show f x = 0 by simpa using hx']
        · by_contra! hlt
          rcases mul_pos_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · nlinarith [mul_pos h3 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
          · nlinarith [mul_neg_of_pos_of_neg h3 h2, mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.2 ht.2) h1.le])
      let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
      let B : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) g x
      have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (F t) x ((1 - t) • A + t • B : E →L[ℝ] ℝ) :=
        ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (1 - t)).add
          ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul t)
      have h2 : (1 - t) * A v + t * B v = 0 := DFunLike.congr_fun (h1.mfderiv.symm.trans h0) v
      have h3 : 0 < A v := hv f (mem_insert _ _)
      have h4 : 0 < B v := hv g (mem_insert_of_mem _ rfl)
      rcases ht.1.eq_or_lt with rfl | h5
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h2
        exact h3.ne' h2
      · nlinarith [mul_pos h5 h4, mul_nonneg (sub_nonneg.2 ht.2) h3.le]
  refine ⟨ψ, ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩,
    ?_⟩
  rw [image_eq_preimage_of_inverse (ψ 1).symm_apply_apply (ψ 1).apply_symm_apply]
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, ψ 1 x = y := ⟨_, (ψ 1).apply_symm_apply y⟩
  have h1 := (hψF 1 (right_mem_Icc.2 zero_le_one) 0 rfl x).2.1
  have h2 : F 1 (ψ 1 x) = g (ψ 1 x) := by simp [F]
  have h3 : F 0 x = f x := by simp [F]
  rw [h2, h3] at h1
  rw [mem_preimage, (ψ 1).symm_apply_apply]
  exact h1.symm

end Manifold
