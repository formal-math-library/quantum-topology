import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A box at a non-degenerate critical point

Near a non-degenerate critical point a function is concave along a maximal negative subspace of
the Hessian and convex along a maximal positive one. So the critical point has a small
contractible neighbourhood whose part below the critical value has trivial first homology unless
the index is two, and cyclic first homology then. No normal form of the function is used.
-/

noncomputable section

open Set Filter Metric Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of a real variable with derivative zero at the left end and non-negative second
derivative does not decrease, and strictly increases when that is positive. -/
theorem le_of_deriv2_nonneg {φ φ' φ'' : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) (h0 : φ' 0 = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ'' t) :
    φ 0 ≤ φ 1 ∧ ((∀ t ∈ Icc (0 : ℝ) 1, 0 < φ'' t) → φ 0 < φ 1) := by
  have hm : MonotoneOn φ' (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (h' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h' t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hnn t (interior_subset ht)
  refine ⟨monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ h0 ▸ hm (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one, fun hpos ↦ ?_⟩
  have hs : StrictMonoOn φ' (Icc 0 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (h' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h' t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ hpos t (interior_subset ht)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).hasDerivWithinAt) (fun t ht ↦ ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
  exact h0 ▸ hs (left_mem_Icc.2 zero_le_one) (interior_subset ht) ht'.1

section Line

variable {G : E → ℝ} {q w : E} {S : Set E}

/-- The first two derivatives along a segment. -/
theorem hasDerivAt_line (hG : ∀ y ∈ S, ContDiffAt ℝ 2 G y)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, q + t • w ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ G (q + s • w)) (fderiv ℝ G (q + t • w) w) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (q + s • w) w)
        (fderiv ℝ (fderiv ℝ G) (q + t • w) w w) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ q + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add q
  have h := hG _ (hseg t ht)
  refine ⟨(h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline, ?_⟩
  have h2 := ((h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp _ h2).comp_hasDerivAt t hline

/-- A second derivative non-negative along a segment makes the values below the larger end. -/
theorem le_max_of_deriv2_nonneg (hG : ∀ y ∈ S, ContDiffAt ℝ 2 G y)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, q + t • w ∈ S)
    (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ fderiv ℝ (fderiv ℝ G) (q + t • w) w w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G (q + t • w) ≤ max (G q) (G (q + w)) := by
  have hc : ConvexOn ℝ (Icc (0 : ℝ) 1) fun s ↦ G (q + s • w) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hasDerivAt_line hG hseg hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_line hG hseg (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs ↦ (hasDerivAt_line hG hseg (interior_subset hs)).2.hasDerivWithinAt)
      fun s hs ↦ hnn s (interior_subset hs)
  simpa using hc.le_max_of_mem_Icc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ht

end Line

/-- Coordinates in which a symmetric non-degenerate form is negative on the first factor and
positive on the second. -/
theorem exists_split_of_nondegenerate [FiniteDimensional ℝ E] (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u v, H u v = H v u) (hnd : ∀ u, (∀ v, H u v = 0) → u = 0) {k : ℕ}
    (hk : sigNeg (LinearMap.BilinMap.toQuadraticMap H.toLinearMap₁₂) = k) :
    ∃ (P : Submodule ℝ E) (L : (EuclideanSpace ℝ (Fin k) × P) ≃L[ℝ] E),
      (∀ v, v ≠ 0 → H (L (v, 0)) (L (v, 0)) < 0) ∧ ∀ w, w ≠ 0 → 0 < H (L (0, w)) (L (0, w)) := by
  subst hk
  set Q := LinearMap.BilinMap.toQuadraticMap H.toLinearMap₁₂
  have hQ : ∀ v, Q v = H v v := fun v ↦ rfl
  obtain ⟨N, hN, hNd⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  obtain ⟨P, hP, hPd⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hrad : Q.radical = ⊥ := (Submodule.eq_bot_iff _).2 fun m hm ↦ hnd m fun v ↦ by
    have h := LinearMap.congr_fun hm.2 v
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ, map_add, add_apply,
      LinearMap.zero_apply, hsymm v m] at h
    linarith
  have hd : Disjoint N P := Submodule.disjoint_def.2 fun x hx hx' ↦ by
    by_contra h0
    have h1 := hNd ⟨x, hx⟩ (by simpa using h0)
    have h2 := hPd ⟨x, hx'⟩ (by simpa using h0)
    simp only [QuadraticMap.restrict_apply, neg_apply, Left.neg_pos_iff] at h1 h2
    linarith
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hrad, finrank_bot, add_zero, ← hN, ← hP] at hsum
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq N P
  rw [hd.eq_bot, finrank_bot, add_zero] at hsup
  have hc : IsCompl N P := ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq (by omega))⟩
  let e : EuclideanSpace ℝ (Fin (sigNeg Q)) ≃ₗ[ℝ] N :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, hN])
  refine ⟨P, ((e.prodCongr (LinearEquiv.refl ℝ P)).trans
    (N.prodEquivOfIsCompl P hc)).toContinuousLinearEquiv, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · have := hNd (e v) (by simpa using hv)
    simpa [QuadraticMap.restrict_apply, hQ] using this
  · have := hPd w hw
    simpa [QuadraticMap.restrict_apply, hQ] using this

/-- At a non-degenerate critical point, in suitable coordinates, a small box is a saddle. -/
theorem exists_isBoxSaddle [FiniteDimensional ℝ E] {G : E → ℝ} {p : E} (hG : ContDiffAt ℝ 2 G p)
    (h0 : fderiv ℝ G p = 0) (hnd : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ G) p u v = 0) → u = 0)
    {k : ℕ} (hk : sigNeg (LinearMap.BilinMap.toQuadraticMap
      (fderiv ℝ (fderiv ℝ G) p).toLinearMap₁₂) = k) {O : Set E} (hO : O ∈ 𝓝 p) :
    ∃ (P : Submodule ℝ E) (L : (EuclideanSpace ℝ (Fin k) × P) ≃L[ℝ] E) (r : ℝ),
      0 < r ∧ (∀ z ∈ ball 0 r ×ˢ ball 0 r, p + L z ∈ O) ∧
        IsBoxSaddle (fun z ↦ G (p + L z)) r (G p) := by
  set H := fderiv ℝ (fderiv ℝ G) p
  obtain ⟨P, L, hneg, hpos⟩ := exists_split_of_nondegenerate H
    (fun u v ↦ hG.isSymmSndFDerivAt (by simp) u v) hnd hk
  let ι₁ := L.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ P)
  let ι₂ := L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ P)
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ G)) p :=
    ((hG.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  have ev1 : ∀ᶠ q in 𝓝 p, ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ G) q (ι₁ v) (ι₁ v) < 0 := by
    filter_upwards [hcont.neg.eventually (eventually_forall_pos_apply (L := ι₁) (H₀ := -H)
      fun v hv ↦ by simpa [ι₁] using hneg v hv)] with q hq v hv
    simpa using hq v hv
  have ev2 : ∀ᶠ q in 𝓝 p, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) q (ι₂ v) (ι₂ v) :=
    hcont.eventually (eventually_forall_pos_apply (L := ι₂) fun v hv ↦ by simpa [ι₂] using hpos v hv)
  have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin k) × P), p + L z ∈ O ∧
      ContDiffAt ℝ 2 G (p + L z) ∧
      (∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ G) (p + L z) (ι₁ v) (ι₁ v) < 0) ∧
      ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) (p + L z) (ι₂ v) (ι₂ v) := by
    have ht : Tendsto (fun z ↦ p + L z) (𝓝 0) (𝓝 p) := by
      simpa using (continuous_const.add L.continuous).tendsto
        (0 : EuclideanSpace ℝ (Fin k) × P) (f := fun z ↦ p + L z)
    exact ht.eventually
      ((eventually_mem_set.2 hO).and ((hG.eventually (by simp)).and (ev1.and ev2)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hb : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r ×ˢ ball (0 : P) r, z ∈ ball 0 r :=
    fun z hz ↦ by rwa [← Prod.mk_zero_zero, ← ball_prod_same]
  have hmem : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ∀ y ∈ ball (0 : P) r,
      ∀ t ∈ Icc (0 : ℝ) 1,
      ((t • x, (0 : P)) ∈ ball (0 : EuclideanSpace ℝ (Fin k) × P) r ∧
        (x, t • y) ∈ ball (0 : EuclideanSpace ℝ (Fin k) × P) r) := fun x hx y hy t ht ↦
    ⟨hb _ ⟨(convex_ball _ r).smul_mem_of_zero_mem (mem_ball_self hr) hx ht, mem_ball_self hr⟩,
      hb _ ⟨hx, (convex_ball _ r).smul_mem_of_zero_mem (mem_ball_self hr) hy ht⟩⟩
  have hS : ∀ q ∈ (fun z ↦ p + L z) '' ball 0 r, ContDiffAt ℝ 2 G q := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball z hz).2.1
  refine ⟨P, L, r, hr, fun z hz ↦ (hball z (hb z hz)).1, hr, fun x hx hx0 ↦ ?_, fun y hy ↦ ?_,
    fun x hx y hy t ht ↦ ?_⟩
  · have e : ∀ t : ℝ, p + t • ι₁ x = p + L (t • x, 0) := fun t ↦ by simp [ι₁, ← map_smul]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • ι₁ x ∈ (fun z ↦ p + L z) '' ball 0 r := fun t ht ↦
      ⟨_, (hmem x hx 0 (mem_ball_self hr) t ht).1, (e t).symm⟩
    have hneg' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < -(fderiv ℝ (fderiv ℝ G) (p + t • ι₁ x) (ι₁ x) (ι₁ x)) :=
      fun t ht ↦ by
        rw [Left.neg_pos_iff, e]
        exact (hball _ (hmem x hx 0 (mem_ball_self hr) t ht).1).2.2.1 x hx0
    have := (le_of_deriv2_nonneg (φ := fun t ↦ -G (p + t • ι₁ x))
      (fun t ht ↦ (hasDerivAt_line hS hseg ht).1.neg)
      (fun t ht ↦ (hasDerivAt_line hS hseg ht).2.neg) (by simp [h0])
      fun t ht ↦ (hneg' t ht).le).2 hneg'
    simpa [e, ι₁] using this
  · have e : ∀ t : ℝ, p + t • ι₂ y = p + L (0, t • y) := fun t ↦ by simp [ι₂, ← map_smul]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • ι₂ y ∈ (fun z ↦ p + L z) '' ball 0 r := fun t ht ↦
      ⟨_, (hmem 0 (mem_ball_self hr) y hy t ht).2, (e t).symm⟩
    have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ fderiv ℝ (fderiv ℝ G) (p + t • ι₂ y) (ι₂ y) (ι₂ y) :=
      fun t ht ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · simp
        rw [e]
        exact ((hball _ (hmem 0 (mem_ball_self hr) y hy t ht).2).2.2.2 y hy0).le
    have := (le_of_deriv2_nonneg (φ := fun t ↦ G (p + t • ι₂ y))
      (fun t ht ↦ (hasDerivAt_line hS hseg ht).1) (fun t ht ↦ (hasDerivAt_line hS hseg ht).2)
      (by simp [h0]) hnn).1
    simpa [e, ι₂] using this
  · have e : ∀ t : ℝ, (p + L (x, 0)) + t • ι₂ y = p + L (x, t • y) := fun t ↦ by
      rw [add_assoc]; simp [ι₂, ← map_smul, ← map_add]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        (p + L (x, 0)) + t • ι₂ y ∈ (fun z ↦ p + L z) '' ball 0 r := fun t ht ↦
      ⟨_, (hmem x hx y hy t ht).2, (e t).symm⟩
    have hnn : ∀ t ∈ Icc (0 : ℝ) 1,
        0 ≤ fderiv ℝ (fderiv ℝ G) ((p + L (x, 0)) + t • ι₂ y) (ι₂ y) (ι₂ y) := fun t ht ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · simp
        rw [e]
        exact ((hball _ (hmem x hx y hy t ht).2).2.2.2 y hy0).le
    have := le_max_of_deriv2_nonneg hS hseg hnn ht
    have e1 := e 1
    rw [one_smul, one_smul] at e1
    rw [e, e1, max_comm] at this
    exact this

/-- A critical point has a contractible neighbourhood whose part below the critical value has
trivial first homology, or cyclic first homology when the index is two. -/
theorem exists_criticalBox [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℝ}
    {x : M} (hx : IsNondegenerateCriticalPoint I g x) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ContractibleSpace V ∧
      (hessianIndex I g x ≠ 2 → Subsingleton (ReducedHomology ↥({y | g y < g x} ∩ V) 1)) ∧
      (hessianIndex I g x = 2 → IsAddCyclic (ReducedHomology ↥({y | g y < g x} ∩ V) 1)) := by
  set φ := extChartAt I x
  set p := φ x
  have hint := hx.1
  have htarget : φ.target ∈ 𝓝 p := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hint)] at this
  have hO' : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 p :=
    inter_mem htarget ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by simpa [φ, p, extChartAt_to_inv] using hO))
  obtain ⟨P, L, r, hr, hbox, hsaddle⟩ := exists_isBoxSaddle
    (contDiffAt_comp_extChartAt_symm hint hx.2.1)
    ((isCriticalPoint_iff_fderiv_eq_zero hint (hx.2.1.mdifferentiableAt (by simp))).1 hx.2.2.1)
    hx.2.2.2 (k := hessianIndex I g x) rfl hO'
  have hc : (g ∘ φ.symm) p = g x := by simp [φ, p]
  set box := ball (0 : EuclideanSpace ℝ (Fin (hessianIndex I g x))) r ×ˢ ball (0 : P) r
  let coord : M → EuclideanSpace ℝ (Fin (hessianIndex I g x)) × P := fun y ↦ L.symm (φ y - p)
  have hcoord : ContinuousOn coord φ.source :=
    L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt x).sub continuousOn_const)
  set V := φ.source ∩ coord ⁻¹' box
  have hback : ∀ z ∈ box, φ.symm (p + L z) ∈ V ∧ coord (φ.symm (p + L z)) = z := fun z hz ↦ by
    have e : coord (φ.symm (p + L z)) = z := by
      show L.symm (φ (φ.symm (p + L z)) - p) = z
      rw [φ.right_inv (hbox z hz).1, add_sub_cancel_left]
      exact L.symm_apply_apply z
    exact ⟨⟨φ.map_target (hbox z hz).1, show coord _ ∈ box from e.symm ▸ hz⟩, e⟩
  have hfore : ∀ y ∈ V, φ.symm (p + L (coord y)) = y := fun y hy ↦ by
    show φ.symm (p + L (L.symm (φ y - p))) = y
    erw [L.apply_symm_apply]
    rw [add_sub_cancel, φ.left_inv hy.1]
  have hsymm : ContinuousOn (fun z ↦ φ.symm (p + L z)) box :=
    (continuousOn_extChartAt_symm x).comp (continuous_const.add L.continuous).continuousOn
      fun z hz ↦ (hbox z hz).1
  let e : ↥V ≃ₜ ↥box :=
    { toFun := fun y ↦ ⟨coord y, y.2.2⟩
      invFun := fun z ↦ ⟨φ.symm (p + L z), (hback z z.2).1⟩
      left_inv := fun y ↦ Subtype.ext (hfore y y.2)
      right_inv := fun z ↦ Subtype.ext (hback z z.2).2
      continuous_toFun := ((hcoord.mono inter_subset_left).domRestrict).subtype_mk _
      continuous_invFun := hsymm.domRestrict.subtype_mk _ }
  let eg : ↥({y | g y < g x} ∩ V) ≃ₜ
      ↥(boxSublevel (fun z ↦ (g ∘ φ.symm) (p + L z)) r ((g ∘ φ.symm) p)) :=
    { toFun := fun y ↦ ⟨coord y, y.2.2.2, by
        show g (φ.symm (p + L (coord y))) < _
        rw [hfore y y.2.2, hc]
        exact y.2.1⟩
      invFun := fun z ↦ ⟨φ.symm (p + L z), hc ▸ z.2.2, (hback z z.2.1).1⟩
      left_inv := fun y ↦ Subtype.ext (hfore y y.2.2)
      right_inv := fun z ↦ Subtype.ext (hback z z.2.1).2
      continuous_toFun :=
        ((hcoord.mono (inter_subset_right.trans inter_subset_left)).domRestrict).subtype_mk _
      continuous_invFun := (hsymm.mono fun z hz ↦ hz.1).domRestrict.subtype_mk _ }
  let er := reducedEquivOfHomotopyEquiv eg.toHomotopyEquiv 1
  refine ⟨V,
    hcoord.isOpen_inter_preimage (isOpen_extChartAt_source x) (isOpen_ball.prod isOpen_ball),
    ⟨mem_extChartAt_source x, ?_⟩, fun y hy ↦ ?_, ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · simp [coord, p, box, hr]
  · have := (hbox _ hy.2).2
    rwa [mem_preimage, hfore y hy] at this
  · have : ContractibleSpace box := ((convex_ball _ r).prod (convex_ball _ r)).contractibleSpace
      ⟨0, mem_ball_self hr, mem_ball_self hr⟩
    exact e.contractibleSpace
  · have := hsaddle.subsingleton_reducedHomology (i := 1) (fun h ↦ hk h.symm)
    exact er.injective.subsingleton
  · have := hsaddle.isAddCyclic_reducedHomology (m := 1) hk.symm
    exact er.symm.isAddCyclic.1 this

end Canon

end
