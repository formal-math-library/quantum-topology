import Canon.Other.Proofs.Knot.SeifertSurface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The set of points of a Seifert surface

A Seifert surface is path connected, and for small positive amounts its push-off misses it.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix Topology
open Set Filter Metric

namespace Canon

/-- If near `x` a set is the preimage of a convex set under a map with invertible derivative, the
nearby points of the set are joined to `x` inside the set. -/
lemma eventually_joinedIn_of_preimage_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A U C : Set E} {g : E → E} {x : E} (hU : IsOpen U) (hxU : x ∈ U)
    (hxA : x ∈ A) (hg : ContDiffAt ℝ 1 g x) (hinj : Function.Injective (fderiv ℝ g x))
    (hC : Convex ℝ C) (hA : A ∩ U = {y ∈ U | g y ∈ C}) :
    ∀ᶠ y in 𝓝 x, y ∈ A → JoinedIn A x y := by
  let L : E ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
  have hd : HasFDerivAt g (L : E →L[ℝ] E) x := by
    rw [show (L : E →L[ℝ] E) = fderiv ℝ g x from ContinuousLinearMap.ext fun v => rfl]
    exact (hg.differentiableAt one_ne_zero).hasFDerivAt
  set φ := (hg.toOpenPartialHomeomorph g hd one_ne_zero).restrOpen U hU with hφ
  have hcoe : ⇑φ = g := rfl
  have hxs : x ∈ φ.source := by
    rw [hφ, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hg.mem_toOpenPartialHomeomorph_source hd one_ne_zero, hxU⟩
  have hsU : φ.source ⊆ U := by
    rw [hφ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hxs)
  have hgx : g x ∈ ball (g x) r ∩ C :=
    ⟨mem_ball_self hr, ((Set.ext_iff.1 hA x).1 ⟨hxA, hxU⟩).2⟩
  have hev : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ g y ∈ ball (g x) r :=
    Filter.Eventually.and (φ.open_source.mem_nhds hxs)
      ((hg.continuousAt).preimage_mem_nhds (ball_mem_nhds _ hr))
  filter_upwards [hev] with y hy hyA
  have hgy : g y ∈ ball (g x) r ∩ C := ⟨hy.2, ((Set.ext_iff.1 hA y).1 ⟨hyA, hsU hy.1⟩).2⟩
  have hpc : IsPathConnected (φ.symm '' (ball (g x) r ∩ C)) :=
    (((convex_ball _ r).inter hC).isPathConnected ⟨_, hgx⟩).image'
      (φ.continuousOn_symm.mono fun z hz => hball hz.1)
  have hsub : φ.symm '' (ball (g x) r ∩ C) ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    have hs := φ.map_target (hball hz.1)
    have hgz : g (φ.symm z) = z := φ.right_inv (hball hz.1)
    exact ((Set.ext_iff.1 hA _).2 ⟨hsU hs, by rw [hgz]; exact hz.2⟩).1
  have hx' : φ.symm (g x) = x := φ.left_inv hxs
  have hy' : φ.symm (g y) = y := φ.left_inv hy.1
  exact (hpc.joinedIn x ⟨_, hgx, hx'⟩ y ⟨_, hgy, hy'⟩).mono hsub

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Near each of its points the surface lies in the zero set of a function that increases along
the normal. -/
lemma exists_increasing_function {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F.carrier) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ x ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ y ∈ F.carrier, y ∈ U → f y = 0) ∧ 0 < fderiv ℝ f x (F.normal x) := by
  by_cases h : x ∈ L.image
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, hU, hxU, f, g, hf, -, he, -, hd, -, -⟩ := F.exists_boundary_chart i t
    exact ⟨U, hU, hxU, f, hf, fun y hy hyU => ((Set.ext_iff.1 he y).1 ⟨hy, hyU⟩).2.1, hd⟩
  · obtain ⟨U, hU, hxU, f, hf, he, hd, -⟩ := F.exists_chart x hx h
    exact ⟨U, hU, hxU, f, hf, fun y hy hyU => ((Set.ext_iff.1 he y).1 ⟨hy, hyU⟩).2, hd⟩

/-- For all small positive amounts the push-off of the surface misses the surface. -/
theorem eventually_pushOff_notMem :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier := by
  refine F.isCompact.induction_on (p := fun s => ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ s,
      F.pushOff ε p ∉ F.carrier) (Eventually.of_forall fun ε p hp => hp.elim)
    (fun s t hst ht => ht.mono fun ε h p hp => h p (hst hp))
    (fun s t hs ht => (hs.and ht).mono fun ε h p hp => hp.elim (h.1 p) (h.2 p)) fun x hx => ?_
  obtain ⟨U, hU, hxU, f, hf, hzero, hd⟩ := F.exists_increasing_function hx
  have hcd : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ f z.1 z.2) (U ×ˢ univ) :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuousOn_fst fun z hz =>
      hz.1).clm_apply
      continuousOn_snd
  have hev := (hcd.continuousAt ((hU.prod isOpen_univ).mem_nhds
    (show (x, F.normal x) ∈ U ×ˢ univ from ⟨hxU, trivial⟩))).eventually_const_lt hd
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hxU) hP)
  refine ⟨F.carrier ∩ (ball x (δ / 2) ∩ {p | Q (F.normal p)}), ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ (half_pos hδ))) ((F.continuousOn_normal x hx) hQ))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε
  rintro p ⟨hp, hpb, hpQ⟩ hout
  have hmem : ∀ s ∈ Icc (0 : ℝ) ε, p + s • F.normal p ∈ ball x δ := fun s hs => by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖s • F.normal p‖ = s := by
      rw [norm_smul, F.norm_normal p hp, mul_one, Real.norm_of_nonneg hs.1]
    have h2 := mem_ball_iff_norm.1 hpb
    calc ‖p + s • F.normal p - x‖ = ‖p - x + s • F.normal p‖ := by rw [add_sub_right_comm]
      _ ≤ ‖p - x‖ + s := (norm_add_le _ _).trans (by rw [h1])
      _ < δ := by linarith [hs.2, hε.2]
  have hder : ∀ s ∈ Icc (0 : ℝ) ε, HasDerivAt (fun s => f (p + s • F.normal p))
      (fderiv ℝ f (p + s • F.normal p) (F.normal p)) s := fun s hs => by
    have hl : HasDerivAt (fun s : ℝ => p + s • F.normal p) (F.normal p) s := by
      simpa using ((hasDerivAt_id s).smul_const (F.normal p)).const_add p
    exact ((hf.contDiffAt (hU.mem_nhds (hball (hmem s hs)).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hl
  have hmono : StrictMonoOn (fun s => f (p + s • F.normal p)) (Icc 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hder s hs').deriv]
    exact hPQ (hball (hmem s hs')).2 hpQ
  have h := hmono (left_mem_Icc.2 hε.1.le) (right_mem_Icc.2 hε.1.le) hε.1
  simp only [zero_smul, add_zero] at h
  have h0 : p ∈ U := (hball (by simpa using hmem 0 (left_mem_Icc.2 hε.1.le))).1
  have h1 : F.pushOff ε p ∈ U := (hball (hmem ε (right_mem_Icc.2 hε.1.le))).1
  rw [hzero p hp h0, show p + ε • F.normal p = F.pushOff ε p from rfl, hzero _ hout h1] at h
  exact lt_irrefl _ h

/-- Near each point of the surface the points of the surface are joined to it inside it. -/
lemma eventually_joinedIn {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F.carrier) :
    ∀ᶠ y in 𝓝 x, y ∈ F.carrier → JoinedIn F.carrier x y := by
  set n := F.normal x with hn
  have hnn : ⟪n, n⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, F.norm_normal x hx, one_pow]
  have hker : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ v, ⟪n, v⟫ = 0 → fderiv ℝ f x v = 0) →
        ∀ v, fderiv ℝ f x v = ⟪n, v⟫ * fderiv ℝ f x n := fun {f} hf v => by
    have h := hf (v - ⟪n, v⟫ • n) (by rw [inner_sub_right, real_inner_smul_right, hnn]; ring)
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  by_cases hxL : x ∈ L.image
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
    obtain ⟨U, hU, hxU, f, h, hf, hh, he, -, hd, hperp, hdh⟩ := F.exists_boundary_chart i t
    set x := L.curve i t
    set m : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp (deriv (L.curve i) t))
    have hnm : ⟪n, m⟫ = (0 : ℝ) := by
      rw [PiLp.inner_apply]
      simp [m, crossProduct, Fin.sum_univ_three]
      ring
    have hm0 : m ≠ 0 := fun e => by rw [e, map_zero] at hdh; exact lt_irrefl _ hdh
    set μ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (‖m‖ ^ 2)⁻¹ • innerSL ℝ m with hμ
    have hμm : μ m = 1 := by
      simp [hμ, hm0]
    have hμn : μ n = 0 := by simp [hμ, real_inner_comm n m, hnm]
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      y + (f y - ⟪n, y⟫) • n + (h y - μ y) • m
    have hfd : HasFDerivAt g (ContinuousLinearMap.id ℝ _ +
        (fderiv ℝ f x - innerSL ℝ n).smulRight n + (fderiv ℝ h x - μ).smulRight m) x :=
      ((hasFDerivAt_id x).add (((((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt
        (by simp)).hasFDerivAt).sub (innerSL ℝ n).hasFDerivAt).smul_const n)).add
        (((((hh.contDiffAt (hU.mem_nhds hxU)).differentiableAt
          (by simp)).hasFDerivAt).sub μ.hasFDerivAt).smul_const m)
    refine eventually_joinedIn_of_preimage_convex (g := g)
      (C := {z | ⟪n, z⟫ = 0 ∧ 0 ≤ μ z}) hU hxU hx ?_ ?_ ?_ ?_
    · have h1 := hf.contDiffAt (hU.mem_nhds hxU)
      have h2 := hh.contDiffAt (hU.mem_nhds hxU)
      exact ((contDiffAt_id.add (((h1.of_le (by simp)).sub
        (innerSL ℝ n).contDiff.contDiffAt).smul contDiffAt_const)).add
        (((h2.of_le (by simp)).sub μ.contDiff.contDiffAt).smul contDiffAt_const))
    · rw [hfd.fderiv, injective_iff_map_eq_zero]
      intro v hv
      simp only [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, sub_apply,
        innerSL_apply_apply] at hv
      have h1 := congrArg (fun w => ⟪n, w⟫) hv
      simp only [inner_add_right, real_inner_smul_right, hnn, hnm, inner_zero_right] at h1
      have hfv : fderiv ℝ f x v = 0 := by linarith
      have hnv : ⟪n, v⟫ = (0 : ℝ) := by
        have := hker hperp v
        rw [hfv] at this
        exact (mul_eq_zero.1 this.symm).resolve_right hd.ne'
      rw [hfv, hnv, sub_zero, zero_smul, add_zero] at hv
      have hhv : fderiv ℝ h x v = 0 := by
        have h2 := congrArg μ hv
        simp only [map_add, map_smul, smul_eq_mul, hμm, map_zero] at h2
        linarith
      rw [hhv, zero_sub] at hv
      have hv' : v = μ v • m := by
        rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hv; exact hv
      have h3 := congrArg (fderiv ℝ h x) hv'
      rw [hhv, map_smul, smul_eq_mul] at h3
      rw [hv', (mul_eq_zero.1 h3.symm).resolve_right hdh.ne', zero_smul]
    · exact (convex_hyperplane (innerSL ℝ n).isLinear 0).inter
        (convex_halfSpace_ge μ.isLinear 0)
    · have h1 : ∀ y, ⟪n, g y⟫ = f y := fun y => by
        simp only [g, inner_add_right, real_inner_smul_right, hnn, hnm]; ring
      have h2 : ∀ y, μ (g y) = h y := fun y => by
        simp only [g, map_add, map_smul, hμm, hμn, smul_eq_mul]; ring
      rw [he]
      simp only [mem_ofPred_eq, h1, h2]
  · obtain ⟨U, hU, hxU, f, hf, he, hd, hperp⟩ := F.exists_chart x hx hxL
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      y + (f y - ⟪n, y⟫) • n
    have hfd : HasFDerivAt g (ContinuousLinearMap.id ℝ _ +
        (fderiv ℝ f x - innerSL ℝ n).smulRight n) x :=
      (hasFDerivAt_id x).add (((((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt
        (by simp)).hasFDerivAt).sub (innerSL ℝ n).hasFDerivAt).smul_const n)
    refine eventually_joinedIn_of_preimage_convex (g := g)
      (C := {z | ⟪n, z⟫ = 0}) hU hxU hx ?_ ?_ ?_ ?_
    · exact contDiffAt_id.add ((((hf.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)).sub
        (innerSL ℝ n).contDiff.contDiffAt).smul contDiffAt_const)
    · rw [hfd.fderiv, injective_iff_map_eq_zero]
      intro v hv
      simp only [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, sub_apply,
        innerSL_apply_apply] at hv
      have h1 := congrArg (fun w => ⟪n, w⟫) hv
      simp only [inner_add_right, real_inner_smul_right, hnn, inner_zero_right] at h1
      have hfv : fderiv ℝ f x v = 0 := by linarith
      have hnv : ⟪n, v⟫ = (0 : ℝ) := by
        have := hker hperp v
        rw [hfv] at this
        exact (mul_eq_zero.1 this.symm).resolve_right hd.ne'
      simpa [hfv, hnv] using hv
    · exact convex_hyperplane (innerSL ℝ n).isLinear 0
    · have h1 : ∀ y, ⟪n, g y⟫ = f y := fun y => by
        simp only [g, inner_add_right, real_inner_smul_right, hnn]; ring
      rw [he]
      simp only [mem_ofPred_eq, h1]

/-- A Seifert surface is path connected. -/
theorem pathConnectedSpace_carrier : PathConnectedSpace F.carrier := by
  obtain ⟨x₀, hx₀⟩ := F.isConnected.nonempty
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨x₀, hx₀, fun {y} hy => ?_⟩
  refine F.isConnected.isPreconnected.induction₂ (fun a b => JoinedIn F.carrier a b)
    (fun a ha => ?_) (fun a b c _ _ _ => JoinedIn.trans) (fun a b _ _ => JoinedIn.symm) hx₀ hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (F.eventually_joinedIn ha), self_mem_nhdsWithin]
    with b hb hmem using hb hmem

end SeifertSurface

end Canon
