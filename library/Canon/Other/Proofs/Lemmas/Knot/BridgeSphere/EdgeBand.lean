import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialField
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The band of an edge

An edge is a band of the sphere without critical point between the levels of its ends. A field
tangent to the spheres about the origin follows it, so it is connected between any two levels, and
its closure has more of each end level than the saddle there.

## Main definitions

* `Canon.BridgeSphere.levelGrad`, `Canon.BridgeSphere.crossingField`: the field along the levels
  that, added to the unit position, keeps a function.

## Main results

* `Canon.BridgeSphere.IsEdge.mem_of_follows`;
* `Canon.BridgeSphere.IsEdge.isPreconnected_band`;
* `Canon.BridgeSphere.exists_ne_mem_closure_level`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace Manifold
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The field -/

/-- The differential of `F` as a vector, its part tangent to the sphere about the origin, times
`‖y‖ ^ 2`. -/
def levelGrad (F : E → ℝ) (y : E) : E :=
  tangential y (∑ i : Fin 3, fderiv ℝ F y (EuclideanSpace.single i 1) • EuclideanSpace.single i 1)

/-- The field tangent to the spheres about the origin that, added to the unit position, keeps
`F`. -/
def crossingField (F : E → ℝ) (y : E) : E :=
  (-(fderiv ℝ F y y / ‖y‖) / fderiv ℝ F y (levelGrad F y)) • levelGrad F y

variable {F : E → ℝ} {y : E}

/-- The field is tangent to the spheres about the origin. -/
lemma inner_crossingField (F : E → ℝ) (y : E) : ⟪y, crossingField F y⟫ = 0 := by
  simp [crossingField, levelGrad, inner_smul_right, inner_tangential]

/-- Where `F` is regular on the sphere about the origin, it rises along its tangential
differential. -/
lemma fderiv_levelGrad_pos (hy : y ≠ 0) (h : ∃ v, ⟪y, v⟫ = 0 ∧ fderiv ℝ F y v ≠ 0) :
    0 < fderiv ℝ F y (levelGrad F y) := by
  obtain ⟨v, hv, hne⟩ := h
  set n : E := ∑ i : Fin 3, fderiv ℝ F y (EuclideanSpace.single i 1) • EuclideanSpace.single i 1
  have hn : ∀ u, fderiv ℝ F y u = ⟪n, u⟫ := fun u => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
    simp [n, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  set T := levelGrad F y
  have hT : T = ‖y‖ ^ 2 • n - ⟪y, n⟫ • y := rfl
  have hTy : ⟪y, T⟫ = 0 := inner_tangential y n
  have hyy : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  have h1 : ⟪T, v⟫ = ‖y‖ ^ 2 * fderiv ℝ F y v := by
    rw [hT, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, mul_zero, sub_zero, hn]
  have hT0 : T ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left, eq_comm, mul_eq_zero, or_iff_right hyy.ne'] at h1
    exact hne h1
  have h2 : ‖T‖ ^ 2 = ‖y‖ ^ 2 * fderiv ℝ F y T := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hT]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hTy, mul_zero, sub_zero, hn]
  exact pos_of_mul_pos_right (h2 ▸ pow_pos (norm_pos_iff.2 hT0) 2) hyy.le

/-- The points at which `F` is regular on the sphere about the origin form an open set, on which
the field is smooth. -/
lemma isOpen_levelGrad_pos (hF : ContDiff ℝ ∞ F) :
    IsOpen {y : E | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} ∧
      ContDiffOn ℝ ∞ (crossingField F) {y : E | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hT : ContDiff ℝ ∞ (levelGrad F) :=
    contDiff_tangential contDiff_id (ContDiff.sum fun i _ =>
      (hd.clm_apply contDiff_const).smul contDiff_const)
  refine ⟨isOpen_ne.inter (isOpen_lt continuous_const (hd.clm_apply hT).continuous),
    fun y hy => ContDiffAt.contDiffWithinAt ?_⟩
  exact ((((hd.clm_apply contDiff_id).contDiffAt).div (contDiffAt_norm ℝ hy.1)
    (norm_ne_zero_iff.2 hy.1)).neg.div (hd.clm_apply hT).contDiffAt hy.2.ne').smul hT.contDiffAt

/-- Along the unit position plus `ξ` times the field, `F` changes at the rate `1 - ξ` times the
rate along the unit position. -/
lemma fderiv_add_crossingField (ξ : ℝ) (h : ξ = 0 ∨ fderiv ℝ F y (levelGrad F y) ≠ 0) :
    fderiv ℝ F y (‖y‖⁻¹ • y + ξ • crossingField F y) =
      (1 - ξ) * (fderiv ℝ F y y / ‖y‖) := by
  rcases h with rfl | h
  · simp [div_eq_inv_mul]
  · simp only [crossingField, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
    ring

/-- A smooth cutoff: one near a compact set, of compact support in an open set about it. -/
lemma exists_cutoff_of_isCompact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ξ : E → ℝ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ U ∧
      (∀ᶠ y in 𝓝ˢ K, ξ y = 1) ∧ ∀ y, ξ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨a, ha1, ha0, ha01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hsupp : tsupport (a : E → ℝ) ⊆ L :=
    closure_minimal (fun q hq => by_contra fun h => hq (ha0 q h)) hL.isClosed
  exact ⟨a, a.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hLU, ha1, ha01⟩

/-- A cutoff supported where `F` is regular times the field is smooth, of compact support. -/
lemma contDiff_smul_crossingField (hF : ContDiff ℝ ∞ F) {ξ : E → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hs : tsupport ξ ⊆ {y : E | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)}) :
    ContDiff ℝ ∞ fun y => ξ y • crossingField F y :=
  contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport ξ
    · exact hξ.contDiffAt.smul ((isOpen_levelGrad_pos hF).2.contDiffAt
        ((isOpen_levelGrad_pos hF).1.mem_nhds (hs hy)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]

/-! ### Edges -/

/-- A punctured small cap about a point of the sphere is preconnected and inside a given
neighbourhood. -/
lemma exists_preconnected_punctured {σ : E} (hσ : ‖σ‖ = 1) {O : Set E} (hO : O ∈ 𝓝 σ) :
    ∃ N : Set E, IsPreconnected (N \ {σ}) ∧ (∀ z ∈ N, z ∈ O ∧ ‖z‖ = 1) ∧
      ∀ᶠ z in 𝓝 σ, ‖z‖ = 1 → z ∈ N := by
  obtain ⟨s, hs⟩ : ∃ s : Bool, 1 + (if s then -1 else 1) * σ 2 ≠ 0 := by
    by_contra! h
    have h1 := h false
    have h2 := h true
    simp at h1 h2
    linarith
  set u := sphereChartInv s σ
  have hu : sphereChart s u = σ := sphereChart_sphereChartInv s hσ hs
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((contDiff_sphereChart s).continuous.continuousAt.preimage_mem_nhds (hu.symm ▸ hO))
  have hinj : Injective (sphereChart s) := fun a b e => by
    simpa [sphereChartInv_sphereChart] using congrArg (sphereChartInv s) e
  have hpun : IsPreconnected (ball u η \ {u}) := by
    have h2 : (1 : Cardinal) < Module.rank ℝ (ℝ × ℝ) :=
      Module.lt_rank_of_lt_finrank (show (1 : ℕ) < Module.finrank ℝ (ℝ × ℝ) by simp)
    set e := OpenPartialHomeomorph.univBall u η
    have hes : e.source = univ := OpenPartialHomeomorph.univBall_source u η
    have hei : Injective e := fun a b hab => e.injOn (hes ▸ mem_univ a) (hes ▸ mem_univ b) hab
    have he : e '' univ = ball u η := by
      rw [← hes, e.image_source_eq_target, OpenPartialHomeomorph.univBall_target u hη]
    convert (isConnected_compl_singleton_of_one_lt_rank h2 (0 : ℝ × ℝ)).isPreconnected.image e
      (OpenPartialHomeomorph.continuous_univBall u η).continuousOn using 1
    rw [compl_eq_univ_sdiff, image_sdiff hei, he, image_singleton,
      OpenPartialHomeomorph.univBall_apply_zero]
  refine ⟨sphereChart s '' ball u η, ?_, fun z ⟨w, hw, hwz⟩ => hwz ▸
    ⟨hball hw, norm_sphereChart s w⟩, ?_⟩
  · rw [show ({σ} : Set E) = sphereChart s '' {u} by rw [image_singleton, hu],
      ← image_sdiff hinj]
    exact hpun.image _ (contDiff_sphereChart s).continuous.continuousOn
  · have hcont : ContinuousAt (fun z : E => 1 + (if s then -1 else 1) * z 2) σ :=
      continuousAt_const.add (continuousAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt)
    filter_upwards [hcont.eventually_ne hs,
      ((hu ▸ differentiableAt_sphereChartInv s u :
        DifferentiableAt ℝ (sphereChartInv s) σ).continuousAt.eventually_mem
          (ball_mem_nhds u hη))] with z h1 h2 hn
    exact ⟨sphereChartInv s z, h2, sphereChart_sphereChartInv s hn h1⟩

/-- A connected part of the sphere strictly between a join and a higher level, closed there, that
reaches the join reaches the level of the join at another point too. -/
theorem exists_ne_mem_closure_level {g : E → ℝ} (hg : Continuous g) {σ : E} {A : Set E} {c : ℝ}
    (hj : IsJoin g σ) (hA : A ⊆ {x | ‖x‖ = 1 ∧ g σ < g x ∧ g x < c}) (hAp : IsPreconnected A)
    (hcl : ∀ x ∈ closure A, g σ < g x → g x < c → x ∈ A)
    (hop : ∀ x ∈ A, ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ A) (hσ : σ ∈ closure A) (hc : g σ < c) :
    ∃ z ∈ closure A, g z = g σ ∧ z ≠ σ := by
  by_contra! h
  obtain ⟨hσc, y₁, y₂, hne, h₁, h₂⟩ := hj
  obtain ⟨N, hNp, hNc, hNn⟩ := exists_preconnected_punctured (norm_of_mem_sphereCritical hσc)
    (hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hc))
  set N' := N \ {σ}
  -- near the join all is in `A`
  have hNA : N' ⊆ A := by
    intro x hx
    by_contra hxA
    obtain ⟨v, hv, hvN⟩ := mem_closure_iff_nhds.1 hσ _ hNn
    have hvN' : v ∈ N' := ⟨hv (hA hvN).1, fun e => lt_irrefl _ (e ▸ (hA hvN).2.1)⟩
    obtain ⟨U, hU⟩ : ∃ U : Set E, ∀ x, x ∈ U ↔ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ A := ⟨_, fun _ => Iff.rfl⟩
    have hUo : IsOpen U := isOpen_iff_eventually.2 fun x hx => by
      filter_upwards [eventually_eventually_nhds.2 ((hU x).1 hx)] with z hz using (hU z).2 hz
    obtain ⟨w, hwN, hw1, hw2⟩ := hNp U (closure A)ᶜ hUo isClosed_closure.isOpen_compl
      (fun w hw => by
        by_cases hwA : w ∈ closure A
        · left
          rcases eq_or_ne (g w) (g σ) with he | he
          · exact absurd (h w hwA he) hw.2
          · refine (hU w).2 (hop w (hcl w hwA (lt_of_le_of_ne (closure_minimal (fun z hz => (hA hz).2.1.le)
              (isClosed_le continuous_const hg) hwA) he.symm) (hNc w hw.1).1))
        · exact Or.inr hwA)
      ⟨v, hvN', (hU v).2 (hop v hvN)⟩ ⟨x, hx, fun hxc => by
        rcases eq_or_ne (g x) (g σ) with he | he
        · exact hx.2 (h x hxc he)
        · exact hxA (hcl x hxc (lt_of_le_of_ne (closure_minimal (fun z hz => (hA hz).2.1.le)
            (isClosed_le continuous_const hg) hxc) he.symm) (hNc x hx.1).1)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hU w).1 hw1)
    exact hw2 (subset_closure (hball w (mem_ball_self hε) (hNc w hwN.1).2))
  refine hne ?_
  have hget : ∀ y, σ ∈ closure (connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y) →
      ∃ x ∈ connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y, x ∈ A := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_closure_iff_nhds.1 hy _ hNn
    have hx' := connectedComponentIn_subset _ _ hxy
    exact ⟨x, hxy, hNA ⟨hx hx'.1, fun e => lt_irrefl _ (e ▸ hx'.2 : g σ < g σ)⟩⟩
  obtain ⟨x₁, hx₁, hx₁A⟩ := hget y₁ h₁
  obtain ⟨x₂, hx₂, hx₂A⟩ := hget y₂ h₂
  have hsub : A ⊆ {x | ‖x‖ = 1 ∧ g σ < g x} := fun x hx => ⟨(hA hx).1, (hA hx).2.1⟩
  rw [connectedComponentIn_eq hx₁]
  have := hAp.subset_connectedComponentIn hx₁A hsub hx₂A
  rw [connectedComponentIn_eq this, ← connectedComponentIn_eq hx₂]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hx₂⟩)

namespace IsEdge

variable {g : E → ℝ} {σ τ : E} {A : Set E} (h : IsEdge g σ τ A)

include h

/-- An edge is connected. -/
lemma isPreconnected : IsPreconnected A := by
  obtain ⟨y, -, hy⟩ := h.component
  exact hy ▸ isPreconnected_connectedComponentIn

/-- An edge lies on the sphere between the levels of its ends. -/
lemma of_mem {x : E} (hx : x ∈ A) : ‖x‖ = 1 ∧ g σ < g x ∧ g x < g τ := by
  obtain ⟨y, -, hy⟩ := h.component
  rw [hy] at hx
  exact connectedComponentIn_subset {x : E | ‖x‖ = 1 ∧ g σ < g x ∧ g x < g τ} y hx

/-- An edge has a point. -/
lemma nonempty : A.Nonempty := by
  obtain ⟨y, hy, -⟩ := h.component
  exact ⟨y, hy⟩

/-- The lower end is lower. -/
lemma lt : g σ < g τ :=
  let ⟨_, hx⟩ := h.nonempty
  (h.of_mem hx).2.1.trans (h.of_mem hx).2.2

/-- A point of the closure between the levels is on the edge. -/
lemma mem_of_mem_closure {x : E} (hx : x ∈ closure A) (h1 : g σ < g x) (h2 : g x < g τ) :
    x ∈ A := by
  obtain ⟨y, hy, hA⟩ := h.component
  have hn : ‖x‖ = 1 := closure_minimal (fun z hz => (h.of_mem hz).1)
    (isClosed_eq continuous_norm continuous_const) hx
  have hins : IsPreconnected (insert x A) :=
    h.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  rw [hA]
  refine hins.subset_connectedComponentIn (mem_insert_of_mem _ hy) ?_ (mem_insert _ _)
  exact insert_subset ⟨hn, h1, h2⟩ fun z hz => h.of_mem hz

/-- A point of the closure is on the sphere, not below the lower end and not above the upper. -/
lemma of_mem_closure (hg : Continuous g) {x : E} (hx : x ∈ closure A) :
    ‖x‖ = 1 ∧ g σ ≤ g x ∧ g x ≤ g τ :=
  closure_minimal (t := {z | ‖z‖ = 1} ∩ ({z | g σ ≤ g z} ∩ {z | g z ≤ g τ}))
    (fun _ hz => ⟨(h.of_mem hz).1, (h.of_mem hz).2.1.le, (h.of_mem hz).2.2.le⟩)
    ((isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const))) hx

/-- The closure is compact. -/
lemma isCompact_closure : IsCompact (closure A) :=
  (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => by simpa using (h.of_mem hz).1) Metric.isClosed_sphere)

/-- Near a point of the edge the sphere consists of it. -/
lemma eventually_mem (hg : Continuous g) {x : E} (hx : x ∈ A) :
    ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ A := by
  obtain ⟨y, hy, hA⟩ := h.component
  obtain ⟨hn, h1, h2⟩ := h.of_mem hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuousAt.eventually_mem (Ioo_mem_nhds h1 h2))
  set k : ℝ := max 0 (1 - ε ^ 2 / 2)
  have hk : k < 1 := max_lt one_pos (by nlinarith [pow_pos hε 2])
  have hO : {z : E | ‖z‖ = 1 ∧ k < ⟪x, z⟫} ⊆ {z | ‖z‖ = 1 ∧ g σ < g z ∧ g z < g τ} :=
    fun z ⟨hz, hp⟩ => by
      refine ⟨hz, hball z ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖z - x‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_sq_real, hz, hn, real_inner_comm]
        linarith [le_max_right (0 : ℝ) (1 - ε ^ 2 / 2)]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hsub := (isPreconnected_sphereCap x (le_max_left 0 (1 - ε ^ 2 / 2))
    ).subset_connectedComponentIn (show x ∈ _ from ⟨hn, by rw [real_inner_self_eq_norm_sq, hn, one_pow]; exact hk⟩) hO
  rw [hA] at hx ⊢
  rw [← connectedComponentIn_eq hx] at hsub
  filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
    (lt_mem_nhds (show k < ⟪x, x⟫ by simp [hn, hk]))] with z hz hn
  exact hsub ⟨hn, hz⟩

/-- The only critical points on the closure are the ends. -/
lemma critical_closure (hg : Continuous g) (hinj : InjOn g (sphereCritical g)) {x : E}
    (hx : x ∈ closure A) (hc : x ∈ sphereCritical g) : x = σ ∨ x = τ := by
  obtain ⟨-, h1, h2⟩ := h.of_mem_closure hg hx
  have hσ : σ ∈ sphereCritical g := h.lower.elim (·.1) fun hj => by
    simpa [sphereCritical, Function.comp_def, fderiv_fun_neg] using hj.1
  have hτ : τ ∈ sphereCritical g := h.upper.elim (·.1) fun hj => by
    simpa [sphereCritical, Function.comp_def, fderiv_fun_neg] using hj.1
  rcases h1.eq_or_lt with e | h1
  · exact Or.inl (hinj hc hσ e.symm)
  rcases h2.eq_or_lt with e | h2
  · exact Or.inr (hinj hc hτ e)
  exact absurd ⟨hc, h.mem_of_mem_closure hx h1 h2⟩ (eq_empty_iff_forall_notMem.1 h.critical x)

end IsEdge

/-! ### Following an edge -/

variable {φ : AmbientIsotopy} {σ τ : E} {A : Set E} {o : ℝ}

/-- A path that follows the field near the placed edge stays on it. -/
theorem IsEdge.mem_of_follows (h : IsEdge (radialHeight φ) σ τ A) (ho : o ≠ 0)
    {c : ℝ → E} {w : E → E} {r₁ r₂ : ℝ} (h₁ : ‖φ.toFun 1 σ‖ < r₁) (h₂ : r₂ < ‖φ.toFun 1 τ‖)
    (hn : ∀ r ∈ Icc r₁ r₂, ‖c r‖ = r)
    (hd : ∀ r ∈ Icc r₁ r₂, HasDerivAt c (r⁻¹ • c r + w (c r)) r)
    (hw : ∀ r ∈ Icc r₁ r₂, c r ∈ φ.toFun 1 '' A →
      ∀ᶠ y in 𝓝 (c r), w y = crossingField (fun z => o * insideFun φ z) y ∧
        fderiv ℝ (fun z => o * insideFun φ z) y
          (levelGrad (fun z => o * insideFun φ z) y) ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc r₁ r₂) (h0 : c r₀ ∈ φ.toFun 1 '' A) :
    ∀ r ∈ Icc r₁ r₂, c r ∈ φ.toFun 1 '' A := by
  set F : E → ℝ := fun z => o * insideFun φ z
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_insideFun φ)
  have hgc := (contDiff_radialHeight φ).continuous
  have hzero : ∀ y, F y = 0 → ∃ x, ‖x‖ = 1 ∧ φ.toFun 1 x = y := fun y hy => by
    obtain ⟨x, hx, e⟩ := (insideFun_eq_zero_iff φ).1 ((mul_eq_zero.1 hy).resolve_left ho)
    exact ⟨x, by simpa using hx, e⟩
  set J := Icc r₁ r₂
  have hcc : ContinuousOn c J := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  set P : Set J := {r | c r ∈ φ.toFun 1 '' A}
  have hPc : IsClosed P := by
    refine isClosed_of_closure_subset fun r hr => ?_
    have hmem : c r ∈ closure (φ.toFun 1 '' A) := by
      refine closure_mono ?_ ((hcc.domRestrict.continuousWithinAt (s := P) (x := r)
        ).mem_closure_image hr)
      rintro _ ⟨u, hu, rfl⟩
      exact hu
    have hcl : φ.toFun 1 '' closure A = closure (φ.toFun 1 '' A) :=
      (image_closure_subset_closure_image (φ.smooth_at 1).continuous).antisymm
        (closure_minimal (image_mono subset_closure)
          ((h.isCompact_closure.image (φ.smooth_at 1).continuous).isClosed))
    rw [← hcl] at hmem
    obtain ⟨x, hx, e⟩ := hmem
    refine ⟨x, h.mem_of_mem_closure hx ?_ ?_, e⟩
    · rw [radialHeight, radialHeight, e, hn r r.2]
      exact pow_lt_pow_left₀ (h₁.trans_le r.2.1) (norm_nonneg _) two_ne_zero
    · rw [radialHeight, radialHeight, e, hn r r.2]
      refine pow_lt_pow_left₀ (r.2.2.trans_lt h₂) ?_ two_ne_zero
      exact (norm_nonneg _).trans (h₁.le.trans r.2.1)
  have hPo : IsOpen P := isOpen_iff_eventually.2 fun r hr => by
    obtain ⟨x, hx, e⟩ := hr
    have hA : ∀ᶠ y in 𝓝 (c r), F y = 0 → y ∈ φ.toFun 1 '' A := by
      have hev := ((φ.smooth_inv_at 1).continuous.tendsto (c r))
      rw [← e, φ.left_inv] at hev
      rw [← e]
      filter_upwards [hev.eventually (h.eventually_mem hgc hx)] with y hy hy0
      obtain ⟨z, hz, rfl⟩ := hzero y hy0
      exact ⟨z, by simpa [φ.left_inv] using hy (by simpa [φ.left_inv] using hz), rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hw r r.2 ⟨x, hx, e⟩).and hA)
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hcc r r.2) ε hε
    refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun u hu => ?_⟩
    have hconv : Convex ℝ (ball (r : ℝ) δ ∩ J) := (convex_ball _ _).inter (convex_Icc _ _)
    have hin : ∀ z ∈ ball (r : ℝ) δ ∩ J, c z ∈ ball (c r) ε := fun z hz => hδb hz.2 hz.1
    have hu' : (u : ℝ) ∈ ball (r : ℝ) δ ∩ J := ⟨hu, u.2⟩
    have hder : ∀ z ∈ ball (r : ℝ) δ ∩ J,
        HasDerivWithinAt (fun z => F (c z)) 0 (ball (r : ℝ) δ ∩ J) z := fun z hz => by
      have hb := (hball _ (hin z hz)).1
      refine (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
        (hd z hz.2)).hasDerivWithinAt).congr_deriv ?_
      have h1 := fderiv_add_crossingField (F := F) (y := c z) 1 (Or.inr hb.2)
      rw [hn z hz.2, one_smul] at h1
      rw [hb.1, h1]
      simp
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder (by simp)
      (show (r : ℝ) ∈ _ from ⟨mem_ball_self hδ, r.2⟩) hu'
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    refine (hball _ (hin u hu')).2 ?_
    rw [this, ← e]
    exact mul_eq_zero_of_right _ ((insideFun_eq_zero_iff φ).2
      ⟨x, by simpa using (h.of_mem hx).1, rfl⟩)
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  intro r hr
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hPc, hPo⟩ ⟨⟨r₀, hr₀⟩, h0⟩) ⟨r, hr⟩

/-- Off the critical points the function of the placed sphere is regular along the levels. -/
lemma fderiv_levelGrad_pos_of_notMem (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0) (ho : o ≠ 0) {x : E}
    (hx : ‖x‖ = 1)
    (hc : x ∉ sphereCritical (radialHeight φ)) :
    φ.toFun 1 x ∈ {y : E | y ≠ 0 ∧ 0 < fderiv ℝ (fun z => o * insideFun φ z) y
      (levelGrad (fun z => o * insideFun φ z) y)} := by
  obtain ⟨v, hv, hv'⟩ := exists_fderiv_insideFun_ne_zero hx hc
  refine ⟨hne x hx, fderiv_levelGrad_pos (hne x hx) ⟨v, hv, ?_⟩⟩
  rw [fderiv_const_mul ((contDiff_insideFun φ).differentiable (by simp) _)]
  exact mul_ne_zero ho hv'

/-- The part of the edge with placed radii in a convex set of radii is connected. -/
theorem IsEdge.isPreconnected_band (h : IsEdge (radialHeight φ) σ τ A)
    (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0) {I : Set ℝ} (hI : I.OrdConnected) :
    IsPreconnected {x ∈ A | ‖φ.toFun 1 x‖ ∈ I} := by
  have hgc := (contDiff_radialHeight φ).continuous
  have hφ : Continuous (φ.toFun 1) := (φ.smooth_at 1).continuous
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  -- a compact connected piece of the edge through both
  set A₀ : Set Sphere2 := Subtype.val ⁻¹' A
  have hAsub : A ⊆ range (Subtype.val : Sphere2 → E) := fun x hx =>
    ⟨⟨x, by simpa using (h.of_mem hx).1⟩, rfl⟩
  have hA₀o : IsOpen A₀ := isOpen_iff_eventually.2 fun z hz => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h.eventually_mem hgc hz)]
      with w hw
    exact hw (by simp)
  have hA₀c : IsConnected A₀ := by
    refine ⟨⟨⟨u, by simpa using (h.of_mem hu.1).1⟩, hu.1⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      image_preimage_eq_of_subset hAsub]
    exact h.isPreconnected
  obtain ⟨γ, hγ⟩ := ((hA₀o.isConnected_iff_isPathConnected).1 hA₀c).joinedIn
    ⟨u, by simpa using (h.of_mem hu.1).1⟩ hu.1 ⟨v, by simpa using (h.of_mem hv.1).1⟩ hv.1
  set P : Set E := (fun t => ((γ t : Sphere2) : E)) '' univ
  have hPc : IsCompact P :=
    isCompact_univ.image (continuous_subtype_val.comp γ.continuous)
  have hPA : P ⊆ A := by rintro _ ⟨t, -, rfl⟩; exact hγ t
  have hPp : IsPreconnected P :=
    isPreconnected_univ.image _ (continuous_subtype_val.comp γ.continuous).continuousOn
  have huP : u ∈ P := ⟨0, mem_univ _, by simp [γ.source]⟩
  have hvP : v ∈ P := ⟨1, mem_univ _, by simp [γ.target]⟩
  set ρ : E → ℝ := fun x => ‖φ.toFun 1 x‖
  obtain ⟨a', ha', hamin⟩ := hPc.exists_isMinOn ⟨u, huP⟩ hφ.norm.continuousOn
  obtain ⟨b', hb', hbmax⟩ := hPc.exists_isMaxOn ⟨u, huP⟩ hφ.norm.continuousOn
  set a := ρ a'
  set b := ρ b'
  have hρP : ∀ x ∈ P, ρ x ∈ Icc a b := fun x hx => ⟨hamin hx, hbmax hx⟩
  have hs : ‖φ.toFun 1 σ‖ < a := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h.of_mem (hPA ha')).2.1
  have ht : b < ‖φ.toFun 1 τ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h.of_mem (hPA hb')).2.2
  set F : E → ℝ := fun z => (1 : ℝ) * insideFun φ z
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_insideFun φ)
  set K : Set E := φ.toFun 1 '' (closure A ∩ {x | ρ x ∈ Icc a b})
  have hK : IsCompact K :=
    (h.isCompact_closure.inter_right (isClosed_Icc.preimage hφ.norm)).image hφ
  have hKA : closure A ∩ {x | ρ x ∈ Icc a b} ⊆ A := fun x ⟨hx, h1, h2⟩ =>
    h.mem_of_mem_closure hx (pow_lt_pow_left₀ (hs.trans_le h1) (norm_nonneg _) two_ne_zero)
      (pow_lt_pow_left₀ (lt_of_le_of_lt h2 ht) (norm_nonneg _) two_ne_zero)
  obtain ⟨ξ, hξ, -, hξs, hξ1, -⟩ := exists_cutoff_of_isCompact hK (isOpen_levelGrad_pos hF).1
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact fderiv_levelGrad_pos_of_notMem hne one_ne_zero (h.of_mem (hKA hx)).1
        fun hc => (eq_empty_iff_forall_notMem.1 h.critical x) ⟨hc, hKA hx⟩)
  obtain ⟨ψ, hψn, -, hψ⟩ := exists_radialFlow (contDiff_smul_crossingField hF hξ hξs)
    (fun y => by simp [inner_smul_right, inner_crossingField])
    (show 0 < a from (norm_nonneg _).trans_lt hs) (le_refl a) (hamin hb' : a ≤ b)
  have ha0 : 0 < a := (norm_nonneg _).trans_lt hs
  -- the image of the piece, moved along the field into the band
  set cl : ℝ → ℝ := fun r => max (min (ρ u) (ρ v)) (min (max (ρ u) (ρ v)) r)
  let Q : E → E := fun x =>
    φ.invFun 1 (ψ.toFun 1 ((cl (ρ x) / ρ x) • ψ.invFun 1 (φ.toFun 1 x)))
  have hclI : ∀ r, cl r ∈ Icc (min (ρ u) (ρ v)) (max (ρ u) (ρ v)) := fun r =>
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  have hfix : ∀ x, cl (ρ x) = ρ x → ρ x ≠ 0 → Q x = x := fun x hx hx0 => by
    simp [Q, hx, hx0, φ.left_inv, ψ.right_inv]
  have hQ : ∀ x ∈ P, Q x ∈ A ∧ ρ (Q x) = cl (ρ x) := by
    intro x hx
    have hx0 : 0 < ρ x := ha0.trans_le (hρP x hx).1
    set z := ψ.invFun 1 (φ.toFun 1 x)
    have hz : ‖z‖ = ρ x := by
      rw [← hψn 1 z, ψ.right_inv]
    set dir := (ρ x)⁻¹ • z
    have hdir : ‖dir‖ = 1 := by
      rw [norm_smul, hz, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, inv_mul_cancel₀ hx0.ne']
    have hcr : ∀ r ∈ Icc a b, ‖ψ.toFun 1 (r • dir)‖ = r := fun r hr => by
      rw [hψn, norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_of_pos (ha0.trans_le hr.1)]
    have hI' : cl (ρ x) ∈ Icc a b :=
      ⟨(le_min (hρP u huP).1 (hρP v hvP).1).trans (hclI _).1,
        (hclI _).2.trans (max_le (hρP u huP).2 (hρP v hvP).2)⟩
    have hmem := h.mem_of_follows one_ne_zero
      (w := fun y => ξ y • crossingField F y) hs ht hcr (hψ dir hdir) (fun r hr hA => by
        obtain ⟨w, hw, e⟩ := hA
        have hwK : ψ.toFun 1 (r • dir) ∈ K :=
          ⟨w, ⟨subset_closure hw, by show ‖φ.toFun 1 w‖ ∈ Icc a b; rw [e, hcr r hr]; exact hr⟩, e⟩
        filter_upwards [eventually_nhdsSet_iff_forall.1 hξ1 _ hwK,
          (isOpen_levelGrad_pos hF).1.mem_nhds (hξs (subset_tsupport _ (mem_support.2 (by
            rw [(eventually_nhdsSet_iff_forall.1 hξ1 _ hwK).self_of_nhds]; exact one_ne_zero))))]
          with y hy hy'
        exact ⟨by show ξ y • _ = _; rw [hy, one_smul], hy'.2.ne'⟩)
      (hρP x hx) ⟨x, hPA hx, by simp [dir, smul_smul, hx0.ne', z, ψ.right_inv]⟩ _ hI'
    obtain ⟨w, hw, e⟩ := hmem
    have hQw : Q x = w := by
      simp only [Q]
      rw [div_eq_mul_inv, ← smul_smul]
      show φ.invFun 1 (ψ.toFun 1 (cl (ρ x) • dir)) = w
      rw [← e, φ.left_inv]
    refine ⟨hQw ▸ hw, ?_⟩
    show ‖φ.toFun 1 (Q x)‖ = _
    rw [hQw, e, hcr _ hI']
  have hρ0 : ∀ x ∈ P, ρ x ≠ 0 := fun x hx => (ha0.trans_le (hρP x hx).1).ne'
  refine ⟨Q '' P, ?_, ⟨u, huP, hfix u ?_ (hρ0 u huP)⟩, ⟨v, hvP, hfix v ?_ (hρ0 v hvP)⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(hQ x hx).1, ?_⟩
    show ρ (Q x) ∈ I
    rw [(hQ x hx).2]
    exact hI.uIcc_subset hu.2 hv.2 (hclI _)
  · simp [cl]
  · simp [cl]
  · refine hPp.image _ ((φ.smooth_inv_at 1).continuous.comp_continuousOn
      ((ψ.smooth_at 1).continuous.comp_continuousOn (ContinuousOn.fun_smul ?_ ?_)))
    · exact ((continuous_const.max (continuous_const.min hφ.norm)).continuousOn).div
        hφ.norm.continuousOn hρ0
    · exact ((ψ.smooth_inv_at 1).continuous.comp hφ).continuousOn

end Canon.BridgeSphere

end
