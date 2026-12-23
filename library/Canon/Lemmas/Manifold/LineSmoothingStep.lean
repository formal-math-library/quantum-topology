/-
Smoothing a homeomorphism of one-dimensional manifolds on a compact set.
-/
import Canon.Lemmas.Links3.Topology.ExtendHomeomorph
import Canon.Lemmas.Manifold.ArcCoordinate
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Topology.SupportedIsotopy

/-!
# Smoothing homeomorphisms of one-dimensional manifolds

A homeomorphism of smooth one-dimensional manifolds becomes a local diffeomorphism at the points of
a compact set after an isotopy with compact support near the set, and stays one where it is one.

The compact set is covered by finitely many intervals.  Along an interval the homeomorphism is an
increasing function in a coordinate of the target, and it is replaced by a smooth increasing
function with the same values at the ends, and with the same germs there if these are smooth.

## Main result

* `Manifold.exists_isotopy_isLocalDiffeomorphAt_of_line`
-/

open Set Filter Function Metric Topology DecompositionSpace Manifold3.SmoothUniqueness
open scoped Manifold ContDiff

namespace Manifold

/-- An increasing function of an interval is extended to the line with slope one outside. -/
theorem exists_orderIso_of_strictMonoOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : StrictMonoOn f (Icc a b)) :
    ∃ e : ℝ ≃o ℝ, (∀ t ∈ Icc a b, e t = f t) ∧ (∀ t ≤ a, e t = f a - a + t) ∧
      ∀ t, b ≤ t → e t = f b - b + t := by
  let p : ℝ → Icc a b := projIcc a b hab
  let g : ℝ → ℝ := fun t => f (p t) - p t + t
  have hg : ∀ t ∈ Icc a b, g t = f t := fun t ht => by
    simp [g, p, projIcc_of_mem hab ht]
  have hga : ∀ t ≤ a, g t = f a - a + t := fun t ht => by
    simp [g, p, projIcc_of_le_left hab ht]
  have hgb : ∀ t, b ≤ t → g t = f b - b + t := fun t ht => by
    simp [g, p, projIcc_of_right_le hab ht]
  have hmono : StrictMono g := fun s t hst => by
    have h1 : (p t : ℝ) ≤ p s + (t - s) := by
      simp only [p, coe_projIcc]
      refine max_le (by linarith [le_max_left a (min b s)]) ?_
      rcases le_total b s with h | h
      · linarith [min_le_left b t, min_eq_left h, le_max_right a (min b s)]
      · linarith [min_le_right b t, min_eq_right h, le_max_right a (min b s)]
    show f (p s) - p s + s < f (p t) - p t + t
    rcases (monotone_projIcc hab hst.le : p s ≤ p t).eq_or_lt with h | h
    · rw [show p s = p t from h]
      linarith
    · linarith [hf' (p s).2 (p t).2 h]
  have hp : Continuous fun t => (p t : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hc : Continuous g :=
    ((hf.comp_continuous hp fun t => (p t).2).sub hp).add continuous_id
  exact ⟨hmono.orderIsoOfSurjective g (hc.surjective
    ((tendsto_atTop_add_const_left _ (f b - b) tendsto_id).congr'
      ((eventually_ge_atTop b).mono fun t ht => (hgb t ht).symm))
    ((tendsto_atBot_add_const_left _ (f a - a) tendsto_id).congr'
      ((eventually_le_atBot a).mono fun t ht => (hga t ht).symm))), hg, hga, hgb⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [IsManifold (𝓡 1) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N]

/-- A continuous embedding of the line becomes smooth on an interval by a change of parameter. -/
theorem exists_homeomorph_isLocalDiffeomorphAt_comp {c : ℝ → N} (hc : IsOpenEmbedding c) :
    ∃ σ : ℝ ≃ₜ ℝ, (∀ t, 1 ≤ |t| → σ t = t) ∧
      (∀ t, |t| ≤ 1 / 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (c ∘ σ) t) ∧
      ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ c t →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (c ∘ σ) t := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(3 / 4) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 3 / 4 := ⟨_, rfl⟩
  have hab : a < b := by linarith
  have ha' := left_mem_Icc.2 hab.le
  have hb' := right_mem_Icc.2 hab.le
  obtain ⟨χ, a₁, ha₁, b₁, hb₁, hm, hχ⟩ := exists_coordinate_along hc hab.le
  have hI : Icc a b ⊆ Ioo a₁ b₁ := Icc_subset_Ioo ha₁ hb₁
  let f : ℝ → ℝ := χ ∘ c
  have hf : ContinuousOn f (Icc a b) := fun t ht =>
    ((hχ t (hI ht)).contMDiffAt.continuousAt.comp hc.continuous.continuousAt).continuousWithinAt
  -- the germs at the ends
  have hgerm : ∀ s ∈ Icc a b, ∃ ψ : ℝ → ℝ, ψ s = f s ∧ (∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ ψ t) ∧
      0 < deriv ψ s ∧ (IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ c s → ψ =ᶠ[𝓝 s] f) := fun s hs => by
    by_cases h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ c s
    · obtain ⟨h1, h2⟩ := deriv_pos_of_isLocalDiffeomorphAt (f := f)
        (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ h (hχ s (hI hs))) (isOpen_Ioo.mem_nhds (hI hs))
        hm.monotoneOn
      exact ⟨f, rfl, h1, h2, fun _ => .rfl⟩
    · exact ⟨fun t => t + (f s - s), by ring, .of_forall fun t => by fun_prop, by simp,
        fun h' => (h h').elim⟩
  obtain ⟨ψ₀, e₀, s₀, d₀, g₀⟩ := hgerm a ha'
  obtain ⟨ψ₁, e₁, s₁, d₁, g₁⟩ := hgerm b hb'
  obtain ⟨g, hg, hg', h₀, h₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hab s₀ s₁
    (by rw [e₀, e₁]; exact hm (hI ha') (hI hb') hab) d₀ d₁
  have hga : g a = f a := h₀.self_of_nhds.trans e₀
  have hgb : g b = f b := h₁.self_of_nhds.trans e₁
  obtain ⟨F, hF, hFa, hFb⟩ := exists_orderIso_of_strictMonoOn_Icc hab.le hf (hm.mono hI)
  obtain ⟨K, hK, hKa, hKb⟩ := exists_orderIso_of_strictMonoOn_Icc hab.le hg.continuous.continuousOn
    ((strictMono_of_deriv_pos hg').strictMonoOn _)
  let σ : ℝ ≃o ℝ := K.trans F.symm
  have hσ : ∀ t s, K t = F s → σ t = s := fun t s h => F.symm_apply_eq.2 h
  have hoff : ∀ t ∉ Icc a b, σ t = t := fun t ht => hσ t t <| by
    rcases le_or_gt a t with h | h
    · have h' : b ≤ t := (not_le.1 fun h' => ht ⟨h, h'⟩).le
      rw [hKb t h', hFb t h', hgb]
    · rw [hKa t h.le, hFa t h.le, hga]
  have hσa : σ a = a := hσ a a (by rw [hK a ha', hF a ha', hga])
  have hσb : σ b = b := hσ b b (by rw [hK b hb', hF b hb', hgb])
  have hon : ∀ t ∈ Icc a b, σ t ∈ Icc a b ∧ f (σ t) = g t := fun t ht => by
    have h1 : σ t ∈ Icc a b := ⟨hσa ▸ σ.monotone ht.1, hσb ▸ σ.monotone ht.2⟩
    refine ⟨h1, ?_⟩
    rw [← hF _ h1, ← hK t ht]
    exact F.apply_symm_apply _
  have key : ∀ t ∈ Icc a b, (∀ᶠ s in 𝓝 t, s ∈ Icc a b ∨ g s = f s) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (c ∘ σ) t := fun t ht h => by
    refine IsLocalDiffeomorphAt.of_comp_left (hc.continuous.comp σ.continuous).continuousAt
      (hχ _ (hI (hon t ht).1)) (isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorphAt_line_of_deriv_pos hg (hg' t)) ?_)
    filter_upwards [h] with s hs
    by_cases hs' : s ∈ Icc a b
    · exact (hon s hs').2.symm
    · show g s = f (σ s)
      rw [hoff s hs', hs.resolve_left hs']
  have hin : ∀ t ∈ Ioo a b, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (c ∘ σ) t := fun t ht =>
    key t (Ioo_subset_Icc_self ht) (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun _ => .inl)
  refine ⟨σ.toHomeomorph, fun t ht => hoff t fun h => ?_, fun t ht => hin t ?_, fun t ht => ?_⟩
  · exact ht.not_gt (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact ⟨by linarith, by linarith⟩
  · by_cases h : t ∈ Icc a b
    · rcases h.1.eq_or_lt with rfl | h1
      · exact key a ha' ((h₀.trans (g₀ ht)).mono fun _ => .inr)
      rcases h.2.eq_or_lt with rfl | h2
      · exact key t hb' ((h₁.trans (g₁ ht)).mono fun _ => .inr)
      · exact hin t ⟨h1, h2⟩
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq ht ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs
      exact congrArg c (hoff s hs).symm

/-- About every point of an open set there is a smooth embedding of the line that carries `[-1, 1]`
to the open set. -/
theorem exists_lineParametrization {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ ι : ℝ → M, IsOpenEmbedding ι ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ ι ∧ ι 0 = x ∧
      MapsTo ι (closedBall 0 1) U := by
  obtain ⟨i, hi, hinj, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 1)) x
  have hi' : IsOpenEmbedding i := .of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj
    hi.isOpenMap
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.preimage (hi'.continuous.comp L.continuous)).mem_nhds
      (show (0 : ℝ) ∈ (i ∘ L) ⁻¹' U by simpa using hx))
  let K : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')).trans L
  refine ⟨i ∘ K, hi'.comp K.toHomeomorph.isOpenEmbedding, fun y =>
    IsLocalDiffeomorphAt.comp (𝓡 1) M (K.toDiffeomorph.isLocalDiffeomorph y) (hi _), by simp,
    fun y hy => hsU ?_⟩
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rw [mem_closedBall, dist_zero_right]
  show ‖s * y‖ ≤ s
  rw [norm_mul, Real.norm_of_nonneg hs.le]
  exact mul_le_of_le_one_right hs.le hy'

omit [IsManifold (𝓡 1) ∞ M] in
/-- A homeomorphism is smoothed on an interval by an isotopy that moves a larger interval only. -/
theorem exists_isotopy_isLocalDiffeomorphAt_of_interval [T2Space M] (G : M ≃ₜ N) {ι : ℝ → M}
    (hι : IsOpenEmbedding ι) (hιd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ ι) :
    ∃ Ψ : SupportedIsotopy M (ι '' closedBall 0 1),
      (∀ x, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ G x →
        IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (G ∘ Ψ.slice 1) x) ∧
      ∀ x ∈ ι '' closedBall 0 (1 / 2), IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (G ∘ Ψ.slice 1) x := by
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := exists_homeomorph_isLocalDiffeomorphAt_comp
    (G.isOpenEmbedding.comp hι)
  obtain ⟨S, hS, hS'⟩ := Published3.Links.exists_homeomorph_extend hι σ (isCompact_closedBall 0 1)
    fun t ht => hσ t (by simpa using (not_le.1 fun h => ht (mem_closedBall_zero_iff.2 h)).le)
  obtain ⟨Ψ, hΨ⟩ := exists_supportedIsotopy_of_ball hι S σ hσ hS hS'
  have key : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ ((G ∘ ι) ∘ σ) t →
      IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (G ∘ Ψ.slice 1) (ι t) := fun t ht =>
    isLocalDiffeomorphAt_of_eventually_comp_eq (hιd t) ht
      (.of_forall fun u => congrArg G ((hΨ _).trans (hS u)))
  refine ⟨Ψ, fun x hx => ?_, ?_⟩
  · by_cases h : x ∈ ι '' closedBall 0 1
    · obtain ⟨t, -, rfl⟩ := h
      exact key t (hσ₂ t (IsLocalDiffeomorphAt.comp (𝓡 1) N (hιd t) hx))
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq hx ?_
      have hc := ((isCompact_closedBall 0 1).image hι.continuous).isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy
      exact congrArg G (Ψ.slice_of_notMem 1 hy).symm
  · rintro _ ⟨t, ht, rfl⟩
    exact key t (hσ₁ t (by simpa using ht))

/-- **Smoothing on a compact set, dimension one.**  A homeomorphism of smooth one-dimensional
manifolds that is a local diffeomorphism at the points of a set becomes one at the points of a
compact set as well, after an isotopy with compact support in a given neighbourhood of the compact
set. -/
theorem exists_isotopy_isLocalDiffeomorphAt_of_line [T2Space M] (G : M ≃ₜ N) {P R U : Set M}
    (hPr : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ G x) (hR : IsCompact R) (hU : IsOpen U)
    (hRU : R ⊆ U) :
    ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧
      ∀ x ∈ P ∪ R, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (G ∘ Φ.slice 1) x := by
  classical
  choose ι hι hιd hι0 hιU using fun x : R => exists_lineParametrization hU (hRU x.2)
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x : R => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  suffices key : ∀ t : Finset R, ∃ Φ : SupportedIsotopy M (⋃ a ∈ t, ι a '' closedBall 0 1),
      ∀ x ∈ P ∪ ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2),
        IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (G ∘ Φ.slice 1) x by
    obtain ⟨Φ, hreg⟩ := key t
    exact ⟨_, Φ, t.isCompact_biUnion fun a _ => (isCompact_closedBall _ _).image (hι a).continuous,
      iUnion₂_subset fun a _ => (hιU a).image_subset, fun x hx => hreg x (union_subset_union_right _
        (ht.trans (iUnion₂_mono fun a _ => image_mono ball_subset_closedBall)) hx)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨.refl, fun x hx => hPr x (by simpa using hx)⟩
  | @insert a t _ ih =>
    obtain ⟨Φ, hreg⟩ := ih
    obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_isotopy_isLocalDiffeomorphAt_of_interval
      ((Φ.slice 1).trans G) (hι a) (hιd a)
    let Ψ' := supportedIsotopyMono Ψ (P := ⋃ b ∈ insert a t, ι b '' closedBall 0 1)
      (subset_biUnion_of_mem (u := fun b => ι b '' closedBall 0 1) (Finset.mem_insert_self a t))
    let Φ' := supportedIsotopyMono Φ (P := ⋃ b ∈ insert a t, ι b '' closedBall 0 1)
      (biUnion_subset_biUnion_left fun b hb => Finset.mem_insert_of_mem hb)
    have h : G ∘ (Ψ'.trans Φ').slice 1 = ((Φ.slice 1).trans G) ∘ Ψ.slice 1 :=
      funext fun x => congrArg G (Ψ'.trans_slice Φ' 1 x)
    refine ⟨Ψ'.trans Φ', fun x hx => ?_⟩
    rw [h]
    rw [Finset.set_biUnion_insert, union_left_comm] at hx
    exact hx.elim (hΨ' x) fun hx => hΨ x (hreg x hx)

end Manifold
