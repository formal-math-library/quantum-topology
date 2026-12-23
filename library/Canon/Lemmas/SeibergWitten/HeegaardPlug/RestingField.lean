/-
Where the fields that follow a holomorphic disc do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight

/-!
# Where guided fields do not move

A field that follows a holomorphic disc moves on the lines behind the pages only, and there neither
near the pages nor near the ends of the necks. So it does not move near the axes of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_field_eq`: the field does not move
  off these lines.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_field_eq_axis`: it does not move near
  the axes of the handles.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The neck of a handle is not a point. -/
theorem Handle.period_ne_zero {w d : ℝ} (H : Handle w d) : w ≠ 0 := by
  rintro rfl
  have h := H.isLineMap 0 1 one_pos (by simpa using (pow_pos (H.stretch_pos 1) 2).le)
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint 0 H.radius) (0, 1) ((1 : ℂ), (0 : ℝ)) = 0 := by
    have h2 := (h.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => ((s : ℂ), (1 : ℝ))) ((1 : ℂ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.prodMk (hasDerivAt_const 0 1)
    have h4 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
    have h5 : neckPoint 0 H.radius ∘ (fun s : ℝ => ((s : ℂ), (1 : ℝ))) =
        fun _ => spacePoint (H.radius 1, 0) := by
      funext s
      simp [neckPoint]
    rw [h5] at h4
    rw [mfderiv_eq_fderiv]
    exact h4.unique (hasDerivAt_const 0 _)
  have h2 := h.extDeriv_apply
  rw [h1, ContinuousAlternatingMap.map_coord_zero _ 0 rfl] at h2
  exact zero_ne_one h2

section Compact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Modulo the period the lines of a strip of finite width are compact. -/
theorem ExactField.IsLineStrip.isCompact_image {F : ExactField o} {τ w : ℝ} {D : Set (ℂ × ℝ)}
    {n : ℂ × ℝ → M} (h : F.IsLineStrip τ w D n) (hw : w ≠ 0) {s t : ℝ} {b : ℝ → ℝ}
    (hb : Continuous b) (hD : {p : ℂ × ℝ | p.2 ∈ Icc s t ∧ |p.1.im| ≤ b p.2} ⊆ D) :
    IsCompact (n '' {p : ℂ × ℝ | p.2 ∈ Icc s t ∧ |p.1.im| ≤ b p.2}) := by
  set C : Set (ℂ × ℝ) := {p | |p.1.re| ≤ |w| ∧ p.2 ∈ Icc s t ∧ |p.1.im| ≤ b p.2} with hC
  have h1 : IsCompact C := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) hb.continuousOn
    refine ((isCompact_closedBall (0 : ℂ) (|w| + R)).prod isCompact_Icc).of_isClosed_subset
      ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 ?_, hp.2.1⟩
    · exact (isClosed_le (f := fun p : ℂ × ℝ => |p.1.re|) (by fun_prop) continuous_const).inter
        ((isClosed_Icc.preimage continuous_snd).inter
          (isClosed_le (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) (hb.comp continuous_snd)))
    · exact (norm_le_abs_re_add_abs_im _).trans
        (add_le_add hp.1 (hp.2.2.trans ((le_abs_self _).trans (hR _ hp.2.1))))
  convert h1.image_of_continuousOn (f := n) fun p hp =>
    (h.contMDiffAt p (hD hp.2)).continuousAt.continuousWithinAt using 1
  refine subset_antisymm ?_ (image_mono fun p hp => hp.2)
  rintro _ ⟨p, hp, rfl⟩
  have h2 : ((p.1 + (-⌊p.1.re / w⌋ : ℤ) * w, p.2) : ℂ × ℝ) ∈ C := by
    refine ⟨?_, hp.1, by simpa using hp.2⟩
    have h2 : (p.1 + (-⌊p.1.re / w⌋ : ℤ) * w).re = Int.fract (p.1.re / w) * w := by
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hw]
      simp
      ring
    rw [h2, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg w) (Int.fract_lt_one _).le
  exact ⟨_, h2, ((h.eq_iff p _ (hD hp) (hD h2.2)).2 ⟨_, rfl⟩).symm⟩

end Compact

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField

/-- The axis of a handle up to the neck. -/
theorem axis_mem_closedBall {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) :
    spacePoint ((r : ℂ), 0) ∈ closedBall 0 (H.radius 0) := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (hr.1.trans hr.2), norm_spacePoint_sq]
  simpa using pow_le_pow_left₀ hr.1 hr.2 2

/-- The lines behind the pages do not meet the axes of the handles. -/
theorem line_ne_axis (N : AlignedField F A H P ν ε δ μ B) (hB : H.radius 0 < B)
    {i j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay i)) {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0)) : N.line i p ≠ N.handle j (spacePoint (r, 0)) := by
  have h1 := axis_mem_closedBall (H := H) hr
  obtain rfl | hij := eq_or_ne i j
  · exact fun h2 => N.line_notMem i p hp ⟨_, h1, h2.symm⟩
  · refine fun h2 => disjoint_left.1 (N.disjoint hij) (.inr ⟨p, hp, rfl⟩) (h2 ▸ .inl ?_)
    exact (N.handle j).map_source ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB h1)

namespace IsGuided

/-- Off the lines behind the pages, between the times `μ / 16` and `D - μ`, a guided field does not
move. -/
theorem eventually_field_eq [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) {x : M}
    (hx : ∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), p.2 ∈ Icc (μ / 16) (N.delay j - μ) →
      N.line j p ≠ x) : ∀ᶠ y in 𝓝 x, ∀ s, (G s).field y = N.field y := by
  have hD (j : Fin g ⊕ Fin g) : {p : ℂ × ℝ | p.2 ∈ Icc (μ / 16) (N.delay j - μ) ∧
      |p.1.im| ≤ η * N.height j p.2} ⊆ lineDomain δ μ (-δ) (N.delay j) := fun p hp =>
    h.mem_lineDomain j p ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2
  have hK := isCompact_iUnion fun j => (N.isLineStrip j).isCompact_image H.period_ne_zero
    (continuous_const.mul (contDiff_neckHeight H.contDiff_stretch).continuous) (hD j)
  have hxK := hK.isClosed.isOpen_compl.mem_nhds fun h1 => by
    obtain ⟨j, p, hp, hpx⟩ := mem_iUnion.1 h1
    exact hx j p (hD j hp) hp.1 hpx
  filter_upwards [eventually_eventually_nhds.2 hxK] with y hy s
  refine ExactField.field_eq_of_eventually (hy.mono fun z hz => h.form_eq s z
    fun j p hp ht hpz => hz ?_) fun k => by rw [h.frame_eq s]
  exact mem_iUnion.2 ⟨j, p, ⟨Ioo_subset_Icc_self ht, hp.2.le⟩, hpz⟩

variable [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- Near the axes of the handles a guided field does not move. -/
theorem eventually_field_eq_axis (hμ : 0 < μ) (hB : H.radius 0 < B) (j : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0)) :
    ∀ᶠ x in 𝓝 (N.handle j (spacePoint (r, 0))), ∀ s, (G s).field x = N.field x :=
  h.eventually_field_eq hμ fun _ _ hp _ => N.line_ne_axis hB hp hr

/-- A guided field does not move near the pages, and where its lines arrive at the handles. -/
theorem eventually_field_eq_line (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (ht : p.2 ∉ Icc (μ / 16) (N.delay j - μ)) :
    ∀ᶠ x in 𝓝 (N.line j p), ∀ s, (G s).field x = N.field x := by
  refine h.eventually_field_eq hμ fun i p' hp' ht' h1 => ?_
  obtain rfl | hij := eq_or_ne i j
  · obtain ⟨k, hk⟩ := ((N.isLineStrip i).eq_iff p' p hp' hp).1 h1
    exact ht (hk ▸ ht')
  · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p', hp', rfl⟩) (h1 ▸ .inr ⟨p, hp, rfl⟩)

/-- A guided field moves in the set `A` only. -/
theorem eventually_field_eq_of_notMem (hμ : 0 < μ) {x : M} (hx : x ∉ A) :
    ∀ᶠ y in 𝓝 x, ∀ s, (G s).field y = N.field y :=
  h.eventually_field_eq hμ fun j p hp ht h1 =>
    hx (h1 ▸ N.line_mem j p hp ((by positivity : 0 < μ / 16).trans_le ht.1))

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
