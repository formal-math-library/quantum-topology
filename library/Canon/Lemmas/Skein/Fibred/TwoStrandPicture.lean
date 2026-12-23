/-
The picture of two strands over a box of a fibre chart: the curves of a shadow diagram in the
box, and the agreement of two shadow diagrams outside the box.
-/
import Canon.Lemmas.Skein.Fibred.TwoStrandBox
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.GraphMark
import Canon.Lemmas.Diagram.EventWindow

/-!
# The shadow diagram of two strands over a box

Let the shadows of a core system be two strands over a box of a fibre chart
(`Skein.Fibred.IsTwoStrandBox`), each the graph of a function over the first coordinate.  This
file reads off the picture which a shadow diagram of the system shows in the box, and compares
the shadow diagrams of two such systems which coincide away from the middle of the box.

## Main results

* `Skein.Fibred.IsTwoStrandBox.symm`: the two strands of a box may be exchanged.
* `Skein.Fibred.IsTwoStrandBox.mem_carrier_iff`: in the box the curves of a shadow diagram are
  the two graphs.
* `Skein.Fibred.IsTwoStrandBox.abs_graph_lt`: the graphs stay inside the box.
* `Skein.Fibred.IsTwoStrandBox.graph_eq_of_le`: the graphs of two systems which coincide away
  from the middle of the box agree near the vertical sides.
* `Skein.Fibred.IsTwoStrandBox.graph_ne`, `Skein.Fibred.IsTwoStrandBox.exists_crossings`: disjoint
  strands are disjoint graphs, and strands which cross twice are graphs which cross twice.
* `Skein.Fibred.IsTwoStrandBox.mark_eq_of_crossing`: the slopes and the mark of a shadow diagram
  at a crossing of the two strands.
* `Skein.Fibred.IsTwoStrandBox.agree_off`: shadow diagrams of two systems which coincide away
  from the middle of the box have the same curves and the same marks outside the open box.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {c c' : Fin n → ℝ → M} {i j : Fin n} {s₁ s₂ w ℓ h ε₁ ε₂ ζ : ℝ}

/-! ### The two strands -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The two strands of a box may be exchanged; the order of the heights is reversed. -/
theorem IsTwoStrandBox.symm (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ) :
    IsTwoStrandBox p e ψ c j i s₂ s₁ w ℓ h ε₂ ε₁ (-ζ) where
  pos_width := hbox.pos_width
  width_lt := hbox.width_lt
  pos_length := hbox.pos_length
  pos_height := hbox.pos_height
  sign₁ := hbox.sign₂
  sign₂ := hbox.sign₁
  sign_height := by
    rcases hbox.sign_height with h1 | h1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [h1, neg_neg])
  disjoint := by
    rintro ⟨hji, m, hm⟩
    refine hbox.disjoint ⟨hji.symm, -m, ?_⟩
    rw [abs_sub_comm] at hm
    have h1 : s₂ + ((-m : ℤ) : ℝ) - s₁ = s₂ - (s₁ + m) := by push_cast; ring
    rwa [h1]
  mem_source₁ := hbox.mem_source₂
  mem_source₂ := hbox.mem_source₁
  deriv_pos₁ := hbox.deriv_pos₂
  deriv_pos₂ := hbox.deriv_pos₁
  left₁ := hbox.left₂
  right₁ := hbox.right₂
  left₂ := hbox.left₁
  right₂ := hbox.right₁
  abs_lt₁ := hbox.abs_lt₂
  abs_lt₂ := hbox.abs_lt₁
  only := fun l s h1 h2 h3 => (hbox.only l s h1 h2 h3).symm
  height := fun s hs s' hs' => by
    have h1 := hbox.height s' hs' s hs
    have h2 : -ζ * (chartHeight ψ (c j s) - chartHeight ψ (c i s')) =
        ζ * (chartHeight ψ (c i s') - chartHeight ψ (c j s)) := by ring
    rwa [h2]

omit [IsManifold I ∞ M] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The curves of a core system are unchanged by integer translations of the parameter. -/
theorem IsCoreSystem.apply_sub_intCast (hc : IsCoreSystem I c) (l : Fin n) (s : ℝ) (m : ℤ) :
    c l (s - m) = c l s := by
  have h1 := hc.apply_add_intCast l (s - m) m
  rw [sub_add_cancel] at h1
  exact h1.symm

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow is continuous along the first strand of a box. -/
theorem IsTwoStrandBox.continuousOn₁ (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) :
    ContinuousOn (fun s => e (p (c i s))) (Icc (s₁ - w) (s₁ + w)) := fun s hs =>
  (hψ.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s)
    (hbox.mem_source₁ s hs)).continuousAt.continuousWithinAt

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Along the first strand of a box the first coordinate of the shadow, taken with the sign of
the direction of the strand, is strictly increasing. -/
theorem IsTwoStrandBox.strictMonoOn₁ (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) :
    StrictMonoOn (fun s => ε₁ * e (p (c i s)) 0) (Icc (s₁ - w) (s₁ + w)) := by
  have hd : ∀ s ∈ Icc (s₁ - w) (s₁ + w),
      HasDerivAt (fun s => ε₁ * e (p (c i s)) 0)
        (ε₁ * deriv (fun s => e (p (c i s)) 0) s) s := fun s hs => by
    have h1 : DifferentiableAt ℝ (fun s => e (p (c i s))) s :=
      (hψ.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s) (hbox.mem_source₁ s hs)).differentiableAt
        (by simp)
    have h2 : HasDerivAt (fun s => e (p (c i s)) 0) (deriv (fun s => e (p (c i s))) s 0) s :=
      hasDerivAt_apply h1 0
    rw [h2.deriv]
    exact h2.const_mul ε₁
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
  exact hbox.deriv_pos₁ s (Ioo_subset_Icc_self hs)

/-- The absolute value of a number times a sign. -/
theorem abs_sign_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : ℝ) : |ε * x| = |x| := by
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The middle of a strand stays in the middle.**  Let two core systems be two strands over
the same box and let the second coincide with the first at the parameters of the first window
at which the first coordinate of the shadow of the first system is at least `ℓ / 2` in absolute
value.  Then at the other parameters of the window the first coordinate of the shadow of the
second system is less than `ℓ / 2` in absolute value, too. -/
theorem IsTwoStrandBox.abs_lt_half₁ (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hbox' : IsTwoStrandBox p e ψ c' i j s₁ s₂ w ℓ h ε₁ ε₂ ζ) (hψ : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hend₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e (p (c i s)) 0| → c' i s = c i s)
    {s : ℝ} (hs : s ∈ Icc (s₁ - w) (s₁ + w)) (hlt : |e (p (c i s)) 0| < ℓ / 2) :
    |e (p (c' i s)) 0| < ℓ / 2 := by
  have hℓ := hbox.pos_length
  have hmono' := hbox'.strictMonoOn₁ hψ hc'
  have hcont : ContinuousOn (fun s => ε₁ * e (p (c i s)) 0) (Icc (s₁ - w) (s₁ + w)) :=
    continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (hbox.continuousOn₁ hψ hc))
  have habs : |ε₁ * e (p (c i s)) 0| < ℓ / 2 := by rwa [abs_sign_mul hbox.sign₁]
  rw [abs_lt] at habs
  -- the parameters at which the first system passes `-ℓ / 2` and `ℓ / 2`
  obtain ⟨a, ha, hav⟩ : ∃ a ∈ Icc (s₁ - w) s, ε₁ * e (p (c i a)) 0 = -(ℓ / 2) :=
    intermediate_value_Icc hs.1 (hcont.mono (Icc_subset_Icc_right hs.2))
      ⟨by linarith [hbox.left₁], habs.1.le⟩
  obtain ⟨b, hb, hbv⟩ : ∃ b ∈ Icc s (s₁ + w), ε₁ * e (p (c i b)) 0 = ℓ / 2 :=
    intermediate_value_Icc hs.2 (hcont.mono (Icc_subset_Icc_left hs.1))
      ⟨habs.2.le, by linarith [hbox.right₁]⟩
  have haI : a ∈ Icc (s₁ - w) (s₁ + w) := ⟨ha.1, ha.2.trans hs.2⟩
  have hbI : b ∈ Icc (s₁ - w) (s₁ + w) := ⟨hs.1.trans hb.1, hb.2⟩
  have hca : c' i a = c i a := hend₁ a haI (by
    rw [← abs_sign_mul hbox.sign₁, hav, abs_neg, abs_of_pos (by linarith)])
  have hcb : c' i b = c i b := hend₁ b hbI (by
    rw [← abs_sign_mul hbox.sign₁, hbv, abs_of_pos (by linarith)])
  have has : a < s := lt_of_le_of_ne ha.2 fun h0 => by
    rw [h0] at hav
    linarith [habs.1]
  have hsb : s < b := lt_of_le_of_ne hb.1 fun h0 => by
    rw [← h0] at hbv
    linarith [habs.2]
  have h1 : ε₁ * e (p (c' i a)) 0 < ε₁ * e (p (c' i s)) 0 := hmono' haI hs has
  have h2 : ε₁ * e (p (c' i s)) 0 < ε₁ * e (p (c' i b)) 0 := hmono' hs hbI hsb
  rw [hca, hav] at h1
  rw [hcb, hbv] at h2
  rw [← abs_sign_mul hbox.sign₁, abs_lt]
  exact ⟨h1, h2⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Between the vertical sides of a box the second coordinate of the shadow along the first
strand is bounded by a number less than the height of the box. -/
theorem IsTwoStrandBox.exists_abs_le₁ (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) :
    ∃ h₀ < h, ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| ≤ ℓ → |e (p (c i s)) 1| ≤ h₀ := by
  have hcont := hbox.continuousOn₁ hψ hc
  set S : Set ℝ := Icc (s₁ - w) (s₁ + w) ∩ (fun s => e (p (c i s))) ⁻¹' {z | |z 0| ≤ ℓ} with hS
  have hcl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      continuous_const)
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hf : ContinuousOn (fun s => h - |e (p (c i s)) 1|) S :=
    continuousOn_const.sub (continuous_abs.comp_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        (hcont.mono inter_subset_left)))
  obtain ⟨a, ha, hmin⟩ := hcomp.exists_forall_le' hf (a := 0)
    fun s hs => sub_pos.2 (hbox.abs_lt₁ s hs.1 hs.2)
  exact ⟨h - a, by linarith, fun s hs hx => by linarith [hmin s ⟨hs, hx⟩]⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two core systems which are two strands over the same box and coincide where the first
coordinate of the first strand of the first system is at least `ℓ / 2` in absolute value
coincide at every parameter of the first window, unless both shadows lie in the middle part
`|x| ≤ ℓ / 2`, `|y| ≤ h₀` of the box, where `h₀` bounds the second coordinates along the
strands. -/
theorem IsTwoStrandBox.eq_or_abs_le₁ (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hbox' : IsTwoStrandBox p e ψ c' i j s₁ s₂ w ℓ h ε₁ ε₂ ζ) (hψ : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hend₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e (p (c i s)) 0| → c' i s = c i s)
    {h₀ : ℝ}
    (hh₀ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| ≤ ℓ → |e (p (c i s)) 1| ≤ h₀)
    (hh₀' : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c' i s)) 0| ≤ ℓ → |e (p (c' i s)) 1| ≤ h₀)
    {s : ℝ} (hs : s ∈ Icc (s₁ - w) (s₁ + w)) :
    c' i s = c i s ∨ (|e (p (c i s)) 0| ≤ ℓ / 2 ∧ |e (p (c i s)) 1| ≤ h₀) ∧
      |e (p (c' i s)) 0| ≤ ℓ / 2 ∧ |e (p (c' i s)) 1| ≤ h₀ := by
  have hℓ := hbox.pos_length
  by_cases hx : ℓ / 2 ≤ |e (p (c i s)) 0|
  · exact Or.inl (hend₁ s hs hx)
  · rw [not_le] at hx
    have hx' := hbox.abs_lt_half₁ hbox' hψ hc hc' hend₁ hs hx
    exact Or.inr ⟨⟨hx.le, hh₀ s hs (by linarith)⟩, hx'.le, hh₀' s hs (by linarith)⟩

/-! ### The picture in the box -/

/-- **In the box the curves of a shadow diagram are two graphs.**  Let the shadows of a core
system be two strands over a box of a fibre chart, and let each strand be, where its first
coordinate is less than some `ℓ₁ > ℓ` (`ℓ₂ > ℓ`) in absolute value, on the graph of a function
`f₁` (`f₂`) over the first coordinate, every number of `[-ℓ, ℓ]` being the first coordinate of a
point of the strand.  Then a point of the closed box lies on the curves of a shadow diagram of
the system exactly if it lies on one of the two graphs. -/
theorem IsTwoStrandBox.mem_carrier_iff (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hc : IsCoreSystem I c) {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    {f₁ f₂ : ℝ → ℝ} {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hs₁ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    (hf₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| < ℓ₂ →
      e (p (c j s)) 1 = f₂ (e (p (c j s)) 0))
    (hs₂ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₂ - w) (s₂ + w), e (p (c j s)) 0 = ξ)
    {q : F} (hq : q ∈ e.source) (hq0 : |e q 0| ≤ ℓ) (hq1 : |e q 1| ≤ h) :
    q ∈ D.carrier ↔ e q 1 = f₁ (e q 0) ∨ e q 1 = f₂ (e q 0) := by
  rw [hD.1]
  constructor
  · rintro ⟨l, s, rfl⟩
    rcases hbox.only l s hq hq0 hq1 with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · rw [abs_lt] at hm
      have ht : s - m ∈ Icc (s₁ - w) (s₁ + w) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [← hc.apply_sub_intCast l s m] at hq0 ⊢
      exact Or.inl (hf₁ _ ht (hq0.trans_lt hℓ₁))
    · rw [abs_lt] at hm
      have ht : s - m ∈ Icc (s₂ - w) (s₂ + w) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [← hc.apply_sub_intCast l s m] at hq0 ⊢
      exact Or.inr (hf₂ _ ht (hq0.trans_lt hℓ₂))
  · have key : ∀ y ∈ e.source, e y 0 = e q 0 → e y 1 = e q 1 → y = q := fun y hy h0 h1 =>
      e.injOn hy hq (by
        ext k
        fin_cases k
        · exact h0
        · exact h1)
    rintro (hq' | hq')
    · obtain ⟨s, hs, hsx⟩ := hs₁ (e q 0) hq0
      have hsI := Ioo_subset_Icc_self hs
      refine ⟨i, s, key _ (hbox.mem_source₁ s hsI) hsx ?_⟩
      rw [hf₁ s hsI (by rw [hsx]; exact hq0.trans_lt hℓ₁), hsx, hq']
    · obtain ⟨s, hs, hsx⟩ := hs₂ (e q 0) hq0
      have hsI := Ioo_subset_Icc_self hs
      refine ⟨j, s, key _ (hbox.mem_source₂ s hsI) hsx ?_⟩
      rw [hf₂ s hsI (by rw [hsx]; exact hq0.trans_lt hℓ₂), hsx, hq']

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The graph of the first strand of a box stays inside the box. -/
theorem IsTwoStrandBox.abs_graph_lt (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    {f₁ : ℝ → ℝ} {ℓ₁ : ℝ} (hℓ₁ : ℓ < ℓ₁)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hs₁ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    {ξ : ℝ} (hξ : |ξ| ≤ ℓ) : |f₁ ξ| < h := by
  obtain ⟨s, hs, rfl⟩ := hs₁ ξ hξ
  have hsI := Ioo_subset_Icc_self hs
  rw [← hf₁ s hsI (hξ.trans_lt hℓ₁)]
  exact hbox.abs_lt₁ s hsI hξ

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The graphs of two systems agree near the vertical sides of the box.**  Let the core
system `c'` coincide with `c` at the parameters of a window at which the first coordinate of
the shadow of `c` is at least `ℓ / 2` in absolute value, and let the strands of `c` and `c'`
over the window be on the graphs of `g` and `f`.  Then `f` and `g` agree at the numbers of
absolute value between `ℓ / 2` and `ℓ`. -/
theorem graph_eq_of_le {f g : ℝ → ℝ} {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hend : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e (p (c i s)) 0| → c' i s = c i s)
    (hg : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = g (e (p (c i s)) 0))
    (hs : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    (hf : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c' i s)) 0| < ℓ₂ →
      e (p (c' i s)) 1 = f (e (p (c' i s)) 0))
    {ξ : ℝ} (h1 : ℓ / 2 ≤ |ξ|) (h2 : |ξ| ≤ ℓ) : f ξ = g ξ := by
  obtain ⟨s, hs', rfl⟩ := hs ξ h2
  have hsI := Ioo_subset_Icc_self hs'
  have h3 := hend s hsI h1
  have h4 := hf s hsI (by rw [h3]; exact h2.trans_lt hℓ₂)
  rw [h3] at h4
  rw [← h4, hg s hsI (h2.trans_lt hℓ₁)]

/-! ### The crossings of the two strands -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A parameter of the closed window of the first strand whose shadow lies between the vertical
sides of the box lies in the open window. -/
theorem IsTwoStrandBox.mem_Ioo_of_abs_le (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    {t : ℝ} (ht : t ∈ Icc (s₁ - w) (s₁ + w)) (hx : |e (p (c i t)) 0| ≤ ℓ) :
    t ∈ Ioo (s₁ - w) (s₁ + w) := by
  have h1 : |ε₁ * e (p (c i t)) 0| ≤ ℓ := by rwa [abs_sign_mul hbox.sign₁]
  rw [abs_le] at h1
  refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩
  · rw [← h0] at h1
    linarith [hbox.left₁]
  · rw [h0] at h1
    linarith [hbox.right₁]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point of the domain of a chart of the surface is the point with its two coordinates. -/
theorem symm_apply_eq_of_apply_eq {y : F} (hy : y ∈ e.source) {a b : ℝ} (h0 : e y 0 = a)
    (h1 : e y 1 = b) : e.symm !₂[a, b] = y := by
  have h2 : !₂[a, b] = e y := by
    ext k
    fin_cases k
    · exact h0.symm
    · exact h1.symm
  rw [h2, e.left_inv hy]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Over a number of `[-ℓ, ℓ]` at which the graphs of the two strands of a box have the same
height, the two strands have a common shadow. -/
theorem IsTwoStrandBox.exists_shadow_eq_of_graph_eq
    (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ) {f₁ f₂ : ℝ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hs₁ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    (hf₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| < ℓ₂ →
      e (p (c j s)) 1 = f₂ (e (p (c j s)) 0))
    (hs₂ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₂ - w) (s₂ + w), e (p (c j s)) 0 = ξ)
    {x : ℝ} (hx : |x| ≤ ℓ) (h12 : f₁ x = f₂ x) :
    ∃ s ∈ Ioo (s₁ - w) (s₁ + w), ∃ s' ∈ Ioo (s₂ - w) (s₂ + w),
      e (p (c i s)) 0 = x ∧ p (c i s) = p (c j s') := by
  obtain ⟨s, hs, hsx⟩ := hs₁ x hx
  obtain ⟨s', hs', hsx'⟩ := hs₂ x hx
  have hsI := Ioo_subset_Icc_self hs
  have hsI' := Ioo_subset_Icc_self hs'
  refine ⟨s, hs, s', hs', hsx,
    e.injOn (hbox.mem_source₁ s hsI) (hbox.mem_source₂ s' hsI') ?_⟩
  ext k
  fin_cases k
  · exact hsx.trans hsx'.symm
  · have h1 := hf₁ s hsI (by rw [hsx]; exact hx.trans_lt hℓ₁)
    have h2 := hf₂ s' hsI' (by rw [hsx']; exact hx.trans_lt hℓ₂)
    rw [hsx] at h1
    rw [hsx'] at h2
    exact h1.trans (h12.trans h2.symm)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Disjoint strands are disjoint graphs**: over the box the graphs of two strands with
disjoint shadows do not meet. -/
theorem IsTwoStrandBox.graph_ne (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hdisj : StrandsDisjoint p c i j s₁ s₂ w) {f₁ f₂ : ℝ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hs₁ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    (hf₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| < ℓ₂ →
      e (p (c j s)) 1 = f₂ (e (p (c j s)) 0))
    (hs₂ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₂ - w) (s₂ + w), e (p (c j s)) 0 = ξ)
    {x : ℝ} (hx : |x| ≤ ℓ) : f₁ x ≠ f₂ x := fun h12 => by
  obtain ⟨s, hs, s', hs', -, heq⟩ :=
    hbox.exists_shadow_eq_of_graph_eq hℓ₁ hℓ₂ hf₁ hs₁ hf₂ hs₂ hx h12
  exact hdisj s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') heq

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Strands which cross twice are graphs which cross twice.**  Let the two strands of a box
cross exactly twice, over numbers of absolute value less than `d ≤ ℓ`, and let them be graphs
over the first coordinate.  Then the two crossings lie at parameters of the open windows, over
two numbers `x₁ < x₂`, and over `[-ℓ, ℓ]` the two graphs have the same height exactly at `x₁`
and `x₂`. -/
theorem IsTwoStrandBox.exists_crossings (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) {d : ℝ} (hd : d ≤ ℓ)
    (hcross : StrandsCrossTwice p e c i j s₁ s₂ w d) {f₁ f₂ : ℝ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hs₁ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₁ - w) (s₁ + w), e (p (c i s)) 0 = ξ)
    (hf₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| < ℓ₂ →
      e (p (c j s)) 1 = f₂ (e (p (c j s)) 0))
    (hs₂ : ∀ ξ, |ξ| ≤ ℓ → ∃ s ∈ Ioo (s₂ - w) (s₂ + w), e (p (c j s)) 0 = ξ) :
    ∃ t₁ ∈ Ioo (s₁ - w) (s₁ + w), ∃ t₂ ∈ Ioo (s₁ - w) (s₁ + w),
      ∃ t₁' ∈ Ioo (s₂ - w) (s₂ + w), ∃ t₂' ∈ Ioo (s₂ - w) (s₂ + w),
      p (c i t₁) = p (c j t₁') ∧ p (c i t₂) = p (c j t₂') ∧
      e (p (c i t₁)) 0 < e (p (c i t₂)) 0 ∧ |e (p (c i t₁)) 0| < d ∧ |e (p (c i t₂)) 0| < d ∧
      ∀ x, |x| ≤ ℓ → (f₁ x = f₂ x ↔ x = e (p (c i t₁)) 0 ∨ x = e (p (c i t₂)) 0) := by
  obtain ⟨t₁, t₂, t₁', t₂', ht₁, ht₂, ht₁', ht₂', hne, h1, h2, hd1, hd2, huniq⟩ := hcross
  have hI₁ := hbox.mem_Ioo_of_abs_le ht₁ (hd1.le.trans hd)
  have hI₂ := hbox.mem_Ioo_of_abs_le ht₂ (hd2.le.trans hd)
  have hI₁' := hbox.symm.mem_Ioo_of_abs_le ht₁' (by rw [← h1]; exact hd1.le.trans hd)
  have hI₂' := hbox.symm.mem_Ioo_of_abs_le ht₂' (by rw [← h2]; exact hd2.le.trans hd)
  -- the two graphs have the same height exactly over the two crossings
  have hval : ∀ t ∈ Icc (s₁ - w) (s₁ + w), ∀ t' ∈ Icc (s₂ - w) (s₂ + w),
      p (c i t) = p (c j t') → |e (p (c i t)) 0| < d →
      f₁ (e (p (c i t)) 0) = f₂ (e (p (c i t)) 0) := by
    intro t ht t' ht' heq hdt
    have hA := hf₁ t ht ((hdt.trans_le hd).trans hℓ₁)
    have hB := hf₂ t' ht' (by rw [← heq]; exact (hdt.trans_le hd).trans hℓ₂)
    rw [← heq] at hB
    exact hA.symm.trans hB
  have hzero : ∀ x, |x| ≤ ℓ →
      (f₁ x = f₂ x ↔ x = e (p (c i t₁)) 0 ∨ x = e (p (c i t₂)) 0) := by
    intro x hx
    constructor
    · intro h12
      obtain ⟨s, hs, s', hs', hsx, heq⟩ :=
        hbox.exists_shadow_eq_of_graph_eq hℓ₁ hℓ₂ hf₁ hs₁ hf₂ hs₂ hx h12
      rcases huniq s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') heq with
        ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inl (by rw [← hsx, h3])
      · exact Or.inr (by rw [← hsx, h3])
    · rintro (rfl | rfl)
      · exact hval t₁ ht₁ t₁' ht₁' h1 hd1
      · exact hval t₂ ht₂ t₂' ht₂' h2 hd2
  have hx12 : e (p (c i t₁)) 0 ≠ e (p (c i t₂)) 0 := fun h0 =>
    hne ((hbox.strictMonoOn₁ hψ hc).injOn ht₁ ht₂ (congrArg (fun x => ε₁ * x) h0))
  rcases lt_or_gt_of_ne hx12 with hlt | hgt
  · exact ⟨t₁, hI₁, t₂, hI₂, t₁', hI₁', t₂', hI₂', h1, h2, hlt, hd1, hd2, hzero⟩
  · exact ⟨t₂, hI₂, t₁, hI₁, t₂', hI₂', t₁', hI₁', h2, h1, hgt, hd2, hd1,
      fun x hx => (hzero x hx).trans or_comm⟩

/-- **The mark at a crossing of the two strands of a box.**  Let the shadows of a core system
be regular and two strands over a box of a fibre chart, on the graphs of two smooth functions
`f₁` and `f₂`, and let a point of the first strand and a point of the second one have the same
shadow, between the vertical sides of the box.  Then the two graphs have different slopes at
the crossing, and the marked pair of corners of a shadow diagram is the set on which
`(y - f₁ x) (y - f₂ x)` has the sign of `ζ` times the slope of `f₁` minus the slope of `f₂`:
the corners above and below both graphs if the upper strand is the steeper one, the corners
between the graphs otherwise. -/
theorem IsTwoStrandBox.mark_eq_of_crossing
    (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ) (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) {f₁ f₂ : ℝ → ℝ}
    (hcf₁ : ContDiff ℝ ∞ f₁) (hcf₂ : ContDiff ℝ ∞ f₂) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : ℓ < ℓ₁) (hℓ₂ : ℓ < ℓ₂)
    (hf₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| < ℓ₁ →
      e (p (c i s)) 1 = f₁ (e (p (c i s)) 0))
    (hf₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| < ℓ₂ →
      e (p (c j s)) 1 = f₂ (e (p (c j s)) 0))
    {t t' : ℝ} (ht : t ∈ Ioo (s₁ - w) (s₁ + w)) (ht' : t' ∈ Ioo (s₂ - w) (s₂ + w))
    (heq : p (c i t) = p (c j t')) (hx : |e (p (c i t)) 0| ≤ ℓ) :
    deriv f₁ (e (p (c i t)) 0) ≠ deriv f₂ (e (p (c i t)) 0) ∧
      D.mark (p (c i t)) =
        ((fun q => 0 < ζ * (deriv f₁ (e (p (c i t)) 0) - deriv f₂ (e (p (c i t)) 0)) *
          ((e q 1 - f₁ (e q 0)) * (e q 1 - f₂ (e q 0))) : F → Prop) :
            Filter.Germ (𝓝 (p (c i t))) Prop) := by
  have htI := Ioo_subset_Icc_self ht
  have htI' := Ioo_subset_Icc_self ht'
  have hsrc : p (c i t) ∈ e.source := hbox.mem_source₁ t htI
  have hsrc' : p (c j t') ∈ e.source := hbox.mem_source₂ t' htI'
  have hne : ¬ (i = j ∧ ∃ k : ℤ, t' = t + k) := by
    rintro ⟨hij, k, hk⟩
    refine hbox.disjoint ⟨hij, -k, ?_⟩
    have h1 : s₂ + ((-k : ℤ) : ℝ) - s₁ = (s₂ - t') + (t - s₁) := by
      rw [hk]
      push_cast
      ring
    rw [h1, abs_le]
    exact ⟨by linarith [htI.2, htI'.2, htI.1, htI'.1], by linarith [htI.2, htI'.2, htI.1, htI'.1]⟩
  -- the two branches and their graphs near the crossing
  have hγ₁ : ContDiffAt ℝ ∞ (fun s => e (p (c i s))) t :=
    hψ.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i t) hsrc
  have hγ₂ : ContDiffAt ℝ ∞ (fun s => e (p (c j s))) t' :=
    hψ.contDiffAt_comp (hc.1 j) (hc.2.2.2.2 j t') hsrc'
  have hx' : |e (p (c j t')) 0| ≤ ℓ := by rwa [← heq]
  have hg₁ : ∀ᶠ r in 𝓝 t, e (p (c i r)) 1 = f₁ (e (p (c i r)) 0) := by
    have h1 : ∀ᶠ r in 𝓝 t, |e (p (c i r)) 0| < ℓ₁ :=
      (continuous_abs.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.continuousAt.comp hγ₁.continuousAt)).eventually
          (gt_mem_nhds (hx.trans_lt hℓ₁))
    filter_upwards [h1, Ioo_mem_nhds ht.1 ht.2] with r hr hrI
    exact hf₁ r (Ioo_subset_Icc_self hrI) hr
  have hg₂ : ∀ᶠ r in 𝓝 t', e (p (c j r)) 1 = f₂ (e (p (c j r)) 0) := by
    have h1 : ∀ᶠ r in 𝓝 t', |e (p (c j r)) 0| < ℓ₂ :=
      (continuous_abs.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.continuousAt.comp hγ₂.continuousAt)).eventually
          (gt_mem_nhds (hx'.trans_lt hℓ₂))
    filter_upwards [h1, Ioo_mem_nhds ht'.1 ht'.2] with r hr hrI
    exact hf₂ r (Ioo_subset_Icc_self hrI) hr
  have hdf₁ : ∀ x, DifferentiableAt ℝ f₁ x := fun x => hcf₁.differentiable (by simp) x
  have hdf₂ : ∀ x, DifferentiableAt ℝ f₂ x := fun x => hcf₂.differentiable (by simp) x
  -- the slopes are different, since the velocities are independent
  have hslope : deriv f₁ (e (p (c i t)) 0) ≠ deriv f₂ (e (p (c i t)) 0) :=
    hreg.deriv_ne_of_graphs hp hc hψ heq hsrc hne (hdf₁ _) (hdf₂ _) hg₁ hg₂
  refine ⟨hslope, ?_⟩
  have hζ : ζ ≠ 0 := by
    rcases hbox.sign_height with h1 | h1 <;> rw [h1] <;> norm_num
  refine hD.mark_eq_of_graphs hp hc hreg hψ rfl heq.symm hsrc hne
    (hcf₁.contDiffAt.of_le (by simp)) (hcf₂.contDiffAt.of_le (by simp)) hg₁ hg₂
    (mul_ne_zero hζ (sub_ne_zero.2 hslope)) ?_
  rw [sign_mul, sign_mul, sign_eq_of_mul_pos (hbox.height t htI t' htI')]

/-! ### Outside the box -/

/-- The closed box `|x| ≤ a`, `|y| ≤ b` of the plane is compact. -/
theorem isCompact_setOf_abs_le (a b : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ a ∧ |z 1| ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := a + b)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_abs_add_abs z).trans (add_le_add hz.1 hz.2)

/-- **Shadow diagrams of two systems agree outside the box.**  Let two core systems with
regular shadows be two strands over the same box of a fibre chart, with the same data, and let
them coincide outside the two windows and, on the windows, where the first coordinate of the
shadow of the first system is at least `ℓ / 2` in absolute value.  Then shadow diagrams of the
two systems have the same curves and the same marks at every point of the surface outside the
open box. -/
theorem IsTwoStrandBox.agree_off [T2Space F] (hp : IsSmoothlyFibred o p)
    (hψ : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hreg : IsRegularOver o p c univ) (hreg' : IsRegularOver o p c' univ)
    (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hbox' : IsTwoStrandBox p e ψ c' i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hoff : ∀ l s, ¬ InWindow i s₁ w l s → ¬ InWindow j s₂ w l s → c' l s = c l s)
    (hend₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e (p (c i s)) 0| → c' i s = c i s)
    (hend₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), ℓ / 2 ≤ |e (p (c j s)) 0| → c' j s = c j s)
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hD' : IsShadowDiagram o p c' D') {q : F}
    (hq : q ∈ e.source → ¬ (|e q 0| < ℓ ∧ |e q 1| < h)) :
    (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q := by
  have hℓ := hbox.pos_length
  obtain ⟨h₁, hh₁, H₁⟩ := hbox.exists_abs_le₁ hψ hc
  obtain ⟨h₂, hh₂, H₂⟩ := hbox.symm.exists_abs_le₁ hψ hc
  obtain ⟨h₁', hh₁', H₁'⟩ := hbox'.exists_abs_le₁ hψ hc'
  obtain ⟨h₂', hh₂', H₂'⟩ := hbox'.symm.exists_abs_le₁ hψ hc'
  set h₀ : ℝ := max (max h₁ h₂) (max h₁' h₂') with hh₀
  have hh₀h : h₀ < h := max_lt (max_lt hh₁ hh₂) (max_lt hh₁' hh₂')
  have hle₁ : h₁ ≤ h₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hle₂ : h₂ ≤ h₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hle₁' : h₁' ≤ h₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂' : h₂' ≤ h₀ := (le_max_right _ _).trans (le_max_right _ _)
  -- the middle part of the box, a compact set of the surface
  set K : Set F := e.symm '' {z | |z 0| ≤ ℓ / 2 ∧ |z 1| ≤ h₀} with hK
  have hKc : IsClosed K := ((isCompact_setOf_abs_le (ℓ / 2) h₀).image_of_continuousOn
    (e.continuousOn_symm.mono (by rw [hψ.target_eq]; exact subset_univ _))).isClosed
  have hmemK : ∀ y ∈ e.source, |e y 0| ≤ ℓ / 2 → |e y 1| ≤ h₀ → y ∈ K := fun y hy h1 h2 =>
    ⟨e y, ⟨h1, h2⟩, e.left_inv hy⟩
  have hqK : q ∉ K := by
    rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    have hzt : z ∈ e.target := by
      rw [hψ.target_eq]
      exact mem_univ z
    refine hq (e.map_target hzt) ?_
    rw [e.right_inv hzt]
    exact ⟨lt_of_le_of_lt hz0 (by linarith), lt_of_le_of_lt hz1 hh₀h⟩
  -- the two systems coincide at all parameters with a shadow outside the middle part
  have key : ∀ l s, p (c l s) ∉ K ∨ p (c' l s) ∉ K → c' l s = c l s := by
    intro l s hls
    by_cases hw₁ : InWindow i s₁ w l s
    · obtain ⟨rfl, m, hm⟩ := hw₁
      rw [abs_lt] at hm
      have ht : s - m ∈ Icc (s₁ - w) (s₁ + w) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [← hc.apply_sub_intCast l s m, ← hc'.apply_sub_intCast l s m] at hls ⊢
      rcases hbox.eq_or_abs_le₁ hbox' hψ hc hc' hend₁
        (fun s hs hx => (H₁ s hs hx).trans hle₁) (fun s hs hx => (H₁' s hs hx).trans hle₁')
        ht with h1 | ⟨⟨h1, h2⟩, h3, h4⟩
      · exact h1
      · rcases hls with h5 | h5
        · exact absurd (hmemK _ (hbox.mem_source₁ _ ht) h1 h2) h5
        · exact absurd (hmemK _ (hbox'.mem_source₁ _ ht) h3 h4) h5
    by_cases hw₂ : InWindow j s₂ w l s
    · obtain ⟨rfl, m, hm⟩ := hw₂
      rw [abs_lt] at hm
      have ht : s - m ∈ Icc (s₂ - w) (s₂ + w) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [← hc.apply_sub_intCast l s m, ← hc'.apply_sub_intCast l s m] at hls ⊢
      rcases hbox.symm.eq_or_abs_le₁ hbox'.symm hψ hc hc' hend₂
        (fun s hs hx => (H₂ s hs hx).trans hle₂) (fun s hs hx => (H₂' s hs hx).trans hle₂')
        ht with h1 | ⟨⟨h1, h2⟩, h3, h4⟩
      · exact h1
      · rcases hls with h5 | h5
        · exact absurd (hmemK _ (hbox.mem_source₂ _ ht) h1 h2) h5
        · exact absurd (hmemK _ (hbox'.mem_source₂ _ ht) h3 h4) h5
    exact hoff l s hw₁ hw₂
  refine ⟨?_, ?_⟩
  · rw [hD.1, hD'.1]
    constructor
    · rintro ⟨l, s, rfl⟩
      exact ⟨l, s, by rw [key l s (Or.inl hqK)]⟩
    · rintro ⟨l, s, rfl⟩
      exact ⟨l, s, by rw [key l s (Or.inr hqK)]⟩
  · refine IsShadowDiagram.mark_eq_of_eventually_eq hp hc' hc hreg' hreg hD' hD
      (hKc.isOpen_compl.mem_nhds hqK) (fun l s hs => ?_) fun l s hs => ⟨l, s, ?_⟩
    · refine ⟨l, id, contDiffAt_id, by rw [deriv_id]; exact one_ne_zero, ?_⟩
      filter_upwards [(hp.1.continuous_comp_core hc l).continuousAt.eventually
        (hKc.isOpen_compl.mem_nhds hs)] with r hr
      exact (key l r (Or.inl hr)).symm
    · exact (key l s (Or.inr hs)).symm

end Skein.Fibred

