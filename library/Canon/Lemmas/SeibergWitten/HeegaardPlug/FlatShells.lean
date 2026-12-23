/-
The flat balls about the zeros of a plug, behind the edges of its pages.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm

/-!
# The shells of the flat balls

Near a holomorphic disc the lines of a plug are known near the edges of the pages and in small balls
about the zeros. The remaining points of the flat balls about the zeros have times between those of
the pages and those outside the plug, or they lie on lines at a distance from the curves of the
diagram. These lines form a compact set, which does not meet the disc.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.gap`: the points between the pages and the outside.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isCompact_lines`: lines at a distance from curves.
* `SeibergWitten.HeegaardPlug.exists_forall_mem_shell`: the flat balls behind the pages.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- A point on the pages at a distance from the short orbit like that of the zeros. -/
theorem eq_of_winding_page (hT : 6 < T) {q : S × ℝ} (hq : q ∈ F.page.source) {t : ℝ}
    (ht : t ∈ Ioo (3 / 4 : ℝ) (9 / 4)) (h : F.winding (F.page q) = exp (2 * π / T * (t * I))) :
    q.2 = t ∧ F.height q.1 = 0 := by
  rw [F.winding_page q hq] at h
  have hq2 := (F.page_source ▸ hq).2.1
  have h0 : (2 * π / T * (t * I) : ℂ) = 2 * π / T * ((0 : ℝ) + t * I) := by simp
  obtain ⟨m, hm⟩ := exists_eq_add_mul_of_exp_eq (by linarith) (h.trans (congrArg exp h0))
  have hm0 : m = 0 := by
    by_contra h1
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h1
    have h3 : |(m : ℝ)| * T < 3 / 2 := by
      rw [← abs_of_pos (show 0 < T by linarith), ← abs_mul, abs_lt]
      constructor <;> linarith [hq2.1, hq2.2, ht.1, ht.2]
    nlinarith
  refine ⟨by simpa [hm0] using hm, ?_⟩
  have h1 := congrArg norm h
  rw [h0, norm_exp_time, norm_exp_time, Real.exp_eq_exp, mul_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- The points of a disc near one of its edges are near the curves. -/
theorem exists_forall_mem_of_disc {C C' : Fin g → Set S} {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus C) (torus C') x y u) {V : Set S} (hV : IsOpen V) {τ : ℝ}
    (hτ : τ = 1 ∧ (∀ i, C i ⊆ V) ∨ τ = 2 ∧ ∀ i, C' i ⊆ V) :
    ∃ s > 0, ∀ q ∈ F.page.source, F.page q ∈ {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t,
      ∃ p ∈ points (stripForm u (s, t)), p ≠ c.symm 0 ∧ F.page (p, 2 - s) = x} →
        |q.2 - τ| < s → q.1 ∈ V := by
  have hN : IsOpen (SymmetricProductSpace.mk '' univ.pi fun _ : Fin g => V) :=
    isOpenMap_mk _ (isOpen_set_pi finite_univ fun _ _ => hV)
  obtain ⟨σ, hσ1, hx, hy, h0⟩ : ∃ σ : ℝ, (σ = 1 ∧ τ = 1 ∨ σ = -1 ∧ τ = 2) ∧
      x ∈ SymmetricProductSpace.mk '' univ.pi (fun _ : Fin g => V) ∧
      y ∈ SymmetricProductSpace.mk '' univ.pi (fun _ : Fin g => V) ∧
      ∀ s, stripForm u (1 / 2 + σ * (1 / 2 - 0), s) ∈
        SymmetricProductSpace.mk '' univ.pi fun _ : Fin g => V := by
    have h1 {C : Fin g → Set S} (hC : ∀ i, C i ⊆ V) {w} (hw : w ∈ torus C) :
        w ∈ SymmetricProductSpace.mk '' univ.pi fun _ : Fin g => V := by
      obtain ⟨p, hp, rfl⟩ := hw
      exact ⟨p, fun i _ => hC i (hp i), rfl⟩
    obtain ⟨hx, hy⟩ := mem_inter_of_isWhitneyDisk hu
    obtain ⟨rfl, hV⟩ | ⟨rfl, hV⟩ := hτ
    · refine ⟨1, .inl ⟨rfl, rfl⟩, h1 hV hx.1, h1 hV hy.1, fun s => h1 hV ?_⟩
      rw [show (1 / 2 + 1 * (1 / 2 - 0) : ℝ) = 1 by norm_num]
      exact StripDisc.stripForm_mem_of_one hu s
    · refine ⟨-1, .inr ⟨rfl, rfl⟩, h1 hV hx.2, h1 hV hy.2, fun s => h1 hV ?_⟩
      rw [show (1 / 2 + -1 * (1 / 2 - 0) : ℝ) = 0 by norm_num]
      exact StripDisc.stripForm_mem_of_zero hu s
  obtain ⟨ℓ, hℓ, h1⟩ := exists_forall_stripForm_mem hu (hσ1.imp And.left And.left) hN hx hy
    h0
  refine ⟨ℓ, hℓ.1, fun q hq ⟨s, hs, t, p, hp, hpc, hpq⟩ hqs => ?_⟩
  have h2 : (p, 2 - s) ∈ F.page.source :=
    F.mem_page_source_of_mem_Ioo hpc ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain rfl := F.page.injOn h2 hq hpq
  obtain ⟨r, hr, hrs⟩ : ∃ r ∈ Icc 0 ℓ, 1 / 2 + σ * (1 / 2 - r) = s := by
    rcases hσ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h3 := abs_lt.1 hqs
      exact ⟨1 - s, ⟨by linarith [hs.2], by linarith⟩, by ring⟩
    · have h3 := abs_lt.1 hqs
      exact ⟨s, ⟨hs.1.le, by linarith⟩, by ring⟩
  obtain ⟨p', hp', h3⟩ := h1 t r hr
  rw [hrs] at h3
  obtain ⟨i, rfl⟩ := mem_points_mk.1 (h3 ▸ hp)
  exact hp' i trivial

variable [RiemannSurface S] [CompactSpace S]

/-- **The lines near a time** `τ` at which those of the curve `C` begin or end. -/
theorem exists_isCompact_lines (hT : 6 < T) {τ : ℝ} (hτ : τ = 1 ∨ τ = 2) {C W : Set S} {K D : Set M}
    (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W)
    (hCs : ∀ q : S × ℝ, q.1 ∉ C → q.1 ≠ c.symm 0 → |q.2 - τ| ≤ 1 / 8 → q ∈ F.page.source)
    (hCτ : ∀ p, (p, τ) ∈ F.page.source → p ∉ C) (hK : IsCompact K)
    (hKτ : ∀ x ∈ K, F.winding x = exp (2 * π / T * (τ * I)) → x ∈ F.page.target)
    (hD : ∀ V, IsOpen V → C ⊆ V → ∃ s > 0, ∀ q ∈ F.page.source, F.page q ∈ D → |q.2 - τ| < s →
      q.1 ∈ V) :
    ∃ Z, IsCompact Z ∧ Z ⊆ F.page.target ∧ Disjoint Z (closure D) ∧ ∃ s > 0, ∀ t, |t - τ| ≤ s →
      ∀ x, F.winding x = exp (2 * π / T * (t * I)) → (x ∈ K → x ∈ interior Z) ∧
        ∀ q ∈ F.page.source, F.page q = x → q.1 ∈ W ∨ x ∈ interior Z := by
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hτ2 : τ ∈ Icc (1 : ℝ) 2 := by rcases hτ with rfl | rfl <;> norm_num
  have hτt {t : ℝ} (ht : |t - τ| ≤ 1 / 8) : t ∈ Ioo (3 / 4 : ℝ) (9 / 4) := by
    have := abs_le.1 ht
    exact ⟨by linarith [hτ2.1], by linarith [hτ2.2]⟩
  -- the lines near the short orbit
  obtain ⟨U, hU, hcU, hUh⟩ := mem_nhdsWithin.1 (F.tendsto_height.eventually_lt_atBot (-1))
  obtain ⟨V₀, hV₀, hcV₀, hV₀U⟩ := normal_exists_closure_subset (isClosed_singleton (x := c.symm 0))
    hU (singleton_subset_iff.2 hcU)
  -- the lines of the points of `K` with the time `τ`
  let Kτ : Set M := K ∩ F.winding ⁻¹' {exp (2 * π / T * (τ * I))}
  have hKc : IsCompact Kτ :=
    hK.inter_right (isClosed_singleton.preimage F.contMDiff_winding.continuous)
  have hKt : Kτ ⊆ F.page.target := fun x hx => hKτ x hx.1 hx.2
  have hL : IsCompact (Prod.fst '' (F.page.symm '' Kτ)) :=
    (hKc.image_of_continuousOn (F.page.continuousOn_symm.mono hKt)).image continuous_fst
  have hLC : C ⊆ (Prod.fst '' (F.page.symm '' Kτ))ᶜ := by
    rintro _ hp ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h1 := F.page.map_target (hKt hx)
    have h2 := F.eq_of_winding_page hT h1 (hτt (t := τ) (by simp))
      ((congrArg F.winding (F.page.right_inv (hKt hx))).trans hx.2)
    exact hCτ _ (h2.1 ▸ h1) hp
  obtain ⟨W₁, hW₁, hCW₁, hW₁W⟩ := normal_exists_closure_subset hC.isClosed
    (hW.inter hL.isClosed.isOpen_compl) (subset_inter hCW hLC)
  obtain ⟨W₂, hW₂, hCW₂, hW₂W⟩ := normal_exists_closure_subset hC.isClosed hW₁ hCW₁
  obtain ⟨s₀, hs₀, hsD⟩ := hD W₂ hW₂ hCW₂
  -- the points of `K` with times near `τ`
  let O : Set M := F.page '' (F.page.source ∩ (closure W₁)ᶜ ×ˢ univ)
  have hO : IsOpen O := F.page.isOpen_image_source_inter
    (isClosed_closure.isOpen_compl.prod isOpen_univ)
  have hKO : ∀ᶠ t : ℝ in 𝓝 τ, ∀ x ∈ K, F.winding x = exp (2 * π / T * (t * I)) → x ∈ O := by
    have h1 : IsCompact (F.winding '' (K \ O)) :=
      (hK.diff hO).image F.contMDiff_winding.continuous
    have h2 : exp (2 * π / T * (τ * I)) ∉ F.winding '' (K \ O) := by
      rintro ⟨x, hx, h2⟩
      have h3 : x ∈ Kτ := ⟨hx.1, h2⟩
      exact hx.2 ⟨F.page.symm x, ⟨F.page.map_target (hKt h3), fun h4 =>
        (hW₁W h4).2 ⟨_, ⟨x, h3, rfl⟩, rfl⟩, trivial⟩, F.page.right_inv (hKt h3)⟩
    have h3 : Continuous fun t : ℝ => exp (2 * π / T * (t * I)) := by fun_prop
    filter_upwards [h3.continuousAt.eventually (h1.isClosed.isOpen_compl.mem_nhds h2)]
      with t ht x hx hxt
    by_contra h4
    exact ht ⟨x, ⟨hx, h4⟩, hxt⟩
  obtain ⟨s₁, hs₁, hsO⟩ := Metric.eventually_nhds_iff_ball.1 hKO
  obtain ⟨s, hs, hss₀, hss₁, hs8⟩ : ∃ s > 0, 2 * s < s₀ ∧ s < s₁ ∧ 2 * s < 1 / 8 := by
    have h1 := min_le_right (s₀ / 4) (min (s₁ / 2) (1 / 32))
    exact ⟨min (s₀ / 4) (min (s₁ / 2) (1 / 32)), by positivity,
      by linarith [min_le_left (s₀ / 4) (min (s₁ / 2) (1 / 32))],
      by linarith [min_le_left (s₁ / 2) (1 / 32)], by linarith [min_le_right (s₁ / 2) (1 / 32)]⟩
  have hsub : (W₁ᶜ ∩ V₀ᶜ) ×ˢ Icc (τ - 2 * s) (τ + 2 * s) ⊆ F.page.source := fun q hq =>
    hCs q (fun h => hq.1.1 (hCW₁ h)) (fun h => hq.1.2 (hcV₀ h))
      (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  refine ⟨F.page '' ((W₁ᶜ ∩ V₀ᶜ) ×ˢ Icc (τ - 2 * s) (τ + 2 * s)),
    ((hW₁.isClosed_compl.inter hV₀.isClosed_compl).isCompact.prod
      isCompact_Icc).image_of_continuousOn (F.page.continuousOn.mono hsub), ?_, ?_, s, hs,
        fun t ht x hx => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact F.page.map_source (hsub hq)
  · have h1 : IsOpen (F.page '' (F.page.source ∩ (closure W₂)ᶜ ×ˢ Ioo (τ - s₀) (τ + s₀))) :=
      F.page.isOpen_image_source_inter (isClosed_closure.isOpen_compl.prod isOpen_Ioo)
    have h2 : (W₁ᶜ ∩ V₀ᶜ) ×ˢ Icc (τ - 2 * s) (τ + 2 * s) ⊆
        F.page.source ∩ (closure W₂)ᶜ ×ˢ Ioo (τ - s₀) (τ + s₀) := fun q hq =>
      ⟨hsub hq, fun h => hq.1.1 (hW₂W h), by linarith [hq.2.1], by linarith [hq.2.2]⟩
    refine Disjoint.mono_left (image_mono h2) (Disjoint.closure_right (disjoint_left.2 ?_) h1)
    rintro _ ⟨q, hq, rfl⟩ hqD
    exact hq.2.1 (subset_closure (hsD q hq.1 hqD (abs_lt.2 ⟨by linarith [hq.2.2.1],
      by linarith [hq.2.2.2]⟩)))
  have h1 (q : S × ℝ) (hq : q ∈ F.page.source) (hqx : F.page q = x) (hqW : q.1 ∉ closure W₁) :
      x ∈ interior (F.page '' ((W₁ᶜ ∩ V₀ᶜ) ×ˢ Icc (τ - 2 * s) (τ + 2 * s))) := by
    obtain ⟨h1, h2⟩ := F.eq_of_winding_page hT hq (hτt (t := t) (by linarith))
      ((congrArg F.winding hqx).trans hx)
    have h3 : q.1 ∉ closure V₀ := fun h3 => by
      have h4 : F.height q.1 < -1 := hUh ⟨hV₀U h3, (F.page_source ▸ hq).1⟩
      linarith
    have ht' := abs_le.1 ht
    refine interior_maximal (image_mono fun q hq => ?_) (F.page.isOpen_image_source_inter
      ((isClosed_closure (s := W₁ ∪ V₀)).isOpen_compl.prod (isOpen_Ioo (a := τ - 2 * s)
        (b := τ + 2 * s)))) ⟨q, ⟨hq, ?_, by linarith, by linarith⟩, hqx⟩
    · have h4 := fun h => hq.2.1 (subset_closure h)
      exact ⟨⟨fun h => h4 (.inl h), fun h => h4 (.inr h)⟩, Ioo_subset_Icc_self hq.2.2⟩
    · rw [closure_union]
      exact not_or.2 ⟨hqW, h3⟩
  refine ⟨fun hxK => ?_, fun q hq hqx => ?_⟩
  · obtain ⟨q, hq, hqx⟩ := hsO t (by rw [mem_ball, Real.dist_eq]; linarith) x hxK hx
    exact h1 q hq.1 hqx hq.2.1
  · by_cases hqW : q.1 ∈ W
    · exact .inl hqW
    · exact .inr (h1 q hq hqx fun h => hqW (hW₁W h).1)

end PlugField

/-- The points with times between those of the pages and those outside the plug, at a distance `s`
from the times of the zeros. -/
def PlugField.gap (F : PlugField o ι a b c thin T L) (s : ℝ) : Set M :=
  {x | ∃ h : ℝ, ∃ t ∈ Ioo (1 / 4) (1 - s) ∪ Ioo (2 + s) (11 / 4),
    F.winding x = exp (2 * π / T * (h + t * I))}

/-- The points with times in an open set are open. -/
theorem PlugField.isOpen_setOf_time (F : PlugField o ι a b c thin T L) (hT : 0 < T) {J : Set ℝ}
    (hJ : IsOpen J) :
    IsOpen {x | ∃ h : ℝ, ∃ t ∈ J, F.winding x = exp (2 * π / T * (h + t * I))} := by
  have h0 : (2 * π / T : ℂ) ≠ 0 := div_ne_zero (by simp) (ofReal_ne_zero.2 hT.ne')
  convert (isOpenMap_exp _ ((Homeomorph.mulLeft₀ _ h0).isOpenMap _
    (hJ.preimage continuous_im))).preimage F.contMDiff_winding.continuous using 1
  ext x
  constructor
  · rintro ⟨h, t, ht, hx⟩
    exact ⟨_, ⟨h + t * I, by simpa using ht, rfl⟩, hx.symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
    exact ⟨z.re, z.im, hz, by rw [re_add_im]; exact hx.symm⟩

theorem PlugField.isOpen_gap (F : PlugField o ι a b c thin T L) (hT : 0 < T) (s : ℝ) :
    IsOpen (F.gap s) :=
  F.isOpen_setOf_time hT (isOpen_Ioo.union isOpen_Ioo)

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S]

/-- **The flat balls behind the pages.** A point of a flat ball about a zero is on a line near a
curve and near the edge of the pages, or near the zero and behind the pages, or its time is that of
the pages or of the gap, or it lies in a compact set of lines that does not meet the disc `u`. -/
theorem exists_forall_mem_shell (F₀ : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (hF₀ : F₀.HasTime) {w δ₁ r : ℝ} (hδ₁ : 0 < δ₁) (hr : r ∈ Ioo 0 1) {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₁ (P j)) {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u) :
    ∃ Z, IsCompact Z ∧ Z ⊆ F₀.page.target ∧ Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t,
      ∃ p ∈ points (stripForm u (s, t)), p ≠ c.symm 0 ∧ F₀.page (p, 2 - s) = x}) ∧ ∃ s₀ > 0,
      ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M) (w' d : ℝ)
        (H : Handle w' d) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ μ B ℓ : ℝ)
        (N : AlignedField F A H P ν ε δ μ B), F.page = F₀.page → F.winding = F₀.winding → 0 < ε →
        0 < ℓ → ε + ℓ ≤ s₀ →
        let φ := Sum.elim F₀.lower F₀.upper
        ∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 → φ j p ∈
          ({x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x} ∪
            (interior Z ∪ F₀.gap s₀)) ∪ N.back (r / 2) 0 φ ∪ F.slab (1 + ε + ℓ) (2 - ε - ℓ) := by
  -- the shells
  set φ := Sum.elim F₀.lower F₀.upper
  have hφ (j) {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2) : p ∈ (φ j).source := by
    rw [(F₀.isFlatZero j).source_eq]
    exact hp.trans_lt (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
  let K : Set M := ⋃ j, φ j '' {p | (r / 2) ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 ∧ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2}
  have hK : IsCompact K := by
    refine isCompact_iUnion fun j => IsCompact.image_of_continuousOn ?_
      ((φ j).continuousOn.mono fun p hp => hφ j hp.2)
    have hc : Continuous fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2 := by fun_prop
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc (a := (r / 2) ^ 2)
      (b := r ^ 2)).preimage hc) ((isBounded_closedBall (x := 0) (r := r)).subset fun p hp =>
        mem_closedBall_zero_iff.2 ?_)
    exact max_le (abs_le_of_sq_le_sq' (by linarith [hp.2, sq_nonneg p.2]) hr.1.le).2
      (abs_le_of_sq_le_sq (by linarith [hp.2, sq_nonneg ‖p.1‖]) hr.1.le)
  have hK0 {x : M} (hx : x ∈ K) : F₀.field x ≠ 0 := by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    intro h0
    have h1 := ((F₀.isFlatZero j).field_apply p (hφ j hp.2)).symm.trans h0
    have h2 : (zeroSign j / 2 : ℝ) ≠ 0 := by rcases j with i | i <;> norm_num [zeroSign]
    have h3 := (smul_eq_zero.1 h1).resolve_left h2
    have h4 : p.1.re = 0 := congrFun h3 0
    have h5 : p.1.im = 0 := congrFun h3 1
    have h6 : -2 * p.2 = 0 := congrFun h3 2
    have h7 : p = 0 := Prod.ext (Complex.ext h4 h5) (by simpa using h6)
    have h8 : (r / 2) ^ 2 ≤ 0 := by simpa [h7] using hp.1
    exact absurd h8 (pow_pos (half_pos hr.1) 2).not_ge
  have hT : 6 < T := hD.lt
  have hPW (j) : range (Sum.elim a b j) ⊆ P j '' {z | |z.im| < δ₁} :=
    (hP j).subset.trans (image_mono fun z hz => by simpa [show z.im = 0 from hz] using hδ₁)
  obtain ⟨Z₁, hZ₁, hZ₁F, hZ₁D, s₁, hs₁, h₁⟩ := F₀.exists_isCompact_lines hT (.inl rfl)
    (C := ⋃ i, range (a i)) (W := ⋃ i, P (.inl i) '' {z | |z.im| < δ₁}) (K := K)
    (D := {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ F₀.page (p, 2 - s) = x})
    (isCompact_iUnion fun i => isCompact_range (hD.isCurveFamily_lower.continuous i))
    (isOpen_iUnion fun i => (hP (.inl i)).isOpen_image) (iUnion_mono fun i => hPW (.inl i))
    (fun q hq h0 ht => by
      have := abs_le.1 ht
      rw [F₀.page_source]
      exact ⟨h0, ⟨by linarith, by linarith⟩, fun _ i hi => hq (mem_iUnion.2 ⟨i, hi⟩),
        fun h => by linarith⟩)
    (fun p hp h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (F₀.page_source ▸ hp).2.2.1 le_rfl i hi) hK
    (fun x hx h => hF₀.mem_page_target (h := 0) hT (hK0 hx) ⟨le_rfl, one_le_two⟩ (by simpa using h))
    fun V hV hCV => F₀.exists_forall_mem_of_disc hu hV (.inl ⟨rfl, fun i => (subset_iUnion
        (fun i => range (a i)) i).trans hCV⟩)
  obtain ⟨Z₂, hZ₂, hZ₂F, hZ₂D, s₂, hs₂, h₂⟩ := F₀.exists_isCompact_lines hT (.inr rfl)
    (C := ⋃ i, range (b i)) (W := ⋃ i, P (.inr i) '' {z | |z.im| < δ₁}) (K := K)
    (D := {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ F₀.page (p, 2 - s) = x})
    (isCompact_iUnion fun i => isCompact_range (hD.isCurveFamily_upper.continuous i))
    (isOpen_iUnion fun i => (hP (.inr i)).isOpen_image) (iUnion_mono fun i => hPW (.inr i))
    (fun q hq h0 ht => by
      have := abs_le.1 ht
      rw [F₀.page_source]
      exact ⟨h0, ⟨by linarith, by linarith⟩, fun h => by linarith, fun _ i hi =>
        hq (mem_iUnion.2 ⟨i, hi⟩)⟩)
    (fun p hp h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (F₀.page_source ▸ hp).2.2.2 le_rfl i hi) hK
    (fun x hx h => hF₀.mem_page_target (h := 0) hT (hK0 hx) ⟨one_le_two, le_rfl⟩ (by simpa using h))
    fun V hV hCV => F₀.exists_forall_mem_of_disc hu hV (.inr ⟨rfl, fun i => (subset_iUnion
        (fun i => range (b i)) i).trans hCV⟩)
  refine ⟨Z₁ ∪ Z₂, hZ₁.union hZ₂, union_subset hZ₁F hZ₂F, hZ₁D.union_left hZ₂D, min s₁ s₂,
    lt_min hs₁ hs₂, fun thin F A w' d H ν ε δ μ B ℓ N hF hW hε hℓ hεℓ j p hp => ?_⟩
  have hs1 := min_le_left s₁ s₂
  have hs2 := min_le_right s₁ s₂
  set s₀ := min s₁ s₂
  -- the time
  obtain ⟨t, ht, hx⟩ := F₀.winding_handles _ (F₀.target_subset j ((φ j).map_source (hφ j hp)))
  have hx' : F₀.winding (φ j p) = exp (2 * π / T * ((0 : ℝ) + t * I)) := by simpa using hx
  by_cases h3 : t ∈ Icc (1 + ε + ℓ) (2 - ε - ℓ)
  · exact .inr (F.mem_slab h3 (hW ▸ hx'))
  by_cases h4 : t < 1 - s₀ ∨ 2 + s₀ < t
  · refine .inl (.inl (.inr (.inr ⟨0, t, ?_, hx'⟩)))
    exact h4.imp (fun h4 => ⟨by linarith [ht.1], h4⟩) fun h4 => ⟨h4, by linarith [ht.2]⟩
  rw [not_or, not_lt, not_lt] at h4
  have key {Z : Set M} {W : Set S} (hZ : Z ⊆ Z₁ ∪ Z₂) (h : (φ j p ∈ K → φ j p ∈ interior Z) ∧
      ∀ q ∈ F₀.page.source, F₀.page q = φ j p → q.1 ∈ W ∨ φ j p ∈ interior Z)
      (hW : t ∈ Ioo (1 + ε) (2 - ε) → ∀ p ∈ W, ∃ j z t', |z.im| < δ₁ ∧ t' ∈ Ioo (-ℓ) 0 ∧
        N.pageLine j (z, t') = F₀.page (p, t)) :
      φ j p ∈ ({x | ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-ℓ) 0 ∧ N.pageLine j (z, t) = x} ∪
        (interior (Z₁ ∪ Z₂) ∪ F₀.gap s₀)) ∪ N.back (r / 2) 0 φ := by
    by_cases h5 : φ j p ∈ K
    · exact .inl (.inr (.inl (interior_mono hZ (h.1 h5))))
    have h6 : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (r / 2) ^ 2 := by
      by_contra h6
      exact h5 (mem_iUnion.2 ⟨j, p, ⟨(not_le.1 h6).le, hp⟩, rfl⟩)
    by_cases h7 : ∃ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε + 0) (2 - ε - 0) ∧ F.page q = φ j p
    · obtain ⟨q, hq, hq2, hqx⟩ := h7
      rw [hF] at hq hqx
      have h8 := (F₀.eq_of_winding_page hT hq ht ((congrArg F₀.winding hqx).trans hx)).1
      obtain h9 | h9 := h.2 q hq hqx
      · obtain ⟨j', z, t', hz, ht', h10⟩ := hW (by simpa [h8] using hq2) q.1 h9
        exact .inl (.inl ⟨j', z, t', hz, ht', h10.trans (by rw [← h8, ← hqx])⟩)
      · exact .inl (.inr (.inl (interior_mono hZ h9)))
    · exact .inr ⟨⟨j, p, h6, rfl⟩, fun q hq hq2 hqx => h7 ⟨q, hq, hq2, hqx⟩⟩
  rcases lt_or_ge t (1 + ε + ℓ) with h5 | h5
  · refine .inl (key subset_union_left (h₁ t (abs_le.2 ⟨by linarith, by linarith⟩) _ hx) ?_)
    rintro ht' p hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    refine ⟨.inl i, z, 1 - t + ε, hz, ⟨by linarith, by linarith [ht'.1]⟩, ?_⟩
    rw [AlignedField.pageLine, hF, show zeroSign (Sum.inl i : Fin g ⊕ Fin g) = 1 from rfl]
    congr 2
    ring
  · have h6 : 2 - ε - ℓ < t := by
      by_contra h6
      exact h3 ⟨h5, not_lt.1 h6⟩
    refine .inl (key subset_union_right (h₂ t (abs_le.2 ⟨by linarith, by linarith⟩) _ hx) ?_)
    rintro ht' p hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    refine ⟨.inr i, z, t - 2 + ε, hz, ⟨by linarith, by linarith [ht'.2]⟩, ?_⟩
    rw [AlignedField.pageLine, hF, show zeroSign (Sum.inr i : Fin g ⊕ Fin g) = -1 from rfl]
    congr 2
    ring

end SeibergWitten.HeegaardPlug
