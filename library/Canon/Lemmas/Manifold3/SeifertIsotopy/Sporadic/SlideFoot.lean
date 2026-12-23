/-
The foot of a slide made an embedded curve of the level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerCut
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootFamily
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Corner

/-!
# The embedded foot of a slide

The middle layer of the chain of a slide, carried along a flow of a knot to a level, is a curve
with two rests at corners. At a corner the two arcs leave the knot into different sheets of the
band, so they do not leave in one direction and the corner is cut. Both cuts, made near the
corners, give a family of curves from this one to an embedded regular curve.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_embedded_family`
* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts.exists_embedded_foot`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {g₁ : ℝ → M} {Θ : ℝ → M → M} {c d T : ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- A flow of a knot is injective at each time. -/
theorem IsKnotFlow.flow_injective (hΘ : IsKnotFlow h g₁ Θ c d) (s : ℝ) : Injective (Θ s) :=
  fun x y he => by
    simpa [← hΘ.map_add, hΘ.map_zero] using congrArg (Θ (-s)) he

/-- In the slab a flow of a knot takes exactly the points of the knot to the knot. -/
theorem IsKnotFlow.flow_mem_range_iff (hΘ : IsKnotFlow h g₁ Θ c d) {s : ℝ} {x : M}
    (hx : h x ∈ Icc c d) (hs : h x + s ∈ Icc c d) : Θ s x ∈ range g₁ ↔ x ∈ range g₁ := by
  simpa [levelProj] using hΘ.levelProj_mem_range_iff hs hx

/-- A flow carries the velocities at a point by one injective linear map. -/
theorem IsKnotFlow.exists_flow_velocity (hΘ : IsKnotFlow h g₁ Θ c d) (s : ℝ) (x : M) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective L ∧
      ∀ (f : ℝ → M) (u : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f u → f u = x →
        curveVelocity (fun v => Θ s (f v)) u = L (curveVelocity f u) := by
  have hΨ : ∀ (r : ℝ) (y : M), MDifferentiableAt (𝓡 3) (𝓡 3) (Θ r) y := fun r y =>
    ((hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).mdifferentiableAt
      (by simp)
  refine ⟨mfderiv (𝓡 3) (𝓡 3) (Θ s) x, ?_, fun f u hf hfu => ?_⟩
  · intro v w hvw
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) (Θ s) x
    set D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (Θ (-s)) (Θ s x)
    have h1 := mfderiv_comp x (hΨ (-s) (Θ s x)) (hΨ s x)
    rw [show Θ (-s) ∘ Θ s = id from funext fun y => by simp [← hΘ.map_add, hΘ.map_zero],
      mfderiv_id] at h1
    have h2 : D'.comp D = ContinuousLinearMap.id ℝ _ := h1.symm
    exact (DFunLike.congr_fun h2 v).symm.trans
      ((congrArg D' hvw).trans (DFunLike.congr_fun h2 w))
  · subst hfu
    exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1)
      ((hΨ s (f u)).hasMFDerivAt.comp u hf.hasMFDerivAt).mfderiv

/-- In the slab of a flow, its borders included, the height is regular. -/
theorem IsKnotFlow.mfderiv_height_ne_zero (hΘ : IsKnotFlow h g₁ Θ c d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : M} (hx : h x ∈ Icc c d) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := by
  intro h0
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Θ u x) 0 :=
    (hΘ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hd0 : HasDerivAt (fun u => h (Θ u x)) 0 0 := by
    have h1 := (hh.mdifferentiableAt (by simp) (x := Θ 0 x)).hasMFDerivAt.comp 0 hk.hasMFDerivAt
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ 0 x) = 0 by rw [hΘ.map_zero]; exact h0,
      ContinuousLinearMap.zero_comp] at h1
    have h2 : HasFDerivAt (fun u => h (Θ u x)) (0 : ℝ →L[ℝ] ℝ) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 h1
    simpa using h2.hasDerivAt
  have hI : (0 : ℝ) ∈ Icc (c - h x) (d - h x) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd1 : HasDerivWithinAt (fun u => h (Θ u x)) 1 (Icc (c - h x) (d - h x)) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) _).const_add (h x)).congr
      (fun u hu => hΘ.height u x hx ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (by simp [hΘ.map_zero])
  exact one_ne_zero ((uniqueDiffOn_Icc (by linarith [hΘ.lt]) 0 hI).eq_deriv _ hd1
    hd0.hasDerivWithinAt)

/-- Two arcs of a level which meet on the knot from different edges leave it in directions which
are not opposite. -/
theorem IsBandMap.corner_sheets_ne (B : IsBandMap γ α a) {t : ℝ}
    (hreg : IsRegularLevel (h ∘ a) t) {w w' : ℝ → ℝ × ℝ} (hw : IsBandArc (h ∘ a) t w)
    (hw' : IsBandArc (h ∘ a) t w') {e e' μ μ' s : ℝ} (hee' : e ≠ e')
    (hμ : ∀ u, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) (hμ' : ∀ u, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (h1 : w 1 = (e, (α : ℝ)⁻¹ * s + μ)) (h1' : w' (-1) = (e', (α : ℝ)⁻¹ * s + μ'))
    {P : ℝ} (hP : 0 < P) :
    sheetDifferential a (w' (-1)) (deriv w' (-1)) ≠
      -(P • sheetDifferential a (w 1) (deriv w 1)) := by
  have hr := hw.reverse.start_mul_deriv_neg hreg.smooth
    (hreg.edge _ hw.reverse.start (hw.reverse.level _ (by simp)))
  have hr' := hw'.start_mul_deriv_neg hreg.smooth
    (hreg.edge _ hw'.start (hw'.level _ (by simp)))
  have he : |e| = 1 := by simpa [h1] using hw.finish
  have he' : |e'| = 1 := by simpa [h1'] using hw'.start
  rw [deriv_comp_neg] at hr
  simp only [neg_neg, h1] at hr
  rw [h1'] at hr'
  rw [← smul_neg, ← map_neg, h1, h1']
  refine B.sheet_directions_ne (inv_ne_zero (Nat.cast_ne_zero.2 (by have := B.two_le; omega)))
    he he' hμ hμ' (fun k hk => hee' ?_) (by simpa using hr) hr' hP
  simpa using (congrArg Prod.fst hk).symm

/-- The images under a flow of two such arcs leave their common point in directions which are
not opposite. -/
theorem IsKnotFlow.flow_corner (hΘ : IsKnotFlow h g₁ Θ c d) (B : IsBandMap γ α a) (s : ℝ) {t : ℝ}
    {w w' : ℝ → ℝ × ℝ} (hw : IsBandArc (h ∘ a) t w) (hw' : IsBandArc (h ∘ a) t w')
    (hpt : a (w' (-1)) = a (w 1))
    (hne : ∀ P : ℝ, 0 < P → sheetDifferential a (w' (-1)) (deriv w' (-1)) ≠
      -(P • sheetDifferential a (w 1) (deriv w 1))) :
    curveVelocity (fun y => Θ s (a (w y))) 1 ≠ 0 ∧
      curveVelocity (fun y => Θ s (a (w' y))) (-1) ≠ 0 ∧
      ∀ P : ℝ, 0 < P → curveVelocity (fun y => Θ s (a (w' y))) (-1) ≠
        -(P • curveVelocity (fun y => Θ s (a (w y))) 1) := by
  obtain ⟨L, hL, hLv⟩ := hΘ.exists_flow_velocity s (a (w 1))
  have hd : ∀ {v : ℝ → ℝ × ℝ} (y : ℝ), ContDiff ℝ ∞ v →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun y => a (v y)) y ∧
        curveVelocity (fun y => a (v y)) y = sheetDifferential a (v y) (deriv v y) :=
    fun {v} y hv => ⟨(B.smooth.comp hv.contMDiff).mdifferentiableAt (by simp),
      curveVelocity_comp (Φ := a) (B.smooth.mdifferentiableAt (by simp))
        (hv.differentiable (by simp) y).hasDerivAt⟩
  have hnz : ∀ {v : ℝ → ℝ × ℝ} {y : ℝ}, IsBandArc (h ∘ a) t v → y ∈ Icc (-1 : ℝ) 1 →
      sheetDifferential a (v y) (deriv v y) ≠ 0 := fun {v y} hv hy h0 =>
    hv.velocity y hy (B.immersed _ (hv.abs_fst_le hy)
      (h0.trans (_root_.map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (v y))).symm))
  rw [hLv _ 1 (hd 1 hw.smooth).1 rfl, hLv _ (-1) (hd (-1) hw'.smooth).1 hpt,
    (hd 1 hw.smooth).2, (hd (-1) hw'.smooth).2]
  refine ⟨fun h0 => hnz hw (by simp) (hL (h0.trans (_root_.map_zero L).symm)),
    fun h0 => hnz hw' (by simp) (hL (h0.trans (_root_.map_zero L).symm)),
    fun P hP he => hne P hP (hL ?_)⟩
  rw [he, map_neg, map_smul]

variable [T2Space M]

/-- **A curve with two rests is made embedded by cuts near them.** The curve `W₀` joins two points
of a knot in the level `T`, is off it between, repeats a point only within the rests and is regular
off them; near each rest it can be cut. A family of curves from it ends embedded and regular. -/
theorem exists_embedded_family (hK : IsCompact (range g₁)) {W₀ : ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W₀) (hlevel : ∀ z ∈ Icc (-1 : ℝ) 1, h (W₀ z) = T)
    (hleft : W₀ (-1) ∈ range g₁) (hright : W₀ 1 ∈ range g₁)
    (hoff : ∀ z ∈ Ioo (-1 : ℝ) 1, W₀ z ∉ range g₁)
    (hinj : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ z' ∈ Icc (-1 : ℝ) 1, W₀ z = W₀ z' → z = z' ∨
      (z ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∧ z' ∈ Icc (-1 / 2 : ℝ) (-1 / 4)) ∨
      (z ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ z' ∈ Icc (1 / 4 : ℝ) (1 / 2)))
    (hvel : ∀ z ∈ Icc (-1 : ℝ) 1, z ∉ Icc (-1 / 2 : ℝ) (-1 / 4) → z ∉ Icc (1 / 4 : ℝ) (1 / 2) →
      curveVelocity W₀ z ≠ 0)
    (hcut₁ : ∀ V : Set M, IsOpen V → W₀ (-1 / 2) ∈ V → ∃ (G : ℝ → ℝ → M) (za zb : ℝ),
      za ∈ Ioo (-1 : ℝ) (-1 / 2) ∧ zb ∈ Ioo (-1 / 4 : ℝ) 0 ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun x : ℝ × ℝ => G x.1 x.2) ∧
      (∀ z, G 0 z = W₀ z) ∧ (∀ r z, z ∉ Ioo za zb → G r z = W₀ z) ∧
      (∀ r, ∀ z ∈ Icc za zb, h (G r z) = T ∧ G r z ∈ V) ∧
      (∀ z ∈ Icc za zb, curveVelocity (G 1) z ≠ 0) ∧
      ∀ z ∈ Icc za zb, ∀ z' ∈ Icc (-1 : ℝ) 1, G 1 z = G 1 z' → z = z')
    (hcut₂ : ∀ V : Set M, IsOpen V → W₀ (1 / 4) ∈ V → ∃ (G : ℝ → ℝ → M) (za zb : ℝ),
      za ∈ Ioo (0 : ℝ) (1 / 4) ∧ zb ∈ Ioo (1 / 2 : ℝ) 1 ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun x : ℝ × ℝ => G x.1 x.2) ∧
      (∀ z, G 0 z = W₀ z) ∧ (∀ r z, z ∉ Ioo za zb → G r z = W₀ z) ∧
      (∀ r, ∀ z ∈ Icc za zb, h (G r z) = T ∧ G r z ∈ V) ∧
      (∀ z ∈ Icc za zb, curveVelocity (G 1) z ≠ 0) ∧
      ∀ z ∈ Icc za zb, ∀ z' ∈ Icc (-1 : ℝ) 1, G 1 z = G 1 z' → z = z') :
    ∃ W : ℝ → ℝ → M, (∀ z, W 0 z = W₀ z) ∧ IsFootFamily h g₁ T univ (fun r z _ => W r z) 0 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (W 1) ∧ (∀ z ∈ Icc (-1 : ℝ) 1, h (W 1 z) = T) ∧
      InjOn (W 1) (Icc (-1) 1) ∧ (∀ z ∈ Icc (-1 : ℝ) 1, curveVelocity (W 1) z ≠ 0) ∧
      ∀ r, W r (-1) = W₀ (-1) ∧ W r 1 = W₀ 1 := by
  have hne : W₀ (-1 / 2) ≠ W₀ (1 / 4) := fun he => by
    rcases hinj (-1 / 2) (by norm_num) (1 / 4) (by norm_num) he with h1 | ⟨-, h1⟩ | ⟨h1, -⟩ <;>
      norm_num at h1
  obtain ⟨U₁, U₂, hU₁, hU₂, hP₁, hP₂, hdisj⟩ := t2_separation hne
  set V₁ := U₁ ∩ (range g₁ ∪ W₀ '' Icc 0 1)ᶜ
  set V₂ := U₂ ∩ (range g₁ ∪ W₀ '' Icc (-1) 0)ᶜ
  have hV : ∀ {U : Set M} {p q : ℝ}, IsOpen U → IsOpen (U ∩ (range g₁ ∪ W₀ '' Icc p q)ᶜ) :=
    fun hU => hU.inter (hK.union (isCompact_Icc.image hW.continuous)).isClosed.isOpen_compl
  have hV₁ : W₀ (-1 / 2) ∈ V₁ := by
    refine ⟨hP₁, ?_⟩
    rintro (h1 | ⟨z, hz, h1⟩)
    · exact hoff _ (by norm_num) h1
    · rcases hinj z ⟨by linarith [hz.1], hz.2⟩ (-1 / 2) (by norm_num) h1 with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
      · linarith [hz.1]
      · linarith [hz.1, h2.2]
      · norm_num at h2
  have hV₂ : W₀ (1 / 4) ∈ V₂ := by
    refine ⟨hP₂, ?_⟩
    rintro (h1 | ⟨z, hz, h1⟩)
    · exact hoff _ (by norm_num) h1
    · rcases hinj z ⟨hz.1, by linarith [hz.2]⟩ (1 / 4) (by norm_num) h1 with h2 | ⟨-, h2⟩ | ⟨h2, -⟩
      · linarith [hz.2]
      · norm_num at h2
      · linarith [hz.2, h2.1]
  obtain ⟨G₁, a₁, b₁, ha₁, hb₁, hs₁, h0₁, hout₁, hin₁, hv₁, hi₁⟩ := hcut₁ V₁ (hV hU₁) hV₁
  obtain ⟨G₂, a₂, b₂, ha₂, hb₂, hs₂, h0₂, hout₂, hin₂, hv₂, hi₂⟩ := hcut₂ V₂ (hV hU₂) hV₂
  set W : ℝ → ℝ → M := fun r z => if z < 0 then G₁ r z else G₂ r z
  -- the family is given by either cut away from the other
  have hW₁ : ∀ r z, z ≤ a₂ → W r z = G₁ r z := fun r z hz => by
    simp only [W]
    split_ifs with h1
    · rfl
    · rw [hout₂ r z (fun h2 => absurd h2.1 (not_lt.2 hz)),
        hout₁ r z fun h2 => h1 (h2.2.trans hb₁.2)]
  have hW₂ : ∀ r z, b₁ ≤ z → W r z = G₂ r z := fun r z hz => by
    simp only [W]
    split_ifs with h1
    · rw [hout₁ r z (fun h2 => absurd h2.2 (not_lt.2 hz)),
        hout₂ r z fun h2 => (ha₂.1.trans h2.1).not_gt h1]
    · rfl
  have hWo : ∀ r z, z ∉ Ioo a₁ b₁ → z ∉ Ioo a₂ b₂ → W r z = W₀ z := fun r z h1 h2 => by
    simp only [W]
    split_ifs
    · exact hout₁ r z h1
    · exact hout₂ r z h2
  have hz₁ : ∀ r, ∀ z ∈ Icc a₁ b₁, W r z = G₁ r z ∧ W r z ∈ V₁ := fun r z hz => by
    have h1 := hW₁ r z (hz.2.trans (hb₁.2.trans ha₂.1).le)
    exact ⟨h1, h1.symm ▸ (hin₁ r z hz).2⟩
  have hz₂ : ∀ r, ∀ z ∈ Icc a₂ b₂, W r z = G₂ r z ∧ W r z ∈ V₂ := fun r z hz => by
    have h1 := hW₂ r z ((hb₁.2.trans ha₂.1).le.trans hz.1)
    exact ⟨h1, h1.symm ▸ (hin₂ r z hz).2⟩
  have hVV : ∀ x ∈ V₁, x ∉ V₂ := fun x h1 h2 => disjoint_left.1 hdisj h1.1 h2.1
  have hWo' : ∀ r z, z ∉ Icc a₁ b₁ → z ∉ Icc a₂ b₂ → W r z = W₀ z := fun r z h1 h2 =>
    hWo r z (fun h' => h1 (Ioo_subset_Icc_self h')) fun h' => h2 (Ioo_subset_Icc_self h')
  have hrest : ∀ z, z ∉ Icc a₁ b₁ → z ∉ Icc a₂ b₂ →
      z ∉ Icc (-1 / 2 : ℝ) (-1 / 4) ∧ z ∉ Icc (1 / 4 : ℝ) (1 / 2) := fun z h1 h2 =>
    ⟨fun h' => h1 (Icc_subset_Icc ha₁.2.le hb₁.1.le h'),
      fun h' => h2 (Icc_subset_Icc ha₂.2.le hb₂.1.le h')⟩
  have hzero : ∀ r, W r =ᶠ[𝓝 0] W₀ := fun r =>
    eventually_of_mem (Ioo_mem_nhds hb₁.2 ha₂.1) fun z hz =>
      hWo r z (fun h1 => absurd h1.2 (not_lt.2 hz.1.le)) fun h1 => absurd h1.1 (not_lt.2 hz.2.le)
  have hend : ∀ r, W r (-1) = W₀ (-1) ∧ W r 1 = W₀ 1 := fun r =>
    ⟨hWo r _ (fun h1 => by linarith [h1.1, ha₁.1]) (fun h1 => by linarith [h1.1, ha₂.1]),
      hWo r _ (fun h1 => by linarith [h1.2, hb₁.2]) (fun h1 => by linarith [h1.2, hb₂.2])⟩
  have hsW : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun x : ℝ × ℝ => W x.1 x.2) := fun x => by
    rcases lt_or_ge x.2 a₂ with h1 | h1
    · exact (hs₁ x).congr_of_eventuallyEq (eventually_of_mem
        (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h1))
        fun y hy => hW₁ y.1 y.2 (le_of_lt hy))
    · exact (hs₂ x).congr_of_eventuallyEq (eventually_of_mem
        (continuous_snd.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show b₁ < x.2 by linarith [hb₁.2, ha₂.1])))
        fun y hy => hW₂ y.1 y.2 (le_of_lt hy))
  have hlev : ∀ r, ∀ z ∈ Icc (-1 : ℝ) 1, h (W r z) = T := fun r z hz => by
    by_cases h1 : z ∈ Icc a₁ b₁
    · rw [(hz₁ r z h1).1]
      exact (hin₁ r z h1).1
    by_cases h2 : z ∈ Icc a₂ b₂
    · rw [(hz₂ r z h2).1]
      exact (hin₂ r z h2).1
    · rw [hWo' r z h1 h2]
      exact hlevel z hz
  have hW0 : ∀ z, W 0 z = W₀ z := fun z => by
    simp only [W]
    split_ifs
    exacts [h0₁ z, h0₂ z]
  refine ⟨W, hW0, ⟨isOpen_univ, ?_, fun r _ z hz _ _ => hlev r z hz,
    fun r _ _ _ => ⟨(hend r).1.symm ▸ hleft, (hend r).2.symm ▸ hright⟩,
    fun r _ z hz _ _ => ?_, fun r _ z hz z' hz' _ _ he => ?_, fun r _ _ _ => ?_⟩,
    hsW.comp ((contDiff_const.prodMk contDiff_id).contMDiff), hlev 1,
    fun z hz z' hz' he => ?_, fun z hz => ?_, hend⟩
  · exact (hsW.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff)).contMDiffOn
  · by_cases h1 : z ∈ Icc a₁ b₁
    · exact fun h' => (hz₁ r z h1).2.2 (Or.inl h')
    by_cases h2 : z ∈ Icc a₂ b₂
    · exact fun h' => (hz₂ r z h2).2.2 (Or.inl h')
    · rw [hWo' r z h1 h2]
      exact hoff z hz
  · have h2 : z ∉ Icc a₂ b₂ := fun h' => by linarith [h'.1, ha₂.1, hz.2]
    have h1' : z' ∉ Icc a₁ b₁ := fun h' => by linarith [h'.2, hb₁.2, hz'.1]
    by_cases h1 : z ∈ Icc a₁ b₁ <;> by_cases h2' : z' ∈ Icc a₂ b₂
    · exact absurd (he ▸ (hz₁ r z h1).2) fun h' => hVV _ h' (hz₂ r z' h2').2
    · refine absurd (Or.inr ⟨z', hz', ?_⟩) (hz₁ r z h1).2.2
      rw [← hWo' r z' h1' h2', ← he]
    · refine absurd (Or.inr ⟨z, hz, ?_⟩) (hz₂ r z' h2').2.2
      rw [← hWo' r z h1 h2, he]
    · rw [hWo' r z h1 h2, hWo' r z' h1' h2'] at he
      obtain ⟨hr₁, hr₂⟩ := hrest z h1 h2
      rcases hinj z ⟨hz.1, by linarith [hz.2]⟩ z' ⟨by linarith [hz'.1], hz'.2⟩ he with
        h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [h, absurd h hr₁, absurd h hr₂]
  · rw [curveVelocity_congr (hzero r)]
    exact hvel 0 (by norm_num) (by norm_num) (by norm_num)
  · have hkey₁ : ∀ z ∈ Icc a₁ b₁, ∀ z' ∈ Icc (-1 : ℝ) 1, W 1 z = W 1 z' → z = z' :=
      fun z h1 z' hz' he => by
        by_cases h2 : z' ∈ Icc a₂ b₂
        · exact absurd (he ▸ (hz₁ 1 z h1).2) fun h' => hVV _ h' (hz₂ 1 z' h2).2
        refine hi₁ z h1 z' hz' ?_
        rw [← (hz₁ 1 z h1).1, he]
        by_cases h3 : z' ∈ Icc a₁ b₁
        · exact (hz₁ 1 z' h3).1
        · rw [hWo' 1 z' h3 h2, hout₁ 1 z' fun h' => h3 (Ioo_subset_Icc_self h')]
    have hkey₂ : ∀ z ∈ Icc a₂ b₂, ∀ z' ∈ Icc (-1 : ℝ) 1, W 1 z = W 1 z' → z = z' :=
      fun z h1 z' hz' he => by
        by_cases h2 : z' ∈ Icc a₁ b₁
        · exact absurd (hz₁ 1 z' h2).2 fun h' => hVV _ h' (he ▸ (hz₂ 1 z h1).2)
        refine hi₂ z h1 z' hz' ?_
        rw [← (hz₂ 1 z h1).1, he]
        by_cases h3 : z' ∈ Icc a₂ b₂
        · exact (hz₂ 1 z' h3).1
        · rw [hWo' 1 z' h2 h3, hout₂ 1 z' fun h' => h3 (Ioo_subset_Icc_self h')]
    by_cases h1 : z ∈ Icc a₁ b₁
    · exact hkey₁ z h1 z' hz' he
    by_cases h2 : z ∈ Icc a₂ b₂
    · exact hkey₂ z h2 z' hz' he
    by_cases h1' : z' ∈ Icc a₁ b₁
    · exact (hkey₁ z' h1' z hz he.symm).symm
    by_cases h2' : z' ∈ Icc a₂ b₂
    · exact (hkey₂ z' h2' z hz he.symm).symm
    rw [hWo' 1 z h1 h2, hWo' 1 z' h1' h2'] at he
    obtain ⟨hr₁, hr₂⟩ := hrest z h1 h2
    rcases hinj z hz z' hz' he with h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h hr₁, absurd h hr₂]
  · by_cases h1 : z ∈ Icc a₁ b₁
    · rw [curveVelocity_congr (g := G₁ 1) (eventually_of_mem
        (Iio_mem_nhds (show z < a₂ by linarith [h1.2, hb₁.2, ha₂.1]))
        fun v hv => hW₁ 1 v (le_of_lt hv))]
      exact hv₁ z h1
    by_cases h2 : z ∈ Icc a₂ b₂
    · rw [curveVelocity_congr (g := G₂ 1) (eventually_of_mem
        (Ioi_mem_nhds (show b₁ < z by linarith [h2.1, hb₁.2, ha₂.1]))
        fun v hv => hW₂ 1 v (le_of_lt hv))]
      exact hv₂ z h2
    rw [curveVelocity_congr (g := W₀) (eventually_of_mem
      ((isClosed_Icc.isOpen_compl.inter isClosed_Icc.isOpen_compl).mem_nhds ⟨h1, h2⟩)
      fun v hv => hWo' 1 v hv.1 hv.2)]
    exact hvel z hz (hrest z h1 h2).1 (hrest z h1 h2).2

variable [IsManifold (𝓡 3) ∞ M] {t₀ δ pA pB p₀ q₀ ε : ℝ}
  {wA wl wB : ℝ → ℝ × ℝ} {CA CL CB : ℝ × ℝ → ℝ × ℝ}

/-- **The foot of a slide is made embedded.** The middle layer of the chain of a slide, which
avoids the knot `g₁` between its ends on it, carried by a flow of this knot to the level `T`, is
the first curve of a family of foot curves whose last curve is embedded and regular. -/
theorem IsSlideCharts.exists_embedded_foot (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (B : IsBandMap γ α a) (hreg : IsRegularLevel (h ∘ a) t₀)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) (hg : Continuous g₁) (hgper : Periodic g₁ 1)
    (hleft : slideChain a CA CL CB (-1, 0) ∈ range g₁)
    (hright : slideChain a CA CL CB (1, 0) ∈ range g₁)
    (hoff : ∀ z ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (z, 0) ∉ range g₁)
    (hΘ : IsKnotFlow h g₁ Θ c d) (ht₀ : t₀ ∈ Icc c d) (hT : T ∈ Icc c d) :
    ∃ W : ℝ → ℝ → M, (∀ z, W 0 z = Θ (T - t₀) (slideChain a CA CL CB (z, 0))) ∧
      IsFootFamily h g₁ T univ (fun r z _ => W r z) 0 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (W 1) ∧ (∀ z ∈ Icc (-1 : ℝ) 1, h (W 1 z) = T) ∧
      InjOn (W 1) (Icc (-1) 1) ∧ (∀ z ∈ Icc (-1 : ℝ) 1, curveVelocity (W 1) z ≠ 0) ∧
      ∀ r, W r (-1) = W 0 (-1) ∧ W r 1 = W 0 1 := by
  set s := T - t₀
  set W₀ : ℝ → M := fun z => Θ s (slideChain a CA CL CB (z, 0))
  have h0 : |(0 : ℝ)| ≤ ε := by simpa using Cs.first.pos.le
  have hΨ : ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ s) := hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun z => slideChain a CA CL CB (z, 0) :=
    (Cs.contMDiffOn_slideChain B).comp_contMDiff (f := fun z : ℝ => (z, (0 : ℝ)))
      (contDiff_id.prodMk contDiff_const).contMDiff
      fun z => ⟨mem_univ _, neg_lt_zero.2 Cs.first.pos, Cs.first.pos⟩
  have hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W₀ := hΨ.comp hc
  have hslab : ∀ z ∈ Icc (-1 : ℝ) 1, h (slideChain a CA CL CB (z, 0)) = t₀ := fun z hz =>
    (Cs.height_slideChain h0 hz).trans (add_zero _)
  have hlevel : ∀ z ∈ Icc (-1 : ℝ) 1, h (W₀ z) = T := fun z hz => by
    rw [hΘ.height s _ (by rwa [hslab z hz]) (by rw [hslab z hz]; simpa [s] using hT), hslab z hz]
    ring
  have hiff : ∀ z ∈ Icc (-1 : ℝ) 1,
      W₀ z ∈ range g₁ ↔ slideChain a CA CL CB (z, 0) ∈ range g₁ := fun z hz =>
    hΘ.flow_mem_range_iff (by rwa [hslab z hz]) (by rw [hslab z hz]; simpa [s] using hT)
  have hrests : a (CL (-1, 0)) ≠ a (CL (1, 0)) := by
    rw [Cs.cap_arc, Cs.cap_arc, S.cap.left, S.cap.right]
    exact B.left_edge_ne S.cap.lt S.cap_short
  have hends : a (CA (-1, 0)) ≠ a (CB (-1, 0)) := by
    rw [Cs.first_arc, Cs.second_arc, S.first_left, S.second_left]
    exact B.left_edge_ne S.gap_lt S.gap_short
  have hinj : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ z' ∈ Icc (-1 : ℝ) 1, W₀ z = W₀ z' → z = z' ∨
      (z ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∧ z' ∈ Icc (-1 / 2 : ℝ) (-1 / 4)) ∨
      (z ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ z' ∈ Icc (1 / 4 : ℝ) (1 / 2)) := fun z hz z' hz' he =>
    Cs.slideChain_eq_or_rest B h0 hrests hends hleft hright hoff hz hz' (hΘ.flow_injective s he)
  have hvel : ∀ z ∈ Icc (-1 : ℝ) 1, z ∉ Icc (-1 / 2 : ℝ) (-1 / 4) →
      z ∉ Icc (1 / 4 : ℝ) (1 / 2) → curveVelocity W₀ z ≠ 0 := fun z hz h1 h2 hv => by
    obtain ⟨L, hL, hLv⟩ := hΘ.exists_flow_velocity s (slideChain a CA CL CB (z, 0))
    rw [show W₀ = fun v => Θ s (slideChain a CA CL CB (v, 0)) from rfl,
      hLv _ z (hc.mdifferentiableAt (by simp)) rfl] at hv
    exact Cs.curveVelocity_slideChain_ne_zero B h0 hz h1 h2 (hL (hv.trans (_root_.map_zero L).symm))
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hμ : ∀ u : ℝ, a (1, (α : ℝ)⁻¹ * u + -δ) = γ u := fun u => by
    rw [S.seam, neg_add_cancel_right, B.left_edge, mul_inv_cancel_left₀ hα]
  have hμ' : ∀ u : ℝ, a (-1, (α : ℝ)⁻¹ * u + 0) = γ u := fun u => by
    rw [add_zero, B.left_edge, mul_inv_cancel_left₀ hα]
  have hsm : ∀ {w : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ w →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun y => Θ s (a (w y)) :=
    fun hw => hΨ.comp (B.smooth.comp hw.contMDiff)
  obtain ⟨hA₁, hB₁, hne₁⟩ := hΘ.flow_corner B s S.first S.cap.arc
    (by rw [S.first_right, S.cap.left, S.seam, sub_add_cancel])
    fun P hP => B.corner_sheets_ne hreg S.first S.cap.arc (s := α * p₀) (by norm_num) hμ hμ'
      (by rw [S.first_right, inv_mul_cancel_left₀ hα, sub_eq_add_neg])
      (by rw [S.cap.left, inv_mul_cancel_left₀ hα, add_zero]) hP
  obtain ⟨hA₂, hB₂, hne₂⟩ := hΘ.flow_corner B s S.cap.arc S.second.reverse
    (by simp only [neg_neg]; rw [S.second_right, S.cap.right, S.seam, sub_add_cancel])
    fun P hP => B.corner_sheets_ne hreg S.cap.arc S.second.reverse (s := α * q₀) (by norm_num)
      hμ' hμ
      (by rw [S.cap.right, inv_mul_cancel_left₀ hα, add_zero])
      (by simp only [neg_neg]; rw [S.second_right, inv_mul_cancel_left₀ hα, sub_eq_add_neg]) hP
  have hP₁ : Θ s (a (wA 1)) = Θ s (a (wl (-1))) := by
    rw [S.first_right, S.cap.left, S.seam, sub_add_cancel]
  have hP₂ : Θ s (a (wB 1)) = Θ s (a (wl 1)) := by
    rw [S.second_right, S.cap.right, S.seam, sub_add_cancel]
  have hr₁ : ∀ z ∈ Icc (-1 / 2 : ℝ) (-1 / 4), W₀ z = Θ s (a (wl (-1))) := fun z hz => by
    simp only [W₀, Cs.slideChain_rest_first h0 hz, Cs.cap_arc]
  have hr₂ : ∀ z ∈ Icc (1 / 4 : ℝ) (1 / 2), W₀ z = Θ s (a (wl 1)) := fun z hz => by
    simp only [W₀, Cs.slideChain_rest_second h0 hz, Cs.cap_arc]
  have hcap : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      W₀ z = Θ s (a (wl (edgeStep (-1 / 4) (1 / 4) z))) := fun z hz => by
    simp only [W₀, Cs.slideChain_cap h0 hz, Cs.cap_arc]
  obtain ⟨W, hW0, hrest⟩ := exists_embedded_family (T := T)
    (hgper.compact_of_continuous one_ne_zero hg)
    hW hlevel ((hiff _ (by norm_num)).2 hleft) ((hiff _ (by norm_num)).2 hright)
    (fun z hz h1 => hoff z hz ((hiff z (Ioo_subset_Icc_self hz)).1 h1)) hinj hvel
    (fun V hV hPV => exists_cornerCut hh hW (hsm S.first.smooth) (hsm S.cap.arc.smooth) hlevel
      (P := W₀ (-1 / 2)) (by rw [hr₁ _ (by norm_num), hP₁]) (by rw [hr₁ _ (by norm_num)])
      hA₁ hB₁ hne₁ (hΘ.mfderiv_height_ne_zero hh (by rwa [hlevel _ (by norm_num)]))
      le_rfl (by norm_num) (by norm_num) (by norm_num) zero_le_one contDiff_chainStep
      (contDiff_edgeStep _ _) (chainStep_of_ge le_rfl) (edgeStep_of_le (by norm_num) le_rfl)
      (fun z hz => by
        simp only [W₀, Cs.slideChain_first h0 (show z ≤ -1 / 4 by linarith [hz.2]), Cs.first_arc])
      (fun z hz => hcap z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => deriv_chainStep_pos hz)
      (fun z hz => deriv_edgeStep_pos ⟨hz.1, by linarith [hz.2]⟩)
      (fun z hz => by rw [hr₁ z hz, hr₁ _ (by norm_num)])
      (fun z hz he => by
        rcases hinj z hz (-1 / 2) (by norm_num) he with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
        · rw [h1]; norm_num
        · exact h1
        · norm_num at h1)
      hV hPV)
    (fun V hV hPV => exists_cornerCut hh hW (hsm S.cap.arc.smooth) (hsm S.second.reverse.smooth)
      hlevel (P := W₀ (1 / 4)) (by rw [hr₂ _ (by norm_num)])
      (by simp only [neg_neg]; rw [hr₂ _ (by norm_num), hP₂])
      hA₂ hB₂ hne₂ (hΘ.mfderiv_height_ne_zero hh (by rwa [hlevel _ (by norm_num)]))
      (κ' := fun z => -chainStep (-z))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (contDiff_edgeStep _ _)
      (contDiff_chainStep.comp contDiff_neg).neg
      (edgeStep_of_ge (by norm_num) le_rfl)
      (show -chainStep (-(1 / 2)) = -1 by rw [chainStep_of_ge (by norm_num)])
      (fun z hz => hcap z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => by
        simp only [W₀, Cs.slideChain_second h0 (show (1 / 4 : ℝ) ≤ z by linarith [hz.1]),
          Cs.second_arc, neg_neg])
      (fun z hz => deriv_edgeStep_pos ⟨by linarith [hz.1], hz.2⟩)
      (fun z hz => by
        rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
        exact deriv_chainStep_pos ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      (fun z hz => by rw [hr₂ z hz, hr₂ _ (by norm_num)])
      (fun z hz he => by
        rcases hinj z hz (1 / 4) (by norm_num) he with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
        · rw [h1]; norm_num
        · norm_num at h1
        · exact h1)
      hV hPV)
  obtain ⟨hF, h1, h2, h3, h4, h5⟩ := hrest
  exact ⟨W, hW0, hF, h1, h2, h3, h4, fun r => ⟨(h5 r).1.trans (hW0 _).symm,
    (h5 r).2.trans (hW0 _).symm⟩⟩

end Manifold3.SeifertIsotopy.Thin
