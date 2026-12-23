/-
The linearised equation along the surface of a disc in the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChartExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFields
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.DualParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableDisc
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableErrors

/-!
# The linearised equation in the pages

The surface of a holomorphic disc in the pages is covered by small discs. On a small disc the
linearised equation can be solved up to finitely many fields, which are given in an annulus about a
point of a sheet. So it can be solved up to a small error if these fields are nearly values of the
equation.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSurfaceChart_sheet`: charts of the sheets, with
  constants that do not depend on the scale.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_disc`: small discs in the pages.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_pages`: a compact part of the pages.
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The equation in holomorphic coordinates. -/
private theorem isPlaneElliptic_standard (W : Set ℂ) :
    let J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun _ => I • .id ℝ (ℂ × ℂ)
    ContDiffOn ℝ ∞ (curveLead J) W ∧ ContDiffOn ℝ ∞ (curveTurn J) W ∧
      ContDiffOn ℝ ∞ (curveTerm J) W ∧ IsPlaneElliptic (curveLead J) (curveTurn J) W := by
  intro J
  refine ⟨contDiffOn_const (c := curveLead J 0), contDiffOn_const (c := curveTurn J 0), ?_,
    fun z _ x y hxy => ?_⟩
  · have h1 : curveTerm J = fun _ => 0 := funext fun z => by
      ext1
      simp [curveTerm, J]
    exact h1 ▸ contDiffOn_const
  · refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h1 : (x * I - y) * b = 0 := by
      rw [← hb]
      simp [curveLead, curveTurn, J]
      ring
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => hxy ?_
    exact Prod.ext (by simpa using congrArg im h2) (by simpa using congrArg re h2)

/-- Coordinates at a point of a tuple, in which the other tuples have different points. -/
theorem IsDiscPlan.exists_isSheetChart (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1) {s₀ : S} (hs₀ : s₀ ∈ points (q ζ₀)) (hc : s₀ ≠ c.symm 0) :
    ∃ (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S), IsSheetChart q N₀ G₀ (fun _ => I • .id ℝ (ℂ × ℂ)) ∧
      (∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → (z, 0) ∈ N₀ ∧ (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
        (G₀ (z, 0)).2 ≠ c.symm 0 ∧ (z ≠ 0 → (points (q (G₀ (z, 0)).1)).Nodup ∧
          c.symm 0 ∉ points (q (G₀ (z, 0)).1))) ∧
      ∀ r > 0, ∀ᶠ y in 𝓝 (ζ₀, s₀), y.2 ∈ points (q y.1) → ∃ z : ℂ, ‖z‖ < r ∧ G₀ (z, 0) = y := by
  have hO : {x : ℂ × S | x.1 ∈ verticalStrip 0 1 ∧ x.2 ≠ c.symm 0} ∈ 𝓝 (ζ₀, s₀) :=
    (((isOpen_Ioo.preimage continuous_re).preimage continuous_fst).inter
      (isOpen_ne.preimage continuous_snd)).mem_nhds ⟨hζ₀, hc⟩
  obtain ⟨N₀, G₀, hG, h0, -, hGO, hGr⟩ :=
    HeegaardPlug.exists_isSheetChart (h.contMDiffAt ζ₀ hζ₀) (h.isCleanAt ζ₀ hζ₀) hs₀ hO
  refine ⟨N₀, G₀, hG, ?_, fun r hr => (hGr r hr).mono fun y hy hyq => ?_⟩
  · let B : Set ℂ := {z | (z, 0) ∈ N₀ ∧
      ¬((points (q (G₀ (z, 0)).1)).Nodup ∧ c.symm 0 ∉ points (q (G₀ (z, 0)).1))}
    have hB : B.Finite := by
      refine .of_finite_image (f := fun z => G₀ (z, 0)) ((h.finite.biUnion fun ζ _ =>
        ((finite_singleton ζ).prod (Multiset.finite_toSet (points (q ζ))))).subset ?_)
        (hG.injOn.mono fun z hz => hz.1)
      rintro _ ⟨z, hz, rfl⟩
      exact mem_biUnion (show (G₀ (z, 0)).1 ∈ _ from ⟨(hGO hz.1).1, hz.2⟩)
        ⟨rfl, hG.mem_points z hz.1⟩
    have hW : {z : ℂ | (z, 0) ∈ N₀} ∩ (B \ {0})ᶜ ∈ 𝓝 0 :=
      ((hG.isOpen.preimage (Continuous.prodMk_left (0 : ℂ))).inter
        (hB.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds ⟨h0, fun h => h.2 rfl⟩
    obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 hW
    refine ⟨r, hr, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hrW (mem_closedBall_zero_iff.2 hz)
    refine ⟨h1, (hGO h1).1, (hGO h1).2, fun hz0 => ?_⟩
    by_contra h3
    exact h2 ⟨⟨h1, h3⟩, hz0⟩
  · obtain ⟨z, hz, -, hzy⟩ := hy hyq
    exact ⟨z, hz, hzy⟩

/-- **The sheets in the pages** have charts with the same constants for all small scales. -/
theorem IsDiscPlan.exists_isSurfaceChart_sheet (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart q N₀ G₀ J₀) {Q : Set ℂ} (hQ : IsCompact Q) (hQN : ∀ z ∈ Q,
      (z, 0) ∈ N₀ ∧ (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (G₀ (z, 0)).2 ≠ c.symm 0) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∃ t₁ > 0, ∀ {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t),
      t ≤ t₁ → let G₁ (x : ℂ × ℂ) := F.pageMap (narrowPoint ε D.μ (G₀ x))
      (∀ z ∈ Q, G₁ (z, 0) ∈ D.region ∧ D.σ (G₁ (z, 0)).1 (G₁ (z, 0)).2 = 0) ∧
      ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart D.field.isFrame D.v K₁ (interior Q)
          (fun z => G₁ (z, 0)) E (curveLead J₀) (curveTurn J₀) (curveTerm J₀) ∧
        ∀ z ∈ Q, ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), y) =
          tangentVector D.field.frame (G₁ (z, 0)) (E z y) := by
  obtain ⟨K₁, hK₁, μ₀, hμ₀, h1⟩ := hG.exists_isSurfaceChart F h.mem_Ioc hQ hQN
    (fun x hx ht => h.isProductAt x hx ht)
  have hGc : ContinuousOn (fun z => G₀ (z, 0)) Q := fun z hz =>
    (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) (hG.contMDiffOn.contMDiffAt
      (hG.isOpen.mem_nhds (hQN z hz).1)).continuousAt (by fun_prop)).continuousWithinAt
  have hG1 : ContinuousOn (fun z => (G₀ (z, 0)).1.re) Q :=
    continuous_re.comp_continuousOn hGc.fst
  obtain ⟨r, hr, hr1⟩ := hQ.exists_forall_le' hG1 fun z hz => (hQN z hz).2.1.1
  obtain ⟨r', hr', hr2⟩ := hQ.exists_forall_le' (continuousOn_const.sub hG1)
    fun z hz => sub_pos.2 (hQN z hz).2.1.2
  have hp (s : S) (hs : s ≠ c.symm 0) {t : ℝ} (ht : t ∈ Ioo 1 2) :
      ‖F.winding (F.page (s, t))‖ = ‖F.winding (F.page (s, 3 / 2))‖ := by
    rw [F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo hs ht), F.winding_page _
      (PlugField.mem_page_source_of_mem_Ioo hs ⟨by norm_num, by norm_num⟩), norm_exp_time,
      norm_exp_time]
  have hwc : ContinuousOn (fun z => ‖F.winding (F.page ((G₀ (z, 0)).2, 3 / 2))‖) Q :=
    (F.contMDiff_winding.continuous.comp_continuousOn (F.page.continuousOn.comp
      (hGc.snd.prodMk continuousOn_const) fun z hz =>
        PlugField.mem_page_source_of_mem_Ioo (hQN z hz).2.2 ⟨by norm_num, by norm_num⟩)).norm
  obtain ⟨r₀, hr₀, hr3⟩ := hQ.exists_forall_le' hwc fun z hz => norm_pos_iff.2 (by
    rw [F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo (hQN z hz).2.2
      ⟨by norm_num, by norm_num⟩)]
    exact exp_ne_zero _)
  refine ⟨K₁, hK₁, min (min μ₀ r₀) (min (r / 4) (r' / 4)), by positivity, fun {t} D ht => ?_⟩
  intro G₁
  obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := le_min_iff.1 ht |>.imp le_min_iff.1 le_min_iff.1
  have hμ := D.pos
  have hμt := D.le
  have hA (x : S × ℝ) (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) :
      F.page x ∉ D.support ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1 :=
    ⟨D.page_notMem x hx hx2, (h.isProductAt x hx hx2).2⟩
  have hB : D.handle.radius (d + 1) + 1 ≤ D.size := D.isRaised.radius_eq ▸ D.radius_le
  have ha₀ : a₀ < D.size := by
    have h2 := h.two_lt
    have h3 := h.add_le
    have h4 := h.nine_le
    have h5 := h.lt
    linarith [h.add_le_tubeLength, H.tubeLength_le_core, H.le_radius (d + 1) (by linarith),
      D.radius_le]
  have hζ (z : ℂ) (hz : z ∈ Q) :
      ε - D.μ + (1 - 2 * ε + 2 * D.μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε) := by
    have h3 : r ≤ (G₀ (z, 0)).1.re := hr1 z hz
    have h4 : r' ≤ 1 - (G₀ (z, 0)).1.re := hr2 z hz
    have h6 : 0 ≤ 1 / 2 - 2 * ε + 2 * D.μ := by linarith [h.mem_Ioc.2]
    have h7 := mul_nonneg h6 (hr.le.trans h3)
    have h8 := mul_nonneg h6 (hr'.le.trans h4)
    constructor <;> linarith
  have h2 (z : ℂ) (hz : z ∈ Q) := D.isDiscSection.page_props ha₀ hB
    (by linarith [h.two_lt]) h.mem_Ioc hμ hA (hζ z hz) (hG.mem_points z (hQN z hz).1)
    (hQN z hz).2.2
  have h3 (z : ℂ) (hz : z ∈ Q) : G₁ (z, 0) ∈ D.region := by
    refine D.mem_region _ (h2 z hz).1 (h2 z hz).2.1 ((ht2.trans (hr3 z hz)).trans_eq ?_)
    obtain ⟨-, h4⟩ := F.mem_source_narrowPoint h.mem_Ioc ⟨hζ z hz, (hQN z hz).2.2⟩
    have h5 := h.mem_Ioc.1
    exact (hp _ (hQN z hz).2.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩).symm
  obtain ⟨E, hE, hE1⟩ := h1 (μ := D.μ) (he := F.isFrame) (v := fun _ => F.field) hμ
    (hμt.trans ht1) fun x _ _ => .of_forall fun y k => ⟨rfl, fun _ => rfl⟩
  refine ⟨fun z hz => ⟨h3 z hz, (h2 z hz).2.2.2.1 (D.region_subset (h3 z hz))⟩, E,
    hE.congr_field fun z hz => (h2 z (interior_subset hz)).2.2.2.2, fun z hz y => ?_⟩
  have h5 (k : Fin 3) : D.field.frame k (G₁ (z, 0)).2 = F.frame k (G₁ (z, 0)).2 :=
    (h2 z hz).2.2.2.2.self_of_nhds.2 k
  refine (hE1 z hz y).trans ?_
  simp only [tangentVector, h5]
  rfl

/-- Bounds that are needed in one case only. -/
private theorem exists_bounds {A : Prop} {p : ℝ → ℝ → Prop} (h : A → ∃ K, 0 ≤ K ∧ ∃ t > 0, p K t) :
    ∃ K, 0 ≤ K ∧ ∃ t > 0, A → p K t := by
  by_cases hA : A
  · obtain ⟨K, hK, t, ht, h⟩ := h hA
    exact ⟨K, hK, t, ht, fun _ => h⟩
  · exact ⟨0, le_rfl, 1, one_pos, fun h => (hA h).elim⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **A small disc in a page**: near each point of a page the linearised equation and its adjoint
can be solved, with an error as small as one likes. -/
theorem IsDiscPlan.exists_isSolvableOn_disc {m : ℕ}
    (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    {s₀ : S} (hs₀ : s₀ ∈ points (q ζ₀)) (hc : s₀ ≠ c.symm 0) : ∃ O ∈ 𝓝 (ζ₀, s₀), ∀ δ' > 0,
      ∃ K' t : ℝ, 0 < t ∧ ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧
          ∀ x ∈ O, x.2 ∈ points (q x.1) → F.pageMap (narrowPoint ε D.μ x) ∈ E := by
  obtain ⟨N₀, G₀, hG, ⟨r, hr, hr1⟩, hG1⟩ := h.exists_isSheetChart hζ₀ hs₀ hc
  obtain ⟨K₁, hK₁, t₁, ht₁, h1⟩ := h.exists_isSurfaceChart_sheet hG (isCompact_closedBall 0 r)
    fun z hz => (hr1 z (mem_closedBall_zero_iff.1 hz)).imp_right fun h => ⟨h.1, h.2.1⟩
  rw [interior_closedBall _ hr.ne'] at h1
  obtain ⟨hA, hA', hQ, hAA'⟩ := isPlaneElliptic_standard (ball 0 r)
  have hK₆ : 1 ≤ K₁ ^ 6 := one_le_pow₀ hK₁
  obtain ⟨ρ₁, hρ₁, b₁', hρr₁, hb₁, hbρ₁, h2⟩ := exists_isNearlySolvable_of_disc (Y := M) isOpen_ball
    hA hA' hQ hAA' (mem_ball_self hr) hK₆
  obtain ⟨ρ₂, hρ₂, b₂', hρr₂, hb₂, hbρ₂, h3⟩ := exists_isNearlyDualSolvable_of_disc (Y := M)
    isOpen_ball hA hA' hQ hAA' (mem_ball_self hr) hK₆
  refine ⟨_, hG1 (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂), fun δ' hδ' => ?_⟩
  set ε' := δ' / (32 * (K₁ ^ 6) ^ 2)
  obtain ⟨T₁, hT₁, hT₁ρ, h2⟩ := h2 ε' (by positivity)
  obtain ⟨T₂, hT₂, hT₂ρ, h3⟩ := h3 ε' (by positivity)
  -- the fields that are left over are given in an annulus about the point
  have hsub (b : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) : tsupport (fun z => b z (f z)) ⊆ tsupport b :=
    closure_mono fun z hz hz' => hz (by simp [hz'])
  have key {ρ : ℝ} {b : ℂ → ℂ →L[ℝ] ℂ} (hρ : 0 < ρ) (hρr : closedBall (0 : ℂ) (2 * ρ) ⊆ ball 0 r)
      (hb : ContDiff ℝ ∞ b) (hbρ : tsupport b ⊆ {z | ρ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 3 / 2 * ρ}) {f : ℂ → ℂ}
      (hf : IsPlaneTest (ball 0 (2 * ρ)) f) : IsPlaneTest {z | (z, 0) ∈ N₀} (fun z => b z (f z)) ∧
        ∀ z ∈ tsupport fun z => b z (f z), (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
          (points (q (G₀ (z, 0)).1)).Nodup ∧ c.symm 0 ∉ points (q (G₀ (z, 0)).1) := by
    have h4 {z : ℂ} (hz : ‖z‖ < 2 * ρ) : ‖z‖ ≤ r :=
      (mem_ball_zero_iff.1 (hρr (mem_closedBall_zero_iff.2 hz.le))).le
    refine ⟨(hf.clm_apply hb).mono fun z hz => (hr1 z (h4 (mem_ball_zero_iff.1 hz))).1,
      fun z hz => ?_⟩
    obtain ⟨h5, h6⟩ := hbρ (hsub b f hz)
    rw [sub_zero] at h5 h6
    obtain ⟨-, h7, -, h8⟩ := hr1 z (h4 (by linarith))
    exact ⟨h7, h8 (norm_pos_iff.1 (hρ.trans_le h5))⟩
  obtain ⟨K₂, hK₂, t₂, ht₂, h4⟩ := hden.exists_of_finite hG (hT₁.image fun f z => b₁' z (f z))
    (forall_mem_image.2 fun f hf => (key hρ₁ hρr₁ hb₁ hbρ₁ (hT₁ρ f hf) :)) (half_pos hδ')
  obtain ⟨K₃, hK₃, t₃, ht₃, h5⟩ := exists_bounds
    fun hd : HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f => hd.exists_of_finite hG
      (hT₂.image fun f z => b₂' z (f z))
        (forall_mem_image.2 fun f hf => (key hρ₂ hρr₂ hb₂ hbρ₂ (hT₂ρ f hf) :)) (half_pos hδ')
  refine ⟨2 * K₁ ^ 6 + max K₂ K₃, min t₁ (min t₂ t₃), by positivity, fun D => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  obtain ⟨h6, E, hE, hE1⟩ := h1 D (min_le_left _ _)
  set F₁ : ℂ → ℝ × M := fun z => F.pageMap (narrowPoint ε D.μ (G₀ (z, 0)))
  have hF₁ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁ (ball 0 r) := fun z hz => by
    obtain ⟨N, G₁, J, hG₁, hzN, h7⟩ := hE.exists_isComplexChart z hz
    have h8 : ContDiff ℝ ∞ fun y : ℂ => (y, (0 : ℂ)) := contDiff_id.prodMk contDiff_const
    have h9 := ContMDiffAt.comp (f := fun y : ℂ => (y, (0 : ℂ))) z
      (hG₁.contMDiffOn.contMDiffAt (hG₁.isOpen.mem_nhds hzN)) h8.contMDiff.contMDiffAt
    refine ContMDiffAt.contMDiffWithinAt (h9.congr_of_eventuallyEq ?_)
    filter_upwards [(hG₁.isOpen.preimage (Continuous.prodMk_left (0 : ℂ))).mem_nhds hzN] with x hx
    exact (h7 x hx).2.1.symm
  have h0 (z : ℂ) (hz : z ∈ ball 0 r) : F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 :=
    (h6 z (ball_subset_closedBall hz)).imp_left fun h => D.region_subset h
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  have hρr : ball (0 : ℂ) (min ρ₁ ρ₂) ⊆ ball 0 r := ((ball_subset_ball (min_le_left _ _)).trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))).trans hρr₁
  have hev (p : ℝ × M) (hp : p ∈ F₁ '' ball 0 (min ρ₁ ρ₂)) :
      ∀ᶠ x : ℝ × M in 𝓝 p, D.σ x.1 x.2 = 0 → x ∈ F₁ '' ball 0 (min ρ₁ ρ₂) := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hE.eventually_mem_image hS h0 (hρr hz) (isOpen_ball.mem_nhds hz)
  have hδ1 : 16 * (K₁ ^ 6) ^ 2 * ε' = δ' / 2 := by
    simp only [ε']
    field_simp
    norm_num
  have hk {ρ : ℝ} (hρr : closedBall (0 : ℂ) (2 * ρ) ⊆ ball 0 r) := (hE.mono (U' := ball 0 (2 * ρ))
    isOpen_ball (ball_subset_closedBall.trans hρr) le_rfl).exists_isCurveChart hS.contMDiff_field
      hS.field_ne_zero hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction
      hS.exists_norm_le hK₁ fun z hz => h0 z (hρr (ball_subset_closedBall hz))
  have hsheet {f : ℂ → ℂ} (hf : tsupport f ⊆ ball 0 r) : D.IsSheetOn G₀ f F₁ E 0 := fun z hz => by
    rw [add_zero] at hz ⊢
    exact ⟨.of_forall fun y => by rw [add_zero], hE1 z (ball_subset_closedBall (hf hz))⟩
  refine ⟨F₁ '' ball 0 (min ρ₁ ρ₂), ⟨⟨hev, fun Z hZ hZZ hZE => ?_⟩,
    fun hd s hs => ⟨hev, fun Z hZ hZZ hZE => ?_⟩⟩, fun x hx hxq => ?_⟩
  · have hρz {z : ℂ} (hz : z ∈ ball 0 (2 * ρ₁)) := hρr₁ (ball_subset_closedBall hz)
    obtain ⟨k', hk, hk'⟩ := hk hρr₁
    have hbz {z : ℂ} (hz : ‖z - 0‖ ≤ 3 / 2 * ρ₁) : z ∈ ball 0 (2 * ρ₁) :=
      mem_ball_iff_norm.2 (by linarith)
    have h7 := (h2 hS.isRetraction hk (Z := Z) (Z' := D.region) (fun p hp hp0 => by
      obtain ⟨z, hz, hzp⟩ := hZE p hp hp0
      exact ⟨z, by linarith [mem_ball_iff_norm.1 hz, min_le_left ρ₁ ρ₂], hzp⟩) fun z hz =>
        (h6 z (ball_subset_closedBall (hρz (hbz hz)))).1).isSolvable hn hn1 hS.contMDiff
      hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
      hS.exists_norm_le ⟨hZ, hZZ.trans D.region_subset⟩ ⟨D.isClosed_region, D.region_subset⟩
      (K' := max K₂ K₃) (δ' := δ' / 2) ⟨by positivity, by positivity, by positivity, by positivity⟩
      fun s ⟨hs1, _, hs3, f', hf', hs4⟩ => ?_
    · rwa [hδ1, add_halves] at h7
    have hs0 (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : s t y ≠ 0) :
        ∃ z ∈ ball 0 (2 * ρ₁), F₁ z = (t, y) := by
      obtain ⟨z, hz, hzy⟩ := not_imp_comm.1 (hs3 t y h0) hy
      exact ⟨z, hbz (hbρ₁ hz).2, hzy⟩
    have hf {z : ℂ} (hz : z ∈ tsupport fun z => b₁' z (f' z)) : z ∈ ball 0 (2 * ρ₁) :=
      hbz (hbρ₁ (hsub b₁' f' hz)).2
    obtain ⟨η, w, e1, e2, e3, e4, e5, e6, e7⟩ := h4 D ((min_le_right _ _).trans (min_le_left _ _)) _
      ⟨f', hf', rfl⟩ s ((hsheet fun z hz => hρz (hf hz)).isSheetField isOpen_ball
        (hF₁.mono fun z hz => hρz hz) hk'
        (fun z hz => hf (by rwa [add_zero] at hz)) hs1 hs0 fun z hz => by
          rw [add_zero]
          exact hs4 z (mem_ball_iff_norm.1 hz))
    refine ⟨hs1, fun t y h0 hy => ?_, η, w, e1, e2, e3, e4, e5, e6.trans ?_, e7⟩
    · obtain ⟨z, hz, hzy⟩ := hs0 t y h0 hy
      exact hzy ▸ (h6 z (ball_subset_closedBall (hρz hz))).1
    · gcongr
      exact le_max_left _ _
  · have hρz {z : ℂ} (hz : z ∈ ball 0 (2 * ρ₂)) := hρr₂ (ball_subset_closedBall hz)
    obtain ⟨k', hk, hk'⟩ := hk hρr₂
    obtain ⟨α, hα⟩ := (hE.mono isOpen_ball (fun z hz => hρz hz) le_rfl).exists_isDualChart
      hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK₁
      (fun z hz => h0 z (hρz hz)) hk'
    have hbz {z : ℂ} (hz : ‖z - 0‖ ≤ 3 / 2 * ρ₂) : z ∈ ball 0 (2 * ρ₂) :=
      mem_ball_iff_norm.2 (by linarith)
    have h7 := (h3 hS.isRetraction hk hα ⟨D.isClosed_region, D.region_subset.trans interior_subset⟩
      (Z := Z) (Z' := D.region) (fun p hp hp0 => by
      obtain ⟨z, hz, hzp⟩ := hZE p hp hp0
      exact ⟨z, by linarith [mem_ball_iff_norm.1 hz, min_le_right ρ₁ ρ₂], hzp⟩) fun z hz =>
        (h6 z (ball_subset_closedBall (hρz (hbz hz)))).1).isDualSolvable hn hn1 hS.contMDiff
      hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
      hS.exists_norm_le ⟨D.isClosed_region, D.region_subset⟩ ⟨hZ, hZZ.trans D.region_subset⟩
      ⟨D.isClosed_region, D.region_subset⟩ (K' := max K₂ K₃) (δ' := δ' / 2)
      ⟨by positivity, by positivity, by positivity, by positivity⟩
      (fun i => (hs i).isTestField.1.continuous) fun s₀ ⟨hs1, hs2, hs3, f', hf', hs4⟩ => ?_
    · rwa [hδ1, add_halves] at h7
    have hs0 (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : s₀ t y ≠ 0) : (t, y) ∈ D.region := by
      obtain ⟨z, hz, hzy⟩ := not_imp_comm.1 (hs3 t y h0) hy
      exact hzy ▸ (h6 z (ball_subset_closedBall (hρz (hbz (hbρ₂ hz).2)))).1
    obtain ⟨w, a, e1, e2, e3, e4, e5⟩ := h5 hd D ((min_le_right _ _).trans (min_le_right _ _)) _
      ⟨f', hf', rfl⟩ s₀ s ((hsheet fun z hz => hρz (hbz (hbρ₂ (hsub b₂' f' hz)).2)).isDualField hα
        hs1 hs2 hs0 fun φ g hφ hg => by
          simp only [add_zero]
          exact hs4 φ g hφ fun z hz => hg z (mem_ball_iff_norm.2 hz)) hs
    refine ⟨hs1, hs0, w, a, e1, e2, e3, e4.trans ?_, e5⟩
    gcongr
    exact le_max_right _ _
  · obtain ⟨z, hz, hzx⟩ := hx hxq
    exact ⟨z, mem_ball_zero_iff.2 hz, by simp only [F₁, hzx]⟩

/-- **The pages**: on a compact part of the pages the linearised equation can be solved, with an
error as small as one likes. -/
theorem IsDiscPlan.exists_isSolvableOn_pages {m : ℕ}
    (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) {Q : Set (ℂ × S)} (hQ : IsCompact Q)
    (hQq : ∀ x ∈ Q, x.1 ∈ verticalStrip 0 1 ∧ x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0) {δ' : ℝ}
    (hδ' : 0 < δ') : ∃ K' t : ℝ, 0 < t ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧ ∀ x ∈ Q, F.pageMap (narrowPoint ε D.μ x) ∈ E := by
  choose! O hO h1 using fun x hx =>
    h.exists_isSolvableOn_disc G f hden (hQq x hx).1 (hQq x hx).2.1 (hQq x hx).2.2
  obtain ⟨s, hsQ, hs⟩ := hQ.elim_nhds_subcover O hO
  set δ₁ := δ' / (s.card + 1)
  have hδ₁ : 0 < δ₁ := by positivity
  choose! K' t ht h1 using fun x hx => h1 x hx δ₁ hδ₁
  obtain ⟨t₀, ht₀, hts⟩ : ∃ t₀ > 0, ∀ x ∈ s, t₀ ≤ t x := by
    rcases s.eq_empty_or_nonempty with rfl | hs0
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, hxs⟩ := s.exists_min_image t hs0
      exact ⟨t x, ht x (hsQ x hx), hxs⟩
  refine ⟨∑ x : s, |K' x|, t₀, ht₀, fun D => ?_⟩
  choose E hE hEO using fun x : s => h1 x (hsQ x x.2) (D.ofLE (hts x x.2))
  refine ⟨⋃ x, E x, ?_, fun x hx => ?_⟩
  · have h2 := DiscSetting.IsInvertibleOn.iUnion (D := D) (fun x : s => ⟨abs_nonneg (K' x), hδ₁.le⟩)
      fun x => (hE x).of_ofLE (hts x x.2) le_rfl (abs_of_pos hδ₁).le
    refine DiscSetting.IsInvertibleOn.of_ofLE (D := D) le_rfl h2 (abs_of_nonneg ?_).le
      ((abs_of_nonneg ?_).trans_le ?_)
    · exact Finset.sum_nonneg fun x _ => abs_nonneg _
    · exact Finset.sum_nonneg fun x _ => hδ₁.le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      simp only [δ₁]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hEO ⟨y, hy⟩ x hxy (hQq x hx).2.1⟩

end SeibergWitten.HeegaardPlug

