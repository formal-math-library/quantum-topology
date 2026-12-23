/-
The surface of a disc is joined to the lines of the set where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfacePaths
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# The surface of a disc and the lines at the zeros

Near the zeros of the field nothing moves, and the surface of a holomorphic disc consists of the
axes of the handles. Each point of the surface is joined to them.

## Main results

* `SeibergWitten.HeegaardPlug.IsRayChart.exists_spacePoint_eq`: points on the ray of a zero.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isPreconnected_still`: the connected set.
-/

open Filter Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ}
  {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet he u (Fin g ⊕ Fin g)} {V : Set M} {l : ℝ}

/-- The points of the coordinates along a ray where the field has the direction of the ray are on
the ray. -/
theorem IsRayChart.exists_spacePoint_eq {f : M → Fin 3 → ℝ} {Z : FlatChart he u f}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k m : ℝ → ℝ} {σ δ' l' : ℝ} (h : IsRayChart Z φ k σ μ l δ')
    (hk : IsRayProfile l' k m) (hμ : 0 < μ) {t : ℝ} (ht : (t, 0) ∈ Z.region) (h0 : 0 ≤ Z.length t) :
    ∃ r ∈ Ico 0 l, k r = Z.length t ∧ φ (spacePoint (r, 0)) = Z.toFun (t, 0) := by
  rw [h.region_eq] at ht
  rw [h.length_eq] at h0 ⊢
  refine ⟨σ * t / μ, ⟨?_, (div_lt_iff₀' hμ).2 ht.1.2⟩, rfl, ?_⟩
  · by_contra! h1
    have h2 := hk.pos _ (neg_pos.2 h1)
    rw [hk.odd] at h2
    linarith
  · rw [h.toFun_eq]
    simp

/-- The points of the surface of a disc off the zeros belong to the surface of the still set. -/
private theorem surface_subset {δ' : ℝ} (hδ' : 0 < δ') (hμ : 0 < μ)
    (hc : ∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ l δ')
    (hV : ∀ p ∈ N.surface q ξ, p.2 ∈ V → ∃ j, ∃ r ∈ Ico 0 l, N.handle j (spacePoint (r, 0)) = p.2)
    {p : ℝ × M} (hp : p ∈ N.surface q ξ) (h0 : ∀ j, N.handle j 0 ≠ p.2) :
    p ∈ St.surface V (N.surface q ξ) := by
  by_cases h1 : p.2 ∈ V
  · obtain ⟨j, r, hr, h2⟩ := hV p hp h1
    have h3 : r ≠ 0 := by
      rintro rfl
      refine h0 j (Eq.trans ?_ h2)
      congr 1
      ext k
      fin_cases k <;> simp [spacePoint]
    obtain ⟨t, h4, h5, h6⟩ := (hc j).exists_toFun_eq (zeroSign_eq j) hμ hδ' hr
    exact .inr ⟨j, t, h4, h5 ▸ H.isRayProfile.pos r (hr.1.lt_of_ne' h3), h6.trans h2⟩
  · exact .inl ⟨hp, h1⟩

/-- **Each point of the surface of a disc is joined to a line of the still set**, off neighbourhoods
of the zeros and of the short orbit. -/
theorem AlignedField.IsGuided.exists_isPreconnected_still [T2Space M] [CompactSpace M] [T2Space S]
    [CompactSpace S] (hT : 0 < T) (h : N.IsGuided K κ ℓ η q G ξ Y) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hq : ContinuousOn q (verticalStrip 0 1))
    (hfin : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (q ζ)}.Finite)
    (hR : ∃ R, ∀ ζ ∈ verticalStrip 0 1, R < |ζ.im| →
      ∀ p ∈ points (q ζ), p ∉ c.symm '' closedBall 0 1)
    {δ' : ℝ} (hδ' : 0 < δ')
    (hc : ∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ l δ')
    (hl : l ≤ H.radius 0)
    (hV : ∀ p ∈ N.surface q ξ, p.2 ∈ V → ∃ j, ∃ r ∈ Ico 0 l, N.handle j (spacePoint (r, 0)) = p.2)
    (h0 : ∀ y ∈ St.domain, St.field y = 0 → ∃ j, N.handle j 0 = y)
    (hFe : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y) {ρ : ℝ} (hρ : 0 < ρ)
    (hρF : ρ ≤ F.short.radius) {x : Fin g ⊕ Fin g → ℝ}
    (hx : ∀ j, ∀ t ∈ Ioc 0 1,
      (t * x j, 0) ∈ (St.chart j).region ∧ 0 < (St.chart j).length (t * x j)) :
    let T' (_ : Unit) : LinearTube e := (F.short.congr hFe).shrink hρ hρF
    ∀ A, IsCompact A → A ⊆ St.offZeros T' → ∃ A' ⊆ St.offZeros T', IsCompact A' ∧
      ∀ p ∈ N.surface q ξ, p.2 ∈ A → ∃ C ⊆ St.surface V (N.surface q ξ) ∩ univ ×ˢ A',
        IsPreconnected C ∧ p ∈ C ∧ ∃ j t, (t, (St.chart j).toFun (x j, 0)) ∈ C := by
  intro T' A hA hAT
  have hR0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB
  have hb {r : ℝ} (hr : r ≤ H.radius 0) (j : Fin g ⊕ Fin g) : ball 0 r ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ ball_subset_ball (hr.trans hR0.le)
  have hs0 : spacePoint (0, 0) = 0 := by
    ext k
    fin_cases k <;> simp [spacePoint]
  -- the points on the axes
  have h1 (j : Fin g ⊕ Fin g) : ∃ r ∈ Ioo 0 l,
      (St.chart j).toFun (x j, 0) = N.handle j (spacePoint (r, 0)) := by
    obtain ⟨h1, h2⟩ := hx j 1 ⟨one_pos, le_rfl⟩
    rw [one_mul] at h1 h2
    obtain ⟨r, hr, h3, h4⟩ := (hc j).exists_spacePoint_eq H.isRayProfile hμ h1 h2.le
    refine ⟨r, ⟨hr.1.lt_of_ne' ?_, hr.2⟩, h4.symm⟩
    rintro rfl
    have h5 := H.isRayProfile.odd 0
    rw [neg_zero] at h5
    linarith
  choose r₁ hr₁ hx₁ using h1
  -- the zeros and the short orbit are far from the compact set
  have h2 (j : Fin g ⊕ Fin g) : N.handle j 0 ∉ A := by
    intro hj
    have h2 : H.speed 0 = 0 := by
      have h2 := H.isRayProfile.odd 0
      rw [neg_zero] at h2
      linarith
    have h3 : (St.chart j).toFun 0 = N.handle j 0 := by
      rw [(hc j).toFun_eq, ← hs0]
      simp
    have h4 : 0 ∈ (St.chart j).region := by
      rw [(hc j).region_eq]
      refine ⟨?_, by simpa using mul_pos hμ hδ'⟩
      rw [Prod.fst_zero, mul_zero]
      constructor <;> nlinarith [(hr₁ j).1, (hr₁ j).2]
    refine (hAT hj).1 (.inr (mem_iUnion.2 ⟨j, 0, subset_closure h4, h3⟩)) ?_
    rw [← h3, (St.chart j).isFlatLine.field_apply 0 ((St.chart j).closure_subset
      (subset_closure h4)), (hc j).length_eq]
    simp [ZeroLine.acrossField, h2]
  obtain ⟨κ₀, hκ₀, hκA⟩ : ∃ κ₀ > 0, ∀ y ∈ A, κ₀ ≤ ‖F.winding y‖ :=
    hA.exists_forall_le' F.contMDiff_winding.continuous.norm.continuousOn fun y hy =>
      norm_pos_iff.2 fun h3 => by
        obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff y).1 h3
        exact (hAT hy).2 () t ht.symm
  obtain ⟨r, ⟨hrR, hrA⟩, hr0⟩ : ∃ r, (r < H.radius 0 ∧ ∀ j, r < r₁ j ∧
      Disjoint (N.handle j '' ball 0 r) A) ∧ 0 < r := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    have h3 {r : ℝ} (hr : 0 < r) : ∀ᶠ r' in 𝓝[>] (0 : ℝ), r' < r :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
    refine ((h3 (H.radius_pos le_rfl)).and (eventually_all.2 fun j => (h3 (hr₁ j).1).and ?_)).and
      self_mem_nhdsWithin
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhds_iff.1 (((N.handle j).continuousAt
      (hb le_rfl j (mem_ball_self (H.radius_pos le_rfl)))).preimage_mem_nhds
        (hA.isClosed.isOpen_compl.mem_nhds (h2 j)))
    filter_upwards [h3 hr] with r' hr'
    exact disjoint_left.2 fun y ⟨z, hz, hzy⟩ => hzy ▸ h4 (ball_subset_ball hr'.le hz)
  obtain ⟨κ₁, hκ₁, h3⟩ := h.exists_isPreconnected_surface hT hℓ hμ hε hd hB hF hq hfin hR
    ⟨hr0, hrR.le⟩ hκ₀
  refine ⟨{y | κ₁ ≤ ‖F.winding y‖ ∧ ∀ j, y ∉ N.handle j '' ball 0 r},
    fun y hy => ⟨fun hy1 hy2 => ?_, fun _ t ht => ?_⟩, IsClosed.isCompact ?_, fun p hp hpA => ?_⟩
  · obtain ⟨j, rfl⟩ := h0 y hy1 hy2
    exact hy.2 j ⟨0, mem_ball_self hr0, rfl⟩
  · rw [mem_ofPred_eq, (F.winding_eq_zero_iff y).2 ⟨t, ht.symm⟩, norm_zero] at hy
    exact hy.1.not_gt hκ₁
  · rw [show {y | κ₁ ≤ ‖F.winding y‖ ∧ ∀ j, y ∉ N.handle j '' ball 0 r} =
      {y | κ₁ ≤ ‖F.winding y‖} ∩ ⋂ j, (N.handle j '' ball 0 r)ᶜ by ext; simp]
    exact (isClosed_le continuous_const F.contMDiff_winding.continuous.norm).inter
      (isClosed_iInter fun j => ((N.handle j).isOpen_image_of_subset_source isOpen_ball
        (hb hrR.le j)).isClosed_compl)
  · obtain ⟨C, hC, hC', hpC, j, t, h4⟩ := h3 p hp (hκA _ hpA) fun j hj =>
      disjoint_left.1 (hrA j).2 hj hpA
    refine ⟨C, fun y hy => ?_, hC', hpC, j, t, hx₁ j ▸ h4 _ ⟨(hrA j).1.le, (hr₁ j).2.le.trans hl⟩⟩
    obtain ⟨h5, h6⟩ := hC hy
    exact ⟨surface_subset hδ' hμ hc hV h5 fun j hj => h6.2 j ⟨0, mem_ball_self hr0, hj⟩,
      trivial, h6⟩

end SeibergWitten.HeegaardPlug
