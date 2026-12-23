/-
Normal sections of a rigid surface are normal sections of the surface of its disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Normal sections of rigid surfaces

Near a rigid surface we find solutions with the help of a normal section. Off the page outside the
plug it is a normal section of the surface of the disc, in the region where it is used.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting`: the setting of a disc that is
  given by a rigid surface and a normal section.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_isDiscSection`: the normal sections.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_isSetting`: the settings.
-/

open Complex Metric Set SeibergWitten.VortexEnd SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B K κ ℓ η δ₁ η₁ : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
  {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y}
  {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
  {l a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [Nonempty S] in
/-- Off the still set the section has its zeros on the surface and the short orbit. -/
theorem AlignedField.RigidSurface.eq_zero_iff
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) {p : ℝ × M}
    (hp : p.2 ∉ interior R.still.carrier) : R.σ p.1 p.2 = 0 ↔
      p ∈ N.surfaceWith q R.curve σ₀ ∨ k ≠ 0 ∧ F.winding p.2 = 0 := by
  rw [F.winding_eq_zero_iff]
  exact (R.hasSurface.isMovingSectionAt p fun h1 => hp
    (R.hasSurface.subset_interior h1)).eventually_eq_zero_iff.self_of_nhds.trans (or_congr_right
      ⟨fun ⟨_, s, h1, h2⟩ => ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ => ⟨(), s, h1, h2⟩⟩)

/-- **Normal sections of a rigid surface** follow its disc. The closed set `Z` consists of the
points of the surface of the disc that are off the neighbourhood `W` of the still set and off the
multiple zeros on the short orbit. For late `S` and small `r` these are all points off the balls
about the zeros and off the tube of the size `s` about the short orbit. -/
theorem AlignedField.RigidSurface.exists_isDiscSection
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hD : IsPlugDiagram a b c T)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hμ : 0 < μ) (hμε : μ ≤ ε)
    (hB : H'.radius 0 < B) (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * Real.pi / T * (t * I)))
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hξ : ∀ j s, ∀ t ∈ Ioc (-ℓ) 0,
      R.curve j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) {W : Set M}
    (hW : IsOpen W) (hStW : R.still.carrier ⊆ W) (hξW : ∀ p ∈ N.surface q R.curve, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) {s : ℝ} (hs : 0 < s) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (L r c d : ℝ) (σ P B : ℝ → M → ℍ[ℝ])
      (foot : ℝ × M → ℝ × M) (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), 0 < L → 0 < r → r ≤ r₀ →
      let G := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) fun _ => m
      let Ω := G (S + L) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
      let Ω' := Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ F.plane ζ}
      let Z := {p | p ∈ N.surface q R.curve ∧ p.2 ∉ W ∧ p ∈ G S (2 * r) (2 / 3)}
      IsCurveSetting N.isFrame u R.unit Ω σ P B d foot R' → IsPositiveMultiple Ω c R.σ σ →
        N.IsDiscSection K κ ℓ η a₀ q X R.field R.curve R.guide u R.unit Ω' σ P B d foot R' ∧
        IsClosed Z ∧ Z ⊆ interior Ω' ∧
        (∀ p ∈ Z, p.2 ∈ F.short.image F.short.radius →
          ∀ᶠ x in 𝓝 p, R.unit x.1 x.2 = ![1, 0, 0]) ∧
        ∀ p ∈ N.surface q R.curve, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
          s ≤ ‖F.winding p.2‖ → p ∈ Z := by
  have hT : 0 < T := by linarith [hD.lt]
  have hα : 0 < 2 * Real.pi / T := by positivity
  have hρ := R.radius_pos
  set ρ := R.radius
  set Γ := N.surface q R.curve
  have hO : IsOpen {p : ℝ × M | ∀ ζ ∈ σ₀, p ∉ F.plane ζ} := by
    obtain _ | ζ := σ₀
    · simp
    · simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact (PlugField.isClosed_plane (F := F) (σ := ζ)).isOpen_compl
  have hΓO (p : ℝ × M) (hp : p ∈ Γ) (ζ : ℂ) (hζ : ζ ∈ σ₀) : p ∉ F.plane ζ :=
    disjoint_left.1 (R.isGuided.disjoint_plane hμ ⟨h.mem_Ioc.1, by linarith [h.mem_Ioc.2]⟩ hB hA hT
      (R.im_mem ζ hζ)) hp
  obtain ⟨R₁, hR₁⟩ := h.exists_norm_winding_eq hD
  have hR₁ := hR₁ R.isGuided hμ hμε hB hH
  have hcore : H'.core < B := (H'.le_radius 0 le_rfl).trans_lt hB
  have hsub {x y : ℝ} (hxy : x ≤ y) : F.short.image x ⊆ F.short.image y :=
    image_mono fun _ hp => lt_of_lt_of_le hp hxy
  have hVW : R.ends ⊆ W := R.hasSurface.subset_interior.trans (interior_subset.trans hStW)
  have hΓW (p : ℝ × M) (hp : p ∈ Γ) (hi : ∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) : p.2 ∉ W :=
    fun h1 => by
      obtain ⟨j, r, hr, h2⟩ := hξW p hp h1
      refine hi j ⟨_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (hr.1.trans hr.2)).2, h2⟩
      rw [norm_spacePoint_sq]
      simpa using pow_le_pow_left₀ hr.1 hr.2 2
  -- near the short orbit the surface is late
  obtain ⟨w₁, hw₁, hw₁'⟩ := F.short.exists_image_subset
    (isOpen_lt F.contMDiff_winding.continuous.norm continuous_const) (U := {y | ‖F.winding y‖ < s})
    fun t => by
      have h1 : F.winding (F.short (t, 0)) = 0 := (F.winding_eq_zero_iff _).2 ⟨t, rfl⟩
      simpa [h1] using hs
  have hlate (p : ℝ × M) (hp : p ∈ Γ) (hpF : p.2 ∈ F.short.image F.short.radius)
      (hps : s ≤ ‖F.winding p.2‖) : |p.1| ≤ |R₁| + |Real.log s| / (2 * Real.pi / T) := by
    obtain ⟨y, hy, h1⟩ := hR₁ p hp (hF _ hpF)
    have h2 := hF _ hpF
    rw [h1] at h2 hps
    have h3 : y - p.1 < 0 := by
      by_contra! h3
      linarith [Real.one_le_exp (mul_nonneg hα.le h3)]
    have h4 : Real.log s / (2 * Real.pi / T) ≤ y - p.1 := by
      rw [div_le_iff₀' hα]
      exact (Real.log_le_iff_le_exp hs).2 hps
    have h5 : -(|Real.log s| / (2 * Real.pi / T)) ≤ Real.log s / (2 * Real.pi / T) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) hα.le
    have h6 : 0 ≤ |Real.log s| / (2 * Real.pi / T) := by positivity
    exact abs_le.2 ⟨by linarith [hy.1, le_abs_self R₁], by linarith [hy.2, le_abs_self R₁]⟩
  refine ⟨|R₁| + |Real.log s| / (2 * Real.pi / T), fun S' hS' =>
    ⟨min (w₁ / 2) (ρ / 4), lt_min (half_pos hw₁.1) (by positivity), ?_⟩⟩
  intro L' r c' d' σ P' B' foot R' hL hr hr₀ G Ω Ω' Z hσ hσσ₀
  obtain ⟨hrw, hrρ⟩ := le_min_iff.1 hr₀
  have hreg {x r' a : ℝ} {p : ℝ × M} : p ∈ G x r' a ↔
      (1 < k → p.2 ∉ F.short.image r') ∧ (1 < k → p.1 < -x → p.2 ∉ F.short.image (a * ρ)) ∧
        (1 < m → x < p.1 → p.2 ∉ F.short.image (a * ρ)) := ⟨fun h => h (), fun h _ => h⟩
  have hσ0 (p : ℝ × M) (hp : p ∈ Ω) :
      σ p.1 p.2 = 0 ↔ p ∈ N.surfaceWith q R.curve σ₀ ∨ k ≠ 0 ∧ F.winding p.2 = 0 :=
    (hσσ₀.eq_zero_iff hp).trans (R.eq_zero_iff hp.2)
  have hunit (p : ℝ × M) (hp : p.2 ∉ W) :
      ∀ᶠ x in 𝓝 p, (R.field x.1).field x.2 = R.length x.1 x.2 • R.unit x.1 x.2 := by
    filter_upwards [continuousAt_snd.eventually_mem (R.hasSurface.isClosed.isOpen_compl.mem_nhds
      fun h1 => hp (hVW h1))] with x hx
    exact (R.isFilled x.1).field_eq _ hx
  refine ⟨⟨R.isGuided, hξ, { hσ with isNormalSection := hσ.isNormalSection.mono inter_subset_left },
    fun p hp hi => ?_, fun p hp h0 => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hunit p (hΓW p hp hi)).mono fun x hx => ⟨_, (R.isFilled x.1).pos _, hx⟩
  · obtain ⟨hp, hpO⟩ := interior_subset hp
    refine (hσ0 p hp).trans ((or_iff_left fun h1 => h0 h1.2).trans ?_)
    obtain _ | ζ := σ₀
    exacts [.rfl, or_iff_left (hpO ζ rfl)]
  · exact (AlignedField.isClosed_surface R.isMovingCurve).inter
      ((hW.isClosed_compl.preimage continuous_snd).inter (isClosed_simpleRegion N.isFrame _ _ _ _
        (fun _ => show 2 * r ≤ ρ by linarith) (by norm_num)))
  · obtain ⟨f, hf, -, h1, h2⟩ := exists_simpleRegion_cutoff N.isFrame (T := fun _ : Unit => R.tube)
      (fun _ => k) (fun _ => k) (fun _ => m) (lt_add_of_pos_right S' hL)
      (show r < 2 * r by linarith) (fun _ => show 2 * r < ρ by linarith)
      (show (1 : ℝ) / 2 < 2 / 3 by norm_num) (by norm_num)
    refine fun p hp => mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hf.contMDiff.continuous.continuousAt.eventually_const_lt
      (show 0 < f p.1 p.2 by rw [h1 p hp.2.2]; norm_num), hO.mem_nhds (hΓO p hp.1),
      continuousAt_snd.eventually_mem (R.still.isClosed_carrier.isOpen_compl.mem_nhds
        fun h3 => hp.2.1 (hStW h3))] with x h3 h4 h5
    exact ⟨⟨h2 x h3, fun h6 => h5 (interior_subset h6)⟩, h4⟩
  · intro p hp hpF
    filter_upwards [hunit p hp.2.1, continuousAt_snd.eventually_mem
      ((F.short.isOpen_image F.isFrame le_rfl).mem_nhds hpF)] with x h1 h3
    have h4 := R.isGuided.field_short hμ hcore hH R.frame_eq x.1 h3 (hF _ h3)
    have h5 : R.length x.1 x.2 * R.length x.1 x.2 = 1 := by
      have h5 := congrArg (fun y => y ⬝ᵥ y) (h1.symm.trans h4)
      simpa [(R.isFilled x.1).dotProduct_self] using h5
    rw [← h4, h1, (mul_self_eq_one_iff.1 h5).resolve_right (by linarith [(R.isFilled x.1).pos x.2]),
      one_smul]
  · intro p hp hi hps
    have h1 (h1 : p.2 ∈ F.short.image F.short.radius) := (hlate p hp h1 hps).trans hS'
    have h2 : p.2 ∈ F.short.image (2 / 3 * ρ) → p.2 ∈ F.short.image F.short.radius :=
      fun h => hsub (by linarith [R.radius_le]) h
    refine ⟨hp, hΓW p hp hi, hreg.2 ⟨fun _ h3 => ?_, fun _ h3 h4 => ?_, fun _ h3 h4 => ?_⟩⟩
    · exact (hw₁' (hsub (by linarith) h3)).not_ge hps
    · linarith [abs_le.1 (h1 (h2 h4))]
    · linarith [abs_le.1 (h1 (h2 h4))]

/-- The setting `D` of a disc is the one of the rigid surface `R` and the normal section `σ`. -/
def AlignedField.RigidSurface.IsSetting {K' κ' ℓ' : ℝ}
    (R : N.RigidSurface K' κ' ℓ' C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (Ω Z : Set (ℝ × M))
    (σ P' B' : ℝ → M → ℍ[ℝ]) (d' : ℝ) (foot : ℝ × M → ℝ × M) (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) : Prop :=
  ∃ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃, D =
    { support := A, handle := H', μ := μ, size := B, width := η, field := N, moving := R.field,
      curve := R.curve, guide := R.guide, u := u, v := R.unit, domain := Ω, σ := σ, form := P',
      spinor := B', radius := d', foot := foot, footDeriv := R', region := Z, isRaised := h₁,
      inv_le_integral := h₂, pos := h₃, le := h₄, width_pos := h₅, radius_le := h₆,
      page_notMem := h₇, frame_eq := h₈, direction_eq := h₉, isDiscSection := h₁₀,
      isClosed_region := h₁₁, region_subset := h₁₂, mem_region := h₁₃ }

/-- **Lines near a rigid surface** are settings of its disc. -/
theorem AlignedField.RigidSurface.exists_isSetting
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hD : IsPlugDiagram a b c T)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hH : H.IsRaised H' a₁ b₁)
    (ht : t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x) (hμ : 0 < μ) (hμt : μ ≤ t) (hμε : μ ≤ ε) (hη : 0 < η)
    (hB : H.radius (d + 1) + 1 ≤ B)
    (hAF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * Real.pi / T * (t * I)))
    (hN : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hξ : ∀ j s, ∀ t ∈ Ioc (-ℓ) 0,
      R.curve j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) {W : Set M}
    (hW : IsOpen W) (hStW : R.still.carrier ⊆ W) (hξW : ∀ p ∈ N.surface q R.curve, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) {s : ℝ} (hs : 0 < s) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (L r c d' : ℝ) (σ P' B' : ℝ → M → ℍ[ℝ])
      (foot : ℝ × M → ℝ × M) (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), 0 < L → 0 < r → r ≤ r₀ →
      let G := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) fun _ => m
      let Ω := G (S + L) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
      let Ω' := Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ F.plane ζ}
      let Z := {p | p ∈ N.surface q R.curve ∧ p.2 ∉ W ∧ p ∈ G S (2 * r) (2 / 3)}
      IsCurveSetting N.isFrame u R.unit Ω σ P' B' d' foot R' → IsPositiveMultiple Ω c R.σ σ →
        ∃ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t,
          R.IsSetting Ω' Z σ P' B' d' foot R' D ∧ D.HasRegion s := by
  have hB' : H'.radius 0 < B := by
    have := H.strictMono_radius (show 0 < d + 1 by linarith [h.two_lt])
    rw [hH.radius_eq]
    linarith
  have ht0 : 0 < t := hμ.trans_le hμt
  obtain ⟨S₀, h1⟩ := R.exists_isDiscSection hD hF h hμ hμε hB' hA hN hξ hW hStW hξW (lt_min hs ht0)
  refine ⟨S₀, fun S' hS' => (h1 S' hS').imp fun r₀ ⟨hr₀, h1⟩ => ⟨hr₀, ?_⟩⟩
  intro L' r c' d' σ P' B' foot R' hL hr hr' G Ω Ω' Z hσ hσσ
  obtain ⟨h2, h3, h4, h5, h6⟩ := h1 L' r c' d' σ P' B' foot R' hL hr hr' hσ hσσ
  exact ⟨_, ⟨hH, ht, hμ, hμt, hη, hB, hAF, R.frame_eq, fun p hp _ => h5 p hp, h2, h3, h4,
    fun p hp hi hp' => h6 p hp hi ((min_le_right _ _).trans hp'), rfl⟩,
      fun p hp hi hp' => h6 p hp hi ((min_le_left _ _).trans hp')⟩

end SeibergWitten.HeegaardPlug
