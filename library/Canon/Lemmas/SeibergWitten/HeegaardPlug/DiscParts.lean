/-
The parts of the surface of a disc that have a normal section.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortTime
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules

/-!
# The parts of the surface of a disc

The surface of a holomorphic disc in a plug runs into the zeros of the field, and at its ends it may
cover the short orbit several times. Between these it has normal sections. For each of them we cut
off the ends of the surface, and collect what is given in a `DiscSetting`. So what is known in these
settings is true for all normal sections.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.IsSetting`: an aligned field with a normal section.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSetting.setting`: the setting.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSetting`: the parts of the surface.
-/

open Complex HeegaardFloer Manifold Metric Set SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- Positive multiples have the same zeros. -/
private theorem eq_zero_iff_of_isPositiveMultiple {Y : Type*} {Ω : Set (ℝ × Y)} {c : ℝ}
    {σ σ' : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ σ') {p : ℝ × Y} (hp : p ∈ Ω) :
    σ' p.1 p.2 = 0 ↔ σ p.1 p.2 = 0 := by
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨f, hf, -, h1, -⟩ := h p hp
  have hf0 := hd.trans_le hf
  refine ⟨fun h2 => ?_, fun h2 => by simpa [h2] using h1⟩
  rw [h2, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hf0.le] at h1
  by_contra h3
  nlinarith [norm_pos_iff.2 h3]

namespace HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {q : ℂ → SymmetricProductSpace S g} {A : Set M}

/-- Where a field has the length one, the unit field is the field. -/
private theorem ExactField.IsFilled.unit_eq_of_dotProduct {G : ExactField o} {V : Set M}
    {v : M → Fin 3 → ℝ} {m : M → ℝ} (h : G.IsFilled V v m) {y : M} (hy : y ∉ V)
    (h1 : G.field y ⬝ᵥ G.field y = 1) : v y = G.field y := by
  have h2 := h.field_eq y hy
  rw [h2, smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one]
    at h1
  rw [h2, (mul_self_eq_one_iff.1 h1).resolve_right (by linarith [h.pos y]), one_smul]

variable {H : Handle w d} {K κ ℓ l a₀ a₁ b₁ : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The aligned field `N` and the moving field `G` which follows the disc `q`, with the normal
section `σ` in the set `Ω` and the closed part `Z` of this set, are a `DiscSetting`. -/
structure AlignedField.IsSetting {H' : Handle w d} (N : AlignedField F A H' P ν ε δ μ B)
    (H : Handle w d) (K κ ℓ a₀ a₁ b₁ t η : ℝ) (q : ℂ → SymmetricProductSpace S g)
    (X : Fin g ⊕ Fin g → ℂ → ℂ) (G : ℝ → ExactField o) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
    (Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) (u : (y : M) → TangentSpace (𝓡 3) y)
    (v : ℝ → M → Fin 3 → ℝ) (Ω : Set (ℝ × M)) (σ P' B' : ℝ → M → ℍ[ℝ]) (d' : ℝ)
    (foot : ℝ × M → ℝ × M) (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Z : Set (ℝ × M)) : Prop where
  isRaised : H.IsRaised H' a₁ b₁
  inv_le_integral : t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x
  pos : 0 < μ
  le : μ ≤ t
  width_pos : 0 < η
  radius_le : H.radius (d + 1) + 1 ≤ B
  page_notMem (x : S × ℝ) (hx : x ∈ F.page.source) (ht : x.2 ∈ Ioo (1 + ε) (2 - ε)) :
    F.page x ∉ A
  frame_eq (y : M) (hy : y ∈ F.short.image F.short.radius) (k : Fin 3) : N.frame k y = F.frame k y
  direction_eq (p : ℝ × M) (hp : p ∈ Z) (h0 : σ p.1 p.2 = 0)
    (hF : p.2 ∈ F.short.image F.short.radius) : ∀ᶠ x in 𝓝 p, v x.1 x.2 = ![1, 0, 0]
  isDiscSection : N.IsDiscSection K κ ℓ η a₀ q X G ξ Y u v Ω σ P' B' d' foot R
  isClosed : IsClosed Z
  subset : Z ⊆ interior Ω
  mem (p : ℝ × M) (hp : p ∈ N.surface q ξ) (hi : ∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀)
    (ht : t ≤ ‖F.winding p.2‖) : p ∈ Z

/-- The setting of a normal section. -/
abbrev AlignedField.IsSetting.setting {H' : Handle w d} {N : AlignedField F A H' P ν ε δ μ B}
    {t η : ℝ} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
    {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ}
    {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Z : Set (ℝ × M)}
    (h : N.IsSetting H K κ ℓ a₀ a₁ b₁ t η q X G ξ Y u v Ω σ P' B' d' foot R Z) :
    DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t where
  support := A
  handle := H'
  μ := μ
  size := B
  width := η
  field := N
  moving := G
  curve := ξ
  guide := Y
  u := u
  v := v
  domain := Ω
  σ := σ
  form := P'
  spinor := B'
  radius := d'
  foot := foot
  footDeriv := R
  region := Z
  isRaised := h.isRaised
  inv_le_integral := h.inv_le_integral
  pos := h.pos
  le := h.le
  width_pos := h.width_pos
  radius_le := h.radius_le
  page_notMem := h.page_notMem
  frame_eq := h.frame_eq
  direction_eq := h.direction_eq
  isDiscSection := h.isDiscSection
  isClosed_region := h.isClosed
  region_subset := h.subset
  mem_region := h.mem

variable [CompactSpace M] [T2Space M] [RiemannSurface S] [Nonempty S]

/-- **The parts of a surface that contains the surface of a disc.** The rest `Q` of the surface may
be a page outside the plug, which approaches the short orbit exponentially. Each normal section of
the surface has a part `Z'`, and a smaller part `Z` which ends near the zeros of the field and, near
the short orbit, at the distance `L₀` from the ends of the interval `J` of times. The closed set `C`
contains the surface of the disc and is separate from `Q`. There the normal section is a
`DiscSetting`. -/
theorem AlignedField.IsGuided.exists_isSetting (hD : IsPlugDiagram a b c T)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {t : ℝ} {H' : Handle w d} {η : ℝ}
    {N : AlignedField F A H' P ν ε δ μ B} (hHH : H.IsRaised H' a₁ b₁)
    (hHt : t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x) (hμ : 0 < μ) (hμt : μ ≤ t) (hμε : μ ≤ ε) (hη : 0 < η)
    (hB : H.radius (d + 1) + 1 ≤ B)
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q G ξ Y)
    (hξ : ∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ)))
    {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet N.isFrame u (Fin g ⊕ Fin g)}
    {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : ℝ → M → Fin 3 → ℝ} {m : ℝ → M → ℝ} {ρ : ℝ}
    {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k k' : ℕ} {a' : Fin k' → ℂ → ℂ} {σ₀ : ℝ → M → ℍ[ℝ]}
    (hGV : ∀ s, (G s).IsFilled V (v s) (m s)) (hW : IsOpen W) (hStW : St.carrier ⊆ W)
    (hξW : ∀ p ∈ N.surface q ξ, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2)
    (hχ : ∀ j, ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1)
    {Q C O : Set (ℝ × M)} {R₀ : ℝ} (hQ : ∀ p ∈ Q, p.2 ∉ W ∧
      ‖F.winding p.2‖ = Real.exp (2 * Real.pi / T * (R₀ - p.1)))
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) (hOQ : Disjoint O Q)
    (hξC : ∀ p : ℝ × M, p ∈ N.surface q ξ ∨ F.winding p.2 = 0 → p ∈ C)
    (hσ₀ : St.HasSurface v m (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF) (fun _ => k)
      (fun _ => k) (fun _ => k') (fun _ => F.short.rotation 0) V (N.surface q ξ ∪ Q)
      (fun _ _ _ => 0) (fun _ => a') σ₀) {n : ℕ} {b₀ : Fin n → ℝ → ℝ} {θ : Fin n → M → Fin 3 → ℝ}
    (hθ : ∀ i, HasCompactSupport (b₀ i) ∧
      ∀ y ∈ tsupport (θ i), F.winding y ≠ 0 ∧ y ∉ W ∧ ∀ j, χ j y = 0) {L₀ : ℝ} :
    let T' (_ : Unit) : LinearTube N.frame := (F.short.congr hFN).shrink hρ hρF
    ∃ l₁ : ℝ, ∀ l' L : ℝ, 0 ≤ l' → l' + l₁ ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
      (σ P B : ℝ → M → ℍ[ℝ]) (foot : ℝ × M → ℝ × M) (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      0 < r → r ≤ r₀ →
      let Ω := simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') (S + L) r (1 / 2) \
        {p | p.2 ∈ interior St.carrier}
      IsCurveSetting N.isFrame u v Ω σ P B d foot R → IsPositiveMultiple Ω c σ₀ σ →
        ∃ (J : Set ℝ) (W' : Set M) (Z Z' : Set (ℝ × M)),
          St.HasParts χ v T' (fun _ => k) (fun _ => k) (fun _ => k') b₀ θ S l' L r σ W' Z Z' ∧
          N.IsSetting H K κ ℓ a₀ a₁ b₁ t η q X G ξ Y u v (Ω ∩ O) σ P B d foot R (Z' ∩ C) ∧
          IsOpen J ∧ J.OrdConnected ∧
          (∀ p ∈ N.surface q ξ, p.2 ∈ F.short.image F.short.radius → p.1 ∈ J → p ∈ Z' ∩ C) ∧
          ((∀ s t', (t', F.short (s, 0)) ∈ Z' ∩ C → σ t' (F.short (s, 0)) ≠ 0) ∨
            ∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ Z' ∩ C ∧ σ t' (F.short (s, 0)) = 0) ∧
          IsClosed Z ∧ (∀ p ∈ Z ∩ C, σ p.1 p.2 = 0 →
            (∀ i, p.2 ∉ N.handle i '' closedBall 0 (a₀ + l)) ∧
            (p.2 ∈ F.short.image F.short.radius → Icc (p.1 - L₀) (p.1 + L₀) ⊆ J)) ∧
          (∀ p ∈ Q, p.1 ∈ J → p ∈ Z') ∧ (∀ p ∈ Z, p ∈ Q → Icc (p.1 - L₀) (p.1 + L₀) ⊆ J) ∧
          (∀ p, p.2 ∉ W → |p.1| ≤ t⁻¹ → t ≤ ‖F.winding p.2‖ → p ∈ Z') ∧
          ∀ p ∈ Z', σ p.1 p.2 = 0 ↔ p ∈ N.surface q ξ ∪ Q ∨ k ≠ 0 ∧ F.winding p.2 = 0 := by
  intro T'
  set Γ := N.surface q ξ
  have ht : 0 < t := hμ.trans_le hμt
  have hT : 0 < T := by linarith [hD.lt]
  have hα : 0 < 2 * Real.pi / T := by positivity
  have hl := h.nine_le
  have hrad : H'.radius = H.radius := hHH.radius_eq
  have hB0 : H'.radius 0 < B := by
    rw [hrad]
    linarith [H.strictMono_radius (show 0 < d + 1 by linarith [h.two_lt])]
  have hal : a₀ + l ≤ H'.radius 0 := by
    rw [hrad]
    linarith [h.add_le_tubeLength.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)),
      h.one_le, h.add_le, h.lt]
  have hcore : H'.core < B := (H'.le_radius 0 le_rfl).trans_lt hB0
  have haxis (r : ℝ) : ‖spacePoint (r, 0)‖ = |r| := by
    rw [← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_spacePoint_sq]
    simp
  have hw0 (s : ℝ) : F.winding (F.short (s, 0)) = 0 := (F.winding_eq_zero_iff _).2 ⟨s, rfl⟩
  obtain ⟨R, hR⟩ := h.exists_norm_winding_eq hD
  have hR := hR hG hμ hμε hB0 hH
  have hΓ0 (p : ℝ × M) (hp : p ∈ Γ) : F.winding p.2 ≠ 0 := fun h0 => by
    obtain ⟨y, -, h1⟩ := hR p hp (by rw [h0]; norm_num)
    rw [h0, norm_zero] at h1
    exact (Real.exp_pos _).ne h1
  have hQ0 (p : ℝ × M) (hp : p ∈ Q) : F.winding p.2 ≠ 0 := fun h0 => by
    have h1 := (hQ p hp).2
    rw [h0, norm_zero] at h1
    exact (Real.exp_pos _).ne h1
  -- the surface near the still set
  have hΓW (p : ℝ × M) (hp : p ∈ Γ) (hpW : p.2 ∈ W) : 1 / 2 < ‖F.winding p.2‖ := by
    obtain ⟨j, r, hr, h1⟩ := hξW p hp hpW
    exact hH j _ (h1 ▸ (N.handle j).map_source (N.axis_mem_source j (abs_lt.2
      ⟨by linarith [hr.1, h.one_le], by linarith [hr.2]⟩)))
  have hΓa (p : ℝ × M) (hp : p ∈ Γ) (hi : ∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) : p.2 ∉ W :=
    fun h1 => by
      obtain ⟨j, r, hr, h2⟩ := hξW p hp h1
      exact hi j ⟨_, by rw [mem_closedBall_zero_iff, haxis, abs_of_nonneg hr.1]; exact hr.2, h2⟩
  have hVSt : V ⊆ St.carrier := hσ₀.subset_interior.trans interior_subset
  have hσ₀' (p : ℝ × M) (hp : p.2 ∉ V) :
      σ₀ p.1 p.2 = 0 ↔ p ∈ Γ ∪ Q ∨ k ≠ 0 ∧ F.winding p.2 = 0 := by
    rw [F.winding_eq_zero_iff]
    exact (hσ₀.isMovingSectionAt p hp).eventually_eq_zero_iff.self_of_nhds.trans (or_congr_right
      ⟨fun ⟨_, s, h1, h2⟩ => ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ => ⟨(), s, h1, h2⟩⟩)
  have hk : 1 < k → 1 < k' := fun hk => by
    obtain ⟨_, h1⟩ := hσ₀.toIsSurfaceSection.exists_isSheets
      fun _ => (hσ₀.disjoint_domain ()).mono_left subset_union_left
    exact ((h1 ()).2.2 hk).2.1
  have hRQ (p : ℝ × M) (hp : p ∈ Γ ∪ Q) (hw : ‖F.winding p.2‖ < 1 / 2) :
      ∃ y ∈ Icc (-max R |R₀|) (max R |R₀|),
        ‖F.winding p.2‖ = Real.exp (2 * Real.pi / T * (y - p.1)) := by
    obtain hp | hp := hp
    · obtain ⟨y, hy, h1⟩ := hR p hp hw
      exact ⟨y, Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) hy, h1⟩
    · exact ⟨R₀, abs_le.1 (le_max_right _ _), (hQ p hp).2⟩
  -- the parts
  obtain ⟨l₁, h1⟩ := PlugField.exists_hasParts (χ := χ) (v := v) (b₀ := b₀) (θ := θ) (St := St)
    (hρ := hρ) (hρF := hρF) hT hF hFN hk hW hStW
    (((hσ₀.disjoint_domain ()).mono_left subset_union_right).mono_left St.carrier_subset_domain) hRQ
    (fun p hp hpW => by
      obtain hp | hp := hp
      · obtain ⟨j, r, hr, h1⟩ := hξW p hp hpW
        exact ⟨j, h1 ▸ hχ j r ⟨hr.1, by linarith [hr.2]⟩⟩
      · exact absurd hpW (hQ p hp).1) hθ ht L₀
  -- late and early points of `Q` are near the short orbit
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ p ∈ Q, p.2 ∉ F.short.image F.short.radius → |p.1| ≤ C₁ := by
    obtain ⟨w₁, hw₁, h2⟩ := F.exists_forall_mem_short F.short.radius_pos le_rfl
    obtain ⟨w₂, hw₂⟩ := isCompact_univ.exists_bound_of_continuousOn
      (F.contMDiff_winding.continuous.continuousOn (s := univ))
    refine ⟨|R₀| + (|Real.log w₁| + |Real.log w₂|) / (2 * Real.pi / T), fun p hp hps => ?_⟩
    have h3 := not_lt.1 fun h3 => hps (h2 _ h3)
    have h4 := Real.log_le_log hw₁ h3
    have h5 := Real.log_le_log (hw₁.trans_le h3) (hw₂ p.2 trivial)
    rw [(hQ p hp).2, Real.log_exp] at h4 h5
    have h6 : |R₀ - p.1| ≤ (|Real.log w₁| + |Real.log w₂|) / (2 * Real.pi / T) := by
      have h7 := abs_mul (2 * Real.pi / T) (R₀ - p.1)
      rw [abs_of_pos hα] at h7
      rw [le_div_iff₀' hα, ← h7, abs_le]
      constructor <;> linarith [neg_abs_le (Real.log w₁), le_abs_self (Real.log w₂),
        abs_nonneg (Real.log w₁), abs_nonneg (Real.log w₂)]
    calc |p.1| = |R₀ - (R₀ - p.1)| := by rw [sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_right h6 _)
  refine ⟨l₁, fun l' L' hl' hL' => ?_⟩
  obtain ⟨S₀, h1⟩ := h1 l' L' hl' hL'
  refine ⟨max S₀ (max t⁻¹ (C₁ + |L₀|)), fun S' hS' => ?_⟩
  obtain ⟨hS₀, htS, hCS⟩ : S₀ ≤ S' ∧ t⁻¹ ≤ S' ∧ C₁ + |L₀| ≤ S' := by simpa using hS'
  obtain ⟨r₀, hr₀, h1⟩ := h1 S' hS₀
  refine ⟨r₀, hr₀, fun r c' d' σ P' B' foot R' hr hr' => ?_⟩
  intro Ω hσ hσσ₀
  obtain ⟨J, W', Z, Z', hJ, hJ', hSJ, hZJ, hZt, hZs, hZL, hZc, hZ⟩ := h1 r hr hr'
  have hσ0 (p : ℝ × M) (hp : p ∈ Ω) :
      σ p.1 p.2 = 0 ↔ p ∈ Γ ∪ Q ∨ k ≠ 0 ∧ F.winding p.2 = 0 :=
    (eq_zero_iff_of_isPositiveMultiple hσσ₀ hp).trans
      (hσ₀' p fun h1 => hp.2 (hσ₀.subset_interior h1))
  have hZ := hZ σ fun p hp h0 => ((hσ0 p hp).1 h0).imp_right And.right
  have hZΩ (p : ℝ × M) (hp : p ∈ Z') : p ∈ Ω := interior_subset (hZ.subset_interior hp)
  have hdir (p : ℝ × M) (hp : p ∈ Z') (hpF : p.2 ∈ F.short.image F.short.radius) :
      ∀ᶠ x in 𝓝 p, v x.1 x.2 = ![1, 0, 0] := by
    filter_upwards [continuousAt_snd.eventually_mem (hσ₀.isClosed.isOpen_compl.mem_nhds fun h1 =>
      (hZ.mem_simpleRegion p hp).2 (hZ.carrier_subset (hVSt h1))), continuousAt_snd.eventually_mem
        ((F.short.isOpen_image F.isFrame le_rfl).mem_nhds hpF)] with x h1 h2
    have h3 := hG.field_short hμ hcore hH hFN x.1 h2 (hF _ h2)
    exact ((hGV x.1).unit_eq_of_dotProduct h1 (by simp [h3])).trans h3
  -- the setting
  refine ⟨J, W', Z, Z', hZ,
    { isRaised := hHH
      inv_le_integral := hHt
      pos := hμ
      le := hμt
      width_pos := hη
      radius_le := hB
      page_notMem := hA
      frame_eq := hFN
      direction_eq := fun p hp _ => hdir p hp.1
      isDiscSection := by
        refine ⟨hG, hξ, { hσ with isNormalSection := hσ.isNormalSection.mono inter_subset_left },
          fun p hp hi => ?_, fun p hp h0 => ?_⟩
        · filter_upwards [continuousAt_snd.eventually_mem (hσ₀.isClosed.isOpen_compl.mem_nhds
            fun h1 => hΓa p hp hi (hStW (hVSt h1)))] with x hx
          exact ⟨_, (hGV x.1).pos _, (hGV x.1).field_eq _ hx⟩
        · obtain ⟨hp, hpO⟩ := interior_subset hp
          exact (hσ0 p hp).trans ((or_iff_left fun h1 => h0 h1.2).trans
            (or_iff_left (disjoint_left.1 hOQ hpO)))
      isClosed := hZ.isClosed.inter hC
      subset := fun p hp => by
        rw [interior_inter, hO.interior_eq]
        exact ⟨hZ.subset_interior hp.1, hCO hp.2⟩
      mem := fun p hp hi htw => ⟨hZt p (.inl hp) (hΓa p hp hi) htw, hξC p (.inl hp)⟩ }, hJ, hJ',
    fun p hp hpF hpJ => ⟨hZJ p (fun h1 => (hΓW p hp h1).not_gt (hF _ hpF)) hpJ (.inl (.inl hp)),
      hξC p (.inl hp)⟩, ?_, hZc, fun p hp h0 => ?_,
    fun p hp hpJ => hZJ p (hQ p hp).1 hpJ (.inl (.inr hp)), fun p hp hpQ => ?_,
    fun p hpW hpt htw => hZJ p hpW (hSJ (abs_le.1 (hpt.trans htS))) (.inr htw),
    fun p hp => hσ0 p (hZΩ p hp)⟩
  · -- the short orbit
    obtain ⟨hk1, h2⟩ | ⟨hk1, h2⟩ := hZs
    · exact .inl fun s s' h3 => absurd h3.1 (h2 s s')
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hk1
    · refine .inl fun s s' h3 h4 => ?_
      exact (((hσ0 _ (hZΩ _ h3.1)).1 h4).resolve_right fun h5 => h5.1 rfl).elim
        (fun h5 => hΓ0 _ h5 (hw0 s)) fun h5 => hQ0 _ h5 (hw0 s)
    · exact .inr fun s s' hs' => ⟨⟨h2 s s' hs', hξC _ (.inr (hw0 s))⟩,
        (hσ0 _ (hZΩ _ (h2 s s' hs'))).2 (.inr ⟨one_ne_zero, hw0 s⟩)⟩
  · -- the zeros in the part `Z`
    have h1 := ((hσ0 p (hZΩ p (hZ.subset hp.1))).1 h0)
    obtain ⟨h2, h3⟩ := hZL p hp.1 (h1.imp_right And.right)
    refine ⟨?_, h3⟩
    rintro i ⟨x, hx, hxp : N.handle i x = p.2⟩
    obtain (h4 | h4) | ⟨-, h4⟩ := h1
    · obtain ⟨r', hr', rfl⟩ := hG.exists_eq_axis_of_mem_surface hμ hB0 h.edge_mem_Ioc.1
        (by linarith [h.two_lt]) h.mem_Ioc.1 hA (s := p.1) (closedBall_subset_closedBall hal hx)
          (by rw [hxp]; exact h4)
      rw [mem_closedBall_zero_iff, haxis, abs_of_nonneg hr'.1] at hx
      exact h2 i (hxp ▸ hχ i r' ⟨hr'.1, hx⟩)
    · exact disjoint_left.1 hOQ (hCO hp.2) h4
    · have h5 := hH i _ ((N.handle i).map_source ((N.isScaled i).source_eq ▸
        closedBall_subset_ball (hal.trans_lt hB0) hx))
      rw [hxp, h4] at h5
      norm_num at h5
  -- the rest of the surface
  · by_cases h1 : p.2 ∈ F.short.image F.short.radius
    · exact (hZL p hp (.inl (.inr hpQ))).2 h1
    · refine (Icc_subset_Icc ?_ ?_).trans hSJ <;> linarith [abs_le.1 (hC₁ p hpQ h1),
        le_abs_self L₀]

end HeegaardPlug

end SeibergWitten
