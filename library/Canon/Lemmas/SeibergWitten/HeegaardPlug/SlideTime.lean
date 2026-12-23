/-
Functions that increase along lines that slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSleeve

/-!
# Functions that increase along lines that slide

The lines of a generator slide in the neck of a handle. If they do not slide far, and slowly, there
are functions that increase along the moving field near these lines. So the solutions near the
surface of these lines have common bounds.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_hasTimes`: the functions.
-/

open HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The coordinates near a ray contain its beginning. -/
theorem IsRayChart.apply_zero_mem {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {f : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u f}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ l δ : ℝ} (h : IsRayChart Z φ k σ μ l δ)
    (hμ : 0 < μ) (hl : 0 < l) (hδ : 0 < δ) : φ 0 ∈ Z.toFun '' closure Z.region := by
  refine ⟨0, subset_closure (h.region_eq ▸ ⟨?_, ?_⟩), ?_⟩
  · rw [Prod.fst_zero, mul_zero]
    constructor <;> nlinarith
  · rw [Prod.snd_zero, norm_zero]
    positivity
  · rw [h.toFun_eq]
    congr 1
    ext i
    fin_cases i <;> simp [spacePoint]

/-- **Functions that increase along lines that slide.** The moving field is `Γ (ρ t) (deriv ρ t)`,
and the lines slide from those of the slide at the place `s₀` to places nearby. -/
theorem AlignedField.IsSlide.exists_hasTimes (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o} {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j fun _ => x' j).curve) X)
    {E : Slide} {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K' : ℝ → ExactField o}
    (hK : N.IsSlide j E Θ K') {s₁ : ℝ} (hKG : N.IsStillAt j E K' x x' G s₁)
    {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {ζ : ℝ}
    (hn : n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0))) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K' Θ Z n E.first E.last ζ Γ) :
    ∃ κ' > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ ρ : ℝ → ℝ, (∀ t, |ρ t - s₀| ≤ κ' ∧ |deriv ρ t| ≤ κ') →
      ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m p : ℕ} {δ₁ η₁ l : ℝ}
        (R : N.SolvableSurface he u G₁ G₂ k m p δ₁ η₁), (∀ t, R.field t = Γ (ρ t) (deriv ρ t)) →
        R.surface = {p | p.2 ∈ (fun y => Θ (ρ p.1) ((Θ s₁).symm y)) '' N.stillLines x x'} →
        0 < l → (∀ j, IsRayChart (R.still.chart j) (N.handle j) H.speed (zeroSign j) μ l (1 / 8)) →
          R.HasTimes := by
  have hR0 := H.radius_pos (le_refl (0 : ℝ))
  have hBr : H.radius 0 < B := by linarith [H.strictMono_radius (show 0 < d + 1 by linarith)]
  have hBc : H.core < B := (H.le_radius 0 le_rfl).trans_lt hBr
  have hU : IsClosed (N.sleeve j) := isClosed_closure
  have hU0 (i : Fin g ⊕ Fin g) : N.handle i 0 ∉ N.sleeve j :=
    AlignedField.handle_zero_notMem_sleeve hBr i
  have hUw (y : M) (hy : y ∈ N.sleeve j) : 1 / 2 ≤ ‖F.winding y‖ := by
    refine closure_minimal ?_ (isClosed_le continuous_const F.contMDiff_winding.continuous.norm) hy
    rintro _ ⟨p, hp, rfl⟩
    exact (hH j _ ((N.handle j).map_source ((N.isScaled j).source_eq ▸ hp.1))).le
  have hfix' (s : ℝ) (y : M) (hy : y ∉ N.sleeve j) : Θ s ((Θ s₁).symm y) = y :=
    hK.apply_symm_eq hB hy s s₁
  have hG0 : G.frame = N.frame := hG.frame_eq 0
  have hΓU (s r : ℝ) (y : M) (hy : y ∉ N.sleeve j) :
      (Γ s r).field y = G.field y ∧ ∀ k, (Γ s r).frame k y = G.frame k y :=
    ⟨hKG.field_eq hK hB hn hΓ s r hy, fun k => by
      rw [hΓ.frame_eq, (hK.eq_of_notMem_sleeve hB hy).2, hG0]⟩
  have hΓc := hΓ.continuous_field
  have hne (s : ℝ) (y : M) (hy : N.field y ≠ 0) : (K' s).field y ≠ 0 :=
    hKG.field_ne_zero hK hB (fun y h0 => by_contra fun h1 => by
      simpa [h0] using hG.dotProduct_pos 0 h1) s hy
  have hNU (y : M) (hy : y ∈ N.sleeve j) : N.field y ≠ 0 := fun h0 => by
    obtain ⟨i, rfl⟩ := N.exists_handle_eq hBc h0
    exact hU0 i hy
  have key (s : ℝ) : ∃ V ∈ 𝓝 ((s, 0) : ℝ × ℝ), ∀ γ : ℝ → ℝ × ℝ, (∀ t, γ t ∈ V) →
      N.HasTimes (fun t => Γ (γ t).1 (γ t).2)
        {y | ∃ t, y ∈ (fun y => Θ (γ t).1 ((Θ s₁).symm y)) '' N.stillLines x x'} ∧
      ∀ C, IsCompact C → (∀ y ∈ C, N.field y ≠ 0) → ∃ m > 0, ∀ y ∈ C, ∃ v : Fin 3 → ℝ,
        v ⬝ᵥ v ≤ 1 ∧ ∀ t, m ≤ v ⬝ᵥ (Γ (γ t).1 (γ t).2).field y := by
    have h1 : N.HasTimes (fun _ => G) (N.stillLines x x') :=
      (hG.hasTimes hD.lt hA hF hℓ hμ hκ hd hε hB).mono fun y hy => ⟨0, hy⟩
    have h2 : IsClosed (N.stillLines x x') := (AlignedField.isClosed_surface
      (hG.isMovingCurve_const hD hA hF hx hℓ hμ hε hd hB)).preimage (Continuous.prodMk_right 0)
    obtain ⟨V, hV, h3⟩ := h1.exists_mem_nhds (Γ := fun p : ℝ × ℝ => Γ p.1 p.2) (p₀ := (s, 0)) hU
      hU0 hUw (fun p => by simp only [hΓ.frame_eq]) hΓc (fun p => hΓU p.1 p.2)
      (Ξ := fun p => (Θ s₁).symm.trans (Θ p.1)) (hK.isIsotopy.1.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk ((Θ s₁).symm.continuous.comp continuous_snd)))
      (fun p => hfix' p.1) fun y hy => by
        have h3 := hKG.eventually_eq.self_of_nhdsSet y (.inl (.inl (h2.closure_eq ▸ hy.1)))
        have h4 : G.vector (G.field y) y = (K' s₁).vector ((K' s₁).field y) y := by
          rw [ExactField.vector, ExactField.vector, h3.1, hK.frame_eq, hG0]
          simp only [h3.2]
        rw [h4]
        simp only [hΓ.eq_static]
        exact hK.exists_vector_eq_smul s s₁ y
    obtain ⟨V', hV', h4⟩ := exists_mem_nhds_forall_le_dotProduct
      (u := fun p : ℝ × ℝ => (Γ p.1 p.2).field) (p₀ := (s, 0)) hΓc hU
      (fun p y hy => (hΓU _ _ y hy).1.trans (hΓU _ _ y hy).1.symm) fun y hy => by
        rw [hΓ.eq_static]
        exact hne s y (hNU y hy)
    refine ⟨V ∩ V', Filter.inter_mem hV hV', fun γ hγ =>
      ⟨h3 γ fun t => (hγ t).1, fun C hC hC0 => ?_⟩⟩
    obtain ⟨m, hm, h5⟩ := h4 C hC fun y hy => by
      rw [hΓ.eq_static]
      exact hne s y (hC0 y hy)
    exact ⟨m, hm, fun y hy => (h5 y hy).imp fun v hv => ⟨hv.1, fun t => hv.2 _ (hγ t).2⟩⟩
  choose V hV h1 using key
  obtain ⟨κ', hκ', h2⟩ := exists_pos_forall_exists_mem fun s _ => hV s
  refine ⟨κ', hκ', fun s₀ hs₀ ρ hρ => ?_⟩
  obtain ⟨s, -, h3⟩ := h2 s₀ hs₀
  intro e he u G₁ G₂ k m p δ₁ η₁ l R hR hRZ hl hRc
  obtain ⟨h5, h6⟩ := h1 s (fun t => (ρ t, deriv ρ t)) fun t => h3 _ (hρ t)
  have hRf : R.field = fun t => Γ (ρ t) (deriv ρ t) := funext hR
  have hFN (y : M) (hy : y ∈ F.short.image F.short.radius) : y ∉ N.sleeve j :=
    fun h => (hFs y hy).not_ge (hUw y h)
  exact
  { exists_le_dotProduct := fun C hC hC0 => by
      rw [hRf]
      exact h6 C hC hC0
    mem_domain := fun y hy => by
      obtain ⟨i, rfl⟩ := N.exists_handle_eq hBc hy
      have h7 := (hRc i).apply_zero_mem hμ hl (by norm_num)
      exact ⟨.inr (mem_iUnion.2 ⟨i, h7⟩), (R.eq_of_mem_chart i _ h7).2.1.trans hy⟩
    mem_surface := fun t y hy => by
      obtain ⟨i, rfl⟩ := N.exists_handle_eq hBc hy
      rw [hRZ]
      exact ⟨_, .inr ⟨i, 0, ⟨le_rfl, hR0.le⟩, by rw [spacePoint_zero]⟩, hfix' _ _ (hU0 i)⟩
    field_short := fun t y hy hyw => by
      rw [hR, (hΓU _ _ y (hFN y hy)).1]
      refine hG.field_short hμ hBc hH (fun z hz k => ?_) 0 hy hyw
      rw [← R.frame_eq z hz, ← R.frame_first, ← R.isMovingField.frame_eq 0, hR, hΓ.frame_eq,
        (hK.eq_of_notMem_sleeve hB (hFN z hz)).2]
    hasTimes := by
      rw [hRf, hRZ]
      exact h5
    exists_norm_winding_lt := fun r hr => ⟨0, fun p hp _ hps _ => by
      rw [hRZ] at hp
      obtain ⟨y, hy, hyp⟩ := hp
      obtain rfl : y = p.2 := ((Θ s₁).symm.trans (Θ (ρ p.1))).injective
        (hyp.trans (hfix' _ _ (hFN _ hps)).symm)
      obtain ⟨ζ, hζ, q, hq, hq0, h7⟩ := (hG.mem_surface_iff_of_mem_short hD.lt hD.irrational hμ hd
        hBr (x := (0, p.2)) hps).1 hy
      have h8 := hFs _ hps
      rw [← congrArg Prod.snd h7, discMap, F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo
        hq0 ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩), F.height_eq_zero q fun h9 =>
          (hD.nodup_points hx).2 q hq (image_mono (closedBall_subset_closedBall one_le_two) h9),
        norm_exp_time] at h8
      norm_num at h8⟩ }

end SeibergWitten.HeegaardPlug
