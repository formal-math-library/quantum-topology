/-
All strips of lines that slide slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DisjointStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleSlide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedLines
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# The strips of a slide

A slide moves one of the lines that lead points to the handles. The strips of all lines are disjoint
strips with walls. Off the inner part of the neck in which the line moves, they are the strips of
the lines that do not move.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_areStrips`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

namespace AlignedField

section

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {v : M → Fin 3 → ℝ} {a₀ b₁ : ℝ}
  {i i' : Fin g} {K' κ α : ℝ} {u : ℂ} {F₁ : ℂ → ℝ × M} {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ}
  {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}

/-- Off the inner part of the neck of a slide the points of still strips and the frames do not
move. -/
private theorem IsSlide.apply_eq_self [T2Space M] {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (h : N.IsSlide j E Θ K) {G : ExactField o}
    {s₁ : ℝ} (hs : N.IsStillAt j E K y x G s₁) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0)
    {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o}
    (hζ : ζ ∈ Ioc 0 (1 / 4)) (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2))
    (hnB : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ)
    (hS : N.IsStillStrip v y x a₀ b₁ i i' K' κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃)
    (ha₀ : 0 ≤ a₀) (hP : P (.inl i) (x (.inl i)) ≠ c.symm 0) {z : ℂ}
    (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ))
    (hj : j = .inl i ∨ j = .inr i' → N.neckTime j z ∉ Icc (3 / 4) (d - 3 / 4)) :
    (∀ s, Θ s (F₁ z).2 = (F₁ z).2) ∧ ∀ k, (K 0).frame k (F₁ z).2 = N.frame k (F₁ z).2 := by
  have hR := H.strictMono_radius
  have hE := h.isFlat
  have hd : 0 < d := by linarith [hE.one_le, hE.lt, hE.le_sub]
  refine (h.eventually_field_eq hδ ⟨hε.1, by linarith [hε.2]⟩ hB hF hline hs hn hζ hnB hZ hΓ
    (hS.mem_stillLines z hz).2.1 fun h1 => ?_).self_of_nhds.symm.imp (fun h s => (h s).1) id
  by_cases hj' : j = .inl i ∨ j = .inr i'
  · exact hj hj' (hS.neckTime_mem_Icc hμ hδ hε hB hF hline hj' hz (by norm_num) (by linarith) h1)
  · rw [not_or] at hj'
    obtain ⟨p, hp, hpz⟩ := h1
    refine hS.notMem_target hμ hδ hε ha₀ (by linarith [hR hd]) hF hP hj'.1 hj'.2 hz
      (hpz ▸ (N.handle j).map_source ((N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 ?_))
    have h1 : √(p 0 ^ 2 + p 1 ^ 2) < H.radius d := hp.1.2.trans_lt (hR (by linarith))
    have h2 := Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
    have h3 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
    rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    nlinarith [(sq_le_one_iff_abs_le_one _).2 hp.2]

end

/-- On the axes of the handles a strip is not in the inner part of a neck. -/
theorem neckTime_notMem_Icc {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} (hμ : 0 < μ) (hε : ε < 1 / 2) {i j : Fin g}
    {k k' : Fin g ⊕ Fin g} (hk : k = .inl i ∨ k = .inr j) (hk' : k' = .inl i ∨ k' = .inr j) {z : ℂ}
    (hz : N.neckTime k' z ≤ 0) : N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4) := by
  intro h4
  have hc₁ : 0 < 1 - 2 * ε := by linarith
  have hd : 0 < μ * d := mul_pos hμ (by linarith [h4.1, h4.2])
  obtain rfl | hkk := eq_or_ne k k'
  · linarith [h4.1]
  · have h1 : (edgeCoord (zeroSign k') z).re + (edgeCoord (zeroSign k) z).re = 1 := by
      rcases hk' with rfl | rfl <;> rcases hk with rfl | rfl <;>
        first | exact absurd rfl hkk | (norm_num [edgeCoord, zeroSign]; ring)
    have h2 : N.delay k' + (1 - 2 * ε) * (edgeCoord (zeroSign k') z).re ≤ 0 := by
      simpa using (div_le_iff₀ hμ).1 hz
    have h3 : 0 < (edgeCoord (zeroSign k) z).re := by
      nlinarith [N.lt_delay k']
    refine (h4.2.trans_lt ?_).false
    rw [neckTime, lt_div_iff₀ hμ]
    nlinarith [N.lt_delay k, mul_pos hc₁ h3]

/-- **The strips of lines that slide** are disjoint strips with walls. Off the inner part of the
neck in which a line moves they are the strips of the lines that do not move. Where the clock stands
still, they follow lines of the slide. -/
theorem IsSlide.exists_areStrips [T2Space M] {E : Slide} (hE : E.IsFlat w d) {K : ℝ}
    (hK : 1 ≤ K) : ∃ K' : ℝ, K ≤ K' ∧
    ∀ {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {k : Fin g ⊕ Fin g} {G : ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o}
      {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o}
      {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
      {s₁ a₀ b₁ κ α : ℝ} {τ : Fin g ≃ Fin g} {u : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M}
      {E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Fin g → Set ℝ} {m c' : Fin g → ℂ → ℝ}
      {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ : Fin g ⊕ Fin g → ℝ},
      0 < μ → ε ∈ Ioc 0 (1 / 4) → 0 < κ → 0 < δ → 0 ≤ a₀ → H.radius (d + 1) + 1 ≤ B →
      (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay k),
        N.line k (r, t) = N.handle k p → p 2 = 0) →
      N.IsSlide k E Θ Kf → N.IsStillAt k E Kf y x G s₁ → ζ ∈ Ioc 0 (1 / 4) →
      (n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2)) →
      IsSlidingLine Kf Θ Z n E.first E.last ζ → IsSpeedFamily Kf Θ Z n E.first E.last ζ Γ →
      (∀ i, P (.inl i) (x (.inl i)) ≠ c.symm 0) →
      (Function.Injective fun i => P (.inl i) (x (.inl i))) →
      (∀ i, N.IsStillStrip v y x a₀ b₁ i (τ i) K κ α (u i) (F₁ i) (E₁ i) (R i) (m i) (c' i) (A₁ i)
        (A₁' i) (Q i) (y₀ (.inr (τ i))) (y₁ (.inr (τ i))) (y₁ (.inl i)) (y₀ (.inl i))) →
      (∀ y, v y ⬝ᵥ v y = 1) → (∀ p ∈ N.stillLines y x, (∀ i, p ∉ N.handle i '' closedBall 0 a₀) →
        ∀ᶠ q in 𝓝 p, ∃ l : ℝ, 0 < l ∧ G.field q = l • v q) →
      ∃ η > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
        (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ η ∧ |deriv (deriv c) t| ≤ η) →
        let F₂ (i : Fin g) (z : ℂ) : ℝ × M :=
          ((F₁ i z).1, Θ (c (F₁ i z).1) ((Θ s₁).symm (F₁ i z).2))
        ∀ {v' : ℝ → M → Fin 3 → ℝ}, (∀ t y, v' t y ⬝ᵥ v' t y = 1) →
        (∀ i, ∀ z : ℂ, z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) →
          ∀ᶠ p in 𝓝 (F₂ i z), ∃ l : ℝ, 0 < l ∧
            (Γ (c p.1) (deriv c p.1)).field p.2 = l • v' p.1 p.2) →
        ∃ (E₂ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R₂ : Fin g → Set ℝ) (m₂ c₂ : Fin g → ℂ → ℝ)
          (A₂ A₂' Q₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ),
          AreStrips (Kf 0).isFrame v' K' κ α (4 * μ) τ (fun i => conj (u i) / u i)
            (edgePlaces (N.axisPlace 0)) (edgePlaces y₀) (edgePlaces y₁) F₂ E₂ R₂ m₂ c₂ A₂ A₂' Q₂ ∧
          (∀ i (z : ℂ), z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) →
            (k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4)) →
            F₂ i z = F₁ i z ∧ m₂ i z = m i z ∧ c₂ i z = c' i z ∧ E₂ i z = E₁ i z ∧
              A₂ i z = A₁ i z ∧ A₂' i z = A₁' i z ∧ Q₂ i z = Q i z) ∧
          (∀ i z, |m₂ i z| ≤ K' / (4 * μ) ∧ c₂ i z = 0 ∨ m₂ i z = m i z ∧ c₂ i z = c' i z) ∧
          ((∀ k z t, ν k (z + w, t) = ν k (z, t)) → ∀ r, ∃ ξ f,
            N.FollowLines (Kf 0).frame τ u x y₁ ξ f F₂ E₂ m₂ c₂ A₂ A₂' Q₂
              {t | c t = r ∧ deriv c t = 0 ∧ deriv (deriv c) t = 0}) := by
  obtain ⟨K', hK', hslide⟩ := IsSlide.exists_isWalledStrip (M := M) (o := o) (S := S) (ι := ι)
    (a := a) (b := b) (c := c) (thin := thin) (T := T) (L := L) hE hK
  refine ⟨K', hK', ?_⟩
  intro F A H P ν ε δ μ B N k G Θ Kf n Z ζ Γ v y x s₁ a₀ b₁ κ α τ u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ hμ
    hε hκ hδ ha₀ hB hB' hF hline h hs hζ hn hZ hΓ hP hx hS hv hvG
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hE1 := hE.one_le
  have hE2 := hE.lt
  have hE3 := hE.le_sub
  have hR := H.strictMono_radius
  have hBd : H.radius d + 1 ≤ B := by linarith [hR (by linarith : d < d + 1)]
  have hB0 : H.radius 0 < B := by linarith [hR (by linarith : 0 < d)]
  have hnB : MapsTo n (lineBox E.first E.last ζ) (N.handle k).target := fun p hp => by
    have h1 := (abs_im_le_norm p.1).trans (mem_ball_zero_iff.1 hp.1).le
    rw [hn]
    refine (N.handle k).map_source ((N.isScaled k).source_eq ▸ mem_ball_zero_iff.2 (hB' _ ?_ ?_))
    · simpa using h1.trans (by linarith [hζ.2])
    · exact ⟨by linarith [hp.2.1, hζ.2], by linarith [hp.2.2, hζ.2]⟩
  -- each strip
  have hmove (i : Fin g) : ∃ η > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
      (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ η ∧ |deriv (deriv c) t| ≤ η) →
      let F₂ (z : ℂ) : ℝ × M := ((F₁ i z).1, Θ (c (F₁ i z).1) ((Θ s₁).symm (F₁ i z).2))
      ∀ {v' : ℝ → M → Fin 3 → ℝ}, (∀ t y, v' t y ⬝ᵥ v' t y = 1) →
      (∀ z : ℂ, z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) →
        ∀ᶠ p in 𝓝 (F₂ z), ∃ l : ℝ, 0 < l ∧
          (Γ (c p.1) (deriv c p.1)).field p.2 = l • v' p.1 p.2) →
      ∃ (E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R₂ : Set ℝ) (m₂ c₂ : ℂ → ℝ) (A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ),
        IsWalledStrip (Kf 0).isFrame v' K' κ α (4 * μ) (conj (u i) / u i) F₂ E₂ R₂ m₂ c₂ A₂ A₂' Q₂
          (y₀ (.inr (τ i))) (y₁ (.inr (τ i))) (y₁ (.inl i)) (y₀ (.inl i)) ∧
        (∀ z, |m₂ z| ≤ K' / (4 * μ) ∧ c₂ z = 0 ∨ m₂ z = m i z ∧ c₂ z = c' i z) ∧
        (∀ z, (k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4)) →
          m₂ z = m i z ∧ c₂ z = c' i z ∧ E₂ z = E₁ i z ∧ A₂ z = A₁ i z ∧ A₂' z = A₁' i z ∧
            Q₂ z = Q i z) ∧
        ∀ z, k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4) →
          let s := (F₁ i z).1
          deriv c s = 0 → deriv (deriv c) s = 0 → N.FollowsNeck (Kf 0).frame k
            (k.elim (fun _ => u i) fun _ => 1) (fun t => E.curve (c s, t))
            (fun t => E.density (c s) (E.curve (c s, t)) t)
            (fun t => √(((E.slope (c s) t + E.shear (E.curve (c s, t), t)) /
              E.width (E.curve (c s, t), t)) ^ 2 + 1)) F₂ E₂ m₂ c₂ A₂ A₂' Q₂ z := by
    by_cases hk : k = .inl i ∨ k = .inr (τ i)
    · obtain ⟨η, hη, h1⟩ := hslide hμ hε hκ hδ hB hB' hF hline h hs hζ hn hZ hΓ hk (hS i) hv hvG
      refine ⟨η, hη, fun c hc hcη => ?_⟩
      intro F₂ v' hv' hF₂
      obtain ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, h2, h3⟩ := h1 c hc hcη hv' hF₂
      refine ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, h2, fun z => ?_, fun z hz => ?_, fun z _ hz => ?_⟩
      · have h4 := h3 z
        split_ifs at h4
        · exact .inl ⟨h4.1, h4.2.1⟩
        · exact .inr ⟨h4.1, h4.2.1⟩
      · simpa only [if_neg (hz hk)] using h3 z
      · have h4 := h3 z
        rw [if_pos hz] at h4
        exact h4.2.2
    · refine ⟨1, one_pos, fun c hc hcη => ?_⟩
      intro F₂ v' hv' hF₂
      have h1 := not_or.1 hk
      exact ⟨_, _, _, _, _, _, _, (h.isWalledStrip_of_ne hs hμ hδ hε hB hF hline hζ hn hnB hZ hΓ
        (hS i) ha₀ (hP i) h1.1 h1.2 hv hvG c hv' hF₂).mono hK' (by positivity) hκ.le,
        fun z => .inr ⟨rfl, rfl⟩, fun z _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun z h2 => absurd h2 hk⟩
  choose η' hη' hmove using hmove
  obtain ⟨η, hη, hη0⟩ :=
    ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hη' i)).and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun c hc hcη => ?_⟩
  intro F₂ v' hv' hF₂
  choose E₂ R₂ m₂ c₂ A₂ A₂' Q₂ hW hbound hoff hrest using fun i => hmove i c hc
    (fun t => ⟨(hcη t).1, (hcη t).2.1.trans (hη i).2, (hcη t).2.2.trans (hη i).2⟩) hv' (hF₂ i)
  have hU {i : Fin g} {z : ℂ} (hz : z.re ∈ Ioo (edgePlaces y₁ (τ i) false - 2 * (4 * μ))
      (edgePlaces y₁ i true + 2 * (4 * μ))) :
      z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ) := by
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsame {i : Fin g} {z : ℂ}
      (hz : z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ)) (hkz :
        k = .inl i ∨ k = .inr (τ i) → N.neckTime k z ∉ Icc (3 / 4) (d - 3 / 4)) :
      F₂ i z = F₁ i z ∧ ∀ j, (Kf 0).frame j (F₁ i z).2 = N.frame j (F₁ i z).2 := by
    obtain ⟨h1, h2⟩ :=
      h.apply_eq_self hs hμ hδ hε hBd hF hline hζ hn hnB hZ hΓ (hS i) ha₀ (hP i) hz hkz
    refine ⟨Prod.ext rfl ?_, h2⟩
    have h3 : (Θ s₁).symm (F₁ i z).2 = (F₁ i z).2 := by
      conv_lhs => rw [← h1 s₁, Diffeomorph.symm_apply_apply]
    simp only [F₂]
    rw [h3, h1]
  -- on the axes of the handles nothing moves
  have hedge {i : Fin g} {k' : Fin g ⊕ Fin g} (hk' : k' = .inl i ∨ k' = .inr (τ i)) {z : ℂ}
      (hz : z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ))
      (hzk : N.neckTime k' z ≤ 0) : m₂ i z = m₂ i z.re ∧ ∀ b,
      let u' : ℂ := k'.elim (fun _ => u i) fun _ => 1
      A₂ i z b = I * b ∧ A₂' i z b = -b ∧ Q₂ i z b = c₂ i z * (b - conj (u' * b) / u') +
        zeroSign k' * m₂ i z * I * (conj (u' * b) / u') := by
    have hε' : ε < 1 / 2 := by linarith [hε.2]
    obtain ⟨h1, h2, -, h3, h4, h5⟩ := hoff i z fun h1 => neckTime_notMem_Icc hμ hε' h1 hk' hzk
    obtain ⟨h6, -⟩ := hoff i z.re fun h1 => neckTime_notMem_Icc (z := z.re) hμ hε' h1 hk' hzk
    rw [h1, h2, h3, h4, h5, h6]
    obtain ⟨-, -, h7, -⟩ := (hS i).add_eq z.re z.im
    rw [re_add_im] at h7
    exact ⟨h7, ((hS i).axis k' hk' z hz hzk).2⟩
  refine ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, ⟨fun i => ?_, fun i j z z' hz hz' hzz => ?_, fun i => ?_, ?_,
    fun i z hz => ?_, fun i z hz => ?_⟩, fun i z hz hkz => ⟨(hsame hz hkz).1, hoff i z hkz⟩, hbound,
    fun hν => h.exists_followLines hs hμ hδ hε (by linarith) hν hS
      (fun i z hz hkz => ⟨⟨(hsame hz hkz).1, hoff i z hkz⟩, (hsame hz hkz).2⟩) hrest⟩
  · simpa [edgePlaces] using hW i
  · have h1 : (F₂ i z).1 = (F₂ j z').1 := congrArg Prod.fst hzz
    have h2 := congrArg Prod.snd hzz
    simp only [F₂] at h1 h2
    rw [h1] at h2
    exact eq_of_isStillStrip hμ hδ hε hB0 hF ha₀ hP hx hS (hU hz) (hU hz')
      (Prod.ext h1 ((Θ s₁).symm.injective ((Θ _).injective h2)))
  · have h1 := (hS (τ.symm i)).lt_delay.1
    have h2 := (hS i).lt_delay.2
    have h3 := N.lt_delay (.inl i)
    have h4 := N.lt_delay (.inr i)
    rw [Equiv.apply_symm_apply] at h1
    simp only [edgePlaces, axisPlace, if_true, Bool.false_eq_true, if_false, Pi.zero_apply,
      mul_zero, zero_sub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [lt_div_iff₀' hc₁]
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hc₁.le
    · linarith [div_nonpos_of_nonpos_of_nonneg (by nlinarith : -N.delay (.inl i) ≤ 0) hc₁.le]
    · linarith [(lt_div_iff₀' hc₁).2 h2]
  · have h1 (i : Fin g) : ∃ C, ∀ z : ℂ, z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ)
        (1 - y₁ (.inl i) + 8 * μ) → |m i z| ≤ C ∧ |c' i z| ≤ C := by
      obtain ⟨_, _, _, -, -, -, hw, -⟩ := (hS i).isWallOperator.exists_factors
      have h1 : Continuous fun t : ℝ => ((m i t, c' i t) : ℝ × ℝ) :=
        ((contDiffOn_univ.1 hw.contDiffOn_mass).continuous.comp continuous_ofReal).prodMk
          ((contDiffOn_univ.1 hw.contDiffOn_shear).continuous.comp continuous_ofReal)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := y₁ (.inr (τ i)) - 8 * μ)
        (b := 1 - y₁ (.inl i) + 8 * μ)).exists_bound_of_continuousOn h1.continuousOn
      refine ⟨C, fun z hz => ?_⟩
      obtain ⟨-, -, h2, h3, -⟩ := (hS i).add_eq z.re z.im
      rw [re_add_im] at h2 h3
      rw [h2, h3]
      exact norm_prod_le_iff.1 (hC _ (Ioo_subset_Icc_self hz))
    choose C hC using h1
    obtain ⟨C', hC'⟩ := Finite.exists_le C
    refine ⟨max C' (K' / (4 * μ)), fun i z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hC i z (hU hz)
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := hbound i z
    · rw [h4, abs_zero]
      exact ⟨h3.trans (le_max_right _ _), (abs_nonneg _).trans (h3.trans (le_max_right _ _))⟩
    · rw [h3, h4]
      exact ⟨h1.trans ((hC' i).trans (le_max_left _ _)), h2.trans ((hC' i).trans (le_max_left _ _))⟩
  · simp only [edgePlaces, axisPlace, Bool.false_eq_true, if_false, Pi.zero_apply, mul_zero,
      zero_sub] at hz
    have h1 := (le_div_iff₀' hc₁).1 hz.2
    have h2 : z.re ≤ 0 := hz.2.trans (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [N.lt_delay (.inr (τ i))]) hc₁.le)
    obtain ⟨h3, h4⟩ := hedge (i := i) (k' := .inr (τ i)) (.inr rfl) (z := z)
      ⟨by linarith [hz.1], by linarith [(hS i).right.le, (hS i).right.nonpos]⟩ (by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hμ.le
        norm_num [edgeCoord, zeroSign]
        linarith)
    refine ⟨h3, fun b => ?_⟩
    simpa [zeroSign, sub_eq_add_neg] using h4 b
  · simp only [edgePlaces, axisPlace, if_true, Pi.zero_apply, mul_zero, zero_sub] at hz
    have h0 : 1 - z.re ≤ -N.delay (.inl i) / (1 - 2 * ε) := by linarith [hz.1]
    have h1 := (le_div_iff₀' hc₁).1 h0
    have h2 : 1 - z.re ≤ 0 := h0.trans (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [N.lt_delay (.inl i)]) hc₁.le)
    obtain ⟨h3, h4⟩ := hedge (i := i) (k' := .inl i) (.inl rfl) (z := z)
      ⟨by linarith [(hS i).left.le, (hS i).left.nonpos], by linarith [hz.2]⟩ (by
        refine div_nonpos_of_nonpos_of_nonneg ?_ hμ.le
        norm_num [edgeCoord, zeroSign]
        linarith)
    refine ⟨h3, fun b => ?_⟩
    simpa [zeroSign, mul_div_right_comm, mul_assoc] using h4 b

end AlignedField

end SeibergWitten.HeegaardPlug
