/-
Where two copies of a manifold exchange their fields, a slide changes nothing.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSleeve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface

/-!
# Slides and the exchange of two copies

Two copies of a manifold exchange their fields in the cores of the handles. A line slides in the
neck of a handle, so the frame and the fields of a slide are those of the aligned field there.

## Main results

* `SeibergWitten.HeegaardPlug.IsSpeedFamily.exists_le_dotProduct`: the fields of slow slides are
  never opposite to the aligned field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_isPlugSurface`: **the surfaces of slow
  slides** are fit for an exchange of two copies.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g}

/-- The sleeve of a handle does not meet the cores. -/
theorem handle_notMem_sleeve (hB : H.radius 0 < B) (i : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) : N.handle i p ∉ N.sleeve j := by
  have hs (i : Fin g ⊕ Fin g) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  obtain rfl | hij := eq_or_ne i j
  · refine disjoint_left.1 (Disjoint.closure_right ?_
      ((N.handle i).isOpen_image_of_subset_source isOpen_ball (hs i ▸ ball_subset_ball hB.le)))
        ⟨p, hp, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have h1 := (N.handle i).injOn (hs i ▸ hq.1) (hs i ▸ ball_subset_ball hB.le hp) hqp
    exact hq.2 (h1 ▸ hp)
  · refine disjoint_left.1 (Disjoint.closure_right ?_ (N.handle i).open_target)
      ((N.handle i).map_source (hs i ▸ ball_subset_ball hB.le hp))
    refine (N.disjoint hij).mono subset_union_left (subset_union_of_subset_left ?_ _)
    rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source (hs j ▸ hp.1)

/-- The core of a handle does not meet the sleeves. -/
theorem notMem_sleeve_of_mem_core (hB : H.radius 0 < B) {r : ℝ} (hr : r ≤ H.radius 0)
    {i : Fin g ⊕ Fin g} {y : M} (hy : y ∈ (N.core r i).target) : y ∉ N.sleeve j := by
  have h1 := (N.core r i).map_target hy
  rw [N.source_core (hr.trans hB.le)] at h1
  rw [← (N.core r i).right_inv hy]
  exact handle_notMem_sleeve hB i (ball_subset_ball hr h1)

/-- Where something is exchanged, there are no sleeves. -/
theorem notMem_sleeve_of_cos_ne_zero [T2Space M] (hB : H.radius 0 < B) {s : FineScale w d}
    (hs : s.right + s.room ≤ H.radius 0) {y : M} (hy : Real.cos (N.exchangeAngle s y) ≠ 0) :
    y ∉ N.sleeve j := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (N.tsupport_cos_exchangeAngle_subset s (hs.trans hB.le)
    (subset_tsupport _ hy))
  exact notMem_sleeve_of_mem_core hB hs hi

variable {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- **The frame of a slide** in the cores of the handles. -/
theorem IsSlide.frame_eq_of_mem_core (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B)
    (hB0 : H.radius 0 < B) {r : ℝ} (hr : r ≤ H.radius 0) {i : Fin g ⊕ Fin g} {y : M}
    (hy : y ∈ (N.core r i).target) (k : Fin 3) : (K 0).frame k y = N.frame k y :=
  (hK.eq_of_notMem_sleeve hB (notMem_sleeve_of_mem_core hB0 hr hy)).2 k

/-- The box in which the fields of a slide change lies in the sleeve. -/
theorem IsSlide.image_subset (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B)
    {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (1 / 4)) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2))
    (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) :
    n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0)) := by
  have hE := hK.isFlat
  have h1 := hE.one_le
  have h2 := hE.lt
  have h3 := hE.le_sub
  have hnc : ContinuousOn n (lineBox E.first E.last ζ) := fun p hp =>
    (hZ.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.continuousWithinAt
  rintro _ ⟨p, hp, rfl⟩
  have h4 := N.neckPoint_mem_ball (j := j) (k := fun t => E.curve (0, t))
    (hE.contDiff_curve.continuous.comp (by fun_prop)) hζ.1 (by linarith [hζ.2]) h2.le
    (by linarith [H.strictMono_radius (by linarith : E.first < d + 1)]) (hn ▸ hnc) (hn ▸ hnN)
    (p := p) ⟨closedBall_subset_ball (by linarith [hζ.1]) hp.1,
      Icc_subset_Ioo (by linarith [hζ.1]) (by linarith [hζ.1]) hp.2⟩
  refine hn ▸ ⟨_, ⟨h4, fun h5 => ?_⟩, rfl⟩
  have h6 : 0 ≤ p.2 := by linarith [hp.2.1, hζ.2]
  have h7 := H.radius_pos h6
  have h8 := H.strictMono_radius.monotone h6
  have h9 : H.radius p.2 ^ 2 ≤ ‖neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neckPoint_sq_add_sq]
    linarith [sq_nonneg (neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2) 2)]
  exact (mem_ball_zero_iff.1 h5).not_ge (h8.trans (le_of_sq_le_sq h9 (norm_nonneg _)))

/-- **Slow slides are never opposite to the aligned field**, if the fields at rest are not. -/
theorem _root_.SeibergWitten.HeegaardPlug.IsSpeedFamily.exists_le_dotProduct [T2Space M]
    [CompactSpace M] {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {q q' ζ : ℝ}
    {Γ : ℝ → ℝ → ExactField o} (hΓ : IsSpeedFamily K Θ Z n q q' ζ Γ) (hB : 1 / 10 < B)
    (hH : H.core < B) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (K s).field y = 0 → N.field y = 0)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y,
      c ≤ 1 + N.exchangeUnit (N.inFrame (K s)).field y ⬝ᵥ N.exchangeUnit (K s).field y) :
    ∃ κ > 0, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ κ → ∀ y,
      c ≤ 1 + N.exchangeUnit (N.inFrame (K 0)).field y ⬝ᵥ N.exchangeUnit (Γ s r).field y := by
  let f (r : ℝ) (q : ℝ × M) : ℝ :=
    1 + N.exchangeUnit (N.inFrame (K 0)).field q.2 ⬝ᵥ N.exchangeUnit (Γ q.1 r).field q.2
  have h1 : Continuous (N.exchangeUnit (N.inFrame (K 0)).field) :=
    (contMDiff_exchangeUnit hB hH (N.inFrame (K 0)).contMDiff fun x =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame (K 0)) rfl).1).continuous
  have h2 : Continuous fun q : ℝ × ℝ × M => (Γ q.2.1 q.1).field q.2.2 :=
    hΓ.continuous_field.comp (g := fun q : (ℝ × ℝ) × M => (Γ q.1.1 q.1.2).field q.2)
      (f := fun q : ℝ × ℝ × M => ((q.2.1, q.1), q.2.2)) (by fun_prop)
  have h3 : Continuous N.zeroCutoff := (contMDiff_zeroCutoff hB).continuous
  have hf {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : M) :
      ContinuousAt (fun q : ℝ × ℝ × M => f q.1 q.2) (0, s, y) := by
    by_cases hy : (K s).field y = 0
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      have h4 := notMem_tsupport_zeroCutoff (by linarith) hH (h0 s hs y hy)
      have h4 := (Continuous.tendsto' (f := fun q : ℝ × ℝ × M => q.2.2) (by fun_prop) (0, s, y) y
        rfl).eventually (notMem_tsupport_iff_eventuallyEq.1 h4)
      filter_upwards [h4] with q hq
      have hq : N.zeroCutoff q.2.2 = 0 := hq
      simp [f, exchangeUnit, hq]
    · have h4 : 0 < (K s).field y ⬝ᵥ (K s).field y := Matrix.dotProduct_self_star_pos_iff.2 hy
      have h5 : √((Γ s 0).field y ⬝ᵥ (Γ s 0).field y) ≠ 0 := by
        rw [hΓ.eq_static]
        exact (Real.sqrt_pos.2 h4).ne'
      have h6 : ContinuousAt (fun q : ℝ × ℝ × M => N.exchangeUnit (Γ q.2.1 q.1).field q.2.2)
          (0, s, y) :=
        (ContinuousAt.div (g := fun q : ℝ × ℝ × M =>
          √((Γ q.2.1 q.1).field q.2.2 ⬝ᵥ (Γ q.2.1 q.1).field q.2.2)) (by fun_prop)
            (Real.continuous_sqrt.comp (h2.dotProduct h2)).continuousAt h5).smul h2.continuousAt
      have h7 : Continuous fun v : (Fin 3 → ℝ) × (Fin 3 → ℝ) => v.1 ⬝ᵥ v.2 :=
        continuous_fst.dotProduct continuous_snd
      exact continuousAt_const.add (h7.continuousAt.comp
        ((h1.comp (continuous_snd.comp continuous_snd)).continuousAt.prodMk h6))
  -- the fields at rest
  obtain ⟨c₀, hc₀, h4⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_forall_le' (f := f 0) (a := 0) (fun q hq =>
      (ContinuousAt.comp (f := fun q : ℝ × M => ((0 : ℝ), q)) (hf hq.1 q.2)
        (by fun_prop)).continuousWithinAt) fun q hq => by
    obtain ⟨c, hc, h4⟩ := h q.1 hq.1
    refine hc.trans_le ((h4 q.2).trans_eq ?_)
    rw [show N.inFrame (K q.1) = N.inFrame (K 0) from ExactField.eq_of_form_eq
      (by rw [← hΓ.eq_static]; exact hΓ.frame_eq q.1 0) rfl, ← hΓ.eq_static q.1]
  have h5 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M), c₀ / 2 ≤ f r q :=
    (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun q hq =>
      ((hf hq.1 q.2).eventually (lt_mem_nhds ((half_lt_self hc₀).trans_le (h4 q hq)))).mono
        fun _ h => h.le
  obtain ⟨κ, hκ, h6⟩ := Metric.eventually_nhds_iff.1 h5
  exact ⟨κ / 2, half_pos hκ, c₀ / 2, half_pos hc₀, fun s hs r hr y =>
    h6 (by rw [Real.dist_eq, sub_zero]; linarith) (s, y) ⟨hs, mem_univ y⟩⟩

end SeibergWitten.HeegaardPlug.AlignedField

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- **The surfaces of slow slides are fit for an exchange**, if the fields at rest are never
opposite to the aligned field. -/
theorem AlignedField.IsSlide.exists_isPlugSurface {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hμ : 0 < μ)
    (hB : H.radius (d + 1) + 1 ≤ B) {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ}
    {G : ExactField o} {K₁ κ₁ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K₁ κ₁ ℓ η q (fun _ => G) ξ V) {s₁ : ℝ} (hKG : N.IsStillAt j E K x x' G s₁)
    {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (1 / 4)) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2))
    (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y,
      c ≤ 1 + N.exchangeUnit (N.inFrame (K s)).field y ⬝ᵥ N.exchangeUnit (K s).field y) :
    ∃ κ > 0, ∀ c' : ℝ → ℝ, (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ) →
      ∀ {s : FineScale w d}, s.right + s.room ≤ H.radius 0 →
      ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ K₂ : ℝ}
        {R : N.SolvableSurface (K 0).isFrame u G₁ G₂ k k 0 δ₁ η₁} {x₀ : SymmetricProductSpace S g}
        {x₀' : Fin g ⊕ Fin g → ℝ}, R.IsSliding Γ Θ c' s₁ x₀ x₀' K₂ → R.HasRoom s →
        R.IsPlugSurface s := by
  have hE := hK.isFlat
  have hd : 0 < d + 1 := by linarith [hE.one_le, hE.lt, hE.le_sub]
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius hd]
  obtain ⟨κ, hκ, c₀, hc₀, h1⟩ := hΓ.exists_le_dotProduct (N := N)
    (by linarith [H.radius_pos hd.le]) ((H.le_radius 0 le_rfl).trans_lt hB0) (fun s _ y hy =>
      by_contra fun h0 => hKG.field_ne_zero hK hB (fun y hy => by_contra fun h1 => by
        simpa [hy] using hG.dotProduct_pos 0 h1) s h0 hy) h
  refine ⟨κ, hκ, fun c' hc' s hs u G₁ G₂ k δ₁ η₁ K₂ R x₀ x₀' hR hroom => ?_⟩
  exact {
    hasRoom := hroom
    frame_eq := fun i y hy k => hK.frame_eq_of_mem_core hB hB0 hs hy k
    field_eq := fun t y hy => by
      rw [hR.field_eq, hKG.field_eq hK hB (hK.image_subset hB hζ hn hnN hZ) hΓ _ _
        (AlignedField.notMem_sleeve_of_cos_ne_zero hB0 hs hy)]
      exact hG.field_eq hμ hB0 hs hy 0
    exists_le_dotProduct := ⟨c₀, hc₀, fun t y => by
      rw [hR.field_eq, show N.inFrame G₁ = N.inFrame (K 0) from
        ExactField.eq_of_form_eq R.frame_first rfl]
      exact h1 _ (hc' t).1 _ (hc' t).2 y⟩ }

end SeibergWitten.HeegaardPlug
