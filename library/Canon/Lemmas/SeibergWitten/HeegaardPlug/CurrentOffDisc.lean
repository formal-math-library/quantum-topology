/-
Limit currents vanish off the surface of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentOfDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyGap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugCover
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide

/-!
# Currents off the surface of a disc

Let the zeros of solutions tend to holomorphic pages near a regular disc, and let the clocks of the
disc show the same time on these pages as on the disc. Then the limit current vanishes off the
surface of the disc and the zeros outside the plug and near the short orbit. For a field that does
not move the disc is constant and there are no clocks.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_compl`: discs.
* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_compl_still`: fields that do not move.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The pages do not meet the gap. -/
theorem PlugField.page_notMem_gap {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (hT : 6 < T) {q : S × ℝ} (hq : q ∈ F.page.source) (hq2 : q.2 ∈ Ioo 1 2) {s : ℝ} (hs : 0 ≤ s) :
    F.page q ∉ F.gap s := by
  rintro ⟨h, t, ht, h1⟩
  have h2 := eq_of_exp_eq (by linarith) (abs_lt.2 ?_) ((F.winding_page _ hq).symm.trans h1)
  · rcases ht with ht | ht <;> linarith [hq2.1, hq2.2, ht.1, ht.2]
  · rcases ht with ht | ht <;> constructor <;> linarith [hq2.1, hq2.2, ht.1, ht.2]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

open Classical in
/-- **The zeros lie on the surface of the disc** `u` and in the set `Z₀`, if the pages are near the
disc, the clocks show the same time, and `Z₀` contains all other zeros outside the plug and near the
short orbit. -/
theorem exists_forall_vanishesOn_compl (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (ht : (F 0).HasTime) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) x y u m)
    {Q : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hQ : D.AreClocks Q) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)
    {x₀ y₀ : SymmetricProductSpace S g}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu₀ : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x₀ y₀ u₀) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∃ ε' > 0, ∃ s₁ > 0, ∃ Z, IsCompact Z ∧ Z ⊆ (F 0).page.target ∧
      Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u₀ (s, t)),
        p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) ∧ ∀ s₀ ∈ Ioo 0 s₁,
      HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ _ μ _} η N =>
        let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
        ∀ (K : ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (G : ℝ → ExactField o) (G₁ G₂ : ExactField o),
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let ξ j := (N.guide j (f j)).curve
        N.IsGuided K κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
        IsMovingField G (A n) G₁ G₂ →
        ∀ (R : PathSequence o) (A' : Set M) (D' : ℝ) (k : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞)
          (U : ℂ → SymmetricProductSpace S g), A n ⊆ A' → IsFieldSequence (F n) A' (ε n) D' R →
        HasFieldLimit R (F n) (ε n) k B' E' →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
          (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
            ∀ p ≠ c.symm 0, k ζ p = (points (U ζ)).count p) ∧
          (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, q ζ) ∈ O) ∧
          (ζ.re < s₀ → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < ε'}) ∧
          (1 - s₀ < ζ.re → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < ε'})) →
        (∀ i, ∫ ζ : ℂ, (Q i).re ζ.re * (Q i).im ζ.im * ((points (U
            ((1 - 2 * ε n + 2 * μ : ℝ) * ζ + (ε n - μ : ℝ)))).map (Q i).weight).sum =
          ∫ ζ : ℂ, (Q i).re ζ.re * (Q i).im ζ.im * ((points (q ζ)).map (Q i).weight).sum) →
        ∀ (l : Filter ℕ) (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
          (Λ : PathForm M →ₗ[ℝ] ℝ), l.NeBot → l ≤ atTop →
        (∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A n → τ i p = R.form i p) →
        let v s := (G s).field
        TendsToCurrent N.frame v l τ Λ → IsPositiveCurrent N.frame v Λ →
        (∀ x ∈ Z, ∀ t, ∀ᶠ q in atTop ×ˢ 𝓝 (t, x), q.2 ∉ R.smallSet q.1) →
        ∀ Z₀ : Set (ℝ × M), (∀ p ∈ Z₀, p.2 ∉ (F n).gap 0) →
        (∀ p : ℝ × M, p.2 ∈ (F n).short.image ((F n).short.radius / 2) ∪
            (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
          (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 →
            (F n).pageMap (ζ, q) ≠ p) → p ∉ Z₀ → ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1) →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → U ζ = narrowDisc (ε n) μ q ζ) ∧
          VanishesOn v Λ (N.surface q ξ ∪ Z₀)ᶜ := by
  filter_upwards [exists_forall_vanishesOn_disc hD hF ht hw hA D hQ hκ hℓ C hu₀,
    Ioo_mem_nhdsGT one_pos] with r hr ⟨hr0, hr1⟩
  filter_upwards [hr] with δ₁ ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, s₂, hs₂, h⟩
  have hrad := (F 0).short.radius_pos
  obtain ⟨Z', hZ', hZF', hZu', s₃, hs₃, hc⟩ := exists_isCompact_cover (F 0) hD ht (half_pos hr0)
    ⟨half_pos hrad, half_le_self hrad.le⟩ hu₀
  refine ⟨O, hO, ε', hε', s₁, hs₁, Z ∪ Z', hZ.union hZ', union_subset hZF hZF',
    hZu.union_left hZu', fun s₀ hs₀ => ?_⟩
  obtain ⟨s, hs, hs2, hs3⟩ : ∃ s ∈ Ioo (0 : ℝ) (1 / 4), s ≤ s₂ ∧ s ≤ s₃ :=
    ⟨min (1 / 8) (min s₂ s₃), ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- large numbers
  have hAZ : ∀ᶠ n in atTop, ∀ x ∈ Z', x ∉ A n := by
    have h1 : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ Z', p.2 ∉ A p.1 :=
      hZ'.mem_prod_nhdsSet_of_forall fun x hx => hA.eventually_notMem x (.inl (.inl (hZF' hx)))
    exact h1.curry.mono fun n hn x hx => hn.self_of_nhdsSet x hx
  have hn : HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ H μ B} _ _ =>
      ε n < s ∧ Disjoint (A n) ((F n).gap s) ∧ (∀ x ∈ Z', x ∉ A n) ∧ 0 < μ ∧ H.radius 0 < B := by
    refine ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    filter_upwards [hA.tendsto.eventually_lt_const hs.1, hA.eventually_time s hs.1, hAZ]
      with n h1 h2 h3
    refine .of_forall fun _ H _ _ => ?_
    filter_upwards [eventually_gt_atTop (H.radius 0)] with B hB ℓ _ κ _ k _
    refine .of_forall fun η => .of_forall fun C => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N _
    exact ⟨h1, disjoint_left.2 fun x hx => (F n).notMem_gap hD.lt (fun x hx => by
      rw [hF.winding_eq]
      exact h2 x hx) hx, h3, hμ, hB⟩
  refine ((h s₀ hs₀).and hn).mono fun {n _ H μ B} η N _ ⟨h, hεs, hAs, hAZ, hμ, hB⟩ => ?_
  intro q K f G G₁ G₂ hf ξ hG hGm R A' D' k B' E' U hAA hR hL hU hQU l τ Λ hl' hl hτ v hΛ hΛp hZR
    Z₀ hZ₀ h0
  have hFA := (hA.handles_subset n).trans interior_subset
  have hε := hA.pos_left n
  have hpage {ζ : ℂ} (hζ : ζ.re ∈ Ioo (ε n) (1 - ε n)) {q : S} (hq : q ≠ c.symm 0) :
      (q, 2 - ζ.re) ∈ (F n).page.source ∧ 2 - ζ.re ∈ Ioo 1 2 := by
    have h1 : 2 - ζ.re ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    exact ⟨(F n).mem_page_source_of_mem_Ioo (q := (q, 2 - ζ.re)) hq h1, h1⟩
  -- there are no zeros in the gap
  have hgap : VanishesOn v Λ (univ ×ˢ (F n).gap s) := by
    refine hR.vanishesOn_gap hD (hA.isClosed n) hFA N.isFrame (fun x hx => ⟨N.frame_eq x hx,
      fun t => ((hG.eventually_field_eq_of_notMem hμ hx).self_of_nhds t).trans
        (N.field_eq_of_notMem (hA.isClosed n) hB hx).1⟩) hτ hl hΛ hΛp hs
      (half_pos (F n).short.radius_pos) hAs fun p hp hp' => h0 p hp' (fun ζ hζ q _ hq hqp => ?_)
        fun hp0 => ?_
    · obtain ⟨h1, h2⟩ := hpage hζ hq
      have h3 : (F n).page (q, 2 - ζ.re) = p.2 := congrArg Prod.snd hqp
      exact (F n).page_notMem_gap hD.lt h1 h2 hs.1.le (h3 ▸ hp)
    · obtain ⟨h, t, ht, h1⟩ := hp
      exact hZ₀ p hp0 ⟨h, t, ht.imp (fun h => ⟨h.1, by linarith [h.2, hs.1]⟩)
        fun h => ⟨by linarith [h.1, hs.1], h.2⟩, h1⟩
  obtain ⟨hUq, hΛ'⟩ := h K f G G₁ G₂ hf hG hGm R A' D' k B' E' U hAA hR hL hU hQU l τ Λ hl' hl hτ
    hΛ hΛp (fun x hx => hZR x (.inl hx)) (hgap.mono (prod_mono_right fun x ⟨h, t, ht, hx⟩ =>
      ⟨h, t, ht.imp (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩, hx⟩))
  refine ⟨hUq, vanishesOn_of_forall fun p hp => ?_⟩
  have h1 (hpA : p.2 ∉ A n) (hp : ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1) :
      ∃ V ∈ 𝓝 p, VanishesOn v Λ ((N.surface q ξ ∪ Z₀)ᶜ ∩ V) := by
    obtain ⟨I, hI, V, hV, h1⟩ := eventually_prod_iff.1 hp
    refine ⟨_, inter_mem (eventually_eventually_nhds.2 hV) (((hA.isClosed n).isOpen_compl.preimage
      continuous_snd).mem_nhds hpA), hR.vanishesOn (hA.isClosed n) hFA hτ hl hΛ fun p' hp' =>
        ⟨hp'.2.2, eventually_prod_iff.2 ⟨I, hI, V, hp'.2.1, h1⟩⟩⟩
  have h2 {V : Set M} (hV : IsOpen V) (hp : p.2 ∈ V) (h : V ⊆ (F n).page '' ((F n).page.source ∩
      univ ×ˢ Ioo (1 + ε n) (2 - ε n)) ∪ interior Z ∪ (F n).gap s₂ ∪
        N.back (r / 2) 0 (Sum.elim (F 0).lower (F 0).upper)) :
      ∃ V ∈ 𝓝 p, VanishesOn v Λ ((N.surface q ξ ∪ Z₀)ᶜ ∩ V) :=
    ⟨_, (isOpen_univ.prod hV).mem_nhds ⟨trivial, hp⟩, hΛ'.mono fun p' hp' =>
      ⟨⟨trivial, h hp'.2.2⟩, fun h => hp'.1 (.inl h)⟩⟩
  have h3 (hp' : p.2 ∈ (F n).short.image ((F n).short.radius / 2) ∪
      (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) :
      ∃ V ∈ 𝓝 p, VanishesOn v Λ ((N.surface q ξ ∪ Z₀)ᶜ ∩ V) := by
    refine h1 (fun hpA => hR.disjoint.notMem_of_mem_left (hAA hpA) ?_) (h0 p hp'
      (fun ζ hζ q hq hqc hqp => hp (.inl (.inl (.inl ⟨ζ, Ioo_subset_Icc_self hζ, q, hUq ζ hζ ▸ hq,
        hqc, hqp⟩)))) fun h => hp (.inr h))
    rcases hp' with ⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩
    · exact .inr ⟨y, hy.trans (half_lt_self (F n).short.radius_pos), hyp⟩
    · refine .inl (hyp ▸ (F n).back.map_source ?_)
      have hy2 : 5 / 2 < y.2 := hy.1
      rw [(F n).back_source]
      exact ⟨⟨by linarith, hy.2⟩, fun h => absurd hy2 h.not_gt⟩
  rcases hc s ⟨hs.1, hs3⟩ p.2 with ((((h | h) | h) | h) | h) | ⟨j, p', hp', h⟩
  · obtain ⟨y, hy, hyp⟩ := h
    exact h3 (.inl ⟨y, by rwa [(hF.short_eq n).1], by rwa [(hF.short_eq n).2]⟩)
  · rw [← hF.back_eq n] at h
    exact h3 (.inr h)
  · exact ⟨_, (isOpen_univ.prod ((F n).isOpen_gap (by linarith [hD.lt]) s)).mem_nhds
      ⟨trivial, by simpa only [PlugField.gap, hF.winding_eq n] using h⟩,
        hgap.mono inter_subset_right⟩
  · refine h2 ((F n).page.isOpen_image_source_inter (isOpen_univ.prod isOpen_Ioo)) ?_
      ((subset_union_left.trans subset_union_left).trans subset_union_left)
    obtain ⟨q, ⟨hq, hq2⟩, hqp⟩ := h
    rw [hF.page_eq n]
    exact ⟨q, ⟨hq, trivial, by linarith [hq2.1], by linarith [hq2.2]⟩, hqp⟩
  · exact h1 (hAZ _ (interior_subset h)) (hZR _ (.inr (interior_subset h)) p.1)
  · have h4 : {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < (r / 2) ^ 2} ⊆
        (Sum.elim (F 0).lower (F 0).upper j).source := fun p hp => by
      rw [((F 0).isFlatZero j).source_eq]
      exact lt_trans hp (pow_lt_one₀ (half_pos hr0).le (by linarith) two_ne_zero)
    refine h2 ((Sum.elim (F 0).lower (F 0).upper j).isOpen_image_of_subset_source
      (isOpen_lt (by fun_prop) continuous_const) h4) ⟨p', hp', h⟩ ?_
    rintro _ ⟨p', hp', rfl⟩
    by_cases h5 : ∃ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) ∧
      (F n).page q = Sum.elim (F 0).lower (F 0).upper j p'
    · obtain ⟨q, hq, hq2, h5⟩ := h5
      exact .inl (.inl (.inl ⟨q, ⟨hq, trivial, hq2⟩, h5⟩))
    · exact .inr ⟨⟨j, p', hp'.le, rfl⟩, fun q hq hq2 h6 => h5 ⟨q, hq, by simpa using hq2, h6⟩⟩

open Classical in
/-- **The zeros of solutions for a static field** near the generator `x` lie on its lines and in the
set `Z₀`, if `Z₀` contains all other zeros outside the plug and near the short orbit. -/
theorem exists_forall_vanishesOn_compl_still (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (ht : (F 0).HasTime) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x : SymmetricProductSpace S g}
    (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0) (C : ℝ)
    {x₀ y₀ : SymmetricProductSpace S g}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu₀ : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x₀ y₀ u₀) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∃ ε' > 0, ∃ s₁ > 0, ∃ Z, IsCompact Z ∧ Z ⊆ (F 0).page.target ∧
      Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u₀ (s, t)),
        p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) ∧ ∀ s₀ ∈ Ioo 0 s₁,
      HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ _ _ _} η N =>
        ∀ (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o), (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) →
        N.IsStill η x' G →
        ∀ (R : PathSequence o) (A' : Set M) (D' : ℝ) (k : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞)
          (U : ℂ → SymmetricProductSpace S g), A n ⊆ A' → IsFieldSequence (F n) A' (ε n) D' R →
        HasFieldLimit R (F n) (ε n) k B' E' →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
          (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
            ∀ p ≠ c.symm 0, k ζ p = (points (U ζ)).count p) ∧
          (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, x) ∈ O) ∧
          (ζ.re < s₀ → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < ε'}) ∧
          (1 - s₀ < ζ.re → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < ε'})) →
        ∀ (l : Filter ℕ) (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
          (Λ : PathForm M →ₗ[ℝ] ℝ), l.NeBot → l ≤ atTop →
        (∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A n → τ i p = R.form i p) →
        let v (_ : ℝ) := G.field
        TendsToCurrent N.frame v l τ Λ → IsPositiveCurrent N.frame v Λ →
        (∀ x ∈ Z, ∀ t, ∀ᶠ q in atTop ×ˢ 𝓝 (t, x), q.2 ∉ R.smallSet q.1) →
        ∀ Z₀ : Set (ℝ × M), (∀ p ∈ Z₀, p.2 ∉ (F n).gap 0) →
        (∀ p : ℝ × M, p.2 ∈ (F n).short.image ((F n).short.radius / 2) ∪
            (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
          (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 →
            (F n).pageMap (ζ, q) ≠ p) → p ∉ Z₀ → ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1) →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → U ζ = x) ∧
          VanishesOn v Λ (N.surface (fun _ => x) (fun j => (N.guide j fun _ => (x' j : ℂ)).curve) ∪
            Z₀)ᶜ := by
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  have hQ : D.AreClocks (K := c.symm '' closedBall 0 1) Fin.elim0 := fun η hη _ => by
    have := D.finiteDimensional
    have h1 := Submodule.finrank_eq_zero.1 D.finrank_eq
    exact (Submodule.mem_bot ℝ).1 (h1 ▸ LinearMap.mem_ker.2 hη)
  filter_upwards [exists_forall_vanishesOn_compl hD hF ht hw hA D hQ one_pos one_pos (fun _ => |C|)
    hu₀, hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => |C|) fun _ => abs_nonneg C]
    with r h1 h2
  filter_upwards [h1, h2] with δ₁ ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, h1⟩ h2
  refine ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, fun s₀ hs₀ => ?_⟩
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x) q = x := by
    unfold stripForm diskExtension
    split <;> rfl
  refine ((h1 s₀ hs₀).and h2).mono fun η N _ ⟨h3, K, h4⟩ => ?_
  simp only [hc] at h3
  intro x' G hx' hG
  obtain ⟨h5, h6, h7⟩ := h4 x x' G hx (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hG
  intro R A' D' k B' E' U hAA hR hL hU
  exact h3 K _ (fun _ => G) G G h5 h7 h6 R A' D' k B' E' U hAA hR hL hU fun i => i.elim0

end SeibergWitten.HeegaardPlug
