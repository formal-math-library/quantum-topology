/-
The currents of lines that follow a disc, near the edges of the pages.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InnerPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOfCurrent

/-!
# The currents of lines that follow a disc

We consider solutions for larger and larger multiples of the field of a plug which follow a
holomorphic disc in the mean. For a subsequence their zeros tend to pages near the disc. So near the
edges of the pages the limit currents of these solutions are sums of surfaces over thin collars.

## Main result

* `SeibergWitten.HeegaardPlug.eventually_exists_isPageCurrent`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer
open Metric Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The slices of a disc at the times of a subsequence have a limit. -/
private theorem exists_tendsto_stripForm {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (s : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ R : ℝ, ∀ᶠ n in atTop, R < s (φ n)) ∨ Tendsto (fun n => s (φ n)) atTop atBot) ∧
      ∃ q : ℂ → X, ∀ ζ : ℂ, ζ.re ∈ Icc 0 1 →
        Tendsto (fun n => stripForm u (ζ.re, ζ.im + s (φ n))) atTop (𝓝 (q ζ)) := by
  obtain ⟨a, -, φ, hφ, h⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (s n : EReal)
  have h1 {f : ℝ → C(unitInterval, X)} (hf : ∀ t, Tendsto (fun n => StripPath.stripArc u
      (t + s (φ n))) atTop (𝓝 (f t))) : ∃ q : ℂ → X, ∀ ζ : ℂ, ζ.re ∈ Icc 0 1 →
        Tendsto (fun n => stripForm u (ζ.re, ζ.im + s (φ n))) atTop (𝓝 (q ζ)) := by
    refine ⟨fun ζ => f ζ.im (projIcc 0 1 zero_le_one ζ.re), fun ζ hζ => ?_⟩
    refine ((continuous_eval_const (projIcc 0 1 zero_le_one ζ.re)).tendsto _ |>.comp
      (hf ζ.im)).congr fun n => ?_
    rw [Function.comp_apply, StripPath.stripArc_eq_stripForm, projIcc_of_mem _ hζ]
  refine ⟨φ, hφ, ?_⟩
  induction a with
  | bot =>
    have h2 := EReal.tendsto_coe_nhds_bot_iff.1 h
    exact ⟨.inr h2, h1 fun t => (StripPath.tendsto_stripArc_atBot u).comp
      (tendsto_atBot_add_const_left _ t h2)⟩
  | coe a =>
    have h2 := EReal.tendsto_coe.1 h
    exact ⟨.inl ⟨a - 1, h2.eventually_const_lt (by linarith)⟩, h1 fun t =>
      ((StripPath.stripArc u).continuous.tendsto _).comp (h2.const_add t)⟩
  | top =>
    have h2 := EReal.tendsto_coe_nhds_top_iff.1 h
    exact ⟨.inl ⟨0, h2.eventually_gt_atTop 0⟩, h1 fun t => (StripPath.tendsto_stripArc_atTop u).comp
      (tendsto_atTop_add_const_left _ t h2)⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The currents of lines that follow a disc** are sums of surfaces over thin collars, near the
edges of the pages. The times of the lines may be moved, and a subsequence has to be chosen. -/
theorem eventually_exists_isPageCurrent (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {x y : J × ℕ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x.1) (q y.1) u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2))
    (C₀ : PageFunction c → ℝ) :
    ∀ᶠ δ₁ in 𝓝[>] 0, ∃ ε₁ > 0, ∃ ℓ₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ᶠ n in atTop, ∀ E Q,
      (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V u x y Q → ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (U : Filter ℕ) [U.NeBot], U ≤ map (φ ∘ ψ) atTop →
        ∀ {l μ B : ℝ} {H : Handle w l} (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B)
          {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
          {Λ : PathForm M →ₗ[ℝ] ℝ} {G : ℝ → M → Fin 3 → ℝ},
          (∀ᶠ i in U, ∀ p : ℝ × M, p.2 ∉ A n → τ i p = (Q.shift s).form i p) →
          (∀ t, ∀ x ∉ A n, G t x ⬝ᵥ G t x = 1) → TendsToCurrent N.frame G U τ Λ →
          ∀ ℓ ∈ Ioc 0 ℓ₁, ∃ O Y, N.IsPageCurrent δ₁ ℓ O Y Λ := by
  classical
  have : Nonempty S := ⟨c.symm 0⟩
  have hP (j : Fin g ⊕ Fin g) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧
      IsSqueeze w δ₀ (P j) (ν j) := ⟨hA.isCollar j, hA.isSqueeze j⟩
  obtain ⟨O₁, hO₁, r, hr, hnear⟩ := exists_forall_exists_near (M := M) (o := o) (ι := ι) (L := L) hD
    (O := univ) univ_mem
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_staysNear hD hF hA.toIsShrinking hd hd1 hqT hu hu' hn C₀
    (δ := ε) (hA.eventually_isProductAt.mono fun n h => ⟨hA.pos_left n, fun q hq hq2 =>
      (h q hq hq2).1⟩)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_isNearLabel hD hF hA.toIsShrinking hd hd1 hqT hu hu' hn C₀
  filter_upwards [eventually_exists_edge_coordinates hD.isCurveFamily_lower hD.isCurveFamily_upper
      hw hA.pos hP, eventually_disjoint_collar hD.isCurveFamily_lower hD.isCurveFamily_upper hw hA.pos
        hA.isCollar, Ioo_mem_nhdsGT hA.pos] with δ₁ hY hdis hδ₁
  let W (j : Fin g ⊕ Fin g) : Set S := P j '' {z | |z.im| < δ₁}
  have hPδ (j) := (hP j).1.mono hδ₁.2.le
  obtain ⟨s₁, hs₁, h1⟩ := h1 r hr O₁ (fun w => mem_nhdsSet_iff_forall.1 hO₁ _ rfl) W fun j =>
    ⟨(hPδ j).isOpen_image, fun p hp => by
      obtain ⟨z, hz, rfl⟩ := (hP j).1.subset hp
      exact ⟨z, by rw [mem_ofPred_eq, show z.im = 0 from hz, abs_zero]; exact hδ₁.1, rfl⟩⟩
  obtain ⟨s₀, hs₀, hs₀1, hs₀2⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < s₁ ∧ s₀ ≤ 1 / 2 :=
    ⟨min (s₁ / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (half_lt_self hs₁),
      min_le_right _ _⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, s₀ / 2, half_pos hs₀, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  obtain ⟨V₁, hV₁, h1⟩ := h1 s₀ ⟨hs₀, hs₀1⟩ ∅ isCompact_empty (empty_subset _) (empty_disjoint _) ε₀
    (hε₀.trans_le (min_le_left _ _)) hfine c₀ D₀ hc
  obtain ⟨V₂, hV₂, R, h2⟩ := h2 ε₀ (hε₀.trans_le (min_le_right _ _)) hfine c₀ D₀ hc
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, ?_⟩
  filter_upwards [h1, h2,
    hA.tendsto.eventually_lt_const (show 0 < min (s₀ / 2) (1 / 8) by positivity),
    hA.eventually_isProductAt, hA.eventually_disjoint_inner hF hD hshort
      (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1)]
    with n h1 h2 hεn hprod hdj E Q hQ s φ hφ
  obtain ⟨hεs₀, hε8⟩ := lt_min_iff.1 hεn
  rw [← hF.page_eq n, ← hF.height_eq n] at hprod
  have hFA : (F n).handles ⊆ A n := (hA.handles_subset n).trans interior_subset
  have hfine' := (hF.isFine_iff n).2 hfine
  have hlab : ∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel Q (F n) ε₀ (q x.1) x.2 i t) ∧
      (R < t → IsNearLabel Q (F n) ε₀ (q y.1) y.2 i t) := by
    simpa only [hF.isNearLabel_iff n] using h2 E Q (hQ.mono inter_subset_right)
  -- a subsequence with limits
  obtain ⟨N₀, hN₀⟩ := hQ.exists_forall_isFieldSequence (hA.isClosed n) hFA hdj
    (fun q hq hq2 => (hprod q hq hq2).2) hD (by linarith) hfine' (hqT _) (hqT _) hlab
  obtain ⟨χ, hχ, hs, f, hf⟩ := exists_tendsto_stripForm u fun i => s (φ i)
  have hχ' : StrictMono fun i => χ (i + N₀) := hχ.comp (strictMono_id.add_const N₀)
  have hN {σ : ℕ → ℕ} (hσ : StrictMono σ) (i : ℕ) : N₀ ≤ φ (χ (σ i + N₀)) :=
    (Nat.le_add_left _ _).trans (hχ.le_apply.trans hφ.le_apply)
  obtain ⟨ψ, hψ, K, B', E', hL⟩ := (hN₀ _ (hφ.comp hχ') (fun i => s (φ (χ (i + N₀))))
    (hN strictMono_id)).exists_hasFieldLimit (hA.pos_left n)
  have hσ : StrictMono fun i => χ (ψ i + N₀) := hχ'.comp hψ
  have hL' : HasFieldLimit ((Q.comp (hφ.comp hσ)).shift fun i => s (φ (χ (ψ i + N₀)))) (F n) (ε n)
    K B' E' := hL
  have hseq := hN₀ _ (hφ.comp hσ) (fun i => s (φ (χ (ψ i + N₀)))) (hN hψ)
  refine ⟨_, hσ, fun U _ hU l μ B H N τ Λ G hτ hG hΛ ℓ hℓ => ?_⟩
  -- the pages
  obtain ⟨U', hU'⟩ : ∃ U' : ℂ → SymmetricProductSpace S g, ∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
      (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U' ζ ∧
        ∀ p ≠ c.symm 0, K ζ p = (points (U' ζ)).count p) ∧
      (ζ.re ∈ Icc s₀ (1 - s₀) → (U' ζ, f ζ) ∈ univ) ∧
      (ζ.re < s₀ → U' ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inr j)) ∧
      (1 - s₀ < ζ.re → U' ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inl j)) := by
    have hWc (j) : Disjoint (W j) (c.symm '' closedBall 0 1) := disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩
      exact hA.notMem j z (lt_trans hz hδ₁.2)
    have hψ' : Tendsto (fun i => ψ i + N₀) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_right _ _) hψ.tendsto_atTop
    have h3 (p : J × ℕ) (R' : ℝ) (hp : (F n).action (q p.1) + p.2 ≤ c₀) (h : ∀ t, ∀ᶠ i in atTop,
        ∀ t' ∈ Ioo R' t, IsNearLabel Q (F n) ε₀ (q p.1) p.2 (φ (χ (ψ i + N₀)))
          (t' + s (φ (χ (ψ i + N₀))))) := hnear (thin n) (F n) Q u (ε n) s₀ W ∅
      (h1 E Q (hQ.mono inter_subset_left)) ⟨hA.pos_left n, hε8⟩ hWc _ (hφ.comp hσ) _ _ _ K B' E'
        hseq hL' ε₀ (q p.1) p.2 R' hfine' (hqT _) (hc _ _ (hF.action_eq n ▸ hp)) (fun t =>
          (h t).mono fun i hi t' ht' => isNearLabel_shift_iff.2
            (isNearLabel_comp_iff.2 (hi t' ht'))) f fun ζ hζ =>
              (hf ζ ⟨(hA.pos_left n).le.trans hζ.1.le,
                hζ.2.le.trans (sub_le_self _ (hA.pos_left n).le)⟩).comp hψ'
    have h4 := (hφ.comp hσ).tendsto_atTop.eventually hlab
    rcases hs with ⟨a, hs⟩ | hs
    · refine h3 y (R - a) hQ.action_le.2 fun t => ?_
      filter_upwards [h4, hψ'.eventually hs] with i h4 h5 t' ht'
      exact (h4 _).2 (by linarith [ht'.1])
    · refine h3 x 0 hQ.action_le.1 fun t => ?_
      filter_upwards [h4, hψ'.eventually (hs.eventually_lt_atBot (-R - t))] with i h4 h5 t' ht'
      exact (h4 _).1 (by linarith [ht'.2])
  obtain ⟨Y, hY1, hY2⟩ := hY (ε n) s₀ ℓ U' hℓ.1 (by linarith [hℓ.2]) hs₀2 fun ζ hζ =>
    ⟨(hU' ζ hζ).1.1, (hU' ζ hζ).2.2.1, (hU' ζ hζ).2.2.2⟩
  -- the current
  have hl : comap (φ ∘ fun i => χ (ψ i + N₀)) U ≤ atTop :=
    (comap_mono hU).trans (comap_map (hφ.comp hσ).injective).le
  have : (comap (φ ∘ fun i => χ (ψ i + N₀)) U).NeBot :=
    NeBot.comap_of_range_mem ‹_› (hU range_mem_map)
  exact ⟨_, Y, hL'.isPageCurrent (N := N) (W := ∅) (hA.pos_left n) hℓ.1 (by linarith [hℓ.2]) hPδ
    hdis (fun j z hz => hA.notMem j z (hz.trans hδ₁.2)) hseq (hA.isClosed n) hFA
    hdj.subset_compl_right (fun ζ hζ => (hU' ζ hζ).1) hY1 hY2 (tendsto_comap.eventually hτ) hl hG
    (fun θ hθ hc => (hΛ θ hθ hc).comp tendsto_comap) isOpen_empty (by simp)⟩

end SeibergWitten.HeegaardPlug
