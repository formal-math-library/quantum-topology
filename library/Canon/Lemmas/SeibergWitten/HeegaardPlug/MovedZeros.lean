/-
The zeros of lines that stay at a moving generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ControlledCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLineForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedGenerator

/-!
# Zeros at a moving generator

An isotopy moves the still lines of a generator, and a moving field is near the static field that is
carried along. We measure the distance of these fields by a function that falls along the still
lines. Then the zeros of solutions that stay at the generator tend to the moved lines.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_hasZeroLimit_moved`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Room

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {n : ℕ} {d : ℝ}
  {H : Handle w d} {μ B : ℝ} {U : Set S} {r ε' s : ℝ}

/-- The room of a generator is not near the short orbit. -/
private theorem AlignedField.norm_winding_of_mem_room (hF : IsThinning F)
    (hA : IsAligning F w A P ν ε δ δ₀)
    (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B) (hr : r ∈ Ioo 0 1)
    (hU : Disjoint U (c.symm '' closedBall 0 1)) (hε' : ε' ≤ δ₀) {y : M}
    (hy : y ∈ N.room r ε' s U (Sum.elim (F 0).lower (F 0).upper)) : ‖(F n).winding y‖ = 1 := by
  obtain ⟨⟨j, q, hq, rfl⟩, -⟩ | ⟨q, ⟨hq, hq2, h⟩, rfl⟩ := hy
  · rw [hF.winding_eq]
    refine (F 0).norm_winding_of_mem_handles ?_
    have h1 : q ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
      rw [((F 0).isFlatZero j).source_eq]
      exact hq.trans_lt (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
    have h2 := (Sum.elim (F 0).lower (F 0).upper j).map_source h1
    rcases j with i | i
    exacts [(F 0).balls_subset i (.inl h2), (F 0).balls_subset i (.inr h2)]
  · have h1 : q.1 ∉ c.symm '' closedBall 0 1 := by
      obtain h | ⟨-, j, z, hz, h⟩ | ⟨-, j, z, hz, h⟩ := h
      · exact disjoint_left.1 hU h
      all_goals exact h ▸ hA.notMem _ z (lt_of_lt_of_le hz hε')
    have h2 := norm_exp_ofReal_mul_I (2 * Real.pi / T * q.2)
    rw [(F n).winding_page q hq, (F n).height_eq_zero _ h1, ofReal_zero, zero_add, ← h2]
    push_cast
    rw [mul_assoc]

/-- The room of a generator is in a set that contains the flat balls behind the pages, the pages of
`U`, and those near the edges. -/
private theorem AlignedField.room_subset (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B)
    {V : Set M} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (h1 : N.back r 0 φ ⊆ V)
    (hε : 0 < ε n)
    (h2 : ∀ p ∈ U, ∀ t ∈ Ioo (1 + ε n) (2 - ε n), (F n).page (p, t) ∈ V)
    (h3 : ∀ j z t, |z.im| < ε' → t ∈ Ioo (-s) 0 → N.pageLine j (z, t) ∈ V) :
    N.room r ε' s U φ ⊆ V := by
  rintro _ (hy | ⟨q, ⟨-, hq2, h⟩, rfl⟩)
  · exact h1 hy
  · obtain h | ⟨h4, j, z, hz, h⟩ | ⟨h4, j, z, hz, h⟩ := h
    · exact h2 _ h _ hq2
    · have h5 := h3 (.inl j) z (1 + ε n - q.2) hz ⟨by linarith, by linarith [hq2.1]⟩
      have h6 : q = (P (.inl j) z, 3 / 2 - zeroSign (.inl j) * (1 / 2 - ε n + (1 + ε n - q.2))) :=
        Prod.ext h.symm (by simp only [zeroSign, Sum.elim_inl]; ring)
      exact (congrArg (fun q => (F n).page q ∈ V) h6).mpr h5
    · have h5 := h3 (.inr j) z (q.2 - (2 - ε n)) hz ⟨by linarith, by linarith [hq2.2]⟩
      have h6 : q = (P (.inr j) z, 3 / 2 - zeroSign (.inr j) * (1 / 2 - ε n + (q.2 - (2 - ε n)))) :=
        Prod.ext h.symm (by simp only [zeroSign, Sum.elim_inr]; ring)
      exact (congrArg (fun q => (F n).page q ∈ V) h6).mpr h5

end Room

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {J : Type*}
  {q : J → SymmetricProductSpace S g} [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hpos hshort

/-- **The zeros of lines that stay at a moving generator** tend to the moving lines of this
generator. -/
theorem exists_forall_hasZeroLimit_moved (x : J) (C₀ : PageFunction c → ℝ) (C : ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ H _ B} η N =>
        ∀ (x' : Fin g ⊕ Fin g → ℝ) (E : ExactField o),
          (∀ j, P j (x' j) ∈ points (q x) ∧ |x' j| ≤ C) → N.IsStill η x' E →
        let ξ j := (N.guide j fun _ => (x' j : ℂ)).curve
        ∃ m : M → ℝ, N.IsFall η (q x) ξ m ∧
          ∀ (Z : Set M), IsClosed Z → (∀ y ∈ Z, ∃ j, ∃ p ∈ ball 0 B, N.handle j p = y ∧
            (p 2 = 0 → H.radius (3 / 4) < ‖p‖)) →
          ∀ (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (he : IsPositiveFrame o e),
            (∀ y ∉ Z, ∀ k, e k y = N.frame k y) →
          ∀ (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (U : ℝ → M → Fin 3 → ℝ),
            IsCompactlySupportedIsotopy (𝓡 3) Φ → (∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
              mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ) =
                ∑ k, U s (Φ s y) k • e k (Φ s y)) →
          ∃ δ' > 0, ∀ (K G : ℝ → ExactField o) (τ : ℝ → ℝ) (s : Fin 2 → ℝ) (Y : Set M),
            IsMovingField G (A n) (K (s 0)) (K (s 1)) → N.RunsForward e Y G →
            (∀ y ∉ A n, (K (s 0)).form y = (F n).form y) → ContDiff ℝ ∞ τ →
            (∀ t, τ t ∈ Icc (0 : ℝ) 1) → (∀ i, ∀ᶠ t in ![atBot, atTop] i, τ t = s i) →
            (∀ t, (K (τ t)).frame = e ∧ ∀ y, extDeriv (𝓡 3)
              (pullback (𝓡 3) (𝓡 3) (Φ (τ t)) (K (τ t)).form) y = extDeriv (𝓡 3) E.form y) →
            (∀ t, ∀ y ∉ Z, (G t).field y = E.field y ∧ Φ (τ t) y = y) →
            (∀ y ∈ Z, (∀ i, (K (s i)).field y ≠ 0) ∧ ∀ t, (G t).field y ≠ 0) →
            (∃ D : ℝ, ∀ t, ∀ y ∈ Z, ∃ r ∈ Ioc 0 D,
              let v := (K (τ t)).field (Φ (τ t) y)
              let z := deriv τ t • (U (τ t) (Φ (τ t) y) ⨯₃ v) + v - r • (G t).field (Φ (τ t) y)
              z ⬝ᵥ z ≤ δ' * m y) →
          ∀ (v : (y : M) → TangentSpace (𝓡 3) y), direction he.isFrame v = d → ∀ (k : ℕ)
            (E' : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (Q : PathSequence o),
            (F n).FollowDisc (A n) d ε₀ c₀ D₀ E' q C₀ V (.const _ (q x)) (x, k) (x, k) Q →
          ∀ z : ℕ → ℝ → MonopoleFloer.Field M,
            (∀ i, Q.path i = scaledPath (Q.strength i) (z i)) →
          let W' (i : ℕ) (t : ℝ) := Q.strength i •
            stoppedField G (K (s 0)) (K (s 1)) (Real.log (Q.strength i) ^ 2) t
          (∀ i, IsFlowOn he.isFrame v (fun t _ => (W' i t, 0)) univ (z i)) →
          (∀ i s t, s ≤ t → ∫ t in s..t, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤
            D₀ * Q.strength i) →
          ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ →
            (∀ t y, (0, y) ∈ N.surface (fun _ => q x) ξ → σ t (Φ (τ t) y) = 0) →
            (k ≠ 0 → ∀ s t, σ s ((F n).short (t, 0)) = 0) →
              HasZeroLimit he.isFrame v D₀ Q.strength W' σ z := by
  have hx := hqT x
  have hδ₀ := hA.pos
  have hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q x)
      (.const _ (q x)) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasZeroLimit_of_livesOn hD hF hw hA hd hd1 hqT ht hshort x
    C₀
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_integral_energyDensity_le hD hF hw hA hd hd1 hqT ht hpos
    hshort hu (PlaneModel.isHolomorphicDisk_constDisk _ _) C₀
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  rw [lt_min_iff] at hε₀
  obtain ⟨V₂, hV₂, h2⟩ := h2 ε₀ hε₀.2 hfine c₀ D₀ hc
  filter_upwards [h1 ε₀ hε₀.1 hfine c₀ D₀ hc, exists_isLineForm hD hF hw hA hx C, h2,
    hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => |C|) fun _ => abs_nonneg C,
    Ioo_mem_nhdsGT one_pos] with ρ h1 h3 h2 h4 hρ
  filter_upwards [h1, h3, h2, h4, self_mem_nhdsWithin] with δ₁ h1 ⟨O, hO, hxO, h3⟩ h2 h4 hδ₁
  have hball : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  obtain ⟨V, hV, h1⟩ := h1 (O ∩ (c.symm '' closedBall 0 1)ᶜ) (hO.inter hball.isOpen_compl)
    (fun p hp => ⟨hxO p hp, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hx hp).1
      exact fun h => (hD.disjoint_lower j).notMem_of_mem_left hj
        (image_mono (closedBall_subset_closedBall one_le_two) h)⟩) (min δ₁ δ₀) (lt_min hδ₁ hδ₀)
          (1 / 3) (by norm_num)
  -- the handles are small
  have h0 : 0 < (F 0).scale ^ 2 * (ρ / 2 / 2) ^ 3 := by
    have := (F 0).scale_pos
    have := hρ.1
    positivity
  have h5 : HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n l H μ B} η N =>
      0 ≤ l ∧ 0 < μ ∧ H.radius 1 < B ∧ (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
        (F n).page q ∉ A n) ∧ μ ^ 2 * B ^ 3 < (F 0).scale ^ 2 * (ρ / 2 / 2) ^ 3 := by
    refine ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_isProductAt] with n hFA
    rw [← hF.page_eq n] at hFA
    refine .of_forall fun α H' hH' _ => ?_
    filter_upwards [eventually_gt_atTop (H.radius 1)] with B hB ℓ _ κ _ k _
    refine .of_forall fun η => .of_forall fun C => ?_
    filter_upwards [AlignedField.eventually_sq_mul_lt B h0, self_mem_nhdsWithin] with μ h hμ N _
    exact ⟨hd, hμ, hH'.radius_eq ▸ hB, fun q hq hq2 => (hFA q hq hq2).1, h⟩
  refine ⟨V ∩ V₂, inter_mem hV hV₂, ((h1.and h2).and (h3.and (h4.and h5))).mono
    fun {n l H μ B} η N hflat ⟨⟨h1, h2⟩, h3, ⟨K₀, h4⟩, hl, hμ, hB, hpage, h5⟩ => ?_⟩
  intro x' E hx' hE ξ
  obtain ⟨W, K₁, f, α, hK₁, hα, hαE, hW1, hW2, hW3, k₀, hk₀, hneck⟩ := h3 x' E hx' hE
  obtain ⟨-, -, hguid⟩ := h4 (q x) x' E hx
    (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hE
  have hEN : E.frame = N.frame := hguid.frame_eq 0
  have hsource (j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hp
  have hback (j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      N.handle j p ∈ N.back (ρ / 2) 0 (Sum.elim (F 0).lower (F 0).upper) :=
    hflat.handle_mem_back (half_pos hρ.1).le h5 hpage j (mem_ball_zero_iff.1 hp)
  have hαE' (y : M) (hy : y ∈ W) : VortexSurface.curlField E.frame α y = E.field y := by
    funext k
    rw [E.field_apply, VortexSurface.curlField, hαE y hy]
  refine ⟨fun y => -(E.gradient f y ⬝ᵥ E.field y), ⟨fun j => ?_, fun j p hp hpx => ?_, k₀, hk₀,
    fun j z t ht hz hz' h => hneck j z t ht hz hz' ?_⟩, fun Z hZ hZh e he heN Φ U hΦ hU => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h7 := hα.smooth_function.contMDiffAt (hα.isOpen.mem_nhds (hW1 (hback j hp)))
    have h8 (k : Fin 3) : ContinuousAt (frameDeriv E.frame k f) (N.handle j p) :=
      (FurtherProofs.InstantonKnot.contMDiffAt_frameDeriv
        (contMDiffOn_univ.1 (E.isFrame.contMDiffOn k) _) h7).continuousAt
    have h9 : ContinuousAt (fun y => E.gradient f y ⬝ᵥ E.field y) (N.handle j p) :=
      tendsto_finsetSum _ fun k _ =>
        (h8 k).mul ((continuous_apply k).comp E.contMDiff.continuous).continuousAt
    exact h9.neg.continuousWithinAt
  · rw [neg_pos, ← hαE' _ (hW1 (hback j hp))]
    exact hα.fall_pos _ (hW1 (hback j hp)) hpx
  · obtain ⟨p, hp, h⟩ := h
    exact h ▸ hW1 (hback j hp)
  have hR : H.radius (3 / 4) ∈ Ioc 0 (H.radius 1) :=
    ⟨H.radius_pos (by norm_num), H.strictMono_radius.monotone (by norm_num)⟩
  have hZN (j) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ closedBall 0 (H.radius (3 / 4)))
      (hp2 : p 2 = 0) : N.handle j p ∉ Z := fun h => by
    obtain ⟨i, p', hp', h7, h8⟩ := hZh _ h
    have hpB : p ∈ ball 0 B := closedBall_subset_ball (hR.2.trans_lt hB) hp
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl := (N.handle i).injOn (hsource i hp') (hsource i hpB) h7
      exact (h8 hp2).not_ge (mem_closedBall_zero_iff.1 hp)
    · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hsource i hp')))
        (.inl (h7 ▸ (N.handle j).map_source (hsource j hpB)))
  have hα' := hα
  rw [hEN] at hα'
  obtain ⟨δ', hδ', h6⟩ := hguid.exists_livesOn hμ one_pos hl hB (hA.pos_left n) hpage hR hZ hZN hα'
    hK₁ hαE (fun y hy => by
      obtain ⟨j, p, hp, rfl, -⟩ := hZh y hy
      exact hW1 (hback j hp)) he.isFrame (N.isPositiveFrame.det_frameMatrix_pos he) heN hΦ hU
  refine ⟨δ', hδ', ?_⟩
  intro K G τ s Y hG hY hKF hτ hτ1 hτs hK hGE hG0 hcl v hv k E' Q hQ z hz W' hzW hzE σ hσ hσX hσk
  have hs (i : Fin 2) : ∃ t, τ t = s i := by
    fin_cases i
    exacts [(show ∀ᶠ t in atBot, τ t = s 0 from hτs 0).exists,
      (show ∀ᶠ t in atTop, τ t = s 1 from hτs 1).exists]
  have hKe (i : Fin 2) : (K (s i)).frame = e := by
    obtain ⟨t, ht⟩ := hs i
    exact ht ▸ (hK t).1
  have hKΦ (t : ℝ) : (K (τ t)).field =
      VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ (τ t)).symm E.form) := by
    rw [ExactField.field_eq_of_extDeriv_pullback (hK t).2, (hK t).1]
  have hlives := h6 G (fun i => K (s i)) τ s hG (hKe 0) hτ hτ1 hτs hGE
    (fun i => by
      obtain ⟨t, ht⟩ := hs i
      exact ht ▸ hKΦ t) <| hcl.imp fun D hcl t y hy => by
    obtain ⟨r, hr, h7⟩ := hcl t y hy
    refine ⟨r, hr, ?_⟩
    rw [← hKΦ]
    refine h7.trans_eq ?_
    rw [mul_neg]
    have h8 : E.gradient f y = N.gradient f y := by
      funext k
      rw [ExactField.gradient, ExactField.gradient, hEN]
    rw [h8]
  -- the zeros
  let Z₀ : Set M := ⋃ j, N.handle j '' closedBall 0 (H.radius 1)
  have hZ₀ : IsClosed Z₀ := isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((N.handle j).continuousOn.mono fun p hp =>
      hsource j (closedBall_subset_ball hB hp))).isClosed
  have hE0 (y : M) (hy : E.field y = 0) : y ∈ interior Z₀ := by
    obtain ⟨j, rfl⟩ := hguid.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt
      ((H.strictMono_radius one_pos).trans hB)) 0 hy
    exact mem_interior.2 ⟨N.handle j '' ball 0 (H.radius 1),
      (image_mono ball_subset_closedBall).trans (subset_iUnion_of_subset j subset_rfl),
      (N.handle j).isOpen_image_of_subset_source isOpen_ball fun p hp =>
        hsource j (ball_subset_ball hB.le hp), 0, mem_ball_self (H.radius_pos zero_le_one), rfl⟩
  have hG0' (i : Fin 2) (y : M) (hy : y ∉ Z) : (K (s i)).field y = E.field y := by
    have h7 := hG.isSteady.2 y
    simp only [(hGE _ y hy).1] at h7
    fin_cases i
    exacts [tendsto_nhds_unique h7.1 tendsto_const_nhds,
      tendsto_nhds_unique h7.2 tendsto_const_nhds]
  obtain ⟨D, hmean⟩ := hG.exists_isMeanField (hG.frame_eq 0)
  rw [hKe 0] at hmean
  have henergy := h2 he.isFrame hY hv k k (by
      rw [sub_self]
      exact hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun j h => disjoint_left.1
        (hD.disjoint_lower j) h ⟨0, by simp, rfl⟩) hx rfl) E' Q (hQ.mono inter_subset_right) z 0
    (fun i => stoppedField G (K (s 0)) (K (s 1)) (Real.log (Q.strength i) ^ 2)) D
    (fun i => hmean _ (sq_nonneg _)) (by simpa using hz) hzW hzE
  have hKe0 := hKe 0
  subst hKe0
  refine h1 (fun y hy => ?_) G (fun i => K (s i)) v W Z₀ _ _ hG
    (fun y hy => ⟨hKF y hy, fun k => ?_⟩) hv hα.isOpen ?_ hZ₀ ?_ (fun y hy => ?_) hlives k E' Q
      (hQ.mono inter_subset_left) z hz hzW hzE henergy σ hσ ?_ hσk
  · rw [AlignedField.norm_winding_of_mem_room hF hA N ⟨half_pos hρ.1, by linarith [hρ.2]⟩
      (disjoint_left.2 fun p hp h => hp.2 h) (min_le_right _ _) hy]
    norm_num
  · refine (heN y (fun h => hy ?_) k).trans (N.frame_eq y hy k)
    obtain ⟨j, p, hp, rfl, -⟩ := hZh y h
    exact N.handle_subset j ((N.handle j).map_source (hsource j hp))
  · exact N.room_subset hW1 (hA.pos_left n) (fun p hp => hW2 p hp.1) fun j z t hz ht =>
      hW3 j z t (hz.trans_le (min_le_left _ _)) ⟨by linarith [ht.1], ht.2⟩
  · refine iUnion_subset fun j => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact .inl (hback j (closedBall_subset_ball hB hp))
  · by_cases hyZ : y ∈ Z
    · exact hG0 y hyZ
    · have h7 : E.field y ≠ 0 := fun h => hy (hE0 y h)
      exact ⟨fun i => (hG0' i y hyZ).trans_ne h7, fun t => (hGE t y hyZ).1.trans_ne h7⟩
  · intro p hp
    have h7 := hσX p.1 _ hp
    rwa [(Φ (τ p.1)).apply_symm_apply] at h7

end SeibergWitten.HeegaardPlug
