/-
The zeros of the official solutions along slow parts of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedConstant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideForward
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnSlides
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# Zeros along the slides of a turn

A line of a generator slides slowly in one turn about a handle. We consider the solutions for large
multiples of the sliding field that lead from this generator to itself. Their zeros tend to the
moved lines.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasZeroLimit_slide`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology Uniformity
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (x : E.spinGenerators s) {y : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hy : ∀ j, P j (y j) ∈ points x.1.1) (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
  (i : Fin 2)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx hm hm1 hy

/-- **The zeros of the lines of a slow part of a slide** tend to the moved lines. -/
theorem exists_holds_hasZeroLimit_slide : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ D₀ δ₁ η₁ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n d _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ Z₀ Z₁ μ Θ K K', N.IsStill η y Z₀ → N.IsStill η (Function.update y j (y j + w)) Z₁ →
        N.IsTurnWay x.1.1 y j μ G₀ Z₀ Z₁ Θ K K' →
        let S := turnSlide w (y j + w) i d
        let K₁ := turnPart K i
        ∀ Z ζ Γ, ζ ∈ Ioc 0 (1 / 4) →
        let n' (p : ℂ × ℝ) : Y := N.neck j (p.1 + S.curve (0, p.2), p.2)
        IsSlidingLine K₁ (Θ i.succ) Z n' S.first S.last ζ →
        IsSpeedFamily K₁ (Θ i.succ) Z n' S.first S.last ζ Γ →
        ∃ κ > 0, ∀ (c' : ℝ → ℝ) (t₁ t₂ : ℝ), ContDiff ℝ ∞ c' → (∀ᶠ t in atBot, c' t = t₁) →
          (∀ᶠ t in atTop, c' t = t₂) → (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |c' t - t₁| ≤ κ) →
          ∀ u, direction (K₁ 0).isFrame u = m → ∀ k : ℕ, (F n).action x.1.1 + k ≤ a →
          ∀ R : N.SolvableSurface (K₁ 0).isFrame u (K₁ t₁) (K₁ t₂) k k 0 δ₁ η₁,
            (∀ t, R.field t = Γ (c' t) (deriv c' t)) →
            R.surface = {p | p.2 ∈ (fun z => Θ i.succ (c' p.1) ((Θ i.succ (![0, 1] i)).symm z)) ''
              N.stillLines x.1.1 (![Function.update y j (y j + w), y] i)} →
            ∀ σ : ℝ → Y → ℍ[ℝ], HasBoundedDerivs (K₁ 0).frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
            ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field Y) (z : ℕ → ℝ → MonopoleFloer.Field Y),
            Tendsto r atTop atTop → (∀ i,
              IsMovingLine (K₁ 0).isFrame u (R.perturbation (r i)) (y₁ i) (y₂ i) (z i) ∧
              (F n).HasLabel m ε₁ x.1.1 k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
              (F n).HasLabel m ε₁ x.1.1 k ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2) ∧
              ∀ a b, a ≤ b →
                ∫ t in a..b, fieldNorm (K₁ 0).frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D₀ * r i) →
              ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧ HasZeroLimit (K₁ 0).isFrame u E (r ∘ φ)
                (fun i => R.perturbation (r (φ i))) σ (z ∘ φ) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  -- the lift at the beginning of the slides
  have hy' (i) : P i (Function.update y j (y j + w) i : ℝ) ∈ points x.1.1 := by
    obtain rfl | h := eq_or_ne i j
    · rw [Function.update_self, ← ((hA.isCollar i).eq_iff (y i) _ (by simpa using hA.pos)
        (by simpa using hA.pos)).2 ⟨1, by simp⟩]
      exact hy i
    · rw [Function.update_of_ne h]
      exact hy i
  obtain ⟨C₀, hC₀⟩ := exists_hasVacuumMeans hD hF m
  obtain ⟨ε₁, hε₁, hfol⟩ := exists_holds_followDisc_const hE hD hz hF ht hcl hshort hwind hv hw hA
    hx' hLT haL hx hm hm1 hC₀
  obtain ⟨ε₂, hε₂, hzero⟩ := exists_forall_hasZeroLimit_slide (q := fun x : E.spinGenerators s =>
    x.1.1) hD hF hw hA hm hm1 hgT ht hpos hwind x (fun h => C₀ h.1) _ hy'
  obtain ⟨r₀, hr₀, hC⟩ := hA.exists_hasCollar
  have hT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : k < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 : 0 ≤ (F 0).action x.1.1 := by
      rw [← hF.action_eq n]
      refine PlugField.action_nonneg hn.hasMildZeros fun hp => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε' hε' hfine D₀ δ₁ η₁ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  filter_upwards [hzero ε' hε'2 hfine a D₀ hT, self_mem_nhdsWithin] with ρ hzero hρ
  filter_upwards [hzero, self_mem_nhdsWithin] with δ₂ ⟨V, hV, hzero⟩ hδ₂
  let y' := Function.update y j (y j + w)
  have hneck : HoldsForFineFields F w A P ν ε δ fun {_ d H _ B} _ _ => ∀ p : ℂ × ℝ,
      |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → neckPoint w H.radius p ∈ ball 0 B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ d H _ _ _ _ _ _ _ _ => .of_forall fun _ => .of_forall
      fun _ H' _ _ => (eventually_gt_atTop (H'.radius d + w * 1 / (Real.pi * H'.core ^ 2))).mono
        fun _ hB => .of_forall fun _ => .of_forall fun _ _ _ _ hp hp' =>
          mem_ball_zero_iff.2 ((H'.norm_neckPoint_le hw.le hp' hp).trans_lt hB)⟩
  refine ((((((hfol ε' hε'1 hfine V hV D₀).and
    (hA.holds_sizes hF hD hwind (e := 1 / 4) (by norm_num))).and hneck).and
      ((hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => ∑ i, (|y i| + |y' i|))
        fun _ => Finset.sum_nonneg fun i _ => by positivity).and
          (hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hC))).holdsInBalls hA hF hD ht hw hρ hδ₂).and
            hzero).mono fun {n d H μ' B} η N _ h => ?_
  obtain ⟨⟨⟨⟨hfol, hd, hB, hμ', hε, -, hpage, -, hinner⟩, hneck⟩, ⟨Kg, hguid⟩, hline⟩, hzero⟩ := h
  intro G G₀ Q hG hQm hG₀ hs Z₀ Z₁ μ Θ K K' hZ₀ hZ₁ hK S K₁ Z ζ Γ hζ n' hZ hΓ
  have hslide := hK.isSlide i
  have hvar (s : ℝ) : (F n).IsVariant (A n) (K₁ s) L μ := hK.isVariant_slide i s
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, N.LeadsToSlide j S (y' j) Z₁ (K₁ 0) Ψ := by
    simpa [y'] using hK.exists_leadsToSlide i
  obtain ⟨f, hf, hf0⟩ := hK.exists_rising_slide i
  -- the slides run forward
  have hlift (i') : P i' ((![y', y] i i' : ℝ) : ℂ) ∈ points x.1.1 ∧
      |(![y', y] i : _ → ℝ) i'| ≤ ∑ i, (|y i| + |y' i|) := by
    have h1 := Finset.single_le_sum (f := fun i => |y i| + |y' i|) (fun i _ => by positivity)
      (Finset.mem_univ i')
    clear * - hy hy' h1
    fin_cases i
    exacts [⟨hy' i', by simpa using (le_add_of_nonneg_left (abs_nonneg (y i'))).trans h1⟩,
      ⟨hy i', by simpa using (le_add_of_nonneg_right (abs_nonneg (y' i'))).trans h1⟩]
  have hstill : N.IsStill η (![y', y] i) (![Z₁, Z₀] i) := by
    clear * - hZ₀ hZ₁
    fin_cases i
    exacts [hZ₁, hZ₀]
  have hn : n' '' (closedBall 0 (ζ / 2) ×ˢ Icc (S.first - ζ / 2) (S.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0)) := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 hp.1
    have h2 : 0 ≤ p.2 := by linarith [hp.2.1, hslide.isFlat.one_le, hζ.2]
    refine ⟨_, ⟨hneck (p.1 + S.curve (0, p.2), p.2) ?_ ⟨h2, ?_⟩, fun h3 => ?_⟩, rfl⟩
    · simpa using (abs_im_le_norm p.1).trans (h1.trans (by linarith [hζ.2]))
    · linarith [hp.2.2, hslide.isFlat.le_sub, hζ.2]
    · exact ((H.strictMono_radius.monotone h2).trans (H.radius_le_norm_neckPoint _ h2)).not_gt
        (mem_ball_zero_iff.1 h3)
  obtain ⟨κ₁, hκ₁, hrun⟩ := hslide.exists_runsForward (hA.isClosed n)
    (hinner.mono_right ((F n).screen_subset_inner hD.lt hε)).symm hB
      (hguid x.1.1 _ _ ⟨x.1.2.2, x.1.2.1⟩ hlift hstill).2.2 (hK.isStillAt i) hn hΓ
        fun s _ => ⟨f, hf, hf0 s⟩
  obtain ⟨κ₂, hκ₂, hzero⟩ := hzero Z₁ hZ₁ j S (Θ i.succ) Ψ K₁ hslide
    hΨ (fun z hz => (hvar 0).form_eq z hz) Z ζ Γ hζ hZ hΓ
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro c' t₁ t₂ hc' hc₁ hc₂ hc u hu k hk R hR hRs σ hσ hσ0 r y₁ y₂ z hr hz
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨t, ht⟩ := hc₁.exists
    exact ht ▸ (hc t).1
  obtain ⟨Y₀, -, hY₀⟩ := hrun t₁ ht₁
  have hrun := hY₀ (fun t => Γ (c' t) (deriv c' t)) fun t => ⟨c' t, (hc t).1, deriv c' t,
    (hc t).2.2.trans (min_le_left _ _), (hc t).2.1.trans (min_le_left _ _), rfl⟩
  have hRΓ : R.field = fun t => Γ (c' t) (deriv c' t) := funext hR
  obtain ⟨φ, E', Q', hφ, hQr, hQz, hQ⟩ := hfol G G₀ Q hG hQm hG₀ hs R.field (K₁ t₁) (K₁ t₂)
    R.isMovingField (fun z hz => ⟨(hvar t₁).form_eq z hz, (hvar t₁).frame_eq z hz⟩) (K₁ 0).isFrame
      R.frame_first u hu x k hk r y₁ y₂ z hr hz
  have h3 := hzero c' t₁ t₂ Y₀ hc' hc₁ hc₂
    (fun t => ⟨(hc t).1, (hc t).2.1.trans (min_le_right _ _)⟩) hrun u hu k E' Q' hQ (z ∘ φ)
      fun i => by rw [hQz, hQr]; rfl
  simp only [hQr, Function.comp_apply, ← hRΓ] at h3
  refine ⟨φ, D₀, hφ, h3 (fun i => ⟨(hz (φ i)).1.smooth, fun t _ => (hz (φ i)).1.flow t⟩)
    (fun i => (hz (φ i)).2.2.2) σ hσ (fun t z hz => hσ0 (t, _) (.inl ?_)) fun hk s t => ?_⟩
  · rw [hRs]
    refine ⟨Θ i.succ (![0, 1] i) (Ψ 1 z), hΨ.apply_mem_stillLines hslide (hK.isStillAt i)
      (fun i' hi' => ?_) ?_ hμ'.1 (hA.pos_right n) ?_ ⟨hA.pos_left n, by linarith⟩
        (fun q hq hq2 => (hpage q hq hq2).1) (hline j) hz, ?_⟩
    · clear * - hi'
      fin_cases i
      exacts [rfl, Function.update_of_ne hi' _ _]
    · clear * -
      fin_cases i
      exacts [⟨0, by simp [y']⟩, ⟨1, by simp [y']⟩]
    · linarith [H.strictMono_radius (lt_add_one d)]
    · exact congrArg (Θ i.succ (c' t)) ((Θ i.succ _).symm_apply_apply _)
  · exact hσ0 (s, (F n).short (t, 0)) (.inr (.inr ⟨hk, t, rfl⟩))

end SeibergWitten.HeegaardPlug
