/-
The labels of solutions that are long near a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureFollows
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyNorm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle

/-!
# Labels long near a generator

The solutions of a sequence on a manifold with a plug are near a generator on long intervals of
time. Then they have a constant limit, and their slices in the middle have the label of the
generator.

## Main results

* `SeibergWitten.HeegaardPlug.IsLevelSequence.eventually_hasLabel`: constant limits.
* `SeibergWitten.HeegaardPlug.exists_forall_hasLabel`: long intervals near a generator.
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open SeibergWitten.LargeField (alphaPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The screen is visible. -/
theorem PlugField.screen_subset_visible {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (hT : 6 < T) : F.screen ⊆ F.visible := by
  intro x hx
  rcases F.screen_subset_middle hT hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨p, hp, rfl⟩
  · exact .inl (.inl (F.page.map_source hq.1))
  · refine .inl (.inr (F.back.map_source (F.back_source ▸ ?_)))
    exact ⟨⟨by linarith [hq.2.1], hq.2.2⟩, fun h => absurd hq.2.1 h.not_gt⟩
  · exact .inr ⟨p, lt_of_le_of_lt hp (half_lt_self F.short.radius_pos), rfl⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {x y : SymmetricProductSpace S g} {k : ℕ}

/-- If the limit consists of the lines of `x` and of `k` times the short orbit, the slices at the
time zero have the label of the generator `[x, k]`. -/
theorem IsLevelSequence.eventually_hasLabel (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
    {S₁ : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hl : ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel P (F 0) ε y k n s)
    (hN : ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points x → N ζ p = 0) :
    ∀ᶠ n in atTop, (F n).HasLabel P.direction ε x k (P.path n 0) := by
  obtain ⟨-, hB, hE⟩ := h.limit_eq hD hL hS hR hl hN
  have hx {q : S} (hq : q ∈ points x) : q ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    mem_circleSet_of_mem_points h.mem_torus hq
  have hp {p : S} : p ∈ chartDisc p ε :=
    ⟨_, mem_ball_self h.isFine.pos, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  have h1 : ∀ᶠ z in atTop ×ˢ 𝓝ˢ ((F 0).screen ∩ {z | ε ≤ ‖(F 0).winding z‖ ∧
      ∀ p ∈ points x, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, z ≠ (F 0).page (q, t)}),
      7 / 8 ≤ ‖alphaPath (P.field z.1).isFrame (fun y => (P.field z.1).vector (P.direction y) y)
        (P.field z.1).field (P.path z.1) 0 z.2‖ ^ 2 := by
    refine (h.isFine.isCompact_screen_inter fun p => hx (q := p)).mem_prod_nhdsSet_of_forall
      fun z hz => (h.isSteadyAt ((F 0).screen_subset_visible hD.lt hz.1)).eventually_le_norm_sq ?_
        (by norm_num)
    have h2 : ∀ᶠ q : (ℕ × M) × ℝ in (atTop ×ˢ 𝓝 z) ×ˢ 𝓝ˢ (Icc (-1) 1),
        (q.2, q.1.2) ∉ P.smallSet q.1.1 := by
      refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t _ => ?_
      have h3 := (h.hasScreenLimit hL).eventually_notMem (s := t) hD.lt hz.1
        (fun h5 => h.isFine.pos.not_ge (hz.2.1.trans_eq (by rw [h5, norm_zero])))
        (fun q hq hqt hqz => hN _ ?_ _ ((F 0).page_source ▸ hq).1 fun h4 => hz.2.2 _ h4 _ hp q.2
          ⟨by linarith [hqt.1], by linarith [hqt.2]⟩ hqz.symm)
        (fun q hq hqt _ => hB _ ?_ _) fun Z w _ hw0 hw => (hE _ w hw).trans (if_neg hw0)
      · exact ((tendsto_fst.comp tendsto_fst).prodMk (tendsto_snd.prodMk_nhds
          (tendsto_snd.comp tendsto_fst))).eventually h3
      · rw [verticalStrip, mem_preimage]
        simp only [add_re, sub_re, re_ofNat, ofReal_re, mul_I_re, add_im, ofReal_im]
        constructor <;> linarith [hqt.1, hqt.2]
      · simp only [add_re, sub_re, re_ofNat, ofReal_re, mul_I_re, add_im, ofReal_im]
        constructor <;> linarith [hqt.1, hqt.2, hD.lt]
    filter_upwards [h2.curry] with q hq t ht
    exact hq.self_of_nhdsSet t (abs_le.1 ht)
  filter_upwards [h1.curry, h.isThinning.eventually_isThin hD.lt, h.eventually_isSmoothFamily,
    (h.eventually_isNearLabel hD hL hS hR hl hN).curry] with n h1 h2 h3 h4
  refine h2.hasLabel_of_isNearLabel hD ((h.isThinning.isFine_iff n).2 h.isFine) h.mem_torus
    (h.field_eq n) h3 ((h.isThinning.isNearLabel_iff n).2 h4.self_of_nhds) fun z hz h0 hzx => ?_
  have h5 := h1.self_of_nhdsSet z ⟨h.isThinning.screen_eq n ▸ hz, h.isThinning.winding_eq n ▸ h0,
    h.isThinning.page_eq n ▸ hzx⟩
  rwa [alphaPath, P.direction_eq, h.field_eq] at h5

/-- **Long near a generator** the slices of the solutions have its label. -/
theorem exists_forall_hasLabel (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) :
    ∃ ε₁ > 0, ∀ D : ℝ, ∃ R : ℕ → ℝ, ∀ ε < ε₁, (F 0).IsFine ε →
      ∀ (φ : ℕ → ℕ) (P : PathSequence o), StrictMono φ → P.direction = d →
        (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P → ∀ (s : ℕ → ℝ),
            ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
              (∀ C, ∀ᶠ n in atTop, ∀ t, |t - s n| < C → IsNearLabel P (F 0) ε y k n t) →
                ∀ᶠ n in atTop, (F (φ n)).HasLabel d ε y k (P.path n (s n)) := by
  classical
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_hasLimit (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun D => ?_⟩
  obtain ⟨R, hR⟩ := exists_forall_eq_zero_or_eq_top hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D
  refine ⟨R, fun ε hε hfine φ P hφ hPd hRP hP s y hy k hk hn => ?_⟩
  by_contra h0
  obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_frequently fun n : ℕ =>
    (not_eventually.1 h0).and_eventually
      ((hn n).and (P.tendsto_strength.eventually_gt_atTop 0))
  let Q := (P.comp hψ).shift (s ∘ ψ)
  have h2 (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-(n : ℝ)) n) :
      IsNearLabel Q (F (φ (ψ 0))) ε y k n t :=
    (hF.isNearLabel_iff _).2 (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2
      ((h1 n).2.1 _ (by simpa using abs_lt.2 ht))))
  have h3 : IsLevelSequence (fun n => F (φ (ψ n))) (fun n => A (φ (ψ n))) D Q ε y k :=
    { toIsPlugSequence := (hP.comp hψ).shift (fun n => (h1 n).2.2) _
      isFine := (hF.isFine_iff _).2 hfine
      mem_torus := hy
      lt := hk
      exists_isNearLabel := ⟨fun n => n, tendsto_natCast_atTop_atTop, .of_forall fun n t ht =>
        h2 n t ⟨(neg_nonpos.2 n.cast_nonneg).trans_lt ht.1, ht.2⟩⟩ }
  have hS (χ : ℕ → ℕ) (hχ : StrictMono χ) N B E (m : ℕ) (h : HasLimit (Q.comp hχ) (F m) N B E) ζ p
      (hp : (p, 2 - ζ.re) ∈ (F m).page.source) (hζ : ζ.re < 0 ∨ 1 < ζ.re) : N ζ p = 0 ∨ N ζ p = ⊤ :=
    hR (φ ∘ ψ ∘ χ) (hφ.comp (hψ.comp hχ)) (Q.comp hχ) ε y k N B E hPd (fun n => hRP _)
      (h3.comp hχ) ((hF.hasLimit_iff _).2 ((hF.hasLimit_iff _).1 h)) ζ p
        (by rwa [hF.page_eq] at hp) hζ
  obtain ⟨-, χ, hχ, N, B, E, hL, hN⟩ := h18 _ _ ε hε _ D Q y k h3
    (fun χ hχ N B E h ζ p => hS χ hχ N B E _ h ζ p) fun S => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop S] with n hn t ht
      exact h2 n t ⟨by linarith [ht.1], ht.2.trans_le hn⟩
  have hL' := (hF.hasLimit_iff (φ (ψ (χ 0)))).2 ((hF.hasLimit_iff _).1 hL)
  obtain ⟨n, hn⟩ := ((h3.comp hχ).eventually_hasLabel hD hL' (hS χ hχ N B E _ hL') (S₁ := 0)
    (R := fun n => χ n) (tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop) (fun n t ht =>
      (hF.isNearLabel_iff _).2 (isNearLabel_comp_iff.2 ((hF.isNearLabel_iff _).1 (h2 _ t
        ⟨ht.1, by linarith [ht.2, (χ n).cast_nonneg (α := ℝ)]⟩)))) fun ζ hζ p hp hpy => by
          rw [hN ζ hζ p hp, Multiset.count_eq_zero_of_notMem hpy, Nat.cast_zero]).exists
  have h4 : (Q.comp hχ).path n 0 = P.path (ψ (χ n)) (s (ψ (χ n))) :=
    congrArg (P.path _) (zero_add _)
  exact (h1 (χ n)).1 (by rwa [h4, show (Q.comp hχ).direction = d from hPd] at hn)

end SeibergWitten.HeegaardPlug
