/-
Smooth families of framed immersions are tubular.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Boundary
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Tubular
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth families of framed immersions are tubular

Let the flow category of a diagram on the cube be immersed in a smooth family of ways, with frames
that are transverse to the immersions, such that at the faces the coordinates `rᵢ` of the immersions
have a derivative that is not zero.  Then the family is tubular.

## Main definitions

* `StatementNotions.KhovanovFlow.IsTransverseFamily I`: the conditions on the derivatives.

## Main results

* `StatementNotions.KhovanovFlow.IsTransverseFamily.isTubular`: the family is tubular.
-/

universe u

open CategoryTheory Filter Topology
open scoped ContDiff

namespace StatementNotions.KhovanovFlow

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {g : FlowCategory F → ℕ}

/-- A smooth family of immersions with frames that are transverse to them. -/
def IsTransverseFamily (I : unitInterval → FlowFraming (FlowCategory F) g d) : Prop :=
  ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y), ∃ (ι : ℝ × (Fin n → ℝ) → FlowSpace d)
    (φ : (Σ i : Fin N, Fin (d i)) → ℝ × (Fin n → ℝ) → FlowSpace d),
    (∀ (t : unitInterval) (p : permutohedron (dropped x.vertex y.vertex)),
      ContDiffAt ℝ 1 ι (t, p) ∧ ∀ k, ContDiffAt ℝ 1 (φ k) (t, p)) ∧
      ∀ (t : unitInterval) (p : permutohedron (dropped x.vertex y.vertex)),
        (I t).immersion (show x ⟶ y from (s, p)) = ι (t, p) ∧
        (I t).frame (show x ⟶ y from (s, p)) = (fun k => φ k (t, p)) ∧
        (∀ τ ∈ tangent (dropped x.vertex y.vertex), ∀ b : (Σ i : Fin N, Fin (d i)) → ℝ,
          fderiv ℝ ι (t, p) (0, τ) + ∑ k, b k • φ k (t, p) = 0 →
            τ = 0 ∧ ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → b k = 0) ∧
        ∀ i : Fin N, g y < i → i < g x → ι (t, p) (.inl i) = 0 →
          ∃ τ ∈ tangent (dropped x.vertex y.vertex), fderiv ℝ ι (t, p) (0, τ) (.inl i) ≠ 0

/-- A map that is smooth at all points of the product of the unit interval and a set is continuous
there. -/
theorem continuous_of_contDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set (Fin n → ℝ)} {f : ℝ × (Fin n → ℝ) → V}
    (hf : ∀ (t : unitInterval) (p : P), ContDiffAt ℝ 1 f (t, p)) :
    Continuous fun z : unitInterval × P => f (z.1, z.2) :=
  continuous_iff_continuousAt.2 fun z => (hf z.1 z.2).continuousAt.comp
    (f := fun z : unitInterval × P => ((z.1 : ℝ), (z.2 : Fin n → ℝ))) (by fun_prop)

/-- Near a point the coordinates `rᵢ` of the tubes are not negative, and they are zero only where
those of the immersion are zero. -/
theorem eventually_tube_nonneg_at {I : unitInterval → FlowFraming (FlowCategory F) g d}
    (hI : IsTransverseFamily I) (hg : ∀ x y : FlowCategory F, (x ⟶ y) →
      g x = g y + (dropped x.vertex y.vertex).card) {x y : FlowCategory F} (s : x.Sheet y)
    (i : Fin N) (t₀ : unitInterval) (p₀ : permutohedron (dropped x.vertex y.vertex)) :
    ∀ᶠ w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
        permutohedron (dropped x.vertex y.vertex) in 𝓝 (0, t₀, p₀),
      0 ≤ (I w.2.1).tube (show x ⟶ y from (s, w.2.2)) w.1 (.inl i) ∧
        ((I w.2.1).tube (show x ⟶ y from (s, w.2.2)) w.1 (.inl i) = 0 →
          (I w.2.1).immersion (show x ⟶ y from (s, w.2.2)) (.inl i) = 0) := by
  obtain ⟨ι, φ, hs, h⟩ := hI s
  have htube : ∀ w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
        permutohedron (dropped x.vertex y.vertex),
      (I w.2.1).tube (show x ⟶ y from (s, w.2.2)) w.1 (.inl i) =
        ι (w.2.1, w.2.2) (.inl i) + ∑ k, w.1 k * φ k (w.2.1, w.2.2) (.inl i) := by
    intro w
    rw [tube_apply, (h w.2.1 w.2.2).1, (h w.2.1 w.2.2).2.1]
  by_cases h0 : (I t₀).immersion (show x ⟶ y from (s, p₀)) (.inl i) = 0
  · by_cases hi : g y < i ∧ i < g x
    · obtain ⟨z, a, c, hz, hac⟩ := ((I t₀).immersion_eq_zero_iff _ i hi.1 hi.2).1 h0
      have hxz := hg x z a
      have hzy := hg z y c
      have hxy := hg x y (a ≫ c)
      set T := dropped z.vertex y.vertex with hT
      have hTS : T ⊆ dropped x.vertex y.vertex := by
        rw [← dropped_union_dropped a.1.1 c.1.1]
        exact Finset.subset_union_right
      have hT0 : T.Nonempty := Finset.card_pos.1 (by omega)
      have hTS' : T ≠ dropped x.vertex y.vertex := fun h => by
        rw [← h] at hxy
        omega
      have hpT : slack (p₀ : Fin n → ℝ) T = 0 := by
        have h1 := slack_comp a c
        rwa [hac] at h1
      -- the coordinates of the immersion and of the frames on the product with the parameters
      have hmem : ∀ w ∈ Set.Icc (0 : ℝ) 1 ×ˢ permutohedron (dropped x.vertex y.vertex),
          0 ≤ ι w (.inl i) ∧ (slack w.2 T = 0 → ι w (.inl i) = 0 ∧ ∀ k, φ k w (.inl i) = 0) := by
        rintro ⟨t, p⟩ ⟨ht, hp⟩
        have h1 := h ⟨t, ht⟩ ⟨p, hp⟩
        have h2 : ∀ κ, ι (t, p) κ = (I ⟨t, ht⟩).immersion (show x ⟶ y from (s, ⟨p, hp⟩)) κ :=
          fun κ => by rw [h1.1]
        refine ⟨(h2 _).symm ▸ (I ⟨t, ht⟩).immersion_nonneg _ i, fun hpT' => ?_⟩
        obtain ⟨z', a', c', hz', hac'⟩ :=
          exists_comp_eq_of_slack_eq_zero (show x ⟶ y from (s, ⟨p, hp⟩)) hTS hpT'
        have h3 : (I ⟨t, ht⟩).immersion (show x ⟶ y from (s, ⟨p, hp⟩)) (.inl i) = 0 := by
          refine ((I ⟨t, ht⟩).immersion_eq_zero_iff _ i hi.1 hi.2).2 ⟨z', a', c', ?_, hac'⟩
          rw [hg z' y c', hz', ← hzy, hz]
        refine ⟨(h2 _).trans h3, fun k => ?_⟩
        have h4 := frame_inl_eq_zero _ _ h3 k
        rwa [h1.2.1] at h4
      have hproj : ∀ f : ℝ × (Fin n → ℝ) → FlowSpace d, ContDiffAt ℝ 1 f (t₀, p₀) →
          HasStrictFDerivAt (fun w => f w (.inl i))
            ((EuclideanSpace.proj (Sum.inl i : FlowCoordinate d) : FlowSpace d →L[ℝ] ℝ).comp
              (fderiv ℝ f (t₀, p₀))) ((t₀ : ℝ), (p₀ : Fin n → ℝ)) := fun f hf =>
        (EuclideanSpace.proj (Sum.inl i : FlowCoordinate d) :
          FlowSpace d →L[ℝ] ℝ).hasStrictFDerivAt.comp _
          (hf.hasStrictFDerivAt (by norm_num))
      have hself := self_mem_nhdsWithin (a := ((t₀ : ℝ), (p₀ : Fin n → ℝ)))
        (s := Set.Icc (0 : ℝ) 1 ×ˢ permutohedron (dropped x.vertex y.vertex))
      have hι0 : ι (t₀, p₀) (.inl i) = 0 := by rw [← (h t₀ p₀).1, h0]
      have hC : ∀ k, ∃ C : ℝ, ∀ᶠ w in 𝓝[Set.Icc (0 : ℝ) 1 ×ˢ
          permutohedron (dropped x.vertex y.vertex)] ((t₀ : ℝ), (p₀ : Fin n → ℝ)),
            |φ k w (.inl i)| ≤ C * ι w (.inl i) := fun k =>
        exists_eventually_abs_le_mul hTS hT0 hTS' t₀.2 p₀.2 hpT (hproj ι (hs t₀ p₀).1)
          (mem_of_superset hself fun w hw => (hmem w hw).1)
          (mem_of_superset hself fun w hw hw' => ((hmem w hw).2 hw').1)
          ((h t₀ p₀).2.2.2 i hi.1 hi.2 hι0) (hproj (φ k) ((hs t₀ p₀).2 k))
          (mem_of_superset hself fun w hw hw' => ((hmem w hw).2 hw').2 k)
      choose C hC using hC
      have hlim : Tendsto (fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
          permutohedron (dropped x.vertex y.vertex) => ((w.2.1 : ℝ), (w.2.2 : Fin n → ℝ)))
          (𝓝 (0, t₀, p₀)) (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ permutohedron (dropped x.vertex y.vertex)]
            ((t₀ : ℝ), (p₀ : Fin n → ℝ))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => ⟨w.2.1.2, w.2.2.2⟩⟩
        exact (by fun_prop : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
          permutohedron (dropped x.vertex y.vertex) =>
            ((w.2.1 : ℝ), (w.2.2 : Fin n → ℝ))).tendsto' _ _ rfl
      have hsmall : ∀ᶠ w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
          permutohedron (dropped x.vertex y.vertex) in 𝓝 (0, t₀, p₀),
            ∑ k, |w.1 k| * |C k| < 1 / 2 := by
        have hc : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
          permutohedron (dropped x.vertex y.vertex) => ∑ k, |w.1 k| * |C k| := by fun_prop
        refine Tendsto.eventually_lt_const (v := 0) (by norm_num) (hc.tendsto' _ _ ?_)
        simp
      filter_upwards [hsmall, hlim.eventually (eventually_all.2 hC)] with w hw hwC
      have h1 : 0 ≤ ι (w.2.1, w.2.2) (.inl i) := (hmem _ ⟨w.2.1.2, w.2.2.2⟩).1
      have h2 : |∑ k, w.1 k * φ k (w.2.1, w.2.2) (.inl i)| ≤ 1 / 2 * ι (w.2.1, w.2.2) (.inl i) := by
        calc |∑ k, w.1 k * φ k (w.2.1, w.2.2) (.inl i)|
            ≤ ∑ k, |w.1 k * φ k (w.2.1, w.2.2) (.inl i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k, |w.1 k| * |C k| * ι (w.2.1, w.2.2) (.inl i) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, mul_assoc]
            gcongr
            exact (hwC k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h1)
          _ = (∑ k, |w.1 k| * |C k|) * ι (w.2.1, w.2.2) (.inl i) := by rw [Finset.sum_mul]
          _ ≤ 1 / 2 * ι (w.2.1, w.2.2) (.inl i) := by gcongr
      have h3 := neg_abs_le (∑ k, w.1 k * φ k (w.2.1, w.2.2) (.inl i))
      rw [htube w, (h w.2.1 w.2.2).1]
      exact ⟨by linarith, fun h4 => by linarith⟩
    · refine Eventually.of_forall fun w => ?_
      have h1 : (I w.2.1).immersion (show x ⟶ y from (s, w.2.2)) (.inl i) = 0 :=
        ((I w.2.1).isBetween_immersion _).1 i hi
      refine ⟨?_, fun _ => h1⟩
      rw [tube_apply, h1, Finset.sum_eq_zero fun k _ => ?_, add_zero]
      rw [frame_inl_eq_zero _ _ h1, mul_zero]
  · have hpos : 0 < (I t₀).immersion (show x ⟶ y from (s, p₀)) (.inl i) :=
      lt_of_le_of_ne ((I t₀).immersion_nonneg _ i) (Ne.symm h0)
    have hc : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
        permutohedron (dropped x.vertex y.vertex) =>
        ι (w.2.1, w.2.2) (.inl i) + ∑ k, w.1 k * φ k (w.2.1, w.2.2) (.inl i) := by
      have hf : ∀ f : ℝ × (Fin n → ℝ) → FlowSpace d, (∀ (t : unitInterval)
          (p : permutohedron (dropped x.vertex y.vertex)), ContDiffAt ℝ 1 f (t, p)) →
          Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
            permutohedron (dropped x.vertex y.vertex) => f (w.2.1, w.2.2) (.inl i) := fun f hf =>
        (PiLp.continuous_apply 2 (fun _ => ℝ) _).comp
          ((continuous_of_contDiffAt hf).comp continuous_snd)
      exact (hf ι fun t p => (hs t p).1).add (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp continuous_fst).mul (hf (φ k) fun t p => (hs t p).2 k))
    have h1 : 0 < ι (t₀, p₀) (.inl i) + ∑ k, (0 : (Σ i : Fin N, Fin (d i)) → ℝ) k *
        φ k (t₀, p₀) (.inl i) := by
      simpa [← (h t₀ p₀).1] using hpos
    filter_upwards [hc.continuousAt.eventually_const_lt h1] with w hw
    rw [htube w]
    exact ⟨hw.le, fun h2 => absurd h2 hw.ne'⟩

/-- If the derivative of an immersion and the frame are independent at a point, then different
points near the centre of the tube there have different values, for the same parameter. -/
theorem exists_nhds_tube_eq {S : Finset (Fin n)} {ι : ℝ × (Fin n → ℝ) → FlowSpace d}
    {l m : ℕ} {φ : FrameIndex d l m → ℝ × (Fin n → ℝ) → FlowSpace d} {t : ℝ} {p : Fin n → ℝ}
    (hι : ContDiffAt ℝ 1 ι (t, p)) (hφ : ∀ k, ContDiffAt ℝ 1 (φ k) (t, p))
    (h : ∀ τ ∈ tangent S, ∀ b : FrameIndex d l m → ℝ,
      fderiv ℝ ι (t, p) (0, τ) + ∑ k, b k • φ k (t, p) = 0 → τ = 0 ∧ b = 0) :
    ∃ N ∈ 𝓝 ((t, p), (0 : FrameIndex d l m → ℝ)), ∀ z ∈ N, ∀ z' ∈ N, z.1.1 = z'.1.1 →
      z.1.2 - z'.1.2 ∈ tangent S →
      ι z.1 + ∑ k, z.2 k • φ k z.1 = ι z'.1 + ∑ k, z'.2 k • φ k z'.1 → z = z' := by
  set a : (ℝ × (Fin n → ℝ)) × (FrameIndex d l m → ℝ) := ((t, p), 0) with ha
  have h1 : HasStrictFDerivAt (fun z : (ℝ × (Fin n → ℝ)) × (FrameIndex d l m → ℝ) => ι z.1)
      ((fderiv ℝ ι (t, p)).comp (ContinuousLinearMap.fst ℝ _ _)) a :=
    (hι.hasStrictFDerivAt (by norm_num)).comp a hasStrictFDerivAt_fst
  have h2 : ∀ k, HasStrictFDerivAt
      (fun z : (ℝ × (Fin n → ℝ)) × (FrameIndex d l m → ℝ) => z.2 k • φ k z.1)
      (((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (ℝ × (Fin n → ℝ))
        (FrameIndex d l m → ℝ))).smulRight (φ k (t, p))) a := by
    intro k
    have h3 : HasStrictFDerivAt
        (fun z : (ℝ × (Fin n → ℝ)) × (FrameIndex d l m → ℝ) => φ k z.1)
        ((fderiv ℝ (φ k) (t, p)).comp (ContinuousLinearMap.fst ℝ _ _)) a :=
      ((hφ k).hasStrictFDerivAt (by norm_num)).comp a hasStrictFDerivAt_fst
    have h4 : HasStrictFDerivAt
        (fun z : (ℝ × (Fin n → ℝ)) × (FrameIndex d l m → ℝ) => z.2 k)
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (ℝ × (Fin n → ℝ))
          (FrameIndex d l m → ℝ))) a :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FrameIndex d l m => ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (ℝ × (Fin n → ℝ)) (FrameIndex d l m → ℝ))).hasStrictFDerivAt
    have h5 := h4.fun_smul h3
    simpa [ha] using h5
  have h3 := h1.add (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun k _ => h2 k)
  obtain ⟨N, hN, hN'⟩ := exists_nhds_eq_of_sub_mem h3
    (((⊥ : Submodule ℝ ℝ).prod (tangent S)).prod (⊤ : Submodule ℝ (FrameIndex d l m → ℝ)))
    (by
      rintro ⟨⟨c, τ⟩, b⟩ ⟨⟨hc, hτ⟩, -⟩ h0
      obtain rfl : c = 0 := hc
      obtain ⟨rfl, rfl⟩ := h τ hτ b (by simpa using h0)
      rfl)
  exact ⟨N, hN, fun z hz z' hz' h4 h5 h6 => hN' z hz z' hz'
    ⟨⟨sub_eq_zero.2 h4, h5⟩, Submodule.mem_top⟩ h6⟩

/-- A function of a parameter and a morphism is continuous if it is so on every sheet. -/
theorem continuous_of_sheet {T V : Type*} [TopologicalSpace T] [TopologicalSpace V]
    {x y : FlowCategory F} {f : T × (x ⟶ y) → V} (hf : ∀ s : x.Sheet y,
      Continuous fun z : T × permutohedron (dropped x.vertex y.vertex) =>
        f (z.1, (show x ⟶ y from (s, z.2)))) : Continuous f := by
  have : DiscreteTopology (x.Sheet y) := ⟨rfl⟩
  have h1 : Continuous fun w : x.Sheet y × T × permutohedron (dropped x.vertex y.vertex) =>
      f (w.2.1, (show x ⟶ y from (w.1, w.2.2))) :=
    continuous_prod_of_discrete_left.2 hf
  have h2 : Continuous fun z : T × (x.Sheet y × permutohedron (dropped x.vertex y.vertex)) =>
      (z.2.1, z.1, z.2.2) := by fun_prop
  exact h1.comp h2

/-- **Smooth families are tubular.** -/
theorem IsTransverseFamily.isTubular {I : unitInterval → FlowFraming (FlowCategory F) g d}
    (hI : IsTransverseFamily I) (hg : ∀ x y : FlowCategory F, (x ⟶ y) →
      g x = g y + (dropped x.vertex y.vertex).card) : IsTubular I where
  continuous_immersion x y := by
    refine continuous_of_sheet fun s => ?_
    obtain ⟨ι, φ, hs, h⟩ := hI s
    simp only [fun t p => (h t p).1]
    exact continuous_of_contDiffAt fun t p => (hs t p).1
  continuous_frame x y k := by
    refine continuous_of_sheet fun s => ?_
    obtain ⟨ι, φ, hs, h⟩ := hI s
    simp only [fun t p => (h t p).2.1]
    exact continuous_of_contDiffAt fun t p => (hs t p).2 k
  injective_near x y t f := by
    obtain ⟨s, p⟩ := f
    obtain ⟨ι, φ, hs, h⟩ := hI s
    obtain ⟨N, hN, hN'⟩ := exists_nhds_tube_eq (l := g y) (m := g x) (hs t p).1 (φ := fun k => φ k)
      (fun k => (hs t p).2 k) (S := dropped x.vertex y.vertex) fun τ hτ b hb => by
        have h1 := (h t p).2.2.1 τ hτ (extendFrame b) (by rwa [sum_extendFrame])
        refine ⟨h1.1, funext fun k => ?_⟩
        have h2 := h1.2 k k.2.1 k.2.2
        rwa [extendFrame, dif_pos k.2] at h2
    have hd : DiscreteTopology (x.Sheet y) := ⟨rfl⟩
    have hc : Continuous fun w : unitInterval × (x.Sheet y × permutohedron
        (dropped x.vertex y.vertex)) × (FrameIndex d (g y) (g x) → ℝ) =>
          (((w.1 : ℝ), (w.2.1.2 : Fin n → ℝ)), w.2.2) := by fun_prop
    have hs : Continuous fun w : unitInterval × (x.Sheet y × permutohedron
        (dropped x.vertex y.vertex)) × (FrameIndex d (g y) (g x) → ℝ) => w.2.1.1 := by fun_prop
    refine ⟨_, inter_mem (hc.continuousAt.preimage_mem_nhds hN)
      (hs.continuousAt.preimage_mem_nhds ((isOpen_discrete {s}).mem_nhds rfl)), ?_⟩
    rintro r ⟨s₁, p₁⟩ b₁ ⟨s₂, p₂⟩ b₂ ⟨h₁, rfl⟩ ⟨h₂, hs₂⟩ h₁₂
    obtain rfl : s₂ = s₁ := hs₂
    have htube : ∀ (p : permutohedron (dropped x.vertex y.vertex))
        (b : FrameIndex d (g y) (g x) → ℝ), (I r).tube (show x ⟶ y from (s₂, p)) (extendFrame b) =
          ι (r, p) + ∑ k, b k • φ k (r, p) := fun p b => by
      rw [FlowFraming.tube, (h r p).1, (h r p).2.1, sum_extendFrame]
    have h3 := hN' _ h₁ _ h₂ rfl (sub_mem_tangent p₁.2 p₂.2)
      ((htube p₁ b₁).symm.trans (h₁₂.trans (htube p₂ b₂)))
    exact ⟨Prod.ext rfl (Subtype.ext (congrArg (fun z => z.1.2) h3)), congrArg Prod.snd h3⟩
  nonneg_near x y i t f := by
    obtain ⟨s, p⟩ := f
    have hd : DiscreteTopology (x.Sheet y) := ⟨rfl⟩
    have hc : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
        (x.Sheet y × permutohedron (dropped x.vertex y.vertex)) => (w.1, w.2.1, w.2.2.2) := by
      fun_prop
    have hs : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval ×
        (x.Sheet y × permutohedron (dropped x.vertex y.vertex)) => w.2.2.1 := by fun_prop
    have h1 := (hc.tendsto (0, t, (s, p))).eventually (eventually_tube_nonneg_at hI hg s i t p)
    have h2 := hs.continuousAt.preimage_mem_nhds (x := (0, t, (s, p)))
      ((isOpen_discrete {s}).mem_nhds rfl)
    refine (h1.and h2).mono ?_
    rintro ⟨b, r, s', q⟩ ⟨hq, hs'⟩
    obtain rfl : s' = s := hs'
    exact hq

end StatementNotions.KhovanovFlow
