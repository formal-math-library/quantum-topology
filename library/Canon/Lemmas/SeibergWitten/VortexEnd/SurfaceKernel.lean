/-
Solutions of the linearised equation along a surface that no clock sees.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.DualMean
import Canon.Lemmas.SeibergWitten.VortexEnd.CutLines
import Canon.Lemmas.SeibergWitten.VortexEnd.EndArea
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStartExists

/-!
# The kernel of the linearised equation along a surface

Beside a still set there is a surface, in linear tubes. The adjoint of its linearised equation can
be solved on large parts of the surface, up to the fields of finitely many clocks, with a bound that
does not depend on the part. We show that a bounded solution of the linearised equation that no
clock sees is tangent to the surface.

On each part of the surface the norm in mean square of the solution is controlled by the norm near
the ends with many sheets. With a slowly decaying weight the latter tends to zero, as the parts of
the surface grow.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.isTangentOver`
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Finite ι]

/-- The area of the ends with many sheets, at the border of a part of the surface. -/
private theorem StillSet.HasSurface.exists_end_le (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (L : ℝ) : ∃ C : ℝ, ∀ᶠ S : ℝ in atTop, ∀ (r r' ε d : ℝ) (σ' P B : ℝ → Y → ℍ[ℝ])
      (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (φ : ℝ → Y → ℝ),
      let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      IsCurveSetting he u v Ω σ' P B d foot R → IsPositiveMultiple Ω ε σ σ' →
      IsTestField (N.innerPart T k m m' (S + L) r) φ → (∀ t y, φ t y ∈ Icc 0 1) →
      (∀ t y, φ t y ≠ 0 → (t, y) ∉ simpleRegion T (fun _ => 0) m m' (S - 1) r' (3 / 4)) →
      curveIntegral e σ' foot φ ≤ C := by
  obtain ⟨C, hC⟩ := h.toIsSurfaceSection.exists_curveIntegral_le (L + 1)
  have hR (i : ι) := (T i).radius_pos
  choose c S₀ hc hS₀ using fun i => h.exists_le_norm i (3 / 4 * (T i).radius) (by linarith [hR i])
  refine ⟨C, ?_⟩
  have h0 : Tendsto (fun S : ℝ => S + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [h0.eventually hC,
    eventually_all.2 fun i => eventually_gt_atTop (|S₀ i| + 1)] with S h1 h2
  intro r r' ε d σ' P B foot R φ Ω hS hσ hφ hφ1 hφ0
  refine h1 hS (fun p hp => hσ.eq_zero_iff hp) φ hφ.1.continuous hφ1 fun p hp h0 => ?_
  have h3 := (hφ.2.2 hp).1
  refine ⟨h3, ?_⟩
  have h4 : p ∈ ⋃ i, {p : ℝ × Y | p.2 ∈ T i '' {q | ‖q.2‖ ≤ 3 / 4 * (T i).radius} ∧
      (1 < m i ∧ p.1 ≤ -(S - 1) ∨ 1 < m' i ∧ S - 1 ≤ p.1)} := by
    refine closure_minimal (fun q hq => ?_) (isClosed_iUnion_of_finite fun i => ?_) hp
    · by_contra h4
      simp only [mem_iUnion, not_exists] at h4
      refine hφ0 _ _ hq fun i => ⟨fun h => absurd h (by norm_num), fun hi ht hx => ?_,
        fun hi ht hx => ?_⟩ <;> obtain ⟨x, hx, hxq⟩ := hx
      exacts [h4 i ⟨⟨x, hx.out.le, hxq⟩, .inl ⟨hi, ht.le⟩⟩,
        h4 i ⟨⟨x, hx.out.le, hxq⟩, .inr ⟨hi, ht.le⟩⟩]
    · exact (((T i).isClosed_image_le (by linarith [hR i])).preimage continuous_snd).inter
        ((isClosed_const.inter (isClosed_le continuous_fst continuous_const)).union
          (isClosed_const.inter (isClosed_le continuous_const continuous_fst)))
  obtain ⟨i, ⟨q, hq, hqp⟩, h5⟩ := mem_iUnion.1 h4
  have h6 : S₀ i < |p.1| := by
    have h6 := h2 i
    rcases h5 with h5 | h5
    · linarith [le_abs_self (S₀ i), neg_le_abs p.1]
    · linarith [le_abs_self (S₀ i), le_abs_self p.1]
  have h7 : ‖q.2‖ < 1 / 2 * (T i).radius := by
    by_contra! h7
    have h8 := hS₀ i p.1 q h6 (by linarith) hq
    rw [hqp, (hσ.eq_zero_iff (interior_subset h3)).1 h0, norm_zero] at h8
    exact (hc i).not_ge h8
  obtain ⟨-, h8, h9⟩ := (interior_subset h3).1 i
  refine ⟨i, ⟨q, h7, hqp⟩, h5.imp (fun h5 => ⟨h5.1, ?_, ?_⟩) fun h5 => ⟨h5.1, ?_, ?_⟩⟩
  · by_contra! h10
    exact h8 h5.1 (by linarith) ⟨q, h7, hqp⟩
  · linarith
  · linarith
  · by_contra! h10
    exact h9 h5.1 (by linarith) ⟨q, h7, hqp⟩

/-- **One part of the surface**: a solution that no clock sees is small in mean square if it is
small where the part ends. -/
private theorem StillSet.HasSurface.normalMean_le [Fintype J]
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hZ : ∀ p ∈ Z, ∀ i t, T i (t, 0) ≠ p.2)
    (hN : N.IsSlow 1) {χ : J → Y → ℝ} (hχ : N.AreCutoffs (1 / 4) χ) {X : ℝ × Y → ℍ[ℝ]}
    (hM : ∃ M, ∀ p, ‖X p‖ ≤ M)
    (hX : IsNormalSolutionOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X)
    {S L r ε d K : ℝ} {σ' P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
    {W : Set Y} {Z₁ Z₂ : Set (ℝ × Y)} (hr : 0 < r) (hrT : ∀ i, r < (T i).radius)
    (hS : IsCurveSetting he u v (simpleRegion T k m m' (S + L) r (1 / 2) \
      {p | p.2 ∈ interior N.carrier}) σ' P B d foot R)
    (hσ : IsPositiveMultiple (simpleRegion T k m m' (S + L) r (1 / 2) \
      {p | p.2 ∈ interior N.carrier}) ε σ σ')
    (hI : N.HasInverse χ v T k m m' b η S 0 L r σ' P B d foot W Z₁ Z₂ K)
    (hb : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i))
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) {C : Set (ℝ × Y)} (hC : IsCompact C)
    (hCG : C ⊆ N.innerPart T k m m' (S + L) r) (hqC : ∀ (i : Fin n) (x : ℝ → Y → ℍ[ℝ]),
      Continuous (fun p : ℝ × Y => x p.1 p.2) →
      (∀ p ∈ C, σ' p.1 p.2 = 0 → x p.1 p.2 = derivMap e σ' p (X p)) →
        curveIntegral e σ' foot (fun t y => ⟪clockNormal he u v σ' (b i) (η i) t y, x t y⟫) = 0)
    {g : J → ℝ × ℝ → ℂ} (hg : ∀ j, ContinuousOn (g j)
      (univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}))
    (hgX : ∀ j t x, ∃ c, (N.chart j).frame (c, g j (t, x)) = X (t, (N.chart j).toFun (x, 0)))
    {β : ℝ → ℝ} {γ : ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ t, 0 ≤ β t) (hγ : 0 < γ)
    (hβγ : ∀ t, |deriv β t| ≤ γ * β t) (hβi : Integrable fun t => β t ^ 2)
    (hγK : 8 * γ * (|K| + 1) ≤ 1) (hβ1 : ∀ p ∈ C, β p.1 = 1)
    (hl : ∀ j, ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
      (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤
        (1 / 4) ^ 2 * ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2)
    {δ : ℝ} (hδ : ∀ φ : ℝ → Y → ℝ, IsTestField (N.innerPart T k m m' (S + L) r) φ →
      (∀ t y, φ t y ∈ Icc 0 1) →
      (∀ t y, φ t y ≠ 0 → (t, y) ∉ simpleRegion T (fun _ => 0) m m' (S - 1) r (3 / 4)) →
        normalMean e σ' foot X (fun t y => φ t y * β t) ≤ δ) :
    (∀ ψ : ℝ → Y → ℝ, IsTestField (N.innerPart T k m m' (S + L) r) ψ → (∀ t y, ψ t y ∈ Icc 0 1) →
      normalMean e σ' foot X (fun t y => ψ t y * β t) ≤ 4 * δ) ∧
    ∀ j, ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
      (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤ δ ^ 2 := by
  set G := N.innerPart T k m m' (S + L) r
  have hG := h.isSurfacePart hZ hσ
  have hGV (p : ℝ × Y) (hp : p ∈ G) : p.2 ∉ V := fun h1 =>
    (interior_subset hp.1).2 (h.subset_interior h1)
  -- the supremum of the means
  obtain ⟨M₀, hM₀⟩ := exists_normalMean_le hS hX hG hM hβ hγ hβγ hβi
  let s : Set ℝ := {x | ∃ ψ : ℝ → Y → ℝ, IsTestField G ψ ∧ (∀ t y, ψ t y ∈ Icc 0 1) ∧
    normalMean e σ' foot X (fun t y => ψ t y * β t) = x}
  have hs : BddAbove s := ⟨M₀, by rintro _ ⟨ψ, h1, h2, rfl⟩; exact hM₀ ψ h1 h2⟩
  have h0 : IsTestField G fun _ _ => (0 : ℝ) :=
    ⟨contMDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hm (ψ : ℝ → Y → ℝ) (h1 : IsTestField G ψ) (h2 : ∀ t y, ψ t y ∈ Icc 0 1) :
      normalMean e σ' foot X (fun t y => ψ t y * β t) ≤ sSup s := le_csSup hs ⟨ψ, h1, h2, rfl⟩
  obtain ⟨h1, h2⟩ := h.normalMean_line_le hN hS hX hM hG hGV (by norm_num) hχ
    (fun j x hx t => h.mem_innerPart (.inr (mem_iUnion.2 ⟨j, _, subset_closure hx.1.1, rfl⟩))
      (hχ.notMem_carrier hx) hrT t) hg hgX hβ hβ0 hβi hl hm
  have key : sSup s ≤ 4 * δ := by
    obtain ⟨κ, hκ, hκ1, hκS, hκ0⟩ := exists_simpleRegion_cutoff he (T := T) (fun _ => 0) m m'
      (S := S - 1) (S' := S - 1 / 2) (r := r) (r' := r / 2) (a := 3 / 4) (a' := 2 / 3) (by linarith)
        (by linarith) hrT (by norm_num) (by norm_num)
    have hχs (y : Y) : ∑ j, χ j y ∈ Icc 0 1 := by
      rcases (N.sum_eq (y := y) (f := fun j => χ j y) fun j hj =>
        hχ.tsupport_subset j (subset_tsupport _ hj)).1 with h3 | ⟨j, h3⟩
      exacts [h3.symm ▸ ⟨le_rfl, zero_le_one⟩, h3.symm ▸ hχ.mem_Icc j y]
    have hsum : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ∑ j, χ j y := .sum fun j _ => hχ.contMDiff j
    have h3 : sSup s ≤ 3 / 4 * sSup s + δ := by
      refine csSup_le ⟨_, _, h0, fun _ _ => by simp, rfl⟩ ?_
      rintro _ ⟨ψ, hψ, hψ1, rfl⟩
      have h4 : IsTestField G fun t y => ψ t y * ((1 - ∑ j, χ j y) * κ t y) :=
        hψ.mul_of_contMDiff (((contMDiff_const.sub hsum).comp contMDiff_snd).mul hκ.contMDiff)
      have h5 : IsTestField G fun t y => ψ t y * (1 - κ t y) :=
        hψ.mul_of_contMDiff (contMDiff_const.sub hκ.contMDiff)
      have hβs : IsSmoothFunctionFamily fun t (_ : Y) => β t := hβ.contMDiff.comp contMDiff_fst
      have hκ' (t : ℝ) (y : Y) : 1 - κ t y ∈ Icc 0 1 :=
        ⟨sub_nonneg.2 (hκ1 t y).2, sub_le_self _ (hκ1 t y).1⟩
      have hχ' (y : Y) : 1 - ∑ j, χ j y ∈ Icc 0 1 :=
        ⟨sub_nonneg.2 (hχs y).2, sub_le_self _ (hχs y).1⟩
      have hmul {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : x * y ∈ Icc 0 1 :=
        ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
      have h6 := normalMean_le_sum hS hX hG (χ := ![
        fun t y => ψ t y * ((1 - ∑ j, χ j y) * κ t y) * β t,
        fun t y => ψ t y * ((∑ j, χ j y) * β t), fun t y => ψ t y * (1 - κ t y) * β t]) (fun i => by
          fin_cases i
          exacts [h4.mul_of_contMDiff hβs, hψ.mul_of_contMDiff ((hsum.comp contMDiff_snd).mul hβs),
            h5.mul_of_contMDiff hβs])
          (ψ := fun t y => ψ t y * β t) (hψ.mul_of_contMDiff hβs) fun t y _ => ?_
      · simp only [Fin.sum_univ_three, Matrix.cons_val] at h6
        have h7 := h2 ψ hψ hψ1
        have h8 := hδ _ h5 (fun t y => hmul (hψ1 t y) (hκ' t y)) fun t y h8 h9 => h8 (by
          rw [show κ t y = 1 from hκS (t, y) h9, sub_self, mul_zero])
        have hz (p : ℝ × Y)
            (hp : p ∈ tsupport fun p : ℝ × Y => ψ p.1 p.2 * ((1 - ∑ j, χ j p.2) * κ p.1 p.2))
            (h0 : σ' p.1 p.2 = 0) : p ∈ Z₁ := by
          have h9 := h4.2.2 hp
          have h10 (j : J) : ¬∀ᶠ y in 𝓝 p.2, χ j y = 1 := fun h10 => by
            refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
            filter_upwards [continuousAt_snd.eventually h10] with q hq
            have h11 : ∑ j, χ j q.2 = 1 := (hχs q.2).2.antisymm (hq ▸ Finset.single_le_sum
              (f := fun j => χ j q.2) (fun i _ => (hχ.mem_Icc i q.2).1) (Finset.mem_univ j))
            simp [h11]
          have h11 : p ∈ simpleRegion T (fun _ => 0) m m' (S - 1 / 2) (r / 2) (2 / 3) :=
            closure_minimal (s := Function.support fun p : ℝ × Y =>
              ψ p.1 p.2 * ((1 - ∑ j, χ j p.2) * κ p.1 p.2)) (fun q hq => hκ0 q
                ((hκ1 _ _).1.lt_of_ne' fun h => hq (by simp [h]))) (isClosed_simpleRegion he _ _ _ _
                  (fun i => by linarith [hrT i]) (by norm_num)) hp
          have hhalf (i : ι) : (T i).image (1 / 2 * (T i).radius) ⊆
              (T i).image (2 / 3 * (T i).radius) :=
            image_mono fun q (hq : ‖q.2‖ < 1 / 2 * (T i).radius) =>
              show ‖q.2‖ < _ by linarith [(T i).radius_pos]
          refine hI.mem p h0 (fun i => ⟨((interior_subset h9.1).1 i).1,
            fun hi ht hp => (h11 i).2.1 hi (by linarith) (hhalf i hp),
            fun hi ht hp => (h11 i).2.2 hi (by linarith) (hhalf i hp)⟩) (fun h12 => ?_) h10
          obtain ⟨j, hj⟩ := hχ.exists_eventually_eq p.2 h12 fun h13 =>
            h.toIsContinued.notMem_core (hGV p h9) ((hσ.eq_zero_iff (interior_subset h9.1)).1 h0)
              (interior_subset h13)
          exact h10 j hj
        obtain ⟨ψ', h9, h10, h11⟩ := normalMean_le_of_isDualSolvable hS hX hG hI.subset
          ⟨hI.isClosed, hI.subset_interior⟩ (fun i => ⟨isTestField_clockNormal
            hS.isNormalSection.contMDiff (contMDiff_direction he u hS.contMDiff_field
              hS.field_ne_zero) hS.contMDiff (hb i).1 (hb i).2 (hη i), fun t y h0 hi =>
                (hI.mem_of_clockNormal_ne_zero (t, y) h0 i hi).1.1⟩)
          hI.isDualSolvable hC hCG hqC hβ hγ.le hβγ hγK hβ1 h4
            (fun t y => hmul (hψ1 t y) (hmul (hχ' y) (hκ1 t y))) hz
        linarith [hm ψ' h9 h10]
      · simp only [Fin.sum_univ_three, Matrix.cons_val]
        have h7 := hβ0 t
        rw [abs_of_nonneg (mul_nonneg (hψ1 t y).1 h7), abs_of_nonneg (mul_nonneg
          (hmul (hψ1 t y) (hmul (hχ' y) (hκ1 t y))).1 h7), abs_of_nonneg (mul_nonneg (hψ1 t y).1
            (mul_nonneg (hχs y).1 h7)), abs_of_nonneg (mul_nonneg
              (hmul (hψ1 t y) (hκ' t y)).1 h7)]
        nlinarith [mul_nonneg (mul_nonneg (hψ1 t y).1 h7) (mul_nonneg (hχs y).1 (hκ' t y).1)]
    linarith
  refine ⟨fun ψ h3 h4 => (hm ψ h3 h4).trans key, fun j => (h1 j).trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) ((Real.sqrt_nonneg _).trans
    (hm _ h0 fun _ _ => by simp))) (by linarith) 2

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hZ : ∀ p ∈ Z, ∀ i t, T i (t, 0) ≠ p.2)
  (hN : N.IsSlow (1 / 10)) {χ : J → Y → ℝ} (hχ : N.AreCutoffs (1 / 4) χ) {q : ℕ}
  {b : Fin q → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i))
  {η : Fin q → Y → Fin 3 → ℝ} (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) {K : ℝ}
  {Ψ : Fin q → ℂ × ℂ → ℝ × Y} {J' : Fin q → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  (hΨ : ∀ i, MovingPath.IsAxisChart he (N.unitField v) K (N.surface V Z) (Ψ i) (J' i) ∧
    MapsTo (Ψ i) (ball 0 2) (univ ×ˢ N.offZeros T) ∧
      tsupport (b i) ×ˢ tsupport (η i) ⊆ Ψ i '' ball 0 1 ∧ Disjoint (tsupport (η i)) N.domain)
  (hi : N.IsInvertible χ v T k m m' σ b η) {X : ℝ × Y → ℍ[ℝ]} (hX : ∃ M, ∀ p, ‖X p‖ ≤ M)
  (hX' : IsNormalSolutionOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X)
  (h0 : ∀ i, clockVariation he (N.unitField v) (b i) (η i) (Ψ i) X = 0)

include hu hu0 h hZ hN hχ hb hη hΨ hi hX hX' h0

/-- **Solutions that no clock sees** are small in mean square, on large parts of the surface. -/
private theorem exists_isSurfacePart [Fintype J] {g : J → ℝ × ℝ → ℂ} (hg : ∀ j, ContinuousOn (g j)
      (univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}))
    (hgX : ∀ j t x, ∃ c, (N.chart j).frame (c, g j (t, x)) = X (t, (N.chart j).toFun (x, 0)))
    (hl : ∀ j, ∃ γ > 0, ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t, |deriv β t| ≤ γ * β t) →
      (Integrable fun t => β t ^ 2) →
        ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
          (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤
            (1 / 4) ^ 2 * ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 0 < β t) ∧ (Integrable fun t => β t ^ 2) ∧
      ∀ Q : Set (ℝ × Y), IsCompact Q → (∀ p ∈ Q, p.2 ∉ N.carrier ∧ ∀ i t, T i (t, 0) ≠ p.2) →
      ∀ ε > 0,
      ∃ (Ω G : Set (ℝ × Y)) (σ' P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y)
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), IsCurveSetting he u v Ω σ' P B d foot R ∧
        IsSurfacePart v (N.unitField v) Ω σ' (N.surface V Z) (N.offZeros T) G ∧ Q ⊆ G ∧
        (∀ ψ : ℝ → Y → ℝ, IsTestField G ψ → (∀ t y, ψ t y ∈ Icc 0 1) →
          normalMean e σ' foot X (fun t y => ψ t y * β t) ≤ ε) ∧
        ∀ j, ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
          (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤ ε := by
  obtain ⟨K₀, l₁, hi⟩ := hi
  obtain ⟨M, hM⟩ := hX
  choose γ' hγ' hl using hl
  set L := max l₁ 0
  have hN1 : N.IsSlow 1 := hN.mono (by norm_num)
  obtain ⟨γ, ⟨hγK, hγj⟩, hγ⟩ : ∃ γ : ℝ, (8 * γ * (|K₀| + 1) ≤ 1 ∧ ∀ j, γ ≤ γ' j) ∧ 0 < γ := by
    have h1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, 8 * γ * (|K₀| + 1) ≤ 1 := mem_nhdsWithin_of_mem_nhds
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const one_pos)
    exact ((h1.and (eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (hγ' j)))).and self_mem_nhdsWithin).exists
  -- the clocks
  let C : Set (ℝ × Y) := ⋃ i, tsupport (b i) ×ˢ tsupport (η i)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (hb i).2.isCompact.prod (isClosed_tsupport (η i)).isCompact
  have hCN (p : ℝ × Y) (hp : p ∈ C) : p.2 ∉ N.carrier ∧ ∀ i t, T i (t, 0) ≠ p.2 := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨-, h1, h2, h3⟩ := hΨ i
    obtain ⟨x, hx, rfl⟩ := h2 hi
    exact ⟨fun h4 => disjoint_left.1 h3 hi.2 (N.carrier_subset_domain h4),
      (h1 (ball_subset_ball one_le_two hx)).2.2⟩
  obtain ⟨R₀, hR₀⟩ := (hC.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨β, hβ, hβ0, hβγ, hβi, hβ1, C₁, hC₁⟩ := exists_slowWeight hγ R₀
  obtain ⟨C₂, hC₂⟩ := h.exists_end_le L
  refine ⟨β, hβ, hβ0, hβi, fun Q hQ hQN ε hε => ?_⟩
  obtain ⟨S₁, r₁, hr₁, h1⟩ := N.exists_subset_innerPart (k := k) (m := m) (m' := m') (hQ.union hC)
    fun p hp => hp.elim (hQN p) (hCN p)
  obtain ⟨S₂, h2⟩ := h.exists_isCurveSetting hu hu0 hN1 (l := L) one_pos
  obtain ⟨S₃, h3⟩ := hi 0 L le_rfl (by simp [L])
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ > 0, 4 * δ ≤ ε ∧ δ ≤ 1 :=
    ⟨min (ε / 4) 1, by positivity, by linarith [min_le_left (ε / 4) 1], min_le_right _ _⟩
  have h5 : ∀ᶠ S : ℝ in atTop, (M * (C₁ * (1 + (S - 1) ^ 2)⁻¹)) ^ 2 * |C₂| ≤ δ ^ 2 := by
    have h5 : Tendsto (fun S : ℝ => 1 + (S - 1) ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    have h6 := (((tendsto_inv_atTop_zero.comp h5).const_mul C₁).const_mul M).pow 2
    refine (h6.mul_const |C₂|).eventually_le_const ?_
    simpa using pow_pos hδ 2
  obtain ⟨S, ⟨⟨hS₁, hS₂, hS₃, hS⟩, h4⟩, h5⟩ := ((((eventually_ge_atTop (S₁ - L)).and
    ((eventually_ge_atTop S₂).and ((eventually_ge_atTop S₃).and (eventually_ge_atTop 1)))).and
      hC₂).and h5).exists
  obtain ⟨r₂, hr₂, h2⟩ := h2 S hS₂
  obtain ⟨r₃, hr₃, h3⟩ := h3 S hS₃
  obtain ⟨r, ⟨hrr₁, hrr₂, hrr₃, hrT⟩, hr⟩ : ∃ r : ℝ, (r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧
      ∀ i, r < (T i).radius) ∧ 0 < r := by
    have hle {x : ℝ} (hx : 0 < x) : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ x :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx)
    exact (((hle hr₁).and ((hle hr₂).and ((hle hr₃).and (eventually_all.2 fun i =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (T i).radius_pos))))).and self_mem_nhdsWithin).exists
  obtain ⟨σ', P, B, d, foot, R, h6, h7⟩ := h2 r hr hrr₂
  obtain ⟨W, Z₁, Z₂, h8⟩ := h3 r 1 d σ' P B foot R hr hrr₃ h6 h7
  have h9 := h1 (S + L) r (by linarith) hrr₁
  have hG := h.isSurfacePart hZ h7
  have hqC (i : Fin q) (x : ℝ → Y → ℍ[ℝ]) (hx : Continuous fun p : ℝ × Y => x p.1 p.2)
      (hxC : ∀ p ∈ C, σ' p.1 p.2 = 0 → x p.1 p.2 = derivMap e σ' p (X p)) : curveIntegral e σ' foot
        (fun t y => ⟪clockNormal he u v σ' (b i) (η i) t y, x t y⟫) = 0 := by
    have hCi {p : ℝ × Y} (hp : p ∈ tsupport (b i) ×ˢ tsupport (η i)) : p ∈ C := mem_iUnion.2 ⟨i, hp⟩
    have hCG {p : ℝ × Y} (hp : p ∈ tsupport (b i) ×ˢ tsupport (η i)) := h9 (.inr (hCi hp))
    have h10 := clockVariation_eq_curveIntegral h6 (hΨ i).1 (hb i).1 (hb i).2 (hη i) (hΨ i).2.2.1
      (fun p hp => ⟨hG.mem_iff p (hCG hp), fun _ => ⟨hG.subset (hCG hp), hG.field_eq p (hCG hp)⟩⟩)
        hx fun p hp hpZ => hxC p (hCi hp) ((hG.mem_iff p (hCG hp)).1 hpZ)
    linarith [h0 i]
  have hend (φ : ℝ → Y → ℝ) (hφ : IsTestField (N.innerPart T k m m' (S + L) r) φ)
      (hφ1 : ∀ t y, φ t y ∈ Icc 0 1) (hφ0 : ∀ t y, φ t y ≠ 0 →
        (t, y) ∉ simpleRegion T (fun _ => 0) m m' (S - 1) r (3 / 4)) :
      normalMean e σ' foot X (fun t y => φ t y * β t) ≤ δ := by
    have h10 := normalMean_sq_le h6 hX' hG hM
      (hφ.mul_of_contMDiff (f := fun t _ => β t) (hβ.contMDiff.comp contMDiff_fst)) hφ
        (c := (M * (C₁ * (1 + (S - 1) ^ 2)⁻¹)) ^ 2) fun t y _ => ?_
    · refine (sq_le_sq₀ (Real.sqrt_nonneg _) hδ.le).1 (h10.trans ((mul_le_mul_of_nonneg_left
        ((h4 r r 1 d σ' P B foot R φ h6 h7 hφ hφ1 hφ0).trans (le_abs_self C₂)) (sq_nonneg _)).trans
          h5))
    · by_cases h11 : φ t y = 0
      · simp [h11]
      have h12 : S - 1 ≤ |t| := by
        by_contra! h12
        obtain ⟨h13, h14⟩ := abs_lt.1 h12
        exact hφ0 t y h11 fun i => ⟨fun h => absurd h (by norm_num),
          fun _ h => absurd h h13.not_gt, fun _ h => absurd h h14.not_gt⟩
      have h13 : 0 ≤ C₁ := by simpa using (hβ0 0).le.trans (hC₁ 0)
      have h14 : (S - 1) ^ 2 ≤ t ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (sub_nonneg.2 hS) h12 2
      have h15 : β t ≤ C₁ * (1 + (S - 1) ^ 2)⁻¹ := (hC₁ t).trans (by gcongr)
      have h16 : (M * β t) ^ 2 ≤ (M * (C₁ * (1 + (S - 1) ^ 2)⁻¹)) ^ 2 := by
        rw [mul_pow, mul_pow M]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hβ0 t).le h15 2) (sq_nonneg M)
      refine le_trans (le_of_eq (by ring : _ = (M * β t) ^ 2 * φ t y ^ 2)) (mul_le_mul h16
        (pow_le_of_le_one (hφ1 t y).1 (hφ1 t y).2 two_ne_zero) (sq_nonneg _) (sq_nonneg _))
  obtain ⟨h10, h11⟩ := h.normalMean_le hZ hN1 hχ ⟨M, hM⟩ hX' hr hrT h6 h7 h8 hb hη hC
    (subset_union_right.trans h9) hqC hg hgX hβ (fun t => (hβ0 t).le) hγ hβγ hβi
      hγK (fun p hp => hβ1 _ (hR₀ _ ⟨p, hp, rfl⟩)) (fun j => hl j β hβ (fun t => (hβγ t).trans
        (mul_le_mul_of_nonneg_right (hγj j) (hβ0 t).le)) hβi) hend
  exact ⟨_, _, σ', P, B, d, foot, R, h6, hG, subset_union_left.trans h9,
    fun ψ h12 h13 => (h10 ψ h12 h13).trans hδε, fun j => (h11 j).trans (by nlinarith)⟩

/-- **The kernel**: a bounded solution of the linearised equation along the surface that no clock
sees is tangent, if the adjoint equation can be solved up to the clocks. -/
theorem StillSet.HasSurface.isTangentOver [Finite J] :
    IsTangentOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X := by
  have := Fintype.ofFinite J
  choose g hg hgX hl using fun j => h.exists_lineFunction hN hχ hX hX' j
  obtain ⟨β, hβ, hβ0, hβi, key⟩ :=
    exists_isSurfacePart hu hu0 h hZ hN hχ hb hη hΨ hi hX hX' h0 hg hgX hl
  have hN1 : N.IsSlow 1 := hN.mono (by norm_num)
  intro p hp hpO
  by_cases hpN : p.2 ∈ N.carrier
  · -- on a line
    have hcore : p.2 ∉ interior N.core := fun h1 => by
      rcases hp with ⟨h2, hV⟩ | ⟨j, t, ht, hl, hty⟩
      · exact h.toIsContinued.notMem_core hV ((h.isMovingSectionAt p
          hV).eventually_eq_zero_iff.self_of_nhds.2 (.inl h2)) (interior_subset h1)
      · exact N.notMem_core ht hl (hty ▸ interior_subset h1)
    obtain ⟨j, hj⟩ := hχ.exists_eventually_eq p.2 hpN hcore
    obtain ⟨x, hx, hxp⟩ := hχ.tsupport_subset j (subset_tsupport _ (by
      rw [Function.mem_support, hj.self_of_nhds]
      exact one_ne_zero))
    obtain ⟨h1, h2⟩ := (h.mem_surface_iff hx (by simpa using (hN1 j).1 x.1) p.1).1 (by rwa [hxp])
    obtain ⟨x, z⟩ := x
    obtain rfl : z = 0 := h1
    have h3 : g j (p.1, x) = 0 := by
      obtain ⟨M, hM⟩ := hX
      refine (N.chart j).eq_zero_of_integral_le (hg j) ((N.chart j).norm_le_of_frame_eq hM (hgX j))
        hβ.continuous hβi (hχ.contMDiff j).continuous (hχ.mem_Icc j)
        (le_of_forall_pos_le_add fun ε hε => ?_) hx h2 ?_
      · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, h4⟩ := key ∅ isCompact_empty (by simp) ε hε
        exact (h4 j).trans_eq (zero_add ε).symm
      · rw [hxp, hj.self_of_nhds, one_mul]
        exact (hβ0 _).ne'
    obtain ⟨c, hc⟩ := hgX j p.1 x
    obtain ⟨r, ⟨K, J', h4⟩, hr⟩ := ((h.eventually_isAxisChart hx h2 fun t => by
      simpa using (hN1 j).1 t).and self_mem_nhdsWithin).exists
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
    refine ⟨K, _, J', (r : ℂ)⁻¹ * c, ?_, h4 p.1, ?_⟩
    · simp [FlatChart.lineBox, hxp]
    · have h5 := (N.chart j).closure_subset (subset_closure hx)
      rw [(N.chart j).boxQuaternion_lineBox (by simpa using h5), smul_apply, ← map_smul]
      rw [h3, hxp] at hc
      simpa [hr0] using hc
  · obtain ⟨K, Φ, J', -, rfl, hΦ, -⟩ := hX' p hp hpO
    -- a cut-off function near the point
    have h1 : IsOpen (Φ '' ball 0 1 ∩ {p : ℝ × Y | p.2 ∉ N.carrier ∧ ∀ i t, T i (t, 0) ≠ p.2}) :=
      (hΦ.isBox.isOpen_image isOpen_ball isOpen_ball (ball_subset_ball one_le_two)).inter
        (N.isOpen_offCores T)
    obtain ⟨ψ, hψs, hψ1, h2, Q, hQ, hQO, hψ0⟩ := LargeField.exists_cutoff h1
      (isCompact_singleton (x := Φ 0)) (singleton_subset_iff.2 ⟨⟨0, by simp, rfl⟩, hpN, hpO.2⟩)
    have h3 : (tsupport fun p : ℝ × Y => ψ p.1 p.2) ⊆ Q :=
      closure_minimal (fun p hp => by_contra fun h => hp (hψ0 p h)) hQ.isClosed
    have hψ {G : Set (ℝ × Y)} (hG : Q ⊆ G) : IsTestField G ψ :=
      ⟨hψs, hQ.of_isClosed_subset isClosed_closure h3, h3.trans hG⟩
    have hψβ {G : Set (ℝ × Y)} (hG : Q ⊆ G) : IsTestField G fun t y => ψ t y * β t :=
      (hψ hG).mul_of_contMDiff (f := fun t _ => β t) (hβ.contMDiff.comp contMDiff_fst)
    have hs : (tsupport fun p : ℝ × Y => ψ p.1 p.2 * β p.1) ⊆ Φ '' ball 0 1 :=
      tsupport_mul_subset_left.trans (h3.trans fun p hp => (hQO hp).1)
    obtain ⟨_, _, σ', _, _, _, foot, _, h4, h5, h6, -, -⟩ :=
      key Q hQ (fun p hp => (hQO hp).2) 1 one_pos
    have hm : normalMean e σ' foot X (fun t y => ψ t y * β t) ^ 2 ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨_, _, _, _, _, _, _, _, h7, h8, h9, h10, -⟩ :=
          key Q hQ (fun p hp => (hQO hp).2) (√ε) (Real.sqrt_pos.2 hε)
        rw [normalMean_sq_eq_of_isAxisChart h4 hX' h5 hX hΦ (hψβ h6) hs,
          ← normalMean_sq_eq_of_isAxisChart h7 hX' h8 hX hΦ (hψβ h9) hs, zero_add]
        exact (Real.le_sqrt (Real.sqrt_nonneg _) hε.le).1 (h10 ψ (hψ h9) hψ1)
    obtain ⟨a, ha⟩ := exists_boxQuaternion_eq h4 hX' h5 hX hΦ (hψβ h6) hs (mul_ne_zero (by
      rw [show ψ (Φ 0).1 (Φ 0).2 = 1 from h2 _ rfl]
      exact one_ne_zero) (hβ0 _).ne') (sq_eq_zero_iff.1 (hm.antisymm (sq_nonneg _)))
    exact ⟨K, Φ, J', a, rfl, hΦ, ha⟩

end SeibergWitten.VortexEnd
