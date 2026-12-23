/-
The speed of the sheets of a disc over the pages, for all times.
-/
import Mathlib.Analysis.Complex.Schwarz
import Canon.Lemmas.FloerAnalysis.GenericCurves.Sheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlan
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGraph

/-!
# The speed of the sheets of a disc

Over a closed part of the strip on which the tuples of a disc consist of different points, off the
basepoint, the surface of the disc consists of graphs over the strip. Their speed has a bound for
all times, since the disc has limits at the two ends. For the same reason the points stay away from
the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.induction_on`: properties of closed parts of the strip.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_norm_tangent_le`: the speed of the surface.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_goodPart`: the points are not near the short orbit.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}

/-- The sheets of a disc near a tuple of different points. -/
theorem exists_sheetCoordinate {s₀ : SymmetricProductSpace S g} {z₀ : S} (hs : (points s₀).Nodup)
    (hz : z₀ ∉ points s₀) {ρ : OpenPartialHomeomorph S ℂ → ℂ → ℝ}
    (hρ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ z ∈ φ.target, φ.symm z ≠ z₀ → 0 < ρ φ z) :
    ∃ (φ : Fin g → OpenPartialHomeomorph S ℂ) (y : Fin g → ℂ), (∀ j,
      φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ y j ∈ (φ j).target ∧ (φ j).symm (y j) ≠ z₀) ∧
      ∃ N ∈ 𝓝 s₀, ∀ r > 0, ∀ {q : ℂ → SymmetricProductSpace S g} {ζ : ℂ},
        (∀ ζ' ∈ ball ζ r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ' ∧ q ζ' ∈ N) →
        ∀ {s : ℂ → S}, ContinuousAt s ζ → (∀ᶠ ζ' in 𝓝 ζ, s ζ' ∈ points (q ζ')) →
        ∃ (j : Fin g) (f : ℂ → ℂ), DifferentiableAt ℂ f ζ ∧ f ζ ∈ ball (y j) (ρ (φ j) (y j)) ∧
          ‖deriv f ζ‖ ≤ 2 * ρ (φ j) (y j) / r ∧ s =ᶠ[𝓝 ζ] fun ζ => (φ j).symm (f ζ) := by
  obtain ⟨φ, c, r₀, hφ, hev⟩ := exists_discs hs hz
  let Q (j : Fin g) (s : SymmetricProductSpace S g) : ℂ :=
    c j + coordinate (φ j) (c j) (r₀ j) s
  have hQt {j : Fin g} {s : SymmetricProductSpace S g} (h : s ∈ onePoint (φ j) (c j) (r₀ j) g) :
      Q j s ∈ (φ j).target :=
    (hφ j).2 (by simpa [Q, mem_closedBall_iff_norm] using (symm_add_coordinate_mem h).1.le)
  have hQc {j : Fin g} {s : SymmetricProductSpace S g} (h : s ∈ onePoint (φ j) (c j) (r₀ j) g) :
      ContMDiffAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ) ω (Q j) s :=
    contMDiffAt_const.add ((contMDiffOn_coordinate (hφ j).1 (hφ j).2).contMDiffAt
      ((isOpen_onePoint (hφ j).2).mem_nhds h))
  obtain ⟨-, -, h1, -⟩ := hev.self_of_nhds
  have h2 (j : Fin g) : (φ j).symm (Q j s₀) ≠ z₀ := fun h =>
    hz (h ▸ (symm_add_coordinate_mem (h1 j)).2)
  refine ⟨φ, fun j => Q j s₀, fun j => ⟨(hφ j).1, hQt (h1 j), h2 j⟩, _,
    hev.and (eventually_all.2 fun j => (hQc (h1 j)).continuousAt.eventually
      (ball_mem_nhds _ (hρ _ (hφ j).1 _ (hQt (h1 j)) (h2 j)))), fun r hr {q ζ} hq {s} hs hsq => ?_⟩
  have h3 {ζ' : ℂ} (hζ' : ζ' ∈ ball ζ r) := (hq ζ' hζ').2
  have h4 (j : Fin g) : DifferentiableOn ℂ (fun ζ => Q j (q ζ)) (ball ζ r) := fun ζ' hζ' =>
    ((((hQc ((h3 hζ').1.2.2.1 j)).comp ζ' (hq ζ' hζ').1).contDiffAt).differentiableAt
      (by simp)).differentiableWithinAt
  have h5 := mem_ball_self (x := ζ) hr
  obtain ⟨h6, h7, h8, h9⟩ := (h3 h5).1
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (h9 ▸ hsq.self_of_nhds)
  refine ⟨j, fun ζ => Q j (q ζ), (h4 j).differentiableAt (isOpen_ball.mem_nhds h5), (h3 h5).2 j,
    ?_, ?_⟩
  · refine norm_deriv_le_div_of_mapsTo_ball (h4 j) (fun ζ' hζ' => ?_) hr
    have := dist_triangle_right (Q j (q ζ')) (Q j (q ζ)) (Q j s₀)
    have h10 : dist (Q j (q ζ')) (Q j s₀) < _ := (h3 hζ').2 j
    have h11 : dist (Q j (q ζ)) (Q j s₀) < _ := (h3 h5).2 j
    exact mem_closedBall.2 (by linarith)
  · have h10 (i : Fin g) : ContinuousAt (fun ζ => (φ i).symm (Q i (q ζ))) ζ :=
      ((φ i).continuousAt_symm (hQt (h8 i))).comp (f := fun ζ => Q i (q ζ))
        ((h4 i).differentiableAt (isOpen_ball.mem_nhds h5)).continuousAt
    have h11 (i : Fin g) : ∀ᶠ ζ' in 𝓝 ζ, i ≠ j → s ζ' ≠ (φ i).symm (Q i (q ζ')) := by
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · refine ((hs.prodMk (h10 i)).eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds
          fun h => hij ?_)).mono fun _ h _ => h
        exact Multiset.inj_on_of_nodup_map (h9 ▸ h7) _ (Finset.mem_univ_val _) _
          (Finset.mem_univ_val _) ((mem_diagonal_iff.1 h).symm.trans hj.symm)
    filter_upwards [eventually_all.2 h11, hsq, isOpen_ball.mem_nhds h5] with ζ' k1 k2 k3
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ((h3 k3).1.2.2.2 ▸ k2)
    by_cases hij : i = j
    · exact hij ▸ hi.symm
    · exact absurd hi.symm (k1 i hij)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **The speed of a sheet** in the pages, near a tuple of different points. -/
theorem PlugField.exists_norm_tangent_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {s₀ : SymmetricProductSpace S g} (hs : (points s₀).Nodup) (hc : c.symm 0 ∉ points s₀) {x₁ : ℝ}
    (hx₁ : 0 < x₁) : ∃ N ∈ 𝓝 s₀, ∀ r > 0, ∃ K : ℝ,
      ∀ {q : ℂ → SymmetricProductSpace S g} {ζ : ℂ} {μ : ℝ}, μ ∈ Icc 0 (x₁ / 4) →
        ζ.re ∈ Icc x₁ (1 - x₁) →
        (∀ ζ' ∈ ball ζ r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ' ∧ q ζ' ∈ N) →
        ∀ {s : ℂ → S}, ContinuousAt s ζ → (∀ᶠ ζ' in 𝓝 ζ, s ζ' ∈ points (q ζ')) →
          let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
          ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) =
            tangentVector F.frame (p ζ) h → ‖h‖ ≤ K := by
  choose! ρ hρ hρt hG hGi hGK using fun (κ : OpenPartialHomeomorph S ℂ)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (z : ℂ) (hz : z ∈ κ.target)
    (hzc : κ.symm z ≠ c.symm 0) => F.exists_norm_pageChart_le hε hF hκ hz hzc
  obtain ⟨φ, y, hφ, N, hN, h1⟩ := exists_sheetCoordinate hs hc hρ
  choose K hK using fun j => hGK (φ j) (hφ j).1 (y j) (hφ j).2.1 (hφ j).2.2 (x₁ / 2) (1 - x₁ / 2)
    (half_pos hx₁) (by linarith)
  refine ⟨N, hN, fun r hr => ⟨∑ j, |K j| * (2 + |2 * ρ (φ j) (y j) / r|),
    fun {q ζ μ} hμ hζ hq {s} hsc hsq => ?_⟩⟩
  intro p h hh
  obtain ⟨j, f, hf, hfy, hf', hsf⟩ := h1 r hr hq hsc hsq
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨m, hm⟩ : ∃ m, m = μ / (1 - 2 * ε) := ⟨_, rfl⟩
  have hm1 : (1 - 2 * ε) * m = μ := by rw [hm, mul_div_cancel₀ _ (by linarith)]
  have hm0 : 0 ≤ m := hm ▸ div_nonneg hμ.1 (by linarith)
  have hm2 : m ≤ x₁ / 2 := by nlinarith [hμ.2]
  let Z (ζ : ℂ) : ℂ := (1 + 2 * m : ℝ) * ζ - m
  have hZ : HasDerivAt Z (1 + 2 * m : ℝ) ζ :=
    (((hasDerivAt_id ζ).const_mul ((1 + 2 * m : ℝ) : ℂ)).sub_const (m : ℂ)).congr_deriv (mul_one _)
  have hZ1 : (Z ζ).re ∈ Icc (x₁ / 2) (1 - x₁ / 2) := by
    have h2 : (Z ζ).re = (1 + 2 * m) * ζ.re - m := by simp [Z]
    rw [h2]
    constructor <;> nlinarith [hζ.1, hζ.2]
  have hp : p =ᶠ[𝓝 ζ] fun ζ => F.pageChart ε (φ j) (Z ζ, f ζ) := by
    filter_upwards [hsf] with ζ' h2
    refine congrArg F.pageMap (Prod.ext ?_ h2)
    change ((ε - μ : ℝ) + (1 - 2 * ε + 2 * μ : ℝ) * ζ' : ℂ) = ε + (1 - 2 * ε : ℝ) * Z ζ'
    simp only [Z, ← hm1]
    push_cast
    ring
  have hG1 := ((hG _ (hφ j).1 _ (hφ j).2.1 (hφ j).2.2).contMDiffOn.contMDiffAt
    ((hG _ (hφ j).1 _ (hφ j).2.1 (hφ j).2.2).isOpen.mem_nhds (x := (Z ζ, f ζ))
      ⟨⟨by linarith [hZ1.1], by linarith [hZ1.2]⟩, hfy⟩)).mdifferentiableAt (by simp)
  have h3 := (hG1.hasMFDerivAt.comp ζ ((hZ.hasFDerivAt.restrictScalars ℝ).prodMk
    (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).hasMFDerivAt).congr_of_eventuallyEq hp
  have h4 : h = boxQuaternion F.isFrame (F.pageChart ε (φ j)) (Z ζ, f ζ)
      ((1 + 2 * m : ℝ), deriv f ζ) := by
    refine injective_tangentVector F.isFrame (p := p ζ) (hh.symm.trans ?_)
    rw [h3.mfderiv, hp.self_of_nhds, tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hG1]
    refine congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (φ j)) (Z ζ, f ζ))
      (Prod.ext ?_ ?_)
    · exact one_mul _
    · exact one_mul _
  have h5 := (hK j (Z ζ, f ζ) hZ1 hfy ((1 + 2 * m : ℝ), deriv f ζ)).2
  rw [← h4] at h5
  have h6 : ‖(((1 + 2 * m : ℝ) : ℂ), deriv f ζ)‖ ≤ 2 + |2 * ρ (φ j) (y j) / r| := by
    refine max_le ?_ (hf'.trans ((le_abs_self _).trans (by linarith)))
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [hζ.1, hζ.2, abs_nonneg (2 * ρ (φ j) (y j) / r)]
  calc ‖h‖ ≤ |K j| * (2 + |2 * ρ (φ j) (y j) / r|) := h5.trans (mul_le_mul (le_abs_self _) h6
        (norm_nonneg _) (abs_nonneg _))
    _ ≤ _ := Finset.single_le_sum (f := fun j => |K j| * (2 + |2 * ρ (φ j) (y j) / r|))
      (fun j _ => by positivity) (Finset.mem_univ j)

variable {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- A property of parts of the strip that holds near all tuples of different points holds for closed
parts on which the tuples of a disc consist of different points. -/
theorem IsDiscPlan.induction_on (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ)) {Q : Set ℂ → Prop} (h0 : Q ∅)
    (hmono : ∀ B B', B ⊆ B' → Q B' → Q B) (hunion : ∀ B, Q B → ∀ B', Q B' → Q (B ∪ B'))
    (hQ : ∀ s₀ : SymmetricProductSpace S g, (points s₀).Nodup → c.symm 0 ∉ points s₀ →
      ∃ N ∈ 𝓝 s₀, ∀ r > 0, Q {ζ ∈ A | ∀ ζ' ∈ ball ζ r, ζ' ∈ verticalStrip 0 1 ∧ q ζ' ∈ N}) :
    Q A := by
  have hstrip : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  -- the ends
  have hend (ς : ℝ) (hς : ς = 1 ∨ ς = -1) : ∃ R : ℝ, Q {ζ ∈ A | R < ς * ζ.im} := by
    obtain ⟨x, hx, hx', hlim⟩ := h.exists_limit ς hς
    obtain ⟨N, hN, h1⟩ := hQ x hx hx'
    obtain ⟨R, hR⟩ := hlim N hN
    refine ⟨R + 1, hmono _ _ ?_ (h1 (min x₁ 1) (lt_min hx₁ one_pos))⟩
    refine fun ζ hζ => ⟨hζ.1, fun ζ' hζ' => ?_⟩
    have h2 := (abs_re_le_norm (ζ' - ζ)).trans_lt (mem_ball_iff_norm.1 hζ')
    have h3 := (abs_im_le_norm (ζ' - ζ)).trans_lt (mem_ball_iff_norm.1 hζ')
    rw [sub_re, abs_lt] at h2
    rw [sub_im, abs_lt] at h3
    have h4 := min_le_left x₁ 1
    have h5 := min_le_right x₁ 1
    have h6 := (hA' ζ hζ.1).1
    have h7 : ζ' ∈ verticalStrip 0 1 := ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have h8 : R + 1 < ς * ζ.im := hζ.2
    refine ⟨h7, hR ζ' h7 ?_⟩
    rcases hς with rfl | rfl <;> linarith
  obtain ⟨R, hR⟩ := hend 1 (.inl rfl)
  obtain ⟨R', hR'⟩ := hend (-1) (.inr rfl)
  -- the middle
  have h1 : Q (A ∩ (Icc 0 1 ×ℂ Icc (-R') R)) := by
    refine ((isCompact_Icc.reProdIm isCompact_Icc).inter_left hA).induction_on h0
      (fun B B' => hmono B B') (fun B B' hB hB' => hunion B hB B' hB') fun ζ₀ hζ₀ => ?_
    obtain ⟨h1, h2, h3⟩ := hA' ζ₀ hζ₀.1
    have h4 : ζ₀ ∈ verticalStrip 0 1 := ⟨hx₁.trans_le h1.1, by linarith [h1.2]⟩
    obtain ⟨N, hN, h5⟩ := hQ (q ζ₀) h2 h3
    obtain ⟨r, hr, h6⟩ := nhds_basis_ball.mem_iff.1 (inter_mem (hstrip.mem_nhds h4)
      ((h.contMDiffAt ζ₀ h4).continuousAt hN))
    refine ⟨A ∩ ball ζ₀ (r / 2), ?_, hmono _ _ ?_ (h5 (r / 2) (half_pos hr))⟩
    · exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ₀ (half_pos hr)))
    · exact fun ζ hζ => ⟨hζ.1, fun ζ' hζ' =>
        h6 (ball_subset_ball' (by linarith [mem_ball.1 hζ.2]) hζ')⟩
  refine hmono _ _ (fun ζ hζ => ?_) (hunion _ (hunion _ hR _ hR') _ h1)
  by_cases h2 : R < 1 * ζ.im
  · exact .inl (.inl ⟨hζ, h2⟩)
  by_cases h3 : R' < -1 * ζ.im
  · exact .inl (.inr ⟨hζ, h3⟩)
  have h4 := (hA' ζ hζ).1
  exact .inr ⟨hζ, ⟨hx₁.le.trans h4.1, h4.2.trans (by linarith)⟩, ⟨by linarith, by linarith⟩⟩

/-- **The surface of a disc has bounded speed** over a closed part of the strip, for all times. -/
theorem IsDiscPlan.exists_norm_tangent_le (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ)) :
    ∃ K' : ℝ, ∀ ζ ∈ A, ∀ μ ∈ Icc 0 (x₁ / 4), ∀ {s : ℂ → S}, ContinuousAt s ζ →
      (∀ᶠ ζ' in 𝓝 ζ, s ζ' ∈ points (q ζ')) →
        let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
        ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) =
          tangentVector F.frame (p ζ) h → ‖h‖ ≤ K' := by
  refine h.induction_on hA hx₁ hA' (Q := fun A => ∃ K' : ℝ, ∀ ζ ∈ A, ∀ μ ∈ Icc 0 (x₁ / 4),
      ∀ {s : ℂ → S}, ContinuousAt s ζ → (∀ᶠ ζ' in 𝓝 ζ, s ζ' ∈ points (q ζ')) →
        let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
        ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) =
          tangentVector F.frame (p ζ) h → ‖h‖ ≤ K') ⟨0, fun ζ hζ => hζ.elim⟩
    (fun B B' hB => Exists.imp fun k hk ζ hζ => hk ζ (hB hζ)) ?_ fun s₀ hs₀ hs₀' => ?_
  · rintro B ⟨k, hk⟩ B' ⟨k', hk'⟩
    refine ⟨max k k', fun ζ hζ μ hμ s hs hs' v hv => ?_⟩
    rcases hζ with h1 | h1
    · exact (hk ζ h1 μ hμ hs hs' v hv).trans (le_max_left _ _)
    · exact (hk' ζ h1 μ hμ hs hs' v hv).trans (le_max_right _ _)
  · obtain ⟨N, hN, h1⟩ := F.exists_norm_tangent_le h.mem_Ioc h.isProductAt hs₀ hs₀' hx₁
    refine ⟨N, hN, fun r hr => (h1 r hr).imp fun k hk ζ hζ μ hμ s => ?_⟩
    exact hk hμ (hA' ζ hζ.1).1 fun ζ' hζ' =>
      (hζ.2 ζ' hζ').imp_left (h.contMDiffAt ζ')

/-- **The good part of a disc**: the points of the tuples over a closed part of the strip stay away
from the short orbit. -/
theorem IsDiscPlan.exists_goodPart [CompactSpace S]
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ)) :
    ∃ (r : ℝ) (E : Set ℂ), 0 < r ∧ IsOpen E ∧ A ⊆ E ∧ ∀ ζ ∈ E, ζ ∈ verticalStrip 0 1 ∧
      (points (q ζ)).Nodup ∧ ∀ s ∈ points (q ζ), s ≠ c.symm 0 ∧ ∀ t, (s, t) ∈ F.page.source →
        r ≤ ‖F.winding (F.page (s, t))‖ := by
  have hstrip : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  -- the points away from the short orbit
  let O (r : ℝ) : Set S := {s | s ≠ c.symm 0 ∧ r < Real.exp (2 * Real.pi / T * F.height s)}
  have hO (r : ℝ) : IsOpen (O r) := isOpen_iff_eventually.2 fun s hs => by
    have h1 := (h.isProductAt (s, 3 / 2) (F.mem_page_source_of_mem_Ioo hs.1 (by norm_num))
      ⟨by linarith [h.mem_Ioc.2], by linarith [h.mem_Ioc.2]⟩).1.contMDiffAt.continuousAt
    exact (eventually_ne_nhds hs.1).and ((Real.continuous_exp.continuousAt.comp
      (h1.const_mul (2 * Real.pi / T))).eventually_const_lt hs.2)
  have hU (r : ℝ) : IsOpen {s : SymmetricProductSpace S g | ∀ p ∈ points s, p ∈ O r} := by
    have h1 := isClosedMap_fst_of_compactSpace (Y := S) _
      ((isClosed_setOf_snd_mem_points (S := S) (d := g)).inter
        ((hO r).isClosed_compl.preimage continuous_snd))
    convert h1.isOpen_compl using 1
    ext s
    simp [imp_iff_not_or]
  have h1 : ∃ r > 0, ∀ ζ ∈ A, ∀ p ∈ points (q ζ), p ∈ O r := by
    refine h.induction_on hA hx₁ hA' (Q := fun A => ∃ r > 0, ∀ ζ ∈ A, ∀ p ∈ points (q ζ), p ∈ O r)
      ⟨1, one_pos, fun ζ hζ => hζ.elim⟩
      (fun B B' hB => Exists.imp fun r hr => hr.imp_right fun hr ζ hζ => hr ζ (hB hζ)) ?_
      fun s₀ hs₀ hs₀' => ?_
    · rintro B ⟨r, hr, h1⟩ B' ⟨r', hr', h2⟩
      refine ⟨min r r', lt_min hr hr', fun ζ hζ p hp => ?_⟩
      rcases hζ with hζ | hζ
      · exact (h1 ζ hζ p hp).imp_right (min_le_left _ _).trans_lt
      · exact (h2 ζ hζ p hp).imp_right (min_le_right _ _).trans_lt
    · obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ p ∈ points s₀, p ∈ O r := by
        have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | p ∈ points s₀},
            r < Real.exp (2 * Real.pi / T * F.height p) :=
          (eventually_all_finite (Multiset.finite_toSet _)).2 fun p _ =>
            (eventually_lt_nhds (Real.exp_pos _)).filter_mono nhdsWithin_le_nhds
        obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨r, h3, fun p hp => ⟨fun h => hs₀' (h ▸ hp), h2 p hp⟩⟩
      exact ⟨_, (hU r).mem_nhds h1, fun r' hr' =>
        ⟨r, hr, fun ζ hζ => (hζ.2 ζ (mem_ball_self hr')).2⟩⟩
  obtain ⟨r, hr, h1⟩ := h1
  refine ⟨r, {ζ ∈ verticalStrip 0 1 | (points (q ζ)).Nodup ∧ ∀ p ∈ points (q ζ), p ∈ O r}, hr,
    isOpen_iff_eventually.2 fun ζ hζ => ?_, fun ζ hζ => ⟨⟨hx₁.trans_le (hA' ζ hζ).1.1, ?_⟩,
      (hA' ζ hζ).2.1, h1 ζ hζ⟩, fun ζ hζ => ⟨hζ.1, hζ.2.1, fun s hs => ⟨(hζ.2.2 s hs).1,
        fun t ht => ?_⟩⟩⟩
  · have h2 := (h.contMDiffAt ζ hζ.1).continuousAt
    obtain ⟨_, _, _, -, h3⟩ := exists_discs hζ.2.1 fun h => (hζ.2.2 _ h).1 rfl
    exact (hstrip.eventually_mem hζ.1).and ((h2.eventually (h3.mono fun s hs => hs.2.1)).and
      (h2.eventually ((hU r).mem_nhds hζ.2.2)))
  · linarith [(hA' ζ hζ).1.2]
  · rw [F.winding_page _ ht, norm_exp_time]
    exact (hζ.2.2 s hs).2.le

end SeibergWitten.HeegaardPlug
