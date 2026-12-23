/-
Rigidity of a holomorphic disc for maps that are near it off the edges.
-/
import Canon.Lemmas.Manifold.IdentityTheorem
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarRigidity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeDepth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide

/-!
# Rigidity of the pages

The pages of a trajectory are holomorphic maps of a strip to a symmetric product. Off the edges of
the strip they are near a holomorphic disc. Near the edges it is only known that their tuples have
one point near each curve. If the clocks show the same time, then the difference from the disc is
controlled by its imaginary part on the edges. For this the rigidity of the disc is used at a small
distance from the edges, and holomorphic curves in the collars are compared between there and the
edges.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_contDiffOn_collar`: the points near the edges.
* `SeibergWitten.HeegaardPlug.exists_forall_integral_collar_le`: the rigidity of the pages.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.NearbyStrips
open FloerAnalysis.TR Function HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Let the tuples of a holomorphic family have one point in each collar. In the coordinates of the
collars these points are smooth, and holomorphic for the complex structures of the collars. -/
private theorem exists_forall_contDiffOn {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {w δ σ : ℝ} {c : Fin g → Set S} {P : Fin g → ℂ → S}
    {ν : Fin g → ℂ × ℝ → ℂ} (hw : 0 < w) (hδ : 0 < δ) (hc : ∀ i, IsCompact (c i))
    (hd : Pairwise (Disjoint on c))
    (hP : ∀ i, IsCollar (c i) w δ (P i) ∧ IsSqueeze w δ (P i) (ν i)) :
    ∃ ε > 0, ∀ (U : ℂ → SymmetricProductSpace S g) (A : Set (ℝ × ℝ)) (Y : Fin g → ℝ × ℝ → ℂ),
      IsOpen A → (∀ i, ContinuousOn (Y i) A) → (∀ x ∈ A,
        let ζ : ℂ := ⟨1 / 2 + σ * (1 / 2 - x.2), x.1⟩
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
          U ζ = SymmetricProductSpace.mk (fun i => P i (Y i x)) ∧ ∀ i, |(Y i x).im| ≤ ε) →
      ∀ i, ContDiffOn ℝ ∞ (Y i) A ∧ ∀ x ∈ A, fderiv ℝ (Y i) x (0, 1) =
        σ * quarterTurn (ν i (Y i x, 0)) (fderiv ℝ (Y i) x (1, 0)) := by
  obtain ⟨ε, hε, hεδ⟩ := ((eventually_pairwise_disjoint_collar (fun i => (hP i).1) hw hδ hc hd).and
    (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points
    (fun i => ((hP i).1.mono hεδ.2.le).isOpen_image) hε
  refine ⟨ε / 2, half_pos hεδ.1, fun U A Y hA hY h i => ?_⟩
  let β (x : ℝ × ℝ) : ℂ := ⟨1 / 2 + σ * (1 / 2 - x.2), x.1⟩
  have hβ : ContDiff ℝ ∞ β := equivRealProdCLM.symm.contDiff.comp
    (show ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 / 2 + σ * (1 / 2 - x.2), x.1) by fun_prop)
  have h1 (x) (hx : x ∈ A) (j) : |(Y j x).im| < ε :=
    ((h x hx).2.2 j).trans_lt (half_lt_self hεδ.1)
  have h2 (x) (hx : x ∈ A) := hπ (fun i => P i (Y i x)) fun j _ => mem_image_of_mem _ (h1 x hx j)
  have h3 (x) (hx : x ∈ A) : P i (Y i x) = π (U (β x)) i := by
    rw [show U (β x) = _ from (h x hx).2.1, (h2 x hx).1]
  have h4 (x) (hx : x ∈ A) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun ζ => π (U ζ) i) (β x) := by
    have h4 := (h2 x hx).2 i
    rw [← show U (β x) = _ from (h x hx).2.1] at h4
    exact h4.comp _ (h x hx).1
  have h5 : ContDiffOn ℝ ∞ (Y i) A := by
    refine (hP i).1.contDiffOn_of_comp_eq (hY i) (fun x hx => (h1 x hx i).trans hεδ.2)
      (g := fun x => π (U (β x)) i) (fun x hx => ?_) h3
    have h6 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => π (U ζ) i) (β x) :=
      ⟨(h4 x hx).1, ((h4 x hx).2.restrict_scalars ℝ).of_le le_top⟩
    exact (h6.comp x hβ.contMDiff.contMDiffAt).contMDiffWithinAt
  refine ⟨h5, fun x hx => ?_⟩
  exact (hP i).2.fderiv_apply (hP i).1 (h4 x hx)
    ((h5.contDiffAt (hA.mem_nhds hx)).differentiableAt (by simp)) ((h1 x hx i).trans hεδ.2)
      (eventually_of_mem (hA.mem_nhds hx) h3)

/-- **The points in the collars** of the curves of a diagram, for a holomorphic map of a strip. In
the coordinates of the collars they are smooth, and holomorphic for the complex structures there. -/
theorem exists_forall_contDiffOn_collar {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {w δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j)) :
    ∃ ε > 0, ∀ (U : ℂ → SymmetricProductSpace S g) (A : Set (ℝ × ℝ))
      (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ), IsOpen A → (∀ j, ContinuousOn (Y j) A) →
      (∀ x ∈ A, (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ⟨1 - x.2, x.1⟩ ∧
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ⟨x.2, x.1⟩) ∧
        (U ⟨1 - x.2, x.1⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) x)) ∧
        (U ⟨x.2, x.1⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) x)) ∧
        ∀ j, |(Y j x).im| ≤ ε) →
      ∀ j, ContDiffOn ℝ ∞ (Y j) A ∧ ∀ x ∈ A, fderiv ℝ (Y j) x (0, 1) =
        zeroSign j * quarterTurn (ν j (Y j x, 0)) (fderiv ℝ (Y j) x (1, 0)) := by
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_forall_contDiffOn (σ := 1) hw hδ
    (fun i => isCompact_range (ha.continuous i)) ha.disjoint fun i => hP (.inl i)
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_forall_contDiffOn (σ := -1) hw hδ
    (fun i => isCompact_range (hb.continuous i)) hb.disjoint fun i => hP (.inr i)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun U A Y hA hY hU => ?_⟩
  rintro (i | i)
  · refine H₁ U A (fun i => Y (.inl i)) hA (fun i => hY _) (fun x hx => ?_) i
    obtain ⟨⟨h1, -⟩, h2, -, h3⟩ := hU x hx
    rw [show (1 / 2 + 1 * (1 / 2 - x.2) : ℝ) = 1 - x.2 by ring]
    exact ⟨h1, h2, fun i => (h3 _).trans (min_le_left _ _)⟩
  · refine H₂ U A (fun i => Y (.inr i)) hA (fun i => hY _) (fun x hx => ?_) i
    obtain ⟨⟨-, h1⟩, -, h2, h3⟩ := hU x hx
    rw [show (1 / 2 + -1 * (1 / 2 - x.2) : ℝ) = x.2 by ring]
    exact ⟨h1, h2, fun i => (h3 _).trans (min_le_right _ _)⟩

/-- The weighted mean square of a bounded function over a strip is the sum of those over two
parts. -/
private theorem integral_add_adjacent {G : ℝ × ℝ → ℂ} {γ a b B : ℝ} (hγ : γ ≠ 0)
    (hG : ContinuousOn G (univ ×ˢ Icc a b)) (hB : ∀ s, ∀ t ∈ Icc a b, ‖G (s, t)‖ ≤ B) {c : ℝ}
    (hc : c ∈ Icc a b) :
    let D (s t : ℝ) : ℝ := (‖G (s, t)‖ / Real.cosh (γ * s)) ^ 2
    ∫ s, ∫ t in a..b, D s t = (∫ s, ∫ t in a..c, D s t) + ∫ s, ∫ t in c..b, D s t := by
  intro D
  have h1 : ContinuousOn (uncurry D) (univ ×ˢ Icc a b) :=
    (hG.norm.div (by fun_prop) fun x _ => (Real.cosh_pos _).ne').pow 2
  have h2 (s : ℝ) {a' b' : ℝ} (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
      IntervalIntegrable (D s) volume a' b' := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact h1.comp (f := fun t => (s, t)) (by fun_prop)
      fun t ht => ⟨trivial, ha.trans ht.1, ht.2.trans hb⟩
  have h3 {a' b' : ℝ} (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
      Integrable fun s => ∫ t in a'..b', D s t := by
    simp only [intervalIntegral.integral_of_le hab]
    refine Integrable.integral_prod_left (f := uncurry D) ?_
    have h4 : Ioc a' b' ⊆ Icc a b := fun t ht => ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have h5 : (volume : Measure ℝ).prod (volume.restrict (Ioc a' b')) =
        volume.restrict (univ ×ˢ Ioc a' b') := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine (((integrable_inv_cosh_sq hγ).const_mul (B ^ 2)).comp_fst _).mono' ?_ ?_
    · rw [h5]
      exact (h1.mono (prod_mono_right h4)).aestronglyMeasurable
        (MeasurableSet.univ.prod measurableSet_Ioc)
    · rw [h5]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with x hx
      refine (Real.norm_of_nonneg (sq_nonneg _)).trans_le ?_
      rw [div_pow, div_eq_mul_inv]
      gcongr
      exact hB x.1 x.2 (h4 hx.2)
  rw [← integral_add (h3 le_rfl hc.1 hc.2) (h3 hc.1 hc.2 le_rfl)]
  exact integral_congr_ae (.of_forall fun s => (intervalIntegral.integral_add_adjacent_intervals
    (h2 s le_rfl hc.1 hc.2) (h2 s hc.1 hc.2 le_rfl)).symm)

/-- The identity theorem for a map of a strip and a disc. -/
theorem eq_stripForm_of_forall {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {μ : ℝ} (hμ : 0 ≤ μ)
    {U : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo μ (1 - μ) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) {r r' : ℝ}
    (hr : r < r') (hμr : μ ≤ r) (hr' : r' ≤ 1 - μ)
    (h : ∀ ζ : ℂ, ζ.re ∈ Ioo r r' → U ζ = stripForm u (ζ.re, ζ.im)) (ζ : ℂ)
    (hζ : ζ.re ∈ Ioo μ (1 - μ)) : U ζ = stripForm u (ζ.re, ζ.im) := by
  have h1 : (((r + r') / 2 : ℝ) : ℂ).re ∈ Ioo r r' := by
    rw [ofReal_re]
    constructor <;> linarith
  refine Manifold.eqOn_of_mdifferentiableOn (O := re ⁻¹' Ioo μ (1 - μ))
    (isOpen_Ioo.preimage continuous_re) ((convex_Ioo _ _).linear_preimage reLm).isPreconnected
    (fun ζ hζ => ((hU ζ hζ).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (fun ζ hζ => ((contMDiffAt_stripForm hhol (show _ ∈ Ioo _ _ from ⟨hμ.trans_lt hζ.1,
      by linarith [hζ.2]⟩)).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (Ioo_subset_Ioo hμr hr' h1) ?_ hζ
  filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds h1] with ζ hζ using h ζ hζ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections g p}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
  (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
  (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
  (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
  {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
  (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ)
  (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
    p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
      ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))

include hp hp' ha hb hu h hΦ hhol hsm hends hξ hw hκ hℓ hP hf hfq

/-- **Rigidity of the pages**: a holomorphic map of the strip is near a disc off the edges, has one
point near each curve at the edges, and the clocks show the same time. Then it differs from the disc
by at most a constant times its imaginary part on the edges. -/
theorem exists_forall_integral_collar_le (hab : Crosses a b) {m : ℕ}
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c i) (r i) ⊆ (φ i).target)
    {K : Fin m → Set ℂ} (hK : ∀ i, IsCompact (K i) ∧
      ∀ ζ ∈ K i, ζ.re ∈ Ioo 0 1 ∧ stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (c i) (r i) g)
    {χ : Fin m → ℂ × ℂ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i) ∧ ∀ ζ w, χ i (ζ, w) ≠ 0 → ζ ∈ K i)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, fderiv ℝ (fun w => χ i (ζ, w)) (c i + coordinate (φ i) (c i) (r i)
        (stripForm u (ζ.re, ζ.im))) (pointVelocity Φ (φ i) (c i) (r i)
          ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))) = 0) → η = 0) :
    ∃ C ε r₀ ℓ' : ℝ, 0 < ε ∧ r₀ ∈ Ioo 0 ℓ' ∧ ℓ' < ℓ ∧
      (∀ j s, ∀ t ∈ Icc 0 r₀, |(f j (s, t)).im| ≤ ε / 2) ∧
      ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ μ' μ : ℝ, 0 ≤ μ' → μ' < μ →
      μ ≤ r₀ → ∀ γ ∈ Ioc 0 ε, ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo μ' (1 - μ') → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc r₀ (1 - r₀) → (stripForm u (ζ.re, ζ.im), U ζ) ∈ O) →
      (∀ i, ∃ χ' : ℂ × ℂ → ℝ, ContDiff ℝ 1 χ' ∧ (∀ ζ w, χ' (ζ, w) ≠ 0 → ζ ∈ K i) ∧
        (∀ ζ w, ‖fderiv ℝ (fun w => χ' (ζ, w) - χ i (ζ, w)) w‖ ≤ ε) ∧
        ∫ ζ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (U ζ)) =
          ∫ ζ : ℂ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))) →
      ∀ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContinuousOn (Y j) (univ ×ˢ Ioc μ' ℓ') ∧
        (∃ B, ∀ s, ∀ t ∈ Ioc μ' ℓ', ‖Y j (s, t)‖ ≤ B) ∧
        (∀ s, ∀ t ∈ Ioc μ' r₀, |(Y j (s, t)).im| ≤ ε) ∧
        ∀ s, ∀ t ∈ Icc r₀ ℓ', ‖Y j (s, t) - f j (s, t)‖ ≤ ε) →
      (∀ s, ∀ t ∈ Ioc μ' ℓ',
        (U ⟨1 - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
        U ⟨t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t))) →
      let D (j : Fin g ⊕ Fin g) (s t : ℝ) : ℝ := (‖Y j (s, t) - f j (s, t)‖ / Real.cosh (γ * s)) ^ 2
      let E (j : Fin g ⊕ Fin g) (s : ℝ) : ℝ :=
        ((Y j (s, μ) - f j (s, μ)).im / Real.cosh (γ * s)) ^ 2
      ∑ j, ∫ s, ∫ t in μ..ℓ', D j s t ≤ C * ∑ j, ∫ s, E j s ∧ (∑ j, ∫ s, E j s = 0 →
        ∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) → U ζ = stripForm u (ζ.re, ζ.im)) := by
  obtain ⟨C₈, ε₈, ℓ', hε₈, hℓ', O, hO, H8⟩ := exists_integral_collar_le hp hp' ha hb hu h hΦ hhol
    hsm hends hξ hκ hℓ (fun j => (hP j).1) hf hfq hab hφ hK hχ hker
  have hδ (j : Fin g ⊕ Fin g) : 0 < δ :=
    (abs_nonneg _).trans_lt ((hf j).2 0 0 ⟨neg_lt_zero.2 hℓ, hℓ⟩)
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [.inl rfl, .inr rfl]
  choose ε₉ hε₉ H9 using fun j =>
    (hf j).1.exists_integral_im_sq_le hw (hδ j) hℓ hκ (hσ j) (hP j).2
  choose ε₇ hε₇ H7 using fun j => exists_forall_contDiffOn_collar ha hb hw (hδ j) hP
  -- the constants
  obtain ⟨η, hη, hηj⟩ : ∃ η > 0, ∀ j, η ≤ ε₉ j ∧ η ≤ ε₇ j := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, η ∈ Ioc 0 (min (ε₉ j) (ε₇ j)) :=
      eventually_all.2 fun j => Ioc_mem_nhdsGT (lt_min (hε₉ j).1 (hε₇ j))
    obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨η, h3, fun j => le_min_iff.1 (h2 j).2⟩
  obtain ⟨R', hR0, hR1, hRℓ, hRη⟩ : ∃ R > 0, R ≤ 1 / 2 ∧ R < ℓ' ∧ (|C 1| + 1) * R ≤ η / 2 := by
    have h1 := hℓ'.1
    refine ⟨min (1 / 2) (min (ℓ' / 2) (η / 2 / (|C 1| + 1))), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self h1), ?_⟩
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hRη' : R' ≤ η ∧ |C 1| * R' ≤ η / 2 := by
    constructor <;> nlinarith [abs_nonneg (C 1)]
  choose K₉ H9 using fun j => H9 j R' ⟨hR0, hRη'.1.trans (hηj j).1⟩
  set K' : ℝ := ∑ j, |K₉ j|
  have hK' (j : Fin g ⊕ Fin g) : K₉ j ≤ K' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |K₉ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hK0 : 0 ≤ K' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨r₀, hr0, hrR, hr8, hrK, hrε⟩ : ∃ r > 0, r ≤ R' / 8 ∧ r ≤ ε₈ ∧ |C₈| * K' * r ≤ 1 / 2 ∧
      |C 1| * r ≤ min (min ε₈ (η / 2)) 1 / 2 := by
    have h1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), a * r ≤ b := by
      have h2 : Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul a).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      exact h2.eventually_le_const hb
    obtain ⟨r, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := ((((h1 zero_le_one (by positivity : 0 < R' / 8)).and
      (h1 zero_le_one hε₈)).and (h1 (by positivity : 0 ≤ |C₈| * K') one_half_pos)).and
        (h1 (abs_nonneg (C 1)) (by positivity : 0 < min (min ε₈ (η / 2)) 1 / 2))).and
          self_mem_nhdsWithin |>.exists
    exact ⟨r, h6, by linarith, by linarith, h4, h5⟩
  refine ⟨(K' + 1) * (2 * (|C₈| * K')) + K', min (min ε₈ (η / 2)) 1, r₀, ℓ', by positivity,
    ⟨hr0, by linarith⟩, hℓ'.2, fun j s t ht => ?_, O, hO,
      fun μ' μ hμ' hμ hμr γ hγ U hU hUO hχ' Y hY hUY => ?_⟩
  · refine ((hf j).1.abs_im_le hκ s ⟨by linarith [ht.1], by linarith [ht.2, hℓ'.2]⟩).trans ?_
    rw [abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hrε
  intro D E
  obtain ⟨hγ0, hγ1⟩ := hγ
  simp only [le_min_iff] at hγ1
  have hμR {t : ℝ} (ht : t ∈ Ioo μ' R') : t ∈ Ioc μ' ℓ' := ⟨ht.1, by linarith [ht.2]⟩
  -- rigidity at the distance `r₀` from the edges
  have h8 := H8 r₀ ⟨hr0, hr8⟩ γ ⟨hγ0, hγ1.1.1⟩ U
    ⟨fun ζ hζ => hU ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, hUO⟩
    (fun i => (hχ' i).imp fun χ' h => ⟨h.1, h.2.1, fun ζ w => (h.2.2.1 ζ w).trans
      ((min_le_left _ _).trans (min_le_left _ _)), h.2.2.2⟩) Y
    (fun j => (hY j).1.mono (prod_mono_right fun t ht => ⟨by linarith [ht.1], ht.2⟩))
    (fun j s t ht => ((hY j).2.2.2 s t ht).trans ((min_le_left _ _).trans (min_le_left _ _)))
    fun s t ht => hUY s t ⟨by linarith [ht.1], ht.2⟩
  -- the points near the edges
  have him (j) (s t : ℝ) (ht : t ∈ Ioo μ' R') : |(Y j (s, t)).im| ≤ η := by
    rcases le_total t r₀ with h1 | h1
    · exact ((hY j).2.2.1 s t ⟨ht.1, h1⟩).trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (half_le_self hη.le)))
    · have h2 := (abs_im_le_norm _).trans ((hY j).2.2.2 s t ⟨h1, (hμR ht).2⟩)
      have h3 := (hf j).1.abs_im_le hκ s (r := t) ⟨by linarith, by linarith [ht.2, hℓ'.2]⟩
      rw [abs_of_pos (hr0.trans_le h1)] at h3
      have h4 : |C 1| * t ≤ |C 1| * R' := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
      have h5 := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [sub_im] at h5
      have h6 := abs_sub_abs_le_abs_sub (Y j (s, t)).im (f j (s, t)).im
      linarith
  have h7 (j) := H7 j U (univ ×ˢ Ioo μ' R') Y (isOpen_univ.prod isOpen_Ioo)
    (fun j => (hY j).1.mono (prod_mono_right fun t ht => hμR ht)) (fun x hx =>
      ⟨⟨hU _ ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩,
        hU _ ⟨hx.2.1, by linarith [hx.2.2]⟩⟩, (hUY x.1 x.2 (hμR hx.2)).1,
        (hUY x.1 x.2 (hμR hx.2)).2, fun i => (him i x.1 x.2 hx.2).trans (hηj j).2⟩) j
  have h9 (j) := H9 j μ' μ r₀ γ (Y j) hμ' hμ hμr hrR ⟨hγ0, hγ1.2⟩ (h7 j).1
    ((hY j).2.1.imp fun B hB s t ht => hB s t (hμR ht)) fun s t ht =>
      ⟨(him j s t ht).trans (hηj j).1, (h7 j).2 (s, t) ⟨trivial, ht⟩⟩
  -- the weighted mean squares
  let Q (j : Fin g ⊕ Fin g) (a b : ℝ) : ℝ := ∫ s, ∫ t in a..b, D j s t
  let F (j : Fin g ⊕ Fin g) : ℝ := ∫ s, ((Y j (s, r₀) - f j (s, r₀)).im / Real.cosh (γ * s)) ^ 2
  have hQ0 (j) {a b : ℝ} (hab : a ≤ b) : 0 ≤ Q j a b :=
    integral_nonneg fun s => intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hE0 (j) : 0 ≤ ∫ s, E j s := integral_nonneg fun s => sq_nonneg _
  have hF0 (j) : 0 ≤ F j := integral_nonneg fun s => sq_nonneg _
  have hQ (j) {a : ℝ} (ha : a ∈ Icc μ R') : Q j a ℓ' = Q j a R' + Q j R' ℓ' := by
    obtain ⟨B, hB⟩ := (hY j).2.1
    have h1 : Icc a ℓ' ⊆ Ioc μ' ℓ' := fun t ht => ⟨hμ.trans_le (ha.1.trans ht.1), ht.2⟩
    have h2 : Icc a ℓ' ⊆ Ioo (-ℓ) ℓ := fun t ht =>
      ⟨by linarith [(h1 ht).1], ht.2.trans_lt hℓ'.2⟩
    exact integral_add_adjacent (B := B + C 0) hγ0.ne' (((hY j).1.mono (prod_mono_right h1)).sub
      ((hf j).1.contDiffOn.continuousOn.mono (prod_mono_right h2))) (fun s t ht =>
        (norm_sub_le _ _).trans (add_le_add (hB s t (h1 ht)) ((hf j).1.norm_le s t (h2 ht))))
          ⟨ha.2, hRℓ.le⟩
  have hr₀R : r₀ ≤ R' := by linarith
  have hQr (j) : Q j r₀ R' ≤ Q j r₀ ℓ' := by linarith [hQ j ⟨hμr, hr₀R⟩, hQ0 j hRℓ.le]
  have h10 (j) : F j ≤ K' * (r₀ * Q j r₀ ℓ' + ∫ s, E j s) :=
    (h9 j).1.trans (mul_le_mul (hK' j)
      (add_le_add_left (mul_le_mul_of_nonneg_left (hQr j) hr0.le) _)
      (add_nonneg (mul_nonneg hr0.le (hQ0 j hr₀R)) (hE0 j)) hK0)
  have h11 (j) : Q j μ ℓ' ≤ K' * (Q j r₀ ℓ' + ∫ s, E j s) + Q j r₀ ℓ' := by
    have h12 := (h9 j).2.trans (mul_le_mul (hK' j) (add_le_add_left (hQr j) _)
      (add_nonneg (hQ0 j hr₀R) (hE0 j)) hK0)
    have h13 := hQ j ⟨hμr, hr₀R⟩
    rw [hQ j ⟨le_rfl, hμr.trans hr₀R⟩]
    refine add_le_add h12 ?_
    linarith [hQ0 j hr₀R]
  have h12 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h10 j
  have h13 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h11 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h12
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at h13
  have h14 : ∑ j, Q j r₀ ℓ' ≤ |C₈| * ∑ j, F j := h8.1.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun j _ => hF0 j))
  have h15 : 0 ≤ ∑ j, Q j r₀ ℓ' := Finset.sum_nonneg fun j _ => hQ0 j (hr₀R.trans hRℓ.le)
  have h16 : ∑ j, Q j r₀ ℓ' ≤ 2 * (|C₈| * K') * ∑ j, ∫ s, E j s := by
    have h17 := h14.trans (mul_le_mul_of_nonneg_left h12 (abs_nonneg _))
    have h18 := mul_le_mul_of_nonneg_right hrK h15
    linarith
  refine ⟨h13.trans ?_, fun h17 => ?_⟩
  · have h17 := mul_le_mul_of_nonneg_left h16 (add_nonneg hK0 zero_le_one)
    linarith
  · rw [h17, mul_zero] at h16
    rw [h17, h16.antisymm h15, mul_zero, add_zero, mul_zero] at h12
    have h18 := h8.2 (h12.antisymm (Finset.sum_nonneg fun j _ => hF0 j))
    exact fun ζ hζ => eq_stripForm_of_forall hhol hμ' hU (r := r₀) (r' := 1 - r₀) (by linarith)
      (hμ.le.trans hμr) (by linarith) (fun ζ hζ => h18 ζ (Ioo_subset_Icc_self hζ)) ζ
        ⟨hμ.trans_le hζ.1, by linarith [hζ.2]⟩

end SeibergWitten.HeegaardPlug
