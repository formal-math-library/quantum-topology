/-
The curve of a middle level that is a proper power on both sides.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Small.AnnulusCurve
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.AnnulusSweep.DiscOff
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurveAnnulus
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurveGroups
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurveGroupsOff

/-!
# A regular fibre as a proper power on both sides

An exceptional fibre on a middle level whose complement there has an essential disc has, by the
cabling annuli about it, a regular fibre isotopic into a middle level as a proper power on both
sides and off a disc of each, when the sides of the middle levels have free groups of rank two.
The fibre, off a disc below, splits the levels above as the sweep needs; a loop that is a power of
a primitive on a side misses an essential loop null there; a disc above is turned into one below
by negating the height.

## Main results

* `Manifold3.SeifertIsotopy.exists_curve_of_lowerDisc`
* `Manifold3.SeifertIsotopy.exists_curve_of_steps`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A primitive power of exponent at least two is a proper power curve. -/
theorem isProperPowerCurve_of_isPrimitivePowerIn {A : Set M} {γ : Circle → M} {k : ℤ}
    (hγ : Injective γ) (hk : 2 ≤ k.natAbs) (h : IsPrimitivePowerIn A γ k) :
    IsProperPowerCurve A (range γ) := by
  obtain ⟨σ, u, hσ, hhom⟩ := h.exists_homotopic_pow
  exact ⟨σ, u, k.natAbs, hk, fun x y e => hγ (by rw [← hσ, e, hσ]),
    congrArg range (funext hσ), hhom⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the negative does not vanish where that of the height does not. -/
theorem mfderiv_neg_ne_zero {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : M}
    (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x ≠ 0 := by
  rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -h y) x = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x from
    (((hh x).mdifferentiableAt (by simp)).hasMFDerivAt.neg).mfderiv]
  exact fun e => hx (neg_eq_zero.1 e)

variable [T2Space M] [CompactSpace M]

/-- A level curve that is a primitive power below misses an essential disc there, if such a curve
misses an essential loop null there. -/
theorem exists_sideDisc_off_of_power {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {u : ℝ}
    (hreg : ∀ x, h x = u → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (γ : C(Circle, {x | h x = u}))
    (hoff : ∃ d : C(Circle, {x | h x = u}), Disjoint (range d) (range γ) ∧ ¬d.Nullhomotopic ∧
      IsNullIn {x | h x ≤ u} d) :
    ∃ E, IsSideDisc (h ⁻¹' {u}) (h ⁻¹' Iic u) E ∧ Disjoint E (range fun ζ => (γ ζ : M)) := by
  obtain ⟨d, hdγ, hdn, hdlo⟩ := hoff
  obtain ⟨E, hE, hEu, hEd⟩ := exists_essential_disc_off hh hreg
    (Γ := range fun ζ => (γ ζ : M))
    (isCompact_range (continuous_subtype_val.comp γ.continuous)).isClosed
    (forall_mem_range.2 fun ζ => (γ ζ).2) d
    (fun ζ ⟨ζ', e⟩ => hdγ.le_bot ⟨mem_range_self ζ, ζ', Subtype.ext e⟩) hdn hdlo
  exact ⟨E, ⟨hE, hEu⟩, hEd⟩

variable {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i}

/-- **The curve, from a disc below.** -/
theorem exists_curve_of_lowerDisc [ConnectedSpace M] {I : SeifertSymbol} (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {lo hi : ℝ}
    (hreg : ∀ x, h x ∈ Ioo lo hi → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hsides : ∀ t ∈ Ioo lo hi, GenusTwoSides h t) (g : M ≃ₜ M) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo lo hi) (hgt : g '' coreSet B i ⊆ h ⁻¹' {t}) {D : Set M}
    (hD : IsSideDisc (h ⁻¹' {t}) (h ⁻¹' Iic t) D) (hDd : Disjoint D (g '' coreSet B i)) :
    ∃ W : (B.fibration hβ).FibredTube, W.α = 1 ∧
      ∃ Φ : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ Φ 1 ∧ ∃ u ∈ Ioo lo hi,
        Φ '' (g '' W.core) ⊆ h ⁻¹' {u} ∧
        IsProperPowerCurve (h ⁻¹' Iic u) (Φ '' (g '' W.core)) ∧
        IsProperPowerCurve (h ⁻¹' Ici u) (Φ '' (g '' W.core)) ∧
        ∃ E E', IsSideDisc (h ⁻¹' {u}) (h ⁻¹' Iic u) E ∧
          IsSideDisc (h ⁻¹' {u}) (h ⁻¹' Ici u) E' ∧ Disjoint (E ∪ E') (Φ '' (g '' W.core)) := by
  obtain ⟨t₁, htt₁, ht₁⟩ := exists_between ht.2
  have hreg' : ∀ x, h x ∈ Icc t t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx =>
    hreg x ⟨ht.1.trans_le hx.1, hx.2.trans_lt ht₁⟩
  obtain ⟨⟨⟨φ, hφ, hφD, hφt⟩, hcurve⟩, hDt⟩ := id hD
  let d : C(Circle, {x | h x = t}) := boundaryLoop φ hφ.continuous hφt
  have hdn : ¬d.Nullhomotopic := fun hn =>
    hcurve ⟨d, isEmbedding_boundaryLoop hφ hφt, by
      exact (range_boundaryLoop φ hφ.continuous hφt).trans (by rw [hφD]), hn⟩
  have hdlo : IsNullIn {x | h x ≤ t} d := fun τ hτ =>
    (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨⟨fun z => ⟨φ z,
      hDt (hφD ▸ mem_range_self z)⟩, hφ.continuous.subtype_mk _⟩,
      fun ζ => Subtype.ext (hτ ζ).symm⟩
  have hdc : ∀ ζ, (d ζ : M) ∉ g '' coreSet B i := fun ζ hmem =>
    hDd.le_bot ⟨hφD ▸ mem_range_self _, hmem⟩
  have hUs : ∀ O, IsOpen O → g '' coreSet B i ⊆ O → ∃ r₁ > 0, ∀ r ∈ Ioo (0 : ℝ) r₁,
      g '' (B.openTorus i '' {c | ‖c.1‖ < r}) ⊆ O := by
    intro O hO hsub
    obtain ⟨V, V', hV, -, h0V, hV', hVO⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℂ))) (isCompact_univ (X := Circle))
      (hO.preimage (g.continuous.comp (B.isOpenEmbedding_openTorus i).continuous)) (by
        rintro ⟨w, ζ⟩ ⟨rfl, -⟩
        exact hsub ⟨_, ⟨Complex.arg (ζ : ℂ), rfl⟩, rfl⟩)
    obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨r₁, hr₁, fun r hr => ?_⟩
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact hVO ⟨hr₁V (mem_ball_zero_iff.2 (hc.out.trans hr.2)), hV' (mem_univ c.2)⟩
  have hK : IsClosed (g '' coreSet B i) := by
    have hc : coreSet B i = B.openTorus i '' ({0} ×ˢ (univ : Set Circle)) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨(0, Circle.exp s), ⟨rfl, mem_univ _⟩, B.openTorus_exp i 0 s⟩
      · rintro ⟨⟨w, ζ⟩, ⟨rfl, -⟩, rfl⟩
        exact ⟨Complex.arg (ζ : ℂ), rfl⟩
    rw [hc]
    exact (((isCompact_singleton.prod isCompact_univ).image
      (B.isOpenEmbedding_openTorus i).continuous).image g.continuous).isClosed
  obtain ⟨Φ, R, hΦ, ⟨W, hW, rfl⟩, u, hu, γ, hγi, hγR, hlo', q, hq, hhi'⟩ :=
    exists_curve_above_knot hh htt₁ hreg' (hsides t₁ ⟨ht.1.trans htt₁, ht₁⟩) hK
      (fun x hx => hgt hx) hD.1 hD.2 hDd
      (U := fun r => g '' (B.openTorus i '' {c | ‖c.1‖ < r}))
      (fun r _ => g.isOpenMap _ ((B.isOpenEmbedding_openTorus i).isOpenMap _
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)))
      hUs
      (P := fun R => ∃ W : (B.fibration hβ).FibredTube, W.α = 1 ∧ g '' W.core = R)
      (n := (β i).natAbs) (cl := fun ζ => g (B.openTorus i (0, ζ)))
      (by
        obtain ⟨r₀, hr₀, hA⟩ := exists_isCablingAnnulus hI hB hsmall hβ2 i
        refine ⟨r₀, hr₀, fun r hr => ?_⟩
        obtain ⟨z, hz, A, hA, hAW, σ, τ, hσ, hτ, hστ⟩ := hA r hr
        let gU : C(↥(B.openTorus i '' {c | ‖c.1‖ < r}),
            ↥(g '' (B.openTorus i '' {c | ‖c.1‖ < r}))) :=
          ⟨fun x => ⟨g x, mem_image_of_mem g x.2⟩, by fun_prop⟩
        refine ⟨g ∘ A, hA.map g, ⟨_, B.regularTube_α hβ hz, by rw [← hAW, image_image]; rfl⟩,
          gU.comp σ, gU.comp τ, fun ζ => congrArg g (hσ ζ), fun ζ => ?_,
          (ContinuousMap.Homotopic.refl gU).comp hστ⟩
        show g (τ ζ : M) = g (B.openTorus i (0, ζ ^ (β i).natAbs))
        rw [hτ, ← zpow_natCast, Int.natAbs_of_nonneg (by linarith [hβ2 i])])
      (fun u₀ hu₀ => by
        obtain ⟨r₀, hr₀, hr⟩ := exists_splitting_of_disc_off hI hB hsmall hβ2 h hh g i t u₀ t₁
          hu₀.1 hu₀.2.le hreg' hgt
          (hsides t ht) d hdn hdlo hdc
        exact ⟨r₀, hr₀, fun r hr' => (hr r hr').2⟩)
  have huI : u ∈ Ioo lo hi := ⟨ht.1.trans hu.1, hu.2.trans_lt ht₁⟩
  have hregu : ∀ x, h x = u → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx => hreg x (hx ▸ huI)
  have hn2 : 2 ≤ ((β i).natAbs : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have := hβ2 i
    omega
  have hγM : Injective fun ζ => (γ ζ : M) := Subtype.val_injective.comp hγi
  obtain ⟨E, hE, hEd⟩ := exists_sideDisc_off_of_power hh hregu γ
    (exists_null_loop_off_curve h u (hsides u huI) γ _ hγi (fun e => by simp [e] at hn2) hlo')
  let γ' : C(Circle, {x | -h x = -u}) := ⟨fun ζ => ⟨γ ζ, neg_inj.2 (γ ζ).2⟩, by fun_prop⟩
  obtain ⟨E', hE', hEd'⟩ := exists_sideDisc_off_of_power (h := fun x => -h x) hh.neg
    (fun x hx => mfderiv_neg_ne_zero hh (hregu x (neg_inj.1 hx))) γ'
    (exists_null_loop_off_curve _ _ (hsides u huI).neg γ' q
      (fun x y e => hγi (Subtype.ext (congrArg Subtype.val e :)))
      (fun e => by simp [e] at hq) (by
        rw [show {x | -h x ≤ -u} = {x | u ≤ h x} from Set.ext fun x => by simp]
        exact hhi'))
  have e1 : (fun x => -h x) ⁻¹' {-u} = h ⁻¹' {u} := Set.ext fun x => by simp
  have e2 : (fun x => -h x) ⁻¹' Iic (-u) = h ⁻¹' Ici u := Set.ext fun x => by simp
  rw [e1, e2] at hE'
  refine ⟨W, hW, Φ, hΦ, u, huI, hγR ▸ range_subset_iff.2 fun ζ => (γ ζ).2, ?_, ?_,
    E, E', hE, hE', ?_⟩
  · rw [← hγR]
    exact isProperPowerCurve_of_isPrimitivePowerIn hγM hn2 hlo'
  · rw [← hγR]
    exact isProperPowerCurve_of_isPrimitivePowerIn hγM hq hhi'
  · rw [← hγR]
    exact disjoint_union_left.2 ⟨hEd, hEd'⟩

/-- **The curve of a middle level.** -/
theorem exists_curve_of_steps [ConnectedSpace M] {I : SeifertSymbol} (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) {ε : ℝ} (hs : B.IsSweep ε)
    (hβ2 : ∀ i, 2 ≤ β i)
    (hsides : ∀ t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
      GenusTwoSides (B.height ε) t)
    (f : M ≃ₜ M) (i : Fin 3) (k : M ≃ₜ M) (hk : Homeomorph.IsotopicThrough ⊤ k 1) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    (hkt : k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t}) {A : Set M}
    (hA : A ∈ ({B.height ε ⁻¹' Iic t, B.height ε ⁻¹' Ici t} : Set (Set M))) {D : Set M}
    (hD : IsSideDisc (B.height ε ⁻¹' {t}) A D) (hDd : Disjoint D (k '' (f '' coreSet B i))) :
    ∃ W : (B.fibration hβ).FibredTube, W.α = 1 ∧
      ∃ k' : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k' 1 ∧
        ∃ t' ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε),
          k' '' (f '' W.core) ⊆ B.height ε ⁻¹' {t'} ∧
          IsProperPowerCurve (B.height ε ⁻¹' Iic t') (k' '' (f '' W.core)) ∧
          IsProperPowerCurve (B.height ε ⁻¹' Ici t') (k' '' (f '' W.core)) ∧
          ∃ E E', IsSideDisc (B.height ε ⁻¹' {t'}) (B.height ε ⁻¹' Iic t') E ∧
            IsSideDisc (B.height ε ⁻¹' {t'}) (B.height ε ⁻¹' Ici t') E' ∧
            Disjoint (E ∪ E') (k' '' (f '' W.core)) := by
  have hreg : ∀ x, B.height ε x ∈
      Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := fun x hx => by
    obtain ⟨h1, -, h3⟩ := hs.values_ordered
    exact hs.mfderiv_ne_zero ⟨h1.trans hx.1, hx.2.trans h3⟩ hx.1.ne' hx.2.ne
  have himg : ∀ S : Set M, (f.trans k) '' S = k '' (f '' S) := fun S => (image_image k f S).symm
  have hcomp : ∀ (Φ : M ≃ₜ M) (S : Set M),
      Φ '' ((f.trans k) '' S) = (Φ * k) '' (f '' S) := fun Φ S => by
    rw [himg, image_image]
    rfl
  rcases hA with rfl | rfl
  · obtain ⟨W, hW, Φ, hΦ, u, hu, h1, h2, h3, E, E', hE, hE', hd⟩ := exists_curve_of_lowerDisc hI hB
      hsmall hβ2 (B.contMDiff_height ε) hreg hsides (f.trans k) i ht (by rwa [himg]) hD
      (by rwa [himg])
    rw [hcomp] at h1 h2 h3 hd
    exact ⟨W, hW, Φ * k, hΦ.mul_one hk, u, hu, h1, h2, h3, E, E', hE, hE', hd⟩
  · have e1 : ∀ s, (fun x => -B.height ε x) ⁻¹' {-s} = B.height ε ⁻¹' {s} := fun s =>
      Set.ext fun x => by simp
    have e2 : ∀ s, (fun x => -B.height ε x) ⁻¹' Iic (-s) = B.height ε ⁻¹' Ici s := fun s =>
      Set.ext fun x => by simp
    have e3 : ∀ s, (fun x => -B.height ε x) ⁻¹' Ici (-s) = B.height ε ⁻¹' Iic s := fun s =>
      Set.ext fun x => by simp
    obtain ⟨W, hW, Φ, hΦ, u, hu, h1, h2, h3, E, E', hE, hE', hd⟩ := exists_curve_of_lowerDisc hI hB
      hsmall hβ2 (h := fun x => -B.height ε x) (B.contMDiff_height ε).neg
      (lo := -SeifertBlocks.Sweep.highSaddle ε) (hi := -SeifertBlocks.Sweep.lowSaddle ε)
      (fun x hx => mfderiv_neg_ne_zero (B.contMDiff_height ε)
        (hreg x ⟨neg_lt_neg_iff.1 hx.2, neg_lt_neg_iff.1 hx.1⟩))
      (fun s hs' => neg_neg s ▸ (hsides (-s) ⟨lt_neg.2 hs'.2, neg_lt.2 hs'.1⟩).neg)
      (f.trans k) i (t := -t) ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
      (by rw [e1, himg]; exact hkt) (by rw [e1, e2]; exact hD) (by rwa [himg])
    obtain ⟨v, rfl⟩ : ∃ v, -v = u := ⟨-u, neg_neg u⟩
    rw [hcomp] at h1 h2 h3 hd
    rw [e1] at h1 hE hE'
    rw [e2] at h2 hE
    rw [e3] at h3 hE'
    refine ⟨W, hW, Φ * k, hΦ.mul_one hk, v, ⟨neg_lt_neg_iff.1 hu.2, neg_lt_neg_iff.1 hu.1⟩,
      h1, h3, h2, E', E, hE', hE, ?_⟩
    rwa [union_comm]

end Manifold3.SeifertIsotopy

end
