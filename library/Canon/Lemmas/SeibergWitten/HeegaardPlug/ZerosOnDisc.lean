/-
Solutions whose zeros tend to the points of one holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscAlone
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearDisc

/-!
# The means of solutions near one disc

Let the zeros of a sequence of solutions over the pages tend to points of a holomorphic disc. If the
disc meets the basepoint as often as the labels of the solutions say, no points of the disc are lost
and there are no whole pages. So the means of the curvature over the pages tend to those of the
disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_tendsto_of_notMem`
-/

open Complex Filter FloerAnalysis HeegaardFloer MeasureTheory Metric FurtherProofs.MonopoleKnot
open Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}

omit [CompactSpace S] [ConnectedSpace S] in
/-- The points of a limit are on a disc if the paths have no zeros off this disc. The times may be
moved. -/
private theorem mem_points_of_ne_zero {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hF : IsThinning F) (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0,
      p ∉ points (stripForm u (ζ.re, ζ.im)) →
        ∀ᶠ z in atTop ×ˢ 𝓝 ((F 0).pageMap (ζ, p)), z.2 ∉ P.smallSet z.1) {φ ψ : ℕ → ℕ}
    {hψ : StrictMono ψ} {s : ℕ → ℝ}
    (hQ : IsPlugSequence (fun n => F (φ n)) A D ((P.comp hψ).shift s)) {r : ℝ}
    (hs : Tendsto s atTop (𝓝 r)) {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
    (hL : HasLimit ((P.comp hψ).shift s) (F 0) N B E) {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) {p : S}
    (hp : p ≠ c.symm 0) (hN : N ζ p ≠ 0) :
    p ∈ points (stripForm (translate r u) (ζ.re, ζ.im)) := by
  rw [NICE.stripForm_translate r u (show (ζ.re, ζ.im) ∈ strip from
    ⟨Ioo_subset_Icc_self hζ, trivial⟩)]
  by_contra h1
  have hq : (p, 2 - ζ.re) ∈ (F 0).page.source :=
    (F 0).mk_mem_source hp ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have h2 := hQ.isBoxAt_pageMap (q := (ζ, p)) (by rwa [hF.page_eq])
  rw [hF.pageMap_eq] at h2
  refine hN (((hL.page (ζ, p) hq).eq_zero_iff (hQ.isSteadyAt (.inl (.inl ?_))) h2.map_nhds).2 ?_)
  · rw [hF.page_eq]
    exact (F 0).page.map_source hq
  have h3 : Tendsto (fun z : ℕ × ℝ × M => (ψ z.1, (z.2.1 + s z.1, z.2.2)))
      (atTop ×ˢ 𝓝 ((F 0).pageMap (ζ, p))) (atTop ×ˢ 𝓝 ((F 0).pageMap (ζ + r * I, p))) := by
    have h4 : (F 0).pageMap (ζ + r * I, p) =
        (((F 0).pageMap (ζ, p)).1 + r, ((F 0).pageMap (ζ, p)).2) := by
      simp only [PlugField.pageMap, discMap, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
        I_re, mul_zero, add_zero, add_re, mul_re, sub_self]
      ring_nf
    rw [h4]
    exact (hψ.tendsto_atTop.comp tendsto_fst).prodMk
      (((continuous_fst.tendsto _).comp tendsto_snd |>.add (hs.comp tendsto_fst)).prodMk_nhds
        ((continuous_snd.tendsto _).comp tendsto_snd))
  exact h3.eventually (h (ζ + r * I) (by simpa [verticalStrip] using hζ) p hp (by simpa using h1))

/-- **Solutions whose zeros are on one disc** in the limit: if the disc meets the basepoint as often
as the labels at early and late times say, the means of the curvature of a subsequence tend to those
of the disc. -/
theorem exists_forall_exists_tendsto_of_notMem (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {d : M → Fin 3 → ℝ} {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) :
    ∃ ε₁ > 0, ∀ {φ : ℕ → ℕ} {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}, StrictMono φ →
      IsStripSequence (fun n => F (φ n)) A D ε P → ε < ε₁ → P.direction = d →
      ∀ {x y : SymmetricProductSpace S g × ℕ}
        {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
        (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u),
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2) → y.2 < T →
        (∀ n, ∀ᶠ t in atBot, IsNearLabel P (F 0) ε x.1 x.2 n t) →
        (∀ n, ∀ᶠ t in atTop, IsNearLabel P (F 0) ε y.1 y.2 n t) →
        (∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, p ∉ points (stripForm u (ζ.re, ζ.im)) →
          ∀ᶠ z in atTop ×ˢ 𝓝 ((F 0).pageMap (ζ, p)), z.2 ∉ P.smallSet z.1) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i : Weight × PageFunction c,
          Tendsto (fun n => ∫ t, i.1.1 t * (F (φ (ψ n))).curvature
            (fun x => (P.field (ψ n)).vector (d x) x) i.2.1 (P.path (ψ n) t)) atTop
              (𝓝 (∫ t, i.1.1 t * (C i.2.1 - 4 * π * discMean u i.2.1 t))) := by
  classical
  obtain ⟨ε₁, hε₁, h18⟩ := exists_forall_exists_hasLimit_shift hD hF
  refine ⟨ε₁, hε₁, fun {φ A D ε P} hφ hP hε hPd {x y u} hu hJ hn hyT h₀ h₁ h => ?_⟩
  subst hPd
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  have hfine := (hF.isFine_iff _).1 hP.isFine
  have hS (χ : ℕ → ℕ) (hχ : StrictMono χ) (s : ℕ → ℝ) (x k N B E)
      (h1 : IsLevelSequence (fun n => F (φ (χ n))) (fun n => A (χ n)) D ((P.comp hχ).shift s) ε
        x k) (h2 : HasLimit ((P.comp hχ).shift s) (F 0) N B E) (ζ : ℂ) (p : S)
      (h3 : (p, 2 - ζ.re) ∈ (F 0).page.source) (h4 : ζ.re < 0 ∨ 1 < ζ.re) :
      N ζ p = 0 ∨ N ζ p = ⊤ :=
    hP.eq_zero_or_eq_top χ hχ s x k N B E h1 ((hF.hasLimit_iff _).2 h2) ζ p (by rwa [hF.page_eq]) h4
  -- the chain of discs
  obtain ⟨ψ, hψ, m, s, q, N, v, rfl, rfl, hc⟩ := hP.exists_levels hD hP.isFine
    (fun χ hχ s x k N B E h1 h2 ζ p h3 => hP.eq_zero_or_eq_top χ hχ s x k N B E h1 h2 ζ p h3)
    (mem_inter_of_isWhitneyDisk hu).1 (mem_inter_of_isWhitneyDisk hu).2 hyT
    (fun n => (h₀ n).mono fun s => (hF.isNearLabel_iff _).2)
    fun n => (h₁ n).mono fun s => (hF.isNearLabel_iff _).2
  obtain ⟨σ, -, χ, hχ, hσ⟩ := isCompact_univ.tendsto_subseq
    (x := fun n j => (s n j : EReal)) fun n => mem_univ _
  obtain ⟨ψ, hψ, s, hσ, hc⟩ : ∃ (ψ' : ℕ → ℕ) (hψ' : StrictMono ψ') (s' : ℕ → Fin m → ℝ),
      (∀ j, Tendsto (fun n => (s' n j : EReal)) atTop (𝓝 (σ j))) ∧
        IsLevelChain (P.comp hψ') (F 0) ε s' q N v :=
    ⟨ψ ∘ χ, hψ.comp hχ, s ∘ χ, tendsto_pi_nhds.1 hσ, ((hF.isLevelChain_iff _).1 hc).comp hχ⟩
  have hk := hc.monotone_label
  -- the disc of a limit
  have key {χ : ℕ → ℕ} {hχ : StrictMono χ} {s : ℕ → ℝ} {r : ℝ}
      (hQ : IsPlugSequence (fun n => F (φ (χ n))) (fun n => A (χ n)) D ((P.comp hχ).shift s))
      (hs : Tendsto s atTop (𝓝 r)) {N B E} (hL : HasLimit ((P.comp hχ).shift s) (F 0) N B E)
      {p q : SymmetricProductSpace S g} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
      (hw : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) p q w)
      (hJw : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) w) {Z : Set ℂ}
      (hZ : Z.Finite) (hN : ∀ ζ ∈ verticalStrip 0 1, ζ ∉ Z → ∀ p ≠ c.symm 0,
        N ζ p = (points (stripForm w (ζ.re, ζ.im))).count p) : w = translate r u :=
    eq_of_forall_mem_points hD.isCurveFamily_upper.disjoint hw (hu.comp_diskTranslation _)
      hJw (isHolomorphicDisk_translate GenericCurves.isAlmostComplexPath_complexStructurePath.1 hJ
        r) (hz hD.disjoint_upper) hZ fun ζ hζ hζZ p hp hpz =>
          mem_points_of_ne_zero hF h hQ hs hL hζ hpz (by
            rw [hN ζ hζ hζZ p hpz]
            simpa using hp)
  by_cases hr : ∃ j, ∃ r : ℝ, σ j = r
  · obtain ⟨j, r, hj⟩ := hr
    have hs : Tendsto (fun n => s n j) atTop (𝓝 r) := EReal.tendsto_coe.1 (hj ▸ hσ j)
    obtain ⟨B, E, hL, -⟩ := hc.exists_hasLimit j
    have hv : v j = translate r u := key
      ((hP.toIsPlugSequence.comp hψ).shift (fun n => hP.strength_pos _) _) hs hL
        (hc.isLevel j).isWhitneyDisk (hc.isLevel j).isHolomorphicDisk (hc.isLevel j).finite
          fun ζ hζ hζZ p _ => ((hc.isLevel j).count_eq ζ hζ (fun p hp => hζZ ⟨hζ, p, hp⟩) p).symm
    obtain ⟨h2, h3⟩ : ∃ h : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
        (q 0).1 (q (Fin.last m)).1 (v j), HasClassMultiplicity SymmetricProductSpace.mk
          (fun j => range (a j)) (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨v j, h⟩)
          ((q (Fin.last m)).2 - (q 0).2 : ℤ) := by
      rw [hv]
      exact ⟨hu.comp_diskTranslation _, (hu.whitneyClass_mk_comp_diskTranslation _).symm ▸ hn⟩
    have h4 := (hc.isLevel j).add_le (hz hD.disjoint_lower) (hz hD.disjoint_upper) h2 h3
    have h5 : (q 0).2 ≤ (q j.castSucc).2 := hk (Fin.zero_le _)
    have h6 : (q j.succ).2 ≤ (q (Fin.last m)).2 := hk (Fin.le_last _)
    have h7 := h4.2 (by omega)
    refine ⟨ψ, hψ, fun i => ?_⟩
    have h8 := tendsto_integral_mul_comp_add (((hP.toIsPlugSequence.comp hψ)
      |>.eventually_continuous_curvature i.2.2.1.continuous i.2.2.2.1 i.2.2.2.2).mono fun n hn =>
        (hn.comp (continuous_add_const (s n j))).locallyIntegrable) (fun ρ hρ hρs =>
          hc.tendsto_discMean hD hF hC (hφ.comp hψ) hfine (hP.toIsPlugSequence.comp hψ) rfl j
            i.2.2.1 i.2.2.2.1 i.2.2.2.2 hρ hρs fun ζ hζ _ p => h7 ζ hζ p) i.1.2.1 i.1.2.2 hs.neg
    simpa [hv, discMean_translate] using! h8
  · obtain ⟨i, hi⟩ := hc.exists_isNearLabel_of_tendsto hσ fun j => by
      induction h : σ j with
      | bot => exact .inl rfl
      | coe r => exact absurd ⟨j, r, h⟩ hr
      | top => exact .inr rfl
    obtain ⟨χ, hχ, N, B, E, hQ, hb, hL, hN⟩ := h18 (φ ∘ ψ) ε _ D (P.comp hψ) hε hfine
      (hP.toIsPlugSequence.comp hψ) (fun χ hχ => hS (ψ ∘ χ) (hψ.comp hχ)) _
        (hc.mem_torus (mem_inter_of_isWhitneyDisk hu).1 i) (q i).2
          ((Nat.cast_le.2 (hk (Fin.le_last i))).trans_lt hyT) (fun _ => 0) fun n => by
            simpa using hi n
    have hqi := hc.mem_torus (mem_inter_of_isWhitneyDisk hu).1 i
    have hN' (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (p : S) (hp : p ≠ c.symm 0) :
        N ζ p = (points (stripForm (.const (closedBall 0 1) (q i).1) (ζ.re, ζ.im))).count p := by
      rw [hN ζ hζ p hp, stripForm_const]
    have h1 := key (hχ := hψ.comp hχ) (r := 0) hQ tendsto_const_nhds hL
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hqi.1, fun _ _ _ => hqi.2⟩
      (PlaneModel.isHolomorphicDisk_constDisk _ _) finite_empty fun ζ hζ _ => hN' ζ hζ
    refine ⟨ψ ∘ χ, hψ.comp hχ, fun i => ?_⟩
    have h2 := hC.tendsto_discMean (hφ.comp (hψ.comp hχ)) hQ rfl hb hL isOpen_univ
      (fun ζ hζ _ => hN' ζ hζ) i.2.2.1 i.2.2.2.1 i.2.2.2.2 i.1.2.1 i.1.2.2 (subset_univ _)
    simpa [h1, discMean_translate, PathSequence.shift, PathSequence.comp] using h2

end SeibergWitten.HeegaardPlug
