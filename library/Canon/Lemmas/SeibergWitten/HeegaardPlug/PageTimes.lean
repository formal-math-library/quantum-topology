/-
The complex times of the pages that solutions pass outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassedWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassingClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageWinding

/-!
# The complex times of pages

We consider solutions for larger and larger multiples of a still field, which pass a page outside a
plug. Three clocks compare this page with that of known solutions. They show its complex time if the
two pages are near each other. At the time zero the spinor is small near this page only.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks.eventually_norm_sub_lt`: what clocks show.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_time_of_seq`: the pages of sequences.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_time`: the pages of single solutions.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open SeibergWitten.LargeField (alphaPart)
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- The clocks are outside the plug. -/
theorem PlugField.PageDisc.Clocks.tsupport_factor_subset {X : F.PageDisc} {O : Set (ℝ × M)}
    (Z : X.Clocks O) (hT : 6 < T) (hO : O ⊆ F.planeMap X.time '' (univ ×ˢ ball 0 (1 / 4)))
    (i : Fin 3) : tsupport (Z.factor i) ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} := by
  -- the weight is not zero
  obtain ⟨t, ht⟩ : ∃ t, (Z.weight i).1 t ≠ 0 := by
    by_contra! h
    have h0 (σ : ℂ) : F.planeIntegral F.isFrame (fun t y =>
        (Z.weight i).1 t • gradientForm F.frame (Z.factor i) Z.primitive y, 0) σ = 0 := by
      have h1 : (fun t y => (Z.weight i).1 t • gradientForm F.frame (Z.factor i) Z.primitive y) =
          0 := funext fun t => funext fun y => by rw [h, zero_smul]; rfl
      rw [h1]
      simp [PlugField.planeIntegral, PathForm.apply]
    have hs := Z.size_mem.1
    have hX {z : ℂ} (hz : |z.im| ≤ 1 / 4) : (X.time + z).im ∈ Ioo (5 / 2) (T + 1 / 2) := by
      rw [add_im, X.im_time]
      constructor <;> linarith [abs_le.1 hz]
    obtain ⟨-, -, h1, -⟩ := Z.planeIntegral_eq F.isFrame (hX (z := 0) (by simp))
    let z : ℂ := ⟨Z.size / 4, Z.size / 4⟩
    have hz : ‖z‖ ≤ Z.size := (norm_le_abs_re_add_abs_im z).trans (by
      simp only [z, abs_of_pos (by linarith : 0 < Z.size / 4)]
      linarith)
    obtain ⟨-, -, -, h2⟩ := Z.planeIntegral_eq F.isFrame (hX (z := z) (by
      simp only [z, abs_of_pos (by linarith : 0 < Z.size / 4)]
      linarith [Z.size_mem.2]))
    rw [add_sub_cancel_left] at h2
    obtain ⟨h2, h3⟩ := h2 hz
    have h4 := h1 (by simpa using (by linarith : 0 ≤ Z.size / 8))
    have h5 := hs.ne'
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have h6 := h2.symm.trans (congrArg₂ (fun s t : ℝ => -s - -t) (h0 _) (h0 _))
      simp [z, h5] at h6
    · have h6 := h3.symm.trans (congrArg₂ (fun s t : ℝ => -s - -t) (h0 _) (h0 _))
      simp [z, h5] at h6
    · simpa using h4.symm.trans (congrArg Neg.neg (h0 _))
  intro y hy
  obtain ⟨⟨w, z⟩, ⟨-, hz⟩, h1⟩ := hO (Z.prod_subset i (mk_mem_prod (subset_tsupport _ ht) hy))
  refine ⟨(w, (X.time + z).im), ?_, ?_⟩
  · have h2 := abs_le.1 ((abs_im_le_norm z).trans (mem_ball_zero_iff.1 hz).le)
    rw [mem_ofPred_eq, add_im, X.im_time]
    constructor <;> linarith
  · rw [F.planeMap_eq] at h1
    exact congrArg Prod.snd h1

/-- **The clocks show the complex time** `σ` of a page, if they tend to the integrals over it. -/
theorem PlugField.PageDisc.Clocks.eventually_norm_sub_lt {X : F.PageDisc} {O : Set (ℝ × M)}
    (Z : X.Clocks O) (hT : 6 < T) {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {σ : ℂ}
    (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) {τ : Fin 3 → ℕ → ℝ}
    (hτ : ∀ i,
      let V := F.planeIntegral hf
        (fun t y => (Z.weight i).1 t • gradientForm f (Z.factor i) Z.primitive y, 0)
      Tendsto (τ i) atTop (𝓝 (4 * π * (V X.time - V σ)))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in atTop, (-(2 * π) ≤ τ 2 j → ‖σ - X.time‖ < Z.size) ∧
      (‖σ - X.time‖ ≤ Z.size / 8 → -(2 * π) < τ 2 j) ∧
      (‖σ - X.time‖ ≤ Z.size → ‖(⟨τ 0 j, τ 1 j⟩ : ℂ) - 4 * π * (σ - X.time)‖ < e) := by
  have hs := Z.size_mem.1
  have hπ := Real.pi_pos
  obtain ⟨-, -, hX, -⟩ := Z.planeIntegral_eq hf (σ := X.time) ⟨by rw [X.im_time]; norm_num,
    by rw [X.im_time]; linarith⟩
  obtain ⟨-, h1, h2, h3⟩ := Z.planeIntegral_eq hf hσ
  beta_reduce at hX h1 h2 h3
  replace hX := hX (by rw [sub_self, norm_zero]; positivity)
  refine .and ?_ (.and ?_ ?_)
  · by_cases h : ‖σ - X.time‖ < Z.size
    · exact .of_forall fun _ _ => h
    have h4 := not_not.1 fun h5 => h (h1 h5)
    refine ((hτ 2).eventually_lt_const (u := -(2 * π)) ?_).mono fun j hj hj' => absurd hj' hj.not_ge
    nlinarith
  · refine eventually_imp_distrib_left.2 fun h => (hτ 2).eventually_const_lt ?_
    nlinarith [h2 h]
  · refine eventually_imp_distrib_left.2 fun h => ?_
    obtain ⟨h4, h5⟩ := h3 h
    have h6 := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      ((hτ 0).prodMk_nhds (hτ 1))
    have h7 : equivRealProdCLM.symm (4 * π * (σ - X.time).re, 4 * π * (σ - X.time).im) =
      4 * π * (σ - X.time) := by apply Complex.ext <;> simp
    rw [← h4, ← h5, neg_sub_neg, neg_sub_neg] at h7
    rw [h7] at h6
    exact (Metric.tendsto_nhds.1 h6 e he).mono fun j hj => (dist_eq_norm _ _).symm.trans_lt hj

/-- **Small spinors** at the time zero are near the page to which the zeros of solutions tend. -/
theorem IsFieldSequence.eventually_norm_sub_lt [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {A : Set M} {ε D : ℝ} {Q : PathSequence o} (h : IsFieldSequence F A ε D Q)
    (hT : 6 < T) {σ : ℂ} (hQ : ∀ q : ℂ × ℂ, (σ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      Q.TendstoAt (F.planeMap σ) (fun _ z => if z = 0 then 1 else 0) q) {e : ℝ} (he : 0 < e)
    (B : ℝ) : ∀ᶠ i in atTop, ∀ (w : ℂ) (t : ℝ), ‖w‖ ≤ B → t ∈ Icc (11 / 4) (17 / 4) →
      (0, F.back (w, t)) ∈ Q.smallSet i → ‖(⟨F.backHeight w, t⟩ : ℂ) - σ‖ < e := by
  let ζ (p : ℂ × ℝ) : ℂ := ⟨F.backHeight p.1, p.2⟩
  let Φ (p : ℂ × ℝ) : ℝ × M := (0, F.back p)
  let K : Set (ℂ × ℝ) := closedBall 0 B ×ˢ Icc (11 / 4) (17 / 4) ∩ {p | e ≤ ‖ζ p - σ‖}
  have hζ : Continuous ζ := Complex.equivRealProdCLM.symm.continuous.comp
    (((F.contDiff_backHeight hT).continuous.comp continuous_fst).prodMk continuous_snd)
  have him {p : ℂ × ℝ} (hp : p ∈ K) : (ζ p).im ∈ Ioo (5 / 2) (T + 1 / 2) :=
    ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩
  have hK : IsCompact (Φ '' K) :=
    (((isCompact_closedBall 0 B).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (hζ.sub continuous_const).norm)).image_of_continuousOn
        (continuousOn_const.prodMk (F.back.continuousOn.mono fun p hp =>
          (F.mem_back_source_of_mem (him hp) hT p.1).1))
  have h1 : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (Φ '' K), z.2 ∉ Q.smallSet z.1 := by
    rw [hK.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    rintro _ ⟨p, hp, rfl⟩
    by_contra h2
    refine he.not_ge (hp.2.trans_eq ?_)
    rw [h.eq_of_frequently hT (him hp) hQ (p := Φ p) ?_ (by simpa using h2), sub_self, norm_zero]
    rw [PlugField.plane_eq_range hT (him hp)]
    exact ⟨p.1, (F.backMap_eq _ _).trans (Prod.ext (sub_self _) rfl)⟩
  obtain ⟨pa, hpa, pb, hpb, h2⟩ := eventually_prod_iff.1 h1
  filter_upwards [hpa] with i hi w t hw ht hs
  by_contra! h3
  exact h2 hi (hpb.self_of_nhdsSet _ ⟨(w, t), ⟨⟨mem_closedBall_zero_iff.2 hw, ht⟩, h3⟩, rfl⟩) hs

section Lines

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1) (ht : (F 0).HasTime)
  (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x)
  {k : ℕ} (hk : (k + 1 : ℕ) < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
  (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
      HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
        (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x)
  {κ ℓ : ℝ} (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {X : (F 0).PageDisc} {O : Set (ℝ × M)}
  (Z : X.Clocks O) (hO : O ⊆ (F 0).planeMap X.time '' (univ ×ˢ ball 0 (1 / 4)))
include hD hF hw hA hd hd1 ht hpos hshort hx' hk D hu hO

/-- **Lines that pass a page**: after the choice of a subsequence their zeros tend to one page, and
the clocks show its complex time. -/
theorem exists_forall_exists_time_of_seq : ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
    HoldsForFineFields F w A P ν ε δ fun {n h H _ _} η N =>
      ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (G : ExactField o) (δ₁ η₁ : ℝ)
        (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x) v G G x k (k + 1) 2 δ₁ η₁
          (some X.time)), R.IsPage x' Z → direction N.isFrame v = d → N.IsStill η x' G →
        ∀ x₁ x₂ z₀, R.AreLines x ε₀ x₁ x₂ z₀ → ∀ (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field M),
        Tendsto r atTop atTop →
        (∀ i, (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ (r i) x k (z₀ (r i))) →
        (∀ i, (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ (r i) x k (z i)) →
        ∃ (φ : ℕ → ℕ) (σ : ℂ), StrictMono φ ∧ σ.im ∈ Icc (11 / 4) (13 / 4) ∧
          (∀ i, let θ := gradientForm N.frame (Z.factor i) Z.primitive
            let V := (F 0).planeIntegral N.isFrame (fun t y => (Z.weight i).1 t • θ y, 0)
            Tendsto (fun j => curvatureMean N.isFrame v (Z.weight i).1 θ (z (φ j)) -
              curvatureMean N.isFrame v (Z.weight i).1 θ (z₀ (r (φ j)))) atTop
                (𝓝 (4 * π * (V X.time - V σ)))) ∧
          (∀ e > 0, ∀ B : ℝ, ∀ᶠ i in atTop, ∀ (w : ℂ) (t : ℝ), ‖w‖ ≤ B →
            t ∈ Icc (11 / 4) (17 / 4) → let y := (F 0).back (w, t)
              ‖alphaPart ((F n).field y) (d y) ((√(r (φ i)))⁻¹ • (z (φ i) 0).2 y)‖ ^ 2 < 3 / 4 →
                ‖(⟨(F 0).backHeight w, t⟩ : ℂ) - σ‖ < e) ∧
          (σ = X.time → ∀ s : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame s →
            (∀ p ∈ R.zeros, s p.1 p.2 = 0) → HasZeroLimit N.isFrame v D₀ (r ∘ φ)
              (fun i => R.perturbation (r (φ i))) s (z ∘ φ)) := by
  have hx := (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  have hT := hD.lt
  obtain ⟨C', hC'⟩ := Finite.exists_le fun j => |x' j|
  obtain ⟨ε₁, hε₁, h1⟩ :=
    exists_forall_exists_planes hD hF hw hA hd hd1 ht hpos hshort D hk hu C'
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => ?_⟩
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hT).mono fun n hn _ => hn)
  refine ((h1 ε₀ hε₀ hfine D₀ (R₀ + 1)).and (hthin.and
    (hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 4 by norm_num)))).mono ?_
  rintro n h H μ B η N - ⟨h1, hFn, hh, hB, hμ, -⟩ v G δ₁ η₁ R hRp hv hG x₁ x₂ z₀ hz₀ r z hr hz₀r hzr
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ h + 1 by linarith)]
  have hGF (y : M) (hy : y ∉ A n) : G.field y = (F n).field y ∧
      ∀ k, N.frame k y = (F n).frame k y := by
    refine ⟨?_, N.frame_eq y hy⟩
    rw [← (N.field_eq_of_notMem (hA.isClosed n) hB0 hy).1,
      ← (R.isGuided.eventually_field_eq_of_notMem hμ.1 hy).self_of_nhds 0, hRp.field_eq]
  have hx'' (j) : P j (x' j) ∈ points x ∧ |x' j| ≤ C' := ⟨hx' j, hC' j⟩
  -- both families of lines pass pages
  obtain ⟨Z', hZ0, hZ1⟩ : ∃ Z' : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M,
    Z' 0 = z ∧ Z' 1 = fun i => z₀ (r i) := ⟨![_, _], rfl, rfl⟩
  have hZ' (j i) : (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ (r i) x k (Z' j i) := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    exacts [hZ0 ▸ hzr i, hZ1 ▸ hz₀r i]
  choose Q hQ hQr hQz using fun j => PlugField.exists_passesPage hFn hD ((hF.isFine_iff n).2 hfine)
    hx (hA.isClosed n) ((hA.handles_subset n).trans interior_subset) N.isFrame hG.frame_eq.symm hGF
    (hv ▸ hd) (fun y => hv ▸ hd1 y) hr (hZ' j)
  rw [hv] at hQ
  obtain ⟨φ, hφ, σ, hσ, hσF, hσQ, hσZ, hσ1, hclock⟩ := h1 v x' G hv hx'' hG r Z' Q fun j =>
    ⟨hQ j, hQr j, fun i => congrFun (hQz j) i, fun i => (hZ' j i).isFlowOn,
      fun i s t => (hZ' j i).integral_le⟩
  -- the second page is known
  have hzeros : R.zeros = N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) ∪
      (F n).plane X.time ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2} := by
    rw [← hRp.curve_eq]
    rfl
  have hpert (r : ℝ) : R.perturbation r = fun _ => r • G.field := funext fun t => funext fun y =>
    R.perturbation_eq_smul r t fun t => by rw [hRp.field_eq]
  have hσX : σ 1 = X.time := hσ1 1 X.time (by rw [X.im_time]; norm_num) fun s hs hs0 => by
    obtain ⟨E, hE⟩ := hz₀.exists_hasZeroLimit
    have h3 := hE s hs (hzeros ▸ hs0) r hr
    simp only [hpert] at h3
    rw [hZ1]
    exact ⟨h3.eventually_flow, .of_forall fun i => integral_extendedSection_le N.isFrame
      (hz₀r i).isFlowOn.1 fun s t => (hz₀r i).integral_le, h3.eventually_isVacuumOff⟩
  have hV (θ : PathForm M) : (F n).planeIntegral N.isFrame θ = (F 0).planeIntegral N.isFrame θ :=
    congrArg (fun (f : ℂ × ℂ → ℝ × M) (σ : ℂ) => ∫ w, θ.apply N.isFrame (f (2 + I * σ, w))
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => f (2 + I * σ, w)) w (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => f (2 + I * σ, w)) w I)) (hF.backMap_eq n)
  refine ⟨φ, σ 0, hφ, hσ 0, fun i => ?_, fun e he B => ?_, fun hσ0 s hs hs0 => ?_⟩
  · have h3 := hclock (Z.weight i).1 (gradientForm N.frame (Z.factor i) Z.primitive)
      (Z.weight i).2.1 (Z.weight i).2.2
      (contMDiff_gradientForm (Z.contMDiff_factor i) Z.contMDiff_primitive N.isFrame)
      ((tsupport_gradientForm_subset _ _ _).trans (hF.back_eq n ▸ Z.tsupport_factor_subset hT hO i))
    rw [hσX, hZ0, hZ1, hV] at h3
    exact h3
  · filter_upwards [(hσF 0).eventually_norm_sub_lt hT (hσQ 0) he B] with i hi w t hw ht y hy
    rw [← hF.backHeight_eq n]
    refine hi w t hw ht ?_
    rw [hF.back_eq n, ((Q 0).comp hφ).smallSet_eq ((hQ 0).field_eq _)]
    change ‖alphaPart _ (SeibergWitten.direction _ _ y) (((Q 0).path (φ i) 0).2 y)‖ ^ 2 < _
    rw [ExactField.direction_eq ((Q 0).comp hφ).direction_self, hQz, hZ0]
    exact (hQ 0).direction_eq ▸ hy
  · have h3 := hσZ 0 s hs (hσ0 ▸ hzeros ▸ hs0)
    simp only [hpert]
    rwa [hZ0] at h3

/-- **The pages of exact lines** that pass a page: the clocks show their complex times. The spinor
at the time zero is small near the page only. -/
theorem exists_forall_exists_time : ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
    HoldsForFineFields F w A P ν ε δ fun {n h H _ _} η N =>
      ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (G : ExactField o) (δ₁ η₁ : ℝ)
        (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x) v G G x k (k + 1) 2 δ₁ η₁
          (some X.time)), R.IsPage x' Z → direction N.isFrame v = d → N.IsStill η x' G →
        ∀ x₁ x₂ z₀, R.AreLines x ε₀ x₁ x₂ z₀ → ∀ e > 0, ∀ B : ℝ, ∀ᶠ r in atTop, ∀ z,
          (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ r x k (z₀ r) →
          (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ r x k z →
          let τ (i : Fin 3) := curvatureMean N.isFrame v (Z.weight i).1
            (gradientForm N.frame (Z.factor i) Z.primitive)
          ∃ σ : ℂ, (τ 2 (z₀ r) - 2 * π ≤ τ 2 z → ‖σ - X.time‖ < Z.size) ∧
            (‖σ - X.time‖ ≤ Z.size / 8 → τ 2 (z₀ r) - 2 * π < τ 2 z) ∧
            (‖σ - X.time‖ ≤ Z.size →
              ‖(⟨τ 0 z - τ 0 (z₀ r), τ 1 z - τ 1 (z₀ r)⟩ : ℂ) - 4 * π * (σ - X.time)‖ < e) ∧
            ∀ (w : ℂ) (t : ℝ), ‖w‖ ≤ B → t ∈ Icc (11 / 4) (17 / 4) → let y := (F 0).back (w, t)
              ‖alphaPart ((F n).field y) (d y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4 →
                ‖(⟨(F 0).backHeight w, t⟩ : ℂ) - σ‖ < e := by
  have hT := hD.lt
  obtain ⟨ε₁, hε₁, h1⟩ :=
    exists_forall_exists_time_of_seq hD hF hw hA hd hd1 ht hpos hshort hx' hk D hu C K Z hO
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => (h1 ε₀ hε₀ hfine D₀ R₀).mono ?_⟩
  intro n h H μ B' η N _ h1 v G δ₁ η₁ R hRp hv hG x₁ x₂ z₀ hz₀ e he B
  by_contra hcon
  obtain ⟨r, hr, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  simp only [not_forall] at hbad
  choose z hz₀r hzr hbad using hbad
  obtain ⟨φ, σ, hφ, hσ, hclock, hsmall, -⟩ := h1 v G δ₁ η₁ R hRp hv hG x₁ x₂ z₀ hz₀ r z hr hz₀r hzr
  have h2 := (Z.eventually_norm_sub_lt hT N.isFrame ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hclock
    he).and (hsmall e he B)
  obtain ⟨j, ⟨h3, h4, h5⟩, h6⟩ := h2.exists
  exact hbad (φ j) ⟨σ, fun h => h3 (by linarith), fun h => by linarith [h4 h], h5, h6⟩

end Lines

end SeibergWitten.HeegaardPlug
