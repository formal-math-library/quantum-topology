/-
Solutions of the Seiberg-Witten equations whose zeros tend to one page outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassingClocks

/-!
# Solutions that tend to a page

Let solutions for larger and larger multiples of a field that does not move pass pages outside a
plug. After the choice of a subsequence their zeros tend to one page. Away from this page the
components of their spinors do not vanish, and along circles about it they turn once.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.TendsToPage`: solutions whose zeros tend to a page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.TendsToPage.eventually_spinorInner_ne_zero`: components of
  their spinors off the page.
* `SeibergWitten.HeegaardPlug.exists_forall_eventually_of_tendsToPage`: lines that pass pages.
-/

open Complex EmbeddedContact.Ends Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open Manifold MeasureTheory Metric MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open SeibergWitten.LargeField (alphaPart)
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The paths `z i` are solutions for `r i` times a field that is, outside the plug, that of `F`.
There their zeros tend to the page with the complex time `σ`. -/
structure PlugField.TendsToPage {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (d : M → Fin 3 → ℝ) (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field M) (σ : ℂ) : Prop where
  im_mem : σ.im ∈ Icc (11 / 4) (13 / 4)
  exists_pathSequence : ∃ (A : Set M) (ε D : ℝ) (P : PathSequence o), IsFieldSequence F A ε D P ∧
    P.direction = d ∧ P.strength = r ∧ (∀ i, P.path i = scaledPath (r i) (z i)) ∧
      ∀ q : ℂ × ℂ, (σ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
        P.TendstoAt (F.planeMap σ) (fun _ z => if z = 0 then 1 else 0) q

namespace PlugField.TendsToPage

variable [T2Space M] [CompactSpace M] {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {d : M → Fin 3 → ℝ} {r : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field M} {σ : ℂ} {ψ : ℍ[ℝ]}

/-- **Components of spinors** do not vanish near points on other pages. -/
theorem eventually_spinorInner_ne_zero (h : F.TendsToPage d r z σ) (hT : 6 < T) {x : ℂ × ℂ}
    (hx : (σ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)) (hx0 : x.2 ≠ 0) {t : ℝ} {y : M}
    (hy : F.planeMap σ x = (t, y)) (hψ : alphaPart (F.field y) (d y) ψ ≠ 0) :
    ∀ᶠ q in atTop ×ˢ 𝓝 y, spinorInner (d q.2) ((z q.1 t).2 q.2) ψ ≠ 0 := by
  obtain ⟨A, ε, D, P, hP, rfl, rfl, hPz, hlim⟩ := h.exists_pathSequence
  have hb := F.mem_back_source_of_mem hx hT x.1
  have hyb : F.back (x.1, (σ + x.2).im) = y := congrArg Prod.snd ((F.planeMap_eq x).symm.trans hy)
  have hyA : y ∉ A := fun h1 =>
    disjoint_left.1 hP.disjoint h1 (.inl (hyb ▸ F.back.map_source hb.1))
  have h1 := ((hlim x hx).eq_zero_iff (hP.isSteadyAt (hy ▸ hyA))
    (F.isBox_planeMap.map_nhds F.isComplexChart_planeMap.isOpen hb)).1 (if_neg hx0)
  rw [hy] at h1
  -- near the point the part `β` is small
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨K, hKy, hK, hKc⟩ := local_compact_nhds ((hP.isClosed.isOpen_compl.eventually_mem hyA).and
    ((continuous_alphaPart F.contMDiff.continuous P.contMDiff_direction.continuous
      (continuous_const (y := ψ))).continuousAt.eventually_ne hψ))
  have h2 := P.eventually_norm_betaPart_lt hP.field_eq hKc (fun p hp => hP.isSteadyAt (hK hp).1)
    (fun p hp => (hK hp).2) t
  have h3 : Tendsto (fun q : ℕ × M => (q.1, t, q.2)) (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (t, y)) :=
    tendsto_fst.prodMk ((Continuous.prodMk_right t).continuousAt.tendsto.comp tendsto_snd)
  filter_upwards [h3.eventually h1, tendsto_fst.eventually h2, tendsto_snd.eventually hKy]
    with q h1 h2 h3 h4
  refine spinorInner_ne_zero (F.dotProduct_self q.2 fun h5 => (hK h3).1 (hP.handles_subset h5))
    (P.direction_self q.2) (h2 q.2 h3 h1) ?_
  rw [hPz]
  exact (spinorInner_smul_left _ _ _ _).trans (by rw [h4, mul_zero])

/-- **Components turn once** along circles about the page. -/
theorem eventually_hasWinding {X : F.PageDisc} (h : F.TendsToPage d r z X.time) (hT : 6 < T) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 (1 / 2)) (hρX : ρ ≤ X.radius)
    (hψ : ∀ w, ‖w‖ ≤ ρ → alphaPart (F.field (X.point w)) (d (X.point w)) ψ ≠ 0) :
    ∀ᶠ i in atTop, HasWinding (fun t =>
      spinorInner (d (X.point (ρ * exp (2 * Real.pi * t * I))))
        ((z i 0).2 (X.point (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 1 := by
  obtain ⟨A, ε, D, P, hP, rfl, rfl, hPz, hlim⟩ := h.exists_pathSequence
  exact hP.eventually_hasWinding hT X hlim hPz hρ hρX hψ

/-- If components vanish at points of a disc across the pages, these tend to the point of the disc
that is on the page. -/
theorem eq_of_tendsto {X : F.PageDisc} (h : F.TendsToPage d r z σ) (hT : 6 < T) {l : Filter ℕ}
    (hl : l ≤ atTop) {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w l (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 2)
    (hwX : ‖w₀‖ ≤ X.radius) (hψ : alphaPart (F.field (X.point w₀)) (d (X.point w₀)) ψ ≠ 0)
    (h0 : ∃ᶠ i in l, spinorInner (d (X.point (w i))) ((z i 0).2 (X.point (w i))) ψ = 0) :
    σ = X.time + w₀ := by
  by_contra hne
  have h1 : σ + (X.time + w₀ - σ) = X.time + w₀ := add_sub_cancel _ _
  have h2 : F.planeMap σ (X.place w₀.re, X.time + w₀ - σ) = (0, X.point w₀) := by
    rw [← X.planeMap_eq hwX, F.planeMap_eq, F.planeMap_eq, h1]
  have h3 := h.eventually_spinorInner_ne_zero hT (x := (X.place w₀.re, X.time + w₀ - σ)) (by
    rw [h1, add_im, X.im_time]
    have h4 := abs_lt.1 ((abs_im_le_norm w₀).trans_lt hw₀)
    constructor <;> linarith [h4.1, h4.2]) (sub_ne_zero.2 (Ne.symm hne)) h2 hψ
  have h4 : Tendsto (fun i => (i, X.point (w i))) l (atTop ×ˢ 𝓝 (X.point w₀)) :=
    (tendsto_id'.2 hl).prodMk ((X.continuous_point.tendsto w₀).comp hw)
  exact h0 (h4.eventually h3)

end PlugField.TendsToPage

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Properties of lines that pass pages** hold for large multiples of a field if they hold for
members of all sequences of such lines whose zeros tend to the lines of the generator and one page.
We compare the clocks with those of other lines `s r`, whose page is known. -/
theorem exists_forall_eventually_of_tendsToPage (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {x : SymmetricProductSpace S g}
    (D : RegularDisc q a b (c.symm 0) x x (.const _ x) 0) {k : ℕ} (hk : (k + 1 : ℕ) < T)
    (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x) (C : ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        ∀ (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o),
          (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) → N.IsStill η x' G →
        let u (y : M) : TangentSpace (𝓡 3) y := ∑ j, d y j • N.frame j y
        let IsLine r (z : ℝ → MonopoleFloer.Field M) :=
          (F n).IsPageLine N.isFrame u G.field ε₀ D₀ R₀ r x k z
        let HasZeros E σ (r : ℕ → ℝ) z := ∀ s : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame s →
          (∀ p ∈ N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) ∪ (F n).plane σ ∪
            {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}, s p.1 p.2 = 0) →
          HasZeroLimit N.isFrame u E r (fun i _ => r i • G.field) s z
        ∀ (s : ℝ → ℝ → MonopoleFloer.Field M) (σ₁ : ℂ), σ₁.im ∈ Icc (11 / 4) (13 / 4) →
          (∃ E, ∀ r, Tendsto r atTop atTop → HasZeros E σ₁ r fun i => s (r i)) →
        ∀ p : ℝ → (ℝ → MonopoleFloer.Field M) → Prop,
          (∀ (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field M) (σ₀ : ℂ), Tendsto r atTop atTop →
            (∀ i, IsLine (r i) (z i)) → (F n).TendsToPage d r z σ₀ →
            (F n).TendsToPage d r (fun i => s (r i)) σ₁ → HasZeros D₀ σ₀ r z →
            (∀ (w₁ : ℝ → ℝ) (θ : M → Fin 3 → ℝ), ContDiff ℝ ∞ w₁ → HasCompactSupport w₁ →
              ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ →
              tsupport θ ⊆ (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
              let V := (F n).planeIntegral N.isFrame (fun t y => w₁ t • θ y, 0)
              Tendsto (fun i => curvatureMean N.isFrame u w₁ θ (z i) -
                curvatureMean N.isFrame u w₁ θ (s (r i))) atTop (𝓝 (4 * π * (V σ₁ - V σ₀)))) →
            ∃ i, p (r i) (z i)) →
          ∀ᶠ r in atTop, IsLine r (s r) → ∀ z, IsLine r z → p r z := by
  have hx := (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  have hn : HoldsForFineFields F w A P ν ε δ fun {n _ H μ B} _ _ =>
      (F n).IsThin ∧ 0 < μ ∧ H.radius 0 < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    filter_upwards [hF.eventually_isThin hD.lt] with n h1
    refine .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
      .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N hN using ⟨h1, hμ, hB⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_planes hD hF hw hA hd hd1 ht hpos hshort D hk hu C
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => ?_⟩
  refine (((h1 ε₀ hε₀ hfine D₀ (R₀ + 1)).and hn).and (hA.holds_isGuided_const hD hw one_pos one_pos
    (C := fun _ => |C|) fun _ => abs_nonneg C)).mono fun {n _ _ _ _} η N _ h => ?_
  obtain ⟨⟨h1, hthin, hμ, hB⟩, K, hK⟩ := h
  intro x' G hx' hG u IsLine HasZeros s σ₁ hσ₁ hE p hp
  obtain ⟨-, -, hguid⟩ := hK x x' G hx (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hG
  have hv : direction N.isFrame u = d :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hd1 y)
  by_contra hcon
  obtain ⟨r, hr, h2⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  simp only [not_forall, exists_prop] at h2
  choose hs z hz hzp using h2
  -- the lines as sequences of paths
  have key {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ i, IsLine (r i) (z i)) :=
    hthin.exists_passesPage (hA.isClosed n) ((hA.handles_subset n).trans interior_subset) hd hd1
      G.contMDiff (fun y hy => ⟨N.frame_eq y hy,
        ((hguid.eventually_field_eq_of_notMem hμ hy).self_of_nhds 0).trans
          (N.field_eq_of_notMem (hA.isClosed n) hB hy).1⟩) hr hD ((hF.isFine_iff n).2 hfine) hx hz
  obtain ⟨Q₀, hQ₀, hr₀, hz₀⟩ := key hz
  obtain ⟨Q₁, hQ₁, hr₁, hz₁⟩ := key hs
  obtain ⟨φ, hφ, τ, hτ, hfs, hτT, hZ, hτ1, hclock⟩ := h1 u x' G hv hx' hG r ![z, fun i => s (r i)]
    ![Q₀, Q₁] (Fin.forall_fin_two.2 ⟨⟨hQ₀, hr₀, hz₀, fun i => (hz i).isFlowOn, fun i _ _ =>
      (hz i).integral_le⟩, ⟨hQ₁, hr₁, hz₁, fun i => (hs i).isFlowOn, fun i _ _ =>
        (hs i).integral_le⟩⟩)
  obtain ⟨E, hE⟩ := hE
  obtain rfl : τ 1 = σ₁ := hτ1 1 σ₁ hσ₁ fun σ hσ hσ0 => ⟨(hE r hr σ hσ hσ0).eventually_flow,
    .of_forall fun i => integral_extendedSection_le N.isFrame (hs i).isFlowOn.1 fun _ _ =>
      (hs i).integral_le, (hE r hr σ hσ hσ0).eventually_isVacuumOff⟩
  obtain ⟨i, hi⟩ := hp (r ∘ φ) (z ∘ φ) (τ 0) (hr.comp hφ.tendsto_atTop) (fun i => hz (φ i))
    ⟨hτ 0, _, _, _, Q₀.comp hφ, hfs 0, hQ₀.direction_eq, congrArg (· ∘ φ) hr₀,
      fun i => hz₀ (φ i), hτT 0⟩
    ⟨hτ 1, _, _, _, Q₁.comp hφ, hfs 1, hQ₁.direction_eq, congrArg (· ∘ φ) hr₁,
      fun i => hz₁ (φ i), hτT 1⟩ (hZ 0) hclock
  exact hzp (φ i) hi

end SeibergWitten.HeegaardPlug
