/-
The zeros of exact lines that pass a page outside a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.FloerAnalysis.SheetCurves.NearbyMultiplicity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentOffDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassingEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubePages
import Canon.Lemmas.SeibergWitten.MovingPath.StaticZeroForm

/-!
# The zeros of lines that pass a page

We consider exact lines for larger and larger multiples of a field that does not move. Let them be
near one generator at early and at late times, with one point more of the short orbit at late times,
and let them pass a page outside the plug. Then, after the choice of a subsequence, their zeros tend
to the lines of the generator, to the short orbit, and to one page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_tendsto_plane`: late parts of a page tend to the
  short orbit.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_plane`: the zeros of the lines.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

section OneField

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

/-- **Late parts of a page** outside the plug tend to the short orbit. -/
theorem PlugField.exists_tendsto_plane (F : PlugField o ι a b c thin T L) (hT : 6 < T)
    (hTi : Irrational T) (σ₀ : ℂ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (t t' : ℝ) :
    ∃ p : ℕ → ℝ × M, Tendsto p atTop (𝓝 (t, F.short (t', 0))) ∧
        ∀ᶠ i in atTop, ((p i).1 + s i, (p i).2) ∈ F.plane σ₀ := by
  obtain ⟨k, -, h⟩ := F.exists_mem_plane_iff hT hTi σ₀
  let w (i : ℕ) : ℂ := expSheet (2 * π / T) (fun _ => k) ⟨t + s i, t'⟩
  have hw : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => 2 * π / T * (t + s i)) atTop atTop :=
      (tendsto_atTop_add_const_left _ t hs).const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const ‖k‖
    rw [zero_mul] at h2
    refine squeeze_zero_norm (fun i => le_of_eq ?_) h2
    simp only [w, expSheet]
    rw [Function.comp_apply, norm_mul, norm_exp, neg_re, re_ofReal_mul]
  have hr := F.short.radius_pos
  refine ⟨fun i => (t, F.short (t', exp (F.short.rotation 0 * t' * I) * w i)),
    tendsto_const_nhds.prodMk_nhds ?_, ?_⟩
  · have h1 : ContinuousAt F.short (t', 0) :=
      (F.short.contMDiffOn.contMDiffAt ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (by simpa using hr))).continuousAt
    refine h1.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
    simpa using hw.const_mul (exp (F.short.rotation 0 * t' * I))
  · filter_upwards [hw.norm.eventually_lt_const (by simpa using hr)] with i hi
    exact (h ⟨t + s i, t'⟩ (w i) hi).2 rfl

/-- A page outside the plug is not in the gap. -/
private theorem notMem_gap_of_mem_plane (hT : 6 < T) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Icc (11 / 4) (13 / 4))
    {p : ℝ × M} (hp : p ∈ F.plane σ₀) : p.2 ∉ F.gap 0 := by
  rintro ⟨h, t, ht, hw⟩
  have ht' : t ∈ Ioo (1 / 4) (11 / 4) := ht.elim (fun h => ⟨h.1, by linarith [h.2]⟩)
    fun h => ⟨by linarith [h.1], h.2⟩
  have h1 := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [ht'.1, hσ₀.2], by
    linarith [ht'.2, hσ₀.1]⟩) (hw.symm.trans (PlugField.mem_plane_iff.1 hp))
  linarith [ht'.2, hσ₀.1]

/-- The short orbit is not in the gap. -/
private theorem short_notMem_gap (t : ℝ) : F.short (t, 0) ∉ F.gap 0 := by
  rintro ⟨h, t', -, hw⟩
  exact exp_ne_zero _ (hw.symm.trans ((F.winding_eq_zero_iff _).2 ⟨t, rfl⟩))

/-- The surface of a constant disc does not move. -/
private theorem raise_mem_surface {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {p : ℝ × M}
    (hp : p ∈ N.surface (fun _ => x) fun j => (N.guide j fun _ => x' j).curve) (s : ℝ) :
    (p.1 + s, p.2) ∈ N.surface (fun _ => x) fun j => (N.guide j fun _ => x' j).curve := by
  obtain (⟨ζ, hζ, q, hq, hq0, rfl⟩ | ⟨j, t, ht, h⟩) | ⟨j, r, hr, h⟩ := hp
  · refine .inl (.inl ⟨ζ + s * I, by simpa using hζ, q, hq, hq0, ?_⟩)
    simp [discMap]
    ring
  · refine .inl (.inr ⟨j, t, ht, ?_⟩)
    rw [← h]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  · exact .inr ⟨j, r, hr, h⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  {A : Set M} {d : M → Fin 3 → ℝ} {ε ε₀ D R : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}
  {Q : PathSequence o} {φ : ℕ → ℕ} (hφ : StrictMono φ)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Subsequences have the same limits. -/
private theorem HasFieldLimit.comp {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
    (h : HasFieldLimit Q F ε N B E) : HasFieldLimit (Q.comp hφ) F ε N B E where
  page q hq h1 := .comp (hφ := strictMono_id) (h.page q hq h1) hφ hφ .rfl
  back q hq := .comp (hφ := strictMono_id) (h.back q hq) hφ hφ .rfl
  short q hq := .comp (hφ := strictMono_id) (h.short q hq) hφ hφ .rfl

omit [T2Space M] [CompactSpace M] [RiemannSurface S] in
/-- Lines that pass a page are near one label, if their times are moved to early or late times. -/
private theorem exists_isNearLabel_shift (h : Q.PassesPage F A d ε₀ D R x k) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atBot ∨ Tendsto s atTop atTop) :
    ∃ l ≤ k + 1, (k = 0 → l ≠ 0 → Tendsto s atTop atTop) ∧ ∀ t, ∀ᶠ i in atTop, ∀ t', |t'| < t →
      IsNearLabel ((Q.comp hφ).shift s) F ε₀ x l i t' := by
  have h1 := hφ.tendsto_atTop.eventually h.eventually_isNearLabel
  rcases hs with hs | hs
  · refine ⟨k, Nat.le_succ k, fun h h' => absurd h h', fun t => ?_⟩
    filter_upwards [h1, hs.eventually_lt_atBot (-R - t)] with i hi h2 t' ht'
    exact isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2 ((hi _).1 (by
      linarith [(abs_lt.1 ht').2])))
  · refine ⟨k + 1, le_rfl, fun _ _ => hs, fun t => ?_⟩
    filter_upwards [h1, hs.eventually_gt_atTop (R + t)] with i hi h2 t' ht'
    exact isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2 ((hi _).2 (by
      linarith [(abs_lt.1 ht').1])))

open Classical in
/-- The page of lines that pass a page. -/
private theorem exists_plane_of_passesPage (h : Q.PassesPage F A d ε₀ D R x k)
    (hD : IsPlugDiagram a b c T) {A' : Set M} {D' : ℝ} (hQ : IsFieldSequence F A' ε D' (Q.comp hφ))
    {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} (hL : HasFieldLimit (Q.comp hφ) F ε N B E)
    (hF : F.IsFine ε₀) (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hk : (k + 1 : ℕ) < T) :
    ∃ σ₀ : ℂ, σ₀.im ∈ Icc (11 / 4) (13 / 4) ∧
      (∀ σ : ℂ, σ.im ∈ Ioo (5 / 2) (T + 1 / 2) →
        ∀ w, B (2 + I * σ) w = if σ = σ₀ then ⊤ else 0) ∧
      (∀ q : ℂ × ℂ, (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
        (Q.comp hφ).TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q) ∧
      ∃ r > 0, ∃ S₁ : ℝ, ∀ Z w : ℂ, ‖w‖ < F.short.radius / 2 → ‖w‖ < r ∨ S₁ < |Z.re| →
        E (I * Z) w = if w = 0 then (k : ℕ∞) else
          if F.tubeMap (I * Z, w) ∈ F.plane σ₀ then 1 else 0 := by
  have h1 := hφ.tendsto_atTop.eventually h.eventually_isNearLabel
  exact hL.exists_plane hD hQ hF hx hk (R := R)
    (fun s => h1.mono fun i hi t ht => isNearLabel_comp_iff.2 ((hi t).2 ht.1))
    (fun s hs => h1.mono fun i hi => isNearLabel_comp_iff.2 ((hi s).1 hs))
    ((h1.and (hφ.tendsto_atTop.eventually h.eventually_exists)).frequently.mono
      fun i ⟨hi, t, y, hy, hy0, hty⟩ => ⟨t,
        ⟨not_lt.1 fun h => ((hi t).1 h).slab_notMem hD.lt hF hx hy hy0 hty,
          not_lt.1 fun h => ((hi t).2 h).slab_notMem hD.lt hF hx hy hy0 hty⟩, y, hy, hy0, hty⟩)

end OneField

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- Properties of thin handles hold for fine fields with any flat balls. -/
private theorem HoldsInBalls.of_eventually {r δ₁ : ℝ} {q : ℕ → Prop} (h : ∀ᶠ n in atTop, q n) :
    HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ _ _ _} _ _ => q n :=
  ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => h.mono fun _ hn => .of_forall fun _ _ _ _ =>
    .of_forall fun _ _ _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall
      fun _ _ _ => hn⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S]

/-- **Exact lines that pass a page** outside the plug: after the choice of a subsequence their zeros
tend to the lines of the generator and to one page. -/
theorem exists_forall_exists_plane (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x : SymmetricProductSpace S g}
    (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0) {k : ℕ} (hk : (k + 1 : ℕ) < T)
    (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x) (C : ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o),
          direction N.isFrame v = d → (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) → N.IsStill η x' G →
        ∀ (z : ℕ → ℝ → MonopoleFloer.Field M) (Q : PathSequence o),
          Q.PassesPage (F n) (A n) d ε₀ D₀ R₀ x k →
          (∀ i, Q.path i = scaledPath (Q.strength i) (z i)) →
          (∀ i, IsFlowOn N.isFrame v (fun _ _ => (Q.strength i • G.field, 0)) univ (z i)) →
          (∀ i s t, s ≤ t →
            ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D₀ * Q.strength i) →
        ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ₀ : ℂ), σ₀.im ∈ Icc (11 / 4) (13 / 4) ∧
          (∀ q : ℂ × ℂ, (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
            (Q.comp hφ).TendstoAt ((F n).planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q) ∧
          ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ →
            (∀ p ∈ N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) ∪
              (F n).plane σ₀ ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2},
              σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ (Q.strength ∘ φ)
              (fun i _ => Q.strength (φ i) • G.field) σ (z ∘ φ) := by
  classical
  have hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j) :=
    (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  obtain ⟨ε₁, hε₁, h17⟩ := exists_forall_staysNear_page hD hF hA.toIsShrinking hd hd1 hx hk hu
    (δ := ε) (hA.eventually_isProductAt.mono fun n h =>
      ⟨hA.pos_left n, fun q hq hq2 => (h q hq hq2).1⟩)
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => ?_⟩
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H μ B} _ _ => H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  filter_upwards [exists_forall_vanishesOn_compl_still hD hF ht hw hA D C D.isWhitneyDisk,
    hA.exists_integral_energyDensity_le_page hD hF hw hd hd1 ht hpos hshort hx k hfine C D₀ R₀,
    hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => |C|) fun _ => abs_nonneg C, hB]
    with r h1 h2 h3 hB
  filter_upwards [h1, h2, h3, hB] with δ₁ ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, h1⟩ h2 h3 hB
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x) q = x := by
    unfold stripForm diskExtension
    split <;> rfl
  simp only [hc] at hZu
  -- the constant disc does not meet the basepoint
  have hza (j : Fin g) : c.symm 0 ∉ range (a j) := fun h =>
    (hD.disjoint_lower j).notMem_of_mem_left h ⟨0, by simp, rfl⟩
  have hzb (j : Fin g) : c.symm 0 ∉ range (b j) := fun h =>
    (hD.disjoint_upper j).notMem_of_mem_left h ⟨0, by simp, rfl⟩
  obtain ⟨O', hO', s₃, hs₃, hm⟩ := exists_forall_finsum_eq hza hzb D.isWhitneyDisk
    (Stab.hasClassMultiplicity_zero_of_notMem_points D.isWhitneyDisk fun _ =>
      Stab.notMem_points_of_mem_torus hza hx.1)
  simp only [hc] at hm
  obtain ⟨O₁, hO₁, ρ, hρ, hnear⟩ := exists_forall_exists_near hD (inter_mem hO hO')
    (M := M) (o := o) (ι := ι) (L := L)
  -- neighbourhoods of the curves
  have hε'' : 0 < min ε' δ₀ := lt_min hε' hA.pos
  let W (j : Fin g ⊕ Fin g) : Set S := P j '' {z | |z.im| < min ε' δ₀}
  have hW (j) : IsOpen (W j) ∧ range (Sum.elim a b j) ⊆ W j :=
    ⟨((hA.isCollar j).mono (min_le_right _ _)).isOpen_image, (hA.isCollar j).subset.trans
      (image_mono fun z (hz : z.im = 0) => by simpa [hz] using hε'')⟩
  have hWd (j) : Disjoint (W j) (c.symm '' closedBall 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz : |z.im| < _, rfl⟩
    exact hA.notMem j z (hz.trans_le (min_le_right _ _))
  have hW' (j) : W j ⊆ P j '' {z | |z.im| < ε'} :=
    image_mono fun z (hz : |z.im| < _) => hz.trans_le (min_le_left _ _)
  obtain ⟨s₄, hs₄, h17⟩ := h17 ρ hρ O₁ (fun w => mem_nhdsSet_iff_forall.1 hO₁ (w, w) rfl) W hW
  -- a neighbourhood of the lines behind the pages that do not meet the disc
  obtain ⟨Z', hZ', hZZ', hZ'F⟩ := exists_compact_between hZ
    ((F 0).page.open_target.inter (isClosed_closure (s := {y | ∃ s ∈ Ioo (0 : ℝ) 1,
      ∃ p ∈ points x, (F 0).page (p, 2 - s) = y})).isOpen_compl) (subset_inter hZF
        (hZu.subset_compl_right.trans (compl_subset_compl.2 (closure_mono
          fun y ⟨s, hs, p, hp, h⟩ => ⟨s, hs, 0, p, hp, fun h0 =>
            Stab.notMem_points_of_mem_torus hza hx.1 (h0 ▸ hp), h⟩))))
  obtain ⟨s₀, hs₀0, hs₀⟩ := exists_between
    (lt_min hs₁ (lt_min hs₃ (lt_min hs₄ (show (0 : ℝ) < 1 / 8 by norm_num))))
  simp only [lt_min_iff] at hs₀
  have h5 := (h17 s₀ ⟨hs₀0, hs₀.2.2.1⟩ Z' hZ' (hZ'F.trans inter_subset_left)
    (disjoint_left.2 fun y hy => (hZ'F hy).2) ε₀ hε₀ hfine D₀ R₀).and
      (hA.tendsto.eventually_lt_const hs₀0)
  refine (((h1 s₀ ⟨hs₀0, hs₀.1⟩).and (.of_eventually h5)).and ((h2.and h3).and hB)).mono
    fun {n _ H μ B} η N _ h => ?_
  obtain ⟨⟨h1, hstay, hεs⟩, ⟨h2, K, h3⟩, hB⟩ := h
  have hε : ε n ∈ Ioo 0 s₀ := ⟨hA.pos_left n, hεs⟩
  intro v x' G hv hx' hG z Q hQ hQz hflow hE
  obtain ⟨-, hmove, hguid⟩ := h3 x x' G hx
    (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hG
  obtain ⟨hAi, hsame, ⟨N₀, hN₀⟩, C', hC'⟩ := h2 hv hx' hG hQ hQz hflow hE
  have hfine' : (F n).IsFine ε₀ := (hF.isFine_iff n).2 hfine
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v) := by rwa [hv]
  have hd1' (y : M) : direction N.isFrame v y ⬝ᵥ direction N.isFrame v y = 1 := by rw [hv, hd1]
  -- the page
  have hadd : StrictMono (· + N₀) := fun _ _ h => Nat.add_lt_add_right h N₀
  obtain ⟨φ₁, hφ₁, m₁, B₁, E₁, hL⟩ := (hN₀ _ hadd 0 fun i =>
    Nat.le_add_left N₀ i).exists_hasFieldLimit hε.1
  rw [PathSequence.shift_zero] at hL
  let φ := (· + N₀) ∘ φ₁
  have hφ : StrictMono φ := hadd.comp hφ₁
  have hφN (i : ℕ) : N₀ ≤ φ i := Nat.le_add_left N₀ _
  change HasFieldLimit (Q.comp hφ) _ _ _ _ _ at hL
  obtain ⟨σ₀, hσ₀, hB₀, hplane, r₀, hr₀, S₁, hE₀⟩ := exists_plane_of_passesPage hφ hQ hD
    (PathSequence.shift_zero (Q.comp hφ) ▸ hN₀ φ hφ 0 hφN) hL hfine' hx hk
  refine ⟨φ, hφ, σ₀, hσ₀, hplane, fun σ hσ hσX => ?_⟩
  -- the limit currents of moved subsequences
  let Y := N.surface (fun _ => x) fun j => (N.guide j fun _ => x' j).curve
  have key {χ : ℕ → ℕ} (hχ : StrictMono χ) (hχN : ∀ i, N₀ ≤ χ i) (s : ℕ → ℝ) {m₀ : ℂ → S → ℕ∞}
      {B' E' : ℂ → ℂ → ℕ∞} (hL : HasFieldLimit ((Q.comp hχ).shift s) (F n) (ε n) m₀ B' E') {l : ℕ}
      (hl : l ≤ k + 1) {R' : ℝ} (hlab : ∀ t, ∀ᶠ i in atTop, ∀ t' ∈ Ioo R' t,
        IsNearLabel ((Q.comp hχ).shift s) (F n) ε₀ x l i t') {Z₀ : Set (ℝ × M)}
      (hgap : ∀ p ∈ Z₀, p.2 ∉ (F n).gap 0)
      (hZ₀ : ∀ U : ℂ → SymmetricProductSpace S g, (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
          ∀ p ≠ c.symm 0, m₀ ζ p = (points (U ζ)).count p) →
        (∀ ζ : ℂ, ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, x) ∈ O') →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) s₀ ∪ Ioo (1 - s₀) (1 - ε n) →
          ∀ p ∈ points (U ζ), p ∉ c.symm '' closedBall 0 1) →
        ∀ p : ℝ × M, p.2 ∈ (F n).short.image ((F n).short.radius / 2) ∪
          (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 →
          (F n).pageMap (ζ, q) ≠ p) → p ∉ Z₀ →
        ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ ((Q.comp hχ).shift s).smallSet q.1) {l' : Filter ℕ}
      [l'.NeBot] (hl' : l' ≤ atTop)
      {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
      (hτ : ∀ i, IsZeroForm N.isFrame v (fun _ => Q.strength (χ i) • G.field)
        (fun t => z (χ i) (t + s i)) (τ i))
      (hΛ : TendsToCurrent N.frame (fun _ => G.field) l' τ Λ)
      (hΛ' : IsPositiveCurrent N.frame (fun _ => G.field) Λ) :
      VanishesOn (fun _ => G.field) Λ (Y ∪ Z₀)ᶜ := by
    have hQs := hN₀ χ hχ s hχN
    obtain ⟨U, hU⟩ := hnear (thin n) (F n) Q (.const _ x) (ε n) s₀ W Z' (hstay Q hQ)
      ⟨hε.1, hεs.trans hs₀.2.2.2⟩ hWd χ hχ s _ D₀ m₀ B' E' hQs hL ε₀ x l R' hfine' hx
      (lt_of_le_of_lt (by exact_mod_cast hl) hk) hlab (fun _ => x) fun ζ _ => by
        simp only [hc]
        exact tendsto_const_nhds
    have hUW {ζ : ℂ} (hζ : ζ.re ∈ Ioo (ε n) s₀ ∪ Ioo (1 - s₀) (1 - ε n)) :
        ∀ p ∈ points (U ζ), p ∉ c.symm '' closedBall 0 1 := by
      intro p hp hp0
      obtain hζ | hζ := hζ
      · obtain ⟨q, hq, hqU⟩ := (hU ζ ⟨hζ.1, by linarith [hζ.2]⟩).2.2.1 hζ.2
        obtain ⟨j, rfl⟩ := mem_points_mk.1 (hqU ▸ hp)
        exact (hWd (.inr j)).notMem_of_mem_left (hq j trivial) hp0
      · obtain ⟨q, hq, hqU⟩ := (hU ζ ⟨by linarith [hζ.1], hζ.2⟩).2.2.2 hζ.1
        obtain ⟨j, rfl⟩ := mem_points_mk.1 (hqU ▸ hp)
        exact (hWd (.inl j)).notMem_of_mem_left (hq j trivial) hp0
    refine (h1 x' G hx' hG ((Q.comp hχ).shift s) _ D₀ m₀ B' E' U hAi hQs hL
      (fun ζ hζ => ⟨(hU ζ hζ).1, fun h => ((hU ζ hζ).2.1 h).1,
        fun h => image_mono (pi_mono fun j _ => hW' _) ((hU ζ hζ).2.2.1 h),
        fun h => image_mono (pi_mono fun j _ => hW' _) ((hU ζ hζ).2.2.2 h)⟩) l' τ Λ
      inferInstance hl' ?_ hΛ hΛ' (fun y hy t => ?_) Z₀ hgap
      (hZ₀ U (fun ζ hζ => (hU ζ hζ).1) (fun ζ hζ => ((hU ζ
        ⟨by linarith [hζ.1], by linarith [hζ.2]⟩).2.1 hζ).2) fun ζ hζ => hUW hζ)).2
    · filter_upwards [hl' ((Q.comp hχ).tendsto_strength.eventually_gt_atTop 0)] with i hi p hp
      have h5 := ((Q.comp hχ).shift s).isWindingForm i
      have h6 : ((Q.comp hχ).shift s).path i =
          scaledPath (Q.strength (χ i)) fun t => z (χ i) (t + s i) :=
        funext fun t => congrFun (hQz (χ i)) (t + s i)
      rw [hQs.field_eq i, h6] at h5
      refine hsame.eq_of_isZeroForm hd' hd1' G.contMDiff (fun y hy => ?_) (fun _ _ _ => rfl) hi
        (hτ i) h5 hp
      rw [hsame.field_eq y hy]
      exact (N.field_eq_of_notMem (hA.isClosed n) hB hy).2
    · filter_upwards [(hχ.tendsto_atTop.eventually (hstay Q hQ).eventually_notMem).prod_inl _,
        tendsto_snd.eventually (continuous_snd.continuousAt (isOpen_interior.mem_nhds (hZZ' hy)))]
        with q h5 h6 using h5 _ _ (interior_subset h6)
  -- the zeros
  have hstop (R : ℝ) : stoppedField (fun _ => G) G G R = fun _ => G.field := by
    funext t y
    simp [stoppedField]
  have h5 := hmove.hasZeroLimit (he := N.isFrame) (hguid.frame_eq 0) hd' hd1'
    (r := Q.strength ∘ φ) (Q.comp hφ).tendsto_strength (z := z ∘ φ)
    (fun i => by simpa only [hstop, Function.comp_apply] using hflow (φ i)) (C := C')
    (by simpa only [hstop, Function.comp_apply] using hφ.tendsto_atTop.eventually hC')
    (fun i => hE (φ i))
    (X := Y ∪ (F n).plane σ₀ ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2})
    (fun s ψ F₀ hψ hs => ?_) hσ hσX
  · simpa only [hstop, Function.comp_apply] using h5
  obtain rfl : F₀ = fun _ => G.field := by rcases hs with h | h | h <;> exact h.2
  simp only [hstop]
  have hφψ := hφ.comp hψ
  rcases hs.imp And.left (Or.imp And.left And.left) with rfl | hs
  · -- bounded times
    refine ⟨id, Y ∪ ((F n).plane σ₀ ∪ {p | k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}), strictMono_id,
      fun p hp => ⟨fun _ => p, tendsto_const_nhds, .of_forall fun i => ?_⟩,
      fun U τ Λ hU hτ hΛ hΛ' => key hφψ (fun i => hφN _) 0
        (by rw [PathSequence.shift_zero]; exact hL.comp hψ) le_rfl (R' := R₀) (fun t => ?_) ?_
        (fun U hU _ hUW p hp hpU hpZ => ?_) hU hτ hΛ hΛ'⟩
    · simp only [Pi.zero_apply, add_zero]
      exact hp.elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inl (.inr h))
        fun h => .inr (.inr h)
    · rw [PathSequence.shift_zero]
      exact (hφψ.tendsto_atTop.eventually hQ.eventually_isNearLabel).mono fun i hi t ht =>
        isNearLabel_comp_iff.2 ((hi t).2 ht.1)
    · rintro p (hp | ⟨-, t, ht⟩)
      · exact notMem_gap_of_mem_plane hD.lt hσ₀ hp
      · exact ht ▸ short_notMem_gap t
    · rw [PathSequence.shift_zero]
      exact (hL.comp hψ).eventually_notMem_of_plane
        (PathSequence.shift_zero (Q.comp hφψ) ▸ hN₀ _ hφψ 0 fun i => hφN _) hε hUW hD
        (fun ζ hζ => (hU ζ hζ).2) hσ₀ hB₀ hr₀ hE₀ hp hpU (fun h => hpZ (.inl h))
        fun h t ht => hpZ (.inr ⟨h, t, ht⟩)
  -- early or late times
  obtain ⟨l, hl, hl1, hls⟩ := exists_isNearLabel_shift hφψ hQ hs
  obtain ⟨θ, hθ, m₂, B₂, E₃, hL₂⟩ := (hN₀ _ hφψ s fun i => hφN _).exists_hasFieldLimit hε.1
  change HasFieldLimit ((Q.comp (hφψ.comp hθ)).shift (s ∘ θ)) _ _ _ _ _ at hL₂
  have hls' (t : ℝ) : ∀ᶠ i in atTop, ∀ t', |t'| < t →
      IsNearLabel ((Q.comp (hφψ.comp hθ)).shift (s ∘ θ)) (F n) ε₀ x l i t' :=
    (hθ.tendsto_atTop.eventually (hls t)).mono fun i hi t' ht' =>
      (isNearLabel_comp_iff (hφ := hθ)).2 (hi t' ht')
  refine ⟨θ, Y ∪ {p | l ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}, hθ, fun p hp => ?_,
    fun U τ Λ hU hτ hΛ hΛ' => key (hφψ.comp hθ) (fun i => hφN _) (s ∘ θ) hL₂ hl (R' := 0)
      (fun t => (hls' t).mono fun i hi t' ht' =>
        hi t' (abs_lt.2 ⟨by linarith [ht'.1, ht'.2], ht'.2⟩)) ?_
      (fun U hU hUO hUW p hp hpU hpZ => ?_) hU hτ hΛ hΛ'⟩
  · obtain hp | ⟨hl0, t, ht⟩ := hp
    · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun i =>
        .inl (.inl (raise_mem_surface N hp _))⟩
    by_cases hk0 : k = 0
    · obtain ⟨p', hp', h6⟩ := (F n).exists_tendsto_plane hD.lt hD.irrational σ₀
        ((hl1 hk0 hl0).comp hθ.tendsto_atTop) p.1 t
      exact ⟨p', by rwa [ht] at hp', h6.mono fun i hi => .inl (.inr hi)⟩
    · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun i => .inr (.inr ⟨hk0, t, ht⟩)⟩
  · rintro p ⟨-, t, ht⟩
    exact ht ▸ short_notMem_gap t
  · obtain ⟨m, hm1, -⟩ := hm s₀ ⟨hs₀0, hs₀.2.1⟩ (ε n) hε U (fun ζ hζ => (hU ζ hζ).1) hUO
      fun ζ hζ h => hUW ζ hζ _ h ⟨0, by simp, rfl⟩
    refine hL₂.eventually_notMem_smallSet hD (hN₀ _ (hφψ.comp hθ) _ fun i => hφN _) hU hε
      hs₀.2.2.2 hUW (x := fun _ => x) (fun _ => hx) (k := fun _ => l)
      (lt_of_le_of_lt (by exact_mod_cast hl) hk) (R := 0) hfine' (fun t => ?_) hm1
      (Nat.le_add_right _ _) hp hpU fun h t ht => hpZ ⟨h, t, ht⟩
    filter_upwards [hls' |t|] with i hi
    exact ⟨fun t' ht' => hi t' (abs_lt.2 ⟨by linarith [ht'.1, neg_abs_le t], by
      linarith [ht'.2, abs_nonneg t]⟩), fun t' ht' => hi t' (abs_lt.2 ⟨by
        linarith [ht'.1, abs_nonneg t], by linarith [ht'.2, le_abs_self t]⟩)⟩

end SeibergWitten.HeegaardPlug
