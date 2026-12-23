/-
Sequences of paths in a Heegaard plug that are near a holomorphic disc at all times.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureFollows

/-!
# Paths near a disc

A sequence of paths for the field of a plug is near a holomorphic disc if the paths are near its
ends at early and late times, and if about all times the zeros of the spinors tend to the points of
the disc on the pages, for subsequences. A sequence that follows one disc without whole pages is
near this disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.HasTupleLimit`: the zeros tend to the points of tuples.
* `SeibergWitten.HeegaardPlug.IsNearDisc`: sequences of paths near a disc.
* `SeibergWitten.HeegaardPlug.IsStripSequence`: sequences whose limits have only whole pages outside
  the strip.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_isNearDisc`: limits about bounded times are enough.
* `SeibergWitten.HeegaardPlug.exists_forall_isNearDisc_of_isLevelChain`: sequences that follow one
  disc.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

open Classical in
/-- The zeros of the spinors tend to the points of the tuples `v` on the pages over the strip. There
are no others on the pages, and none outside the plug on the pages at the times `U`. -/
structure HasTupleLimit (P : PathSequence o) {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (U : Set ℝ) (v : ℝ × ℝ → SymmetricProductSpace S g) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞) : Prop
    extends HasLimit P F N B E where
  eq_count (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (p : S) (hp : p ≠ c.symm 0) :
    N ζ p = (points (v (ζ.re, ζ.im))).count p
  eq_zero (ζ : ℂ) (hζ : ζ ∉ verticalStrip 0 1) (p : S) (hp : (p, 2 - ζ.re) ∈ F.page.source) :
    N ζ p = 0
  back_eq_zero (ζ : ℂ) (hζ : 2 - ζ.re ∈ U) (w : ℂ) : B ζ w = 0

section

variable {P : PathSequence o} {U : Set ℝ} {v : ℝ × ℝ → SymmetricProductSpace S g}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}

/-- The limit for other tuples over the strip, and fewer times. -/
theorem HasTupleLimit.congr {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (h : HasTupleLimit P F U v N B E) {U' : Set ℝ} (hU : U' ⊆ U)
    {v' : ℝ × ℝ → SymmetricProductSpace S g} (hv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, v' (r, t) = v (r, t)) :
    HasTupleLimit P F U' v' N B E where
  toHasLimit := h.toHasLimit
  eq_count ζ hζ p hp := (h.eq_count ζ hζ p hp).trans (by rw [hv _ (Ioo_subset_Icc_self hζ)])
  eq_zero := h.eq_zero
  back_eq_zero ζ hζ := h.back_eq_zero ζ (hU hζ)

open Classical in
/-- Limits have no other points if these would need more points of the short orbit. -/
theorem HasLimit.hasTupleLimit {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (h : HasLimit P F N B E)
    (hN : ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0, N ζ p = (points (v (ζ.re, ζ.im))).count p)
    (h0 : ¬((∃ ζ w, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) ∧ B ζ w ≠ 0) ∨ ∃ ζ ∉ verticalStrip 0 1,
      ∃ p, (p, 2 - ζ.re) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧ N ζ p ≠ 0)) :
    HasTupleLimit P F (Ioo (5 / 2) (T + 1 / 2)) v N B E where
  toHasLimit := h
  eq_count := hN
  eq_zero ζ hζ p hp := by
    by_contra h1
    exact h0 (.inr ⟨ζ, hζ, p, F.page_source ▸ hp, h1⟩)
  back_eq_zero ζ hζ w := by
    by_contra h1
    exact h0 (.inl ⟨ζ, w, hζ, h1⟩)

/-- The limits are the same for all fields. -/
theorem IsThinning.hasTupleLimit_iff {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (h : IsThinning F) (n : ℕ) :
    HasTupleLimit P (F n) U v N B E ↔ HasTupleLimit P (F 0) U v N B E :=
  ⟨fun hL => ⟨(h.hasLimit_iff n).1 hL.toHasLimit, hL.eq_count, h.page_eq n ▸ hL.eq_zero,
    hL.back_eq_zero⟩, fun hL => ⟨(h.hasLimit_iff n).2 hL.toHasLimit, hL.eq_count,
      (h.page_eq n).symm ▸ hL.eq_zero, hL.back_eq_zero⟩⟩

end

/-- The paths of the sequence `P` are near the disc `u`: at early and late times they are near the
generators `x` and `y`, and about all times the zeros of a subsequence tend to the points of the
disc, with no other ones on the pages at the times `U` outside the plug. -/
structure IsNearDisc (P : PathSequence o) {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (ε : ℝ) (U : Set ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (x y : SymmetricProductSpace S g × ℕ) : Prop where
  exists_isNearLabel : ∃ R : ℝ, ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε x.1 x.2 n t) ∧
    (R < t → IsNearLabel P F ε y.1 y.2 n t)
  exists_hasTupleLimit (τ : ℕ → ℝ) : ∃ (χ : ℕ → ℕ) (hχ : StrictMono χ) (β : ℕ → ℝ) (σ : ℝ)
    (v : ℝ × ℝ → SymmetricProductSpace S g) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
      Tendsto (fun n => τ (χ n) - β n) atTop (𝓝 σ) ∧
      HasTupleLimit ((P.comp hχ).shift β) F U v N B E ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun z : ℕ × ℝ × ℝ =>
        stripForm u (z.2.1, z.2.2 + β z.1)) (atTop ×ˢ 𝓝[Icc 0 1 ×ˢ univ] q) (𝓝 (v q))

/-- The discs near the paths are the same for all fields. -/
theorem IsThinning.isNearDisc_iff {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (h : IsThinning F) {P : PathSequence o} (n : ℕ)
    {ε : ℝ} {U : Set ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {x y : SymmetricProductSpace S g × ℕ} :
    IsNearDisc P (F n) ε U u x y ↔ IsNearDisc P (F 0) ε U u x y := by
  constructor <;> rintro ⟨h1, h2⟩
  · simp only [h.isNearLabel_iff n, h.hasTupleLimit_iff n] at h1 h2
    exact ⟨h1, h2⟩
  · refine ⟨?_, ?_⟩ <;> simpa only [h.isNearLabel_iff n, h.hasTupleLimit_iff n]

variable [MeasurableSpace M] [BorelSpace M]

/-- Outside the strip the limits of the sequence `P` near generators have only whole pages, also
after the choice of a subsequence and with moved times. -/
structure IsStripSequence {thin : ℕ → Set (S × ℝ)} (F : ∀ n, PlugField o ι a b c (thin n) T L)
    (A : ℕ → Set M) (D ε : ℝ) (P : PathSequence o) : Prop extends IsPlugSequence F A D P where
  isFine : (F 0).IsFine ε
  strength_pos (n : ℕ) : 0 < P.strength n
  eq_zero_or_eq_top (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (x : SymmetricProductSpace S g)
    (k : ℕ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞)
    (h : IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift s) ε x k)
    (hL : HasLimit ((P.comp hφ).shift s) (F 0) N B E) (ζ : ℂ) (p : S)
    (hp : (p, 2 - ζ.re) ∈ (F 0).page.source) (hζ : ζ.re < 0 ∨ 1 < ζ.re) : N ζ p = 0 ∨ N ζ p = ⊤

/-- Subsequences. -/
theorem IsStripSequence.comp {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
    {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o} (h : IsStripSequence F A D ε P) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsStripSequence (fun n => F (φ n)) (fun n => A (φ n)) D ε (P.comp hφ) where
  toIsPlugSequence := h.toIsPlugSequence.comp hφ
  isFine := (h.isThinning.isFine_iff _).2 h.isFine
  strength_pos n := h.strength_pos _
  eq_zero_or_eq_top ψ hψ s x k N B E h1 hL ζ p hp := h.eq_zero_or_eq_top _ (hφ.comp hψ) s x k N B E
    h1 ((h.isThinning.hasLimit_iff _).1 hL) ζ p (by rwa [h.isThinning.page_eq] at hp)

variable [CompactSpace M]

/-- **After given times** a subsequence leaves a generator, if it is near it on long intervals. The
limits of its subsequences have only whole pages outside the strip. -/
theorem IsStripSequence.isLevelSequence {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}
    (h : IsStripSequence F A D ε P) {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} (hk : k < T)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hn : ∀ n, ∀ t ∈ Ioo 0 (R n), IsNearLabel P (F 0) ε x k (χ n) (t + τ n)) :
    IsLevelSequence (fun n => F (χ n)) (fun n => A (χ n)) D ((P.comp hχ).shift τ) ε x k ∧
      ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) N B E,
        HasLimit (((P.comp hχ).shift τ).comp hφ) (F (χ 0)) N B E → ∀ ζ p,
          (p, 2 - ζ.re) ∈ (F (χ 0)).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤ := by
  have h1 : IsLevelSequence (fun n => F (χ n)) (fun n => A (χ n)) D ((P.comp hχ).shift τ) ε x k :=
    { toIsPlugSequence := (h.toIsPlugSequence.comp hχ).shift (fun _ => h.strength_pos _) _
      isFine := (h.isThinning.isFine_iff _).2 h.isFine
      mem_torus := hx
      lt := hk
      exists_isNearLabel := ⟨R, hR, .of_forall fun n t ht => (h.isThinning.isNearLabel_iff _).2
        (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2 (hn n t ht)))⟩ }
  refine ⟨h1, fun φ hφ N B E hL => ?_⟩
  rw [h.isThinning.page_eq]
  exact h.eq_zero_or_eq_top _ (hχ.comp hφ) (τ ∘ φ) x k N B E (h1.comp hφ)
    ((h.isThinning.hasLimit_iff _).1 hL)

variable [T2Space M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]

/-- **Near a generator** on long intervals the zeros tend to the points of the generator, for a
subsequence, and there are no others. -/
theorem exists_forall_exists_hasTupleLimit (hD : IsPlugDiagram a b c T) :
    ∃ ε₁ > 0, ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
      {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}, IsStripSequence F A D ε P → ε < ε₁ →
      ∀ {x} (_ : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ}
        (_ : k < T) {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ : ℕ → ℝ}, (∀ R, ∀ᶠ n in atTop,
          ∀ t ∈ Ioo (-R) R, IsNearLabel P (F 0) ε x k (χ n) (t + τ n)) →
        ∃ (ξ : ℕ → ℕ) (hξ : StrictMono ξ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
          HasTupleLimit ((P.comp (hχ.comp hξ)).shift (τ ∘ ξ)) (F 0) (Ioo (5 / 2) (T + 1 / 2))
            (fun _ => x) N B E := by
  classical
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_hasLimit (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun {thin F A D ε P} h hε x hx k hk χ hχ τ hn => ?_⟩
  have hF := h.isThinning
  obtain ⟨η, hη, h2⟩ := extraction_forall_of_eventually fun m : ℕ => hn m
  obtain ⟨h3, h4⟩ := h.isLevelSequence hx hk (hχ.comp hη) (τ := τ ∘ η) tendsto_natCast_atTop_atTop
    fun n t ht => h2 n t ⟨(neg_nonpos.2 n.cast_nonneg).trans_lt ht.1, ht.2⟩
  have h5 (R : ℝ) : ∀ᶠ n in atTop, ∀ t ∈ Ioo (-R) R,
      IsNearLabel ((P.comp (hχ.comp hη)).shift (τ ∘ η)) (F (χ (η 0))) ε x k n t := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn t ht
    exact (hF.isNearLabel_iff _).2 (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2
      (h2 n t ⟨by linarith [ht.1], ht.2.trans_le hn⟩)))
  obtain ⟨φ, hφ, N, B, E, u, y, l, hL, hy, hu, hB, S₁, R, hR, hnl⟩ := h3.exists_isLevel hD h4
  -- the generator below is the same one
  obtain ⟨rfl, rfl⟩ : y = x ∧ l = k := by
    obtain ⟨n, ⟨h6, h7⟩, h8⟩ := (((hR.eventually_gt_atTop (|S₁| + 1)).and
      (hφ.tendsto_atTop.eventually (h5 (|S₁| + 2)))).and (hφ.tendsto_atTop.eventually
        (h3.eventually_eq_of_isNearLabel hD h3.isFine))).exists
    have h9 := le_abs_self S₁
    have h10 := abs_nonneg S₁
    exact h8 _ hy _ hx _ _ (-(|S₁| + 1)) (isNearLabel_comp_iff.1
      (hnl n _ ⟨by linarith, by linarith⟩)) (h7 _ ⟨by linarith, by linarith⟩)
  obtain ⟨-, ψ, hψ, N', B', E', hL', hN'⟩ := h1 _ _ ε hε _ D _ y l (h3.comp hφ)
    (fun ψ hψ N B E h ζ p hζ => h4 (φ ∘ ψ) (hφ.comp hψ) N B E ((hF.hasLimit_iff _).2
      ((hF.hasLimit_iff _).1 h)) ζ p (by rwa [hF.page_eq] at hζ ⊢)) fun S => by
        filter_upwards [hφ.tendsto_atTop.eventually (h5 S)] with n hn s hs
        exact (hF.isNearLabel_iff _).2 (isNearLabel_comp_iff.2 ((hF.isNearLabel_iff _).1 (hn s hs)))
  refine ⟨_, (hη.comp hφ).comp hψ, N, B, E, (hF.hasTupleLimit_iff _).1
    ((hL.comp hψ).hasTupleLimit (fun ζ hζ p hp => ?_) fun h2 => ?_)⟩
  · have hq : (p, 2 - ζ.re) ∈ (F 0).page.source :=
      (F 0).mk_mem_source hp ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    rw [← hN' ζ hζ p hp]
    exact ((((hF.hasLimit_iff _).1 (hL.comp hψ)).page (ζ, p) hq).eventually_eq
      (((hF.hasLimit_iff _).1 hL').page (ζ, p) hq)).self_of_nhds
  · obtain ⟨k', hk', h3⟩ := hB h2
    obtain ⟨n, -, h4, -⟩ := h3.exists_multiplicity
    omega

/-- **Near a disc**: it is enough to know the generators at early and late times, and the limits
about bounded times. -/
theorem exists_forall_isNearDisc (hD : IsPlugDiagram a b c T) :
    ∃ ε₁ > 0, ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
      {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}, IsStripSequence F A D ε P → ε < ε₁ →
      ∀ {x y : SymmetricProductSpace S g × ℕ}
        {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {U : Set ℝ},
        IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u →
        x.2 < T → y.2 < T → U ⊆ Ioo (5 / 2) (T + 1 / 2) →
        (∃ R : ℝ, ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P (F 0) ε x.1 x.2 n t) ∧
          (R < t → IsNearLabel P (F 0) ε y.1 y.2 n t)) →
        (∀ (χ : ℕ → ℕ) (hχ : StrictMono χ), ∃ (ξ : ℕ → ℕ) (hξ : StrictMono ξ) (β : ℕ → ℝ) (σ : ℝ)
          (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞), Tendsto β atTop (𝓝 σ) ∧
            HasTupleLimit ((P.comp (hχ.comp hξ)).shift β) (F 0) U
              (fun z => stripForm u (z.1, z.2 + σ)) N B E) → IsNearDisc P (F 0) ε U u x y := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_hasTupleLimit (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun {thin F A D ε P} h hε x y u U hu hx hy hU hR hL => ⟨hR, fun τ => ?_⟩⟩
  obtain ⟨R, hR⟩ := hR
  obtain ⟨h2, h3⟩ := mem_inter_of_isWhitneyDisk hu
  obtain ⟨ρ, -, χ, hχ, hρ⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => ((τ n : ℝ) : EReal)) fun n => mem_univ _
  have h4 (q : ℝ × ℝ) : Tendsto (fun z : ℕ × ℝ × ℝ => z.2)
      (atTop ×ˢ 𝓝[Icc 0 1 ×ˢ univ] q) (𝓝 q) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_snd
  have h5 (q : ℝ × ℝ) : ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝[Icc 0 1 ×ˢ univ] q,
      z.2 ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := tendsto_snd.eventually self_mem_nhdsWithin
  induction ρ with
  | bot =>
    have h6 := EReal.tendsto_coe_nhds_bot_iff.1 hρ
    obtain ⟨ξ, hξ, N, B, E, h7⟩ := h1 h hε h2 hx hχ (τ := τ ∘ χ) fun R' => by
      filter_upwards [hχ.tendsto_atTop.eventually hR, h6.eventually_lt_atBot (-R' - R)]
        with n h7 h8 t ht using (h7 _).1 (by
          simp only [Function.comp_apply] at h8 ⊢
          linarith [ht.2])
    refine ⟨_, hχ.comp hξ, _, 0, fun _ => x.1, N, B, E, by simp, h7.congr hU fun _ _ _ => rfl,
      fun q hq => ?_⟩
    exact (GLUB.tendsto_stripForm_atBot hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2
      (((continuous_snd.tendsto q).comp (h4 q)).add_atBot
        (h6.comp (hξ.tendsto_atTop.comp tendsto_fst))),
      tendsto_principal.2 ((h5 q).mono fun z hz => ⟨hz.1, trivial⟩)⟩)
  | coe ρ =>
    obtain ⟨ξ, hξ, β, σ, N, B, E, hβ, h6⟩ := hL χ hχ
    refine ⟨_, hχ.comp hξ, β, ρ - σ, _, N, B, E,
      ((EReal.tendsto_coe.1 hρ).comp hξ.tendsto_atTop).sub hβ, h6, fun q hq => ?_⟩
    refine (StripDisc.continuousOn_stripForm u (q.1, q.2 + σ) ⟨hq.1, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.tendsto q).comp (h4 q)).prodMk_nhds
        (((continuous_snd.tendsto q).comp (h4 q)).add (hβ.comp tendsto_fst)), ?_⟩)
    filter_upwards [h5 q] with z hz using ⟨hz.1, trivial⟩
  | top =>
    have h6 := EReal.tendsto_coe_nhds_top_iff.1 hρ
    obtain ⟨ξ, hξ, N, B, E, h7⟩ := h1 h hε h3 hy hχ (τ := τ ∘ χ) fun R' => by
      filter_upwards [hχ.tendsto_atTop.eventually hR, h6.eventually_gt_atTop (R' + R)]
        with n h7 h8 t ht using (h7 _).2 (by
          simp only [Function.comp_apply] at h8 ⊢
          linarith [ht.1])
    refine ⟨_, hχ.comp hξ, _, 0, fun _ => y.1, N, B, E, by simp, h7.congr hU fun _ _ _ => rfl,
      fun q hq => ?_⟩
    exact (GLUB.tendsto_stripForm_atTop hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2
      (((continuous_snd.tendsto q).comp (h4 q)).add_atTop
        (h6.comp (hξ.tendsto_atTop.comp tendsto_fst))),
      tendsto_principal.2 ((h5 q).mono fun z hz => ⟨hz.1, trivial⟩)⟩)

/-- **Sequences that follow one disc** without whole pages, or stay near one generator, are near the
disc. -/
theorem exists_forall_isNearDisc_of_isLevelChain (hD : IsPlugDiagram a b c T) :
    ∃ ε₁ > 0, ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
      {A : ℕ → Set M} {D ε : ℝ} {P : PathSequence o}, IsStripSequence F A D ε P → ε < ε₁ →
      ∀ {x y : SymmetricProductSpace S g × ℕ}
        {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)},
        IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u →
        y.2 < T → ((∀ w, u w = y.1) ∧ x = y ∧
          (∀ᶠ n in atTop, ∀ t, IsNearLabel P (F 0) ε x.1 x.2 n t) ∨
        ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
          (hv : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 v)
          (s : ℕ → ℝ) (σ : ℝ) (N : ℂ → S → ℕ∞),
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨v, hv⟩) ((y.2 : ℤ) - x.2) ∧
          Tendsto s atTop (𝓝 σ) ∧
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (r, t) = stripForm u (r, t + σ)) ∧
          IsLevelChain P (F 0) ε (fun n (_ : Fin 1) => s n) ![x, y] (fun _ => N) fun _ => v) →
      IsNearDisc P (F 0) ε (Ioo (5 / 2) (T + 1 / 2)) u x y := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isNearDisc (L := L) (o := o) (ι := ι) hD
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_exists_hasTupleLimit (L := L) (o := o) (ι := ι) hD
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {thin F A D ε P} h hε x y u hu hyT hc => ?_⟩
  obtain ⟨hux, rfl, hn⟩ | ⟨v, hv, s, σ, N, hm, hs, huv, hc⟩ := hc
  · refine h1 h (hε.trans_le (min_le_left _ _)) hu hyT hyT subset_rfl
      ⟨0, hn.mono fun n hn t => ⟨fun _ => hn t, fun _ => hn t⟩⟩ fun χ hχ => ?_
    obtain ⟨ξ, hξ, N, B, E, h3⟩ := h2 h (hε.trans_le (min_le_right _ _))
      (mem_inter_of_isWhitneyDisk hu).1 hyT hχ (τ := 0) fun R =>
        (hχ.tendsto_atTop.eventually hn).mono fun n hn t _ => hn _
    exact ⟨ξ, hξ, _, 0, N, B, E, tendsto_const_nhds, h3.congr subset_rfl fun r hr t =>
      (stripForm_eq_apply hr _ u).trans (hux _)⟩
  -- there are no other points
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  have hk {k : ℕ} (h : IsLevel (c.symm 0) a b N v x.1 y.1 x.2 k) :
      y.2 ≤ k ∧ (k = y.2 → ∀ ζ ∈ verticalStrip 0 1, ∀ p, N ζ p ≠ ⊤) := by
    obtain ⟨n, hn, h4, h5⟩ := h.exists_multiplicity
    have h6 := DiagramClasses.hasClassMultiplicity_unique (hz hD.disjoint_lower)
      (hz hD.disjoint_upper) hm hn
    exact ⟨by omega, fun h7 => h5 (by omega)⟩
  have hl : IsLevel (c.symm 0) a b N v x.1 y.1 x.2 y.2 := hc.isLevel 0
  have hxT : x.2 < T := by
    obtain ⟨n, -, h4, -⟩ := hl.exists_multiplicity
    exact (Nat.cast_le.2 ((Nat.le_add_right _ n).trans h4)).trans_lt hyT
  refine h1 h (hε.trans_le (min_le_left _ _)) hu hxT hyT subset_rfl ?_ fun χ hχ => ?_
  · obtain ⟨R', hR'⟩ := hc.exists_isNearLabel
    refine ⟨|σ| + |R'| + 1, ?_⟩
    filter_upwards [hR', hs.eventually (ball_mem_nhds σ one_pos)] with n h4 h5 t
    have h6 := neg_abs_le σ
    have h7 := le_abs_self σ
    have h8 := le_abs_self R'
    rw [Real.dist_eq, abs_lt] at h5
    refine ⟨fun ht => h4 0 t (fun i h => absurd h (Fin.not_lt_zero _)) fun i _ => ?_,
      fun ht => h4 1 t (fun i _ => ?_) fun i h => ?_⟩
    · linarith [h5.1]
    · linarith [h5.2]
    · rw [Subsingleton.elim i 0] at h
      exact absurd h (by decide)
  · obtain ⟨B, E, hL, hB⟩ := hc.exists_hasLimit 0
    refine ⟨id, strictMono_id, s ∘ χ, σ, N, B, E, hs.comp hχ.tendsto_atTop,
      ((hL.comp hχ).hasTupleLimit (v := stripForm v) (fun ζ hζ p _ =>
        (hl.count_eq ζ hζ ((hk hl).2 rfl ζ hζ) p).symm) fun h => ?_).congr subset_rfl
          fun r hr t => (huv r hr t).symm⟩
    obtain ⟨k, hky, h4⟩ := hB h
    exact (hk h4).1.not_gt hky

end SeibergWitten.HeegaardPlug
