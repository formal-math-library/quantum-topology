/-
Triple points are removed by small homotopies.
-/
import Canon.Lemmas.TopologicalFour.Immersion.DoublePoints

/-!
# Removing triple points

Let `f : A → M` be a smooth map of positive codimension with `2 dim A ≤ dim M`, an immersion on a
compact set `K` of interior points which it sends to interior points, all pairs of points of `K`
being in general position.  The double values of `f` on `K` are finitely many, and a small push of
a piece of the surface misses them: so a small homotopy supported near `K` removes the triple
points and keeps the other properties.

## Main results

* `TopologicalFour.exists_supportedHomotopy_isGoodTriple`: the perturbation.
-/

open Set Filter Function Metric MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

/-- Two of the three points coincide or not all of them have one image. -/
def IsGoodTriple (f : A → M) (t : A × A × A) : Prop :=
  t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2 ∨ f t.1 ≠ f t.2.1 ∨ f t.1 ≠ f t.2.2

omit [IsManifold IA ∞ A] [IsManifold IM ∞ M] in
/-- **Good triples are stable** where the map is an immersion. -/
theorem eventually_isGoodTriple [T2Space M] {F : L × A → M}
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM ∞ F) {l : L} {t : A × A × A}
    (ht : IsGoodTriple (fun y => F (l, y)) t)
    (h1 : Injective (mfderiv IA IM (fun y => F (l, y)) t.1))
    (h2 : Injective (mfderiv IA IM (fun y => F (l, y)) t.2.1)) :
    ∀ᶠ q in 𝓝 (l, t), IsGoodTriple (fun y => F (q.1, y)) q.2 := by
  obtain ⟨a, b, c⟩ := t
  have hne : ∀ {π₁ π₂ : L × A × A × A → A}, Continuous π₁ → Continuous π₂ →
      F (l, π₁ (l, a, b, c)) ≠ F (l, π₂ (l, a, b, c)) →
      ∀ᶠ q in 𝓝 (l, a, b, c), F (q.1, π₁ q) ≠ F (q.1, π₂ q) := fun h₁ h₂ h =>
    (isOpen_ne_fun (hF.continuous.comp (continuous_fst.prodMk h₁))
      (hF.continuous.comp (continuous_fst.prodMk h₂))).mem_nhds h
  have hloc : ∀ {π₁ π₂ : L × A × A × A → A} {z : A}, Continuous π₁ → Continuous π₂ →
      π₁ (l, a, b, c) = z → π₂ (l, a, b, c) = z →
      Injective (mfderiv IA IM (fun y => F (l, y)) z) →
      ∀ᶠ q in 𝓝 (l, a, b, c), F (q.1, π₁ q) = F (q.1, π₂ q) → π₁ q = π₂ q := by
    intro π₁ π₂ z h₁ h₂ e₁ e₂ hz
    have hcont : Tendsto (fun q => (q.1, π₁ q, π₂ q)) (𝓝 (l, a, b, c)) (𝓝 (l, z, z)) := by
      have := (continuous_fst.prodMk (h₁.prodMk h₂)).tendsto (l, a, b, c)
      rwa [e₁, e₂] at this
    exact hcont.eventually (eventually_eq_of_eq ((hF (l, z)).of_le (by simp)) hz)
  rcases ht with ht | ht | ht | ht | ht
  · filter_upwards [hloc (π₁ := fun q => q.2.1) (π₂ := fun q => q.2.2.1) (by fun_prop)
      (by fun_prop) rfl ht.symm h1] with q hq
    exact (em (F (q.1, q.2.1) = F (q.1, q.2.2.1))).elim (fun h => Or.inl (hq h))
      fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  · filter_upwards [hloc (π₁ := fun q => q.2.1) (π₂ := fun q => q.2.2.2) (by fun_prop)
      (by fun_prop) rfl ht.symm h1] with q hq
    exact (em (F (q.1, q.2.1) = F (q.1, q.2.2.2))).elim (fun h => Or.inr (Or.inl (hq h)))
      fun h => Or.inr (Or.inr (Or.inr (Or.inr h)))
  · filter_upwards [hloc (π₁ := fun q => q.2.2.1) (π₂ := fun q => q.2.2.2) (by fun_prop)
      (by fun_prop) rfl ht.symm h2] with q hq
    by_cases h : F (q.1, q.2.1) = F (q.1, q.2.2.1) ∧ F (q.1, q.2.1) = F (q.1, q.2.2.2)
    · exact Or.inr (Or.inr (Or.inl (hq (h.1.symm.trans h.2))))
    · exact Or.inr (Or.inr (Or.inr (not_and_or.1 h)))
  · filter_upwards [hne (π₁ := fun q => q.2.1) (π₂ := fun q => q.2.2.1) (by fun_prop)
      (by fun_prop) ht] with q hq
    exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  · filter_upwards [hne (π₁ := fun q => q.2.1) (π₂ := fun q => q.2.2.2) (by fun_prop)
      (by fun_prop) ht] with q hq
    exact Or.inr (Or.inr (Or.inr (Or.inr hq)))

variable [FiniteDimensional ℝ EM] [T2Space A] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The inductive step: a chart of the source carrying the first point, and a chart of the
target. -/
theorem IsSupportedHomotopy.exists_isGoodTriple_chart (hdim : finrank ℝ V < finrank ℝ P)
    (hEdim : 2 * finrank ℝ EA ≤ finrank ℝ EM)
    {c : OpenPartialHomeomorph A V}
    (hc : c.target = univ) (hco : ContMDiffOn IA 𝓘(ℝ, V) ∞ c c.source)
    (hci : ContMDiff 𝓘(ℝ, V) IA ∞ c.symm)
    {B₂ B₃ : Set A} (hB₂ : Disjoint (c.symm '' closedBall 0 2) B₂)
    (hB₃ : Disjoint (c.symm '' closedBall 0 2) B₃)
    {e : OpenPartialHomeomorph M P} (he : e.target = univ)
    (heo : ContMDiffOn IM 𝓘(ℝ, P) ∞ e e.source) (hei : ContMDiff 𝓘(ℝ, P) IM ∞ e.symm)
    {O : Set (A × M)} (hO : IsOpen O) {S : Set A} (hS : c.symm '' closedBall 0 2 ⊆ S)
    {f : A → M} {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H)
    (hHe : ∀ t, ∀ x ∈ c.symm '' closedBall 0 2, H (t, x) ∈ e.source)
    {K : Set A} (hK : IsCompact K) (hB₂K : B₂ ⊆ K) (hB₃K : B₃ ⊆ K)
    (hKi : ∀ x ∈ K, IA.IsInteriorPoint x) (hKf : ∀ x ∈ K, IM.IsInteriorPoint (H (1, x)))
    (hKm : ∀ x ∈ K, Injective (mfderiv IA IM (fun y => H (1, y)) x))
    (hKg : ∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM (fun z => H (1, z)) (x, y))
    {Q : Set (A × A × A)} (hQ : IsCompact Q) (hQK : Q ⊆ K ×ˢ (K ×ˢ K))
    (hQg : ∀ t ∈ Q, IsGoodTriple (fun y => H (1, y)) t) {Inv : (A → M) → Prop}
    (hInv : ∀ D : P × A → P, ContMDiff (𝓘(ℝ, P).prod IA) 𝓘(ℝ, P) ∞ D →
      (∀ x, D (0, x) = 0) → (∀ l, ∀ x ∉ c.symm '' closedBall 0 2, D (l, x) = 0) →
      ∀ᶠ l in 𝓝 (0 : P), Inv (chartPush e (fun x => H (1, x)) fun x => D (l, x))) :
    ∃ H' : ℝ × A → M, IsSupportedHomotopy IA IM O S f H' ∧ Inv (fun y => H' (1, y)) ∧
      (∀ x ∈ K, Injective (mfderiv IA IM (fun y => H' (1, y)) x)) ∧
      (∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM (fun z => H' (1, z)) (x, y)) ∧
      ∀ t ∈ Q ∪ (c.symm '' closedBall 0 1) ×ˢ (B₂ ×ˢ B₃),
        IsGoodTriple (fun y => H' (1, y)) t := by
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_bump_chart hc hco
  set C := c.symm '' closedBall (0 : V) 2
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn hci.continuous.continuousOn
  set D : P × A → P := fun q => ρ q.2 • q.1 with hDdef
  have hD : ContMDiff (𝓘(ℝ, P).prod IA) 𝓘(ℝ, P) ∞ D :=
    ContMDiff.smul (hρ.comp contMDiff_snd) contMDiff_fst
  set f₁ : A → M := fun x => H (1, x)
  have hf₁ : ContMDiff IA IM ∞ f₁ := hH.contMDiff_end
  -- the double values
  set W : Set M := f₁ '' (Prod.fst ''
    {p : A × A | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ f₁ p.1 = f₁ p.2})
  have hW : W.Finite := ((finite_setOf_double hEdim hf₁ hK hKi hKf hKm hKg).image _).image _
  set g : V → P := fun v => e (f₁ (c.symm v))
  have hgU : ∀ v ∈ ball (0 : V) 2, f₁ (c.symm v) ∈ e.source := fun v hv =>
    hHe 1 _ ⟨v, ball_subset_closedBall hv, rfl⟩
  have hg : ∀ v ∈ ball (0 : V) 2, DifferentiableAt ℝ g v := fun v hv =>
    ((heo.comp (hf₁.comp hci).contMDiffOn hgU).contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  borelize P
  -- the translations which carry the piece onto a double value
  have hnull : (Measure.addHaar : Measure P) (⋃ d ∈ W, (fun v => e d - g v) '' ball 0 2) = 0 :=
    (measure_biUnion_null_iff hW.countable).2 fun d _ =>
      measure_image_eq_zero_of_finrank_lt _ hdim fun v hv =>
        (differentiableAt_const _).sub (hg v hv)
  have hgen : ∀ᵐ a ∂(Measure.addHaar : Measure P),
      a ∉ ⋃ d ∈ W, (fun v => e d - g v) '' ball 0 2 :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have hpush := hH.eventually_chartPush heo hei hO hC hS hHe hD (fun x => by simp [hDdef])
    fun l x hx => by simp [hDdef, hρ0 x hx]
  set G : P × A → M := chartPush e (fun q => f₁ q.2) D
  have hG : ContMDiff (𝓘(ℝ, P).prod IA) IM ∞ G :=
    contMDiff_chartPush heo hei (hf₁.comp contMDiff_snd) hD (K := univ ×ˢ C)
      (isClosed_univ.prod hC.isClosed) (fun q hq => hHe 1 _ hq.2)
      fun q hq => by simp [hDdef, hρ0 q.2 fun h => hq ⟨mem_univ _, h⟩]
  have hG0 : (fun y => G (0, y)) = f₁ :=
    funext fun y => chartPush_of_eq_zero e _ (by simp [hDdef])
  have hstab : ∀ᶠ l in 𝓝 (0 : P), (∀ x ∈ K, Injective (mfderiv IA IM (fun y => G (l, y)) x)) ∧
      (∀ p ∈ K ×ˢ K, IsGoodPair IA IM (fun y => G (l, y)) p) ∧
      ∀ t ∈ Q, IsGoodTriple (fun y => G (l, y)) t := by
    refine (eventually_forall_injective_mfderiv (hG.of_le (by simp)) hK fun x hx => ?_).and
      ((eventually_forall_isGoodPair (hG.of_le (by simp)) (hK.prod hK) (fun p hp => ?_)
        fun p hp _ => ?_).and (hQ.eventually_forall_of_forall_eventually fun t ht =>
          eventually_isGoodTriple hG ?_ ?_ ?_))
    all_goals rw [hG0]
    exacts [hKm x hx, hKg _ hp.1 _ hp.2, hKm _ hp.1, hQg t ht, hKm _ (hQK ht).1,
      hKm _ (hQK ht).2.1]
  obtain ⟨a, ⟨⟨⟨H', hH', hH'1⟩, haK, haP, haQ⟩, haI⟩, ha⟩ :=
    mem_closure_iff_nhds.1 (Measure.dense_of_ae hgen 0) _ ((hpush.and hstab).and
      (hInv D hD (fun x => by simp [hDdef]) fun l x hx => by simp [hDdef, hρ0 x hx]))
  have hend : (fun y => H' (1, y)) = fun y => G (a, y) := funext hH'1
  refine ⟨H', hH', (funext hH'1 : (fun y => H' (1, y)) = _) ▸ haI, ?_, ?_, ?_⟩ <;> rw [hend]
  · exact haK
  · exact fun x hx y hy => haP (x, y) ⟨hx, hy⟩
  rintro ⟨x, y, z⟩ (ht | ⟨⟨v, hv, rfl⟩, hy, hz⟩)
  · exact haQ _ ht
  by_contra hbad
  simp only [IsGoodTriple, not_or, not_not] at hbad
  obtain ⟨-, -, hyz, hxy, hxz⟩ := hbad
  have hv2 : v ∈ ball (0 : V) (3 / 2) := closedBall_subset_ball (by norm_num) hv
  have hv2' : v ∈ ball (0 : V) 2 := ball_subset_ball (by norm_num) hv2
  have hvs : c.symm v ∈ c.source := c.map_target (hc ▸ mem_univ v)
  have hfix : ∀ w, w ∉ C → G (a, w) = f₁ w := fun w hw =>
    chartPush_of_eq_zero e _ (by simp [hDdef, hρ0 _ hw])
  have hy' := hfix y fun h => Set.disjoint_left.1 hB₂ h hy
  have hz' := hfix z fun h => Set.disjoint_left.1 hB₃ h hz
  have hd : f₁ y ∈ W := ⟨y, ⟨(y, z), ⟨hB₂K hy, hB₃K hz, hyz,
    hy'.symm.trans ((hxy.symm.trans hxz).trans hz')⟩, rfl⟩, rfl⟩
  have hchart := (chart_chartPush he (f := fun q : P × A => f₁ q.2) D (x := (a, c.symm v))
    (hgU v hv2')).2
  refine ha (mem_iUnion₂.2 ⟨_, hd, v, hv2', ?_⟩)
  rw [← hy', ← hxy]
  show e (G (a, c.symm v)) - g v = a
  rw [hchart]
  simp [hDdef, g, hρ1 _ hvs (by rwa [c.right_inv (hc ▸ mem_univ v)])]

/-- **Triple points are removed** by small homotopies. -/
theorem exists_supportedHomotopy_isGoodTriple (hpos : finrank ℝ EA < finrank ℝ EM)
    (hdim : 2 * finrank ℝ EA ≤ finrank ℝ EM) {f : A → M} (hf : ContMDiff IA IM ∞ f)
    {O : Set (A × M)} (hO : IsOpen O) (hfO : ∀ x, (x, f x) ∈ O) {S : Set A} (hS : IsOpen S)
    {K : Set A} (hK : IsCompact K) (hKS : K ⊆ S) (hKi : ∀ x ∈ K, IA.IsInteriorPoint x)
    (hKf : ∀ x ∈ K, IM.IsInteriorPoint (f x))
    (hKm : ∀ x ∈ K, Injective (mfderiv IA IM f x))
    (hKg : ∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM f (x, y))
    {Inv : (A → M) → Prop} (hInv : IsPushStable IA IM S Inv) (hI : Inv f) :
    ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
      (∀ x ∈ K, IM.IsInteriorPoint (H (1, x))) ∧
      (∀ x ∈ K, Injective (mfderiv IA IM (fun y => H (1, y)) x)) ∧
      (∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM (fun z => H (1, z)) (x, y)) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, IsGoodTriple (fun w => H (1, w)) (x, y, z) := by
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := Manifold.locallyCompact_of_finiteDimensional (M := A) IA
  have hint : IsOpen {y : M | IM.IsInteriorPoint y} :=
    IM.isOpen_interior (n := ∞) (by simp)
  -- graphs which keep `K` in the interior
  set O₁ : Set (A × M) := O ∩ ((Prod.fst ⁻¹' K)ᶜ ∪ Prod.snd ⁻¹' {y | IM.IsInteriorPoint y})
  have hO₁ : IsOpen O₁ := hO.inter ((hK.isClosed.preimage continuous_fst).isOpen_compl.union
    (hint.preimage continuous_snd))
  have hfO₁ : ∀ x, (x, f x) ∈ O₁ := fun x => ⟨hfO x, (em (x ∈ K)).symm.imp id (hKf x)⟩
  set K₃ : Set (A × A × A) := K ×ˢ (K ×ˢ K)
  have hK₃ : IsCompact K₃ := hK.prod (hK.prod hK)
  -- triples near the degenerate ones are good to begin with
  set U : Set (A × A × A) := interior {t | IsGoodTriple f t}
  have hconst : ContMDiff (𝓘(ℝ, ℝ).prod IA) IM ∞ fun q : ℝ × A => f q.2 := hf.comp contMDiff_snd
  set Δ : Set (A × A × A) := {t | t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2}
  have hΔ : IsClosed Δ := (isClosed_eq (by fun_prop) (by fun_prop)).union
    ((isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop)))
  have hΔU : K₃ ∩ Δ ⊆ U := by
    rintro t ⟨ht, hd⟩
    rw [mem_interior_iff_mem_nhds]
    have h1 := eventually_isGoodTriple hconst (l := 0) (t := t)
      (hd.imp_right (Or.imp_right Or.inl)) (hKm _ ht.1) (hKm _ ht.2.1)
    have hin : ContinuousAt (fun t : A × A × A => ((0 : ℝ), t)) t := by fun_prop
    exact hin.eventually h1
  obtain ⟨Q₀, hQ₀, hΔQ₀, hQ₀U⟩ := exists_compact_between (hK₃.inter_right hΔ) isOpen_interior hΔU
  set R := K₃ \ interior Q₀
  let la : EuclideanSpace ℝ (Fin (finrank ℝ EA)) ≃L[ℝ] EA :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let lb : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  have hpt : ∀ t ∈ R, ∃ (c : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))))
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ EM)))) (B₂ B₃ : Set A),
      t.1 ∈ c.source ∧ c t.1 = 0 ∧ c.source ⊆ S ∩ f ⁻¹' e.source ∧ c.target = univ ∧
      ContMDiffOn IA 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) ∞ c c.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ c.symm ∧
      B₂ ∈ 𝓝 t.2.1 ∧ B₃ ∈ 𝓝 t.2.2 ∧ IsClosed B₂ ∧ IsClosed B₃ ∧
      Disjoint c.source B₂ ∧ Disjoint c.source B₃ ∧
      e.target = univ ∧
      ContMDiffOn IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) IM ∞ e.symm ∧
      ∀ y ∈ e.source, IM.IsInteriorPoint y := by
    rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz⟩, hnot⟩
    have hxy : x ≠ y := fun h => hnot (hΔQ₀ ⟨⟨hx, hy, hz⟩, Or.inl h⟩)
    have hxz : x ≠ z := fun h => hnot (hΔQ₀ ⟨⟨hx, hy, hz⟩, Or.inr (Or.inl h)⟩)
    obtain ⟨u₂, v₂, hu₂, hv₂, hxu₂, hyv₂, h₂⟩ := t2_separation hxy
    obtain ⟨u₃, v₃, hu₃, hv₃, hxu₃, hzv₃, h₃⟩ := t2_separation hxz
    obtain ⟨B₂, hB₂, hB₂v, hB₂c⟩ := local_compact_nhds (hv₂.mem_nhds hyv₂)
    obtain ⟨B₃, hB₃, hB₃v, hB₃c⟩ := local_compact_nhds (hv₃.mem_nhds hzv₃)
    obtain ⟨e, hxe, -, -, het, heo, hei, heint⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint lb (hKf x hx) univ_mem
    obtain ⟨c, hxc, hc0, hcs, hct, hco, hci, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint la (hKi x hx)
        (((hS.inter (hf.continuous.isOpen_preimage _ e.open_source)).inter
          (hu₂.inter hu₃)).mem_nhds ⟨⟨hKS hx, hxe⟩, hxu₂, hxu₃⟩)
    exact ⟨c, e, B₂, B₃, hxc, hc0, hcs.trans inter_subset_left, hct, hco, hci, hB₂, hB₃,
      hB₂c.isClosed, hB₃c.isClosed,
      h₂.mono (hcs.trans (inter_subset_right.trans inter_subset_left)) hB₂v,
      h₃.mono (hcs.trans (inter_subset_right.trans inter_subset_right)) hB₃v, het, heo, hei,
      heint⟩
  rcases R.eq_empty_or_nonempty with hR | ⟨t₀, ht₀⟩
  · refine ⟨_, isSupportedHomotopy_refl hf hfO, hI, hKf, hKm, hKg, fun x hx y hy z hz => ?_⟩
    refine interior_subset (s := {t | IsGoodTriple f t}) (hQ₀U (interior_subset ?_))
    exact by_contra fun h => (hR.subset ⟨⟨hx, hy, hz⟩, h⟩ : (x, y, z) ∈ (∅ : Set _))
  obtain ⟨c₀, e₀, -⟩ := hpt t₀ ht₀
  have := Nonempty.intro c₀
  have := Nonempty.intro e₀
  choose! c e B₂ B₃ hxc hc0 hcs hct hco hci hB₂ hB₃ hB₂c hB₃c hd₂ hd₃ het heo hei heint using hpt
  obtain ⟨T, hTR, hcover⟩ := (hK₃.diff (isOpen_interior (s := Q₀))).elim_nhds_subcover
    (fun t => ((c t).source ∩ c t ⁻¹' ball 0 1) ×ˢ (B₂ t ×ˢ B₃ t))
    fun t ht => prod_mem_nhds
      (((c t).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxc t ht, by simp [hc0 t ht]⟩)
      (prod_mem_nhds (hB₂ t ht) (hB₃ t ht))
  set piece : A × A × A → Set (A × A × A) := fun i =>
    (((c i).symm '' closedBall 0 1) ∩ K) ×ˢ ((B₂ i ∩ K) ×ˢ (B₃ i ∩ K))
  have key : ∀ T : Finset (A × A × A), (∀ t ∈ T, t ∈ R) → ∀ O : Set (A × M), IsOpen O →
      (∀ x, (x, f x) ∈ O) → O ⊆ O₁ → ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
        (∀ x ∈ K, Injective (mfderiv IA IM (fun y => H (1, y)) x)) ∧
        (∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM (fun z => H (1, z)) (x, y)) ∧
        ∀ t ∈ (Q₀ ∩ K₃) ∪ ⋃ i ∈ T, piece i, IsGoodTriple (fun y => H (1, y)) t := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _ O _ hfO _
      refine ⟨_, isSupportedHomotopy_refl hf hfO, hI, hKm, hKg, fun t ht => ?_⟩
      have ht' : t ∈ Q₀ ∩ K₃ := by simpa using ht
      exact interior_subset (s := {t | IsGoodTriple f t}) (hQ₀U ht'.1)
    | insert i T hiT ih =>
      intro hT O hO hfO hOO₁
      have hi : i ∈ R := hT i (Finset.mem_insert_self i T)
      have hT' : ∀ j ∈ T, j ∈ R := fun j hj => hT j (Finset.mem_insert_of_mem hj)
      set C := (c i).symm '' closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ EA))) 2
      have hC : IsCompact C :=
        (isCompact_closedBall _ _).image_of_continuousOn (hci i hi).continuous.continuousOn
      have hCs : C ⊆ (c i).source := by
        rintro _ ⟨v, -, rfl⟩
        exact (c i).map_target (hct i hi ▸ mem_univ v)
      set O' : Set (A × M) := O ∩ ((Prod.fst ⁻¹' C)ᶜ ∪ Prod.snd ⁻¹' (e i).source)
      have hO' : IsOpen O' := hO.inter ((hC.isClosed.preimage continuous_fst).isOpen_compl.union
        ((e i).open_source.preimage continuous_snd))
      obtain ⟨H, hH, hHI, hHm, hHp, hHg⟩ := ih hT' O' hO' (fun x =>
        ⟨hfO x, (em (x ∈ C)).symm.imp id fun h => (hcs i hi (hCs h)).2⟩)
        (inter_subset_left.trans hOO₁)
      obtain ⟨H', hH', hH'I, hH'm, hH'p, hH'g⟩ := hH.exists_isGoodTriple_chart (B₂ := B₂ i ∩ K)
        (B₃ := B₃ i ∩ K) (by simpa using hpos) hdim (hct i hi) (hco i hi) (hci i hi)
        ((hd₂ i hi).mono hCs inter_subset_left) ((hd₃ i hi).mono hCs inter_subset_left)
        (het i hi) (heo i hi) (hei i hi) hO' (fun x hx => (hcs i hi (hCs hx)).1) (fun t x hx =>
          (hH.graph_mem t x).2.resolve_left fun h => h hx)
        hK inter_subset_right inter_subset_right hKi
        (fun x hx => (hOO₁ (hH.graph_mem 1 x).1).2.resolve_left fun h => h hx) hHm hHp
        ((hQ₀.inter_right hK₃.isClosed).union <| T.finite_toSet.isCompact_biUnion fun j hj =>
          (((isCompact_closedBall _ _).image_of_continuousOn
            (hci j (hT' j hj)).continuous.continuousOn).inter_right hK.isClosed).prod
          ((hK.inter_left (hB₂c j (hT' j hj))).prod (hK.inter_left (hB₃c j (hT' j hj)))))
        (union_subset inter_subset_right (iUnion₂_subset fun j _ =>
          prod_mono inter_subset_right (prod_mono inter_subset_right inter_subset_right))) hHg
        (fun D hD hD0 hDC => hInv (e i) (het i hi) (heo i hi) (hei i hi) (heint i hi) C hC
          (fun x hx => (hcs i hi (hCs hx)).1) _ hH.contMDiff_end
          (fun x hx => (hH.graph_mem 1 x).2.resolve_left fun h => h hx) _ D hD hD0 hDC hHI)
      refine ⟨H', hH'.mono inter_subset_left Subset.rfl, hH'I, hH'm, hH'p, fun t ht => hH'g t ?_⟩
      rw [Finset.set_biUnion_insert] at ht
      rcases ht with ht | ht | ht
      exacts [Or.inl (Or.inl ht), Or.inr ⟨ht.1.1, ht.2⟩, Or.inl (Or.inr ht)]
  obtain ⟨H, hH, hHI, hm, hp, hg⟩ := key T hTR O₁ hO₁ hfO₁ Subset.rfl
  refine ⟨H, hH.mono inter_subset_left Subset.rfl, hHI,
    fun x hx => (hH.graph_mem 1 x).2.resolve_left fun h => h hx, hm, hp,
    fun x hx y hy z hz => hg (x, y, z) ?_⟩
  by_cases hq : (x, y, z) ∈ interior Q₀
  · exact Or.inl ⟨interior_subset hq, hx, hy, hz⟩
  obtain ⟨i, hiT, ⟨hxs, hxb⟩, hy', hz'⟩ := mem_iUnion₂.1 (hcover ⟨⟨hx, hy, hz⟩, hq⟩)
  exact Or.inr (mem_iUnion₂.2 ⟨i, hiT, ⟨⟨_, ball_subset_closedBall hxb, (c i).left_inv hxs⟩, hx⟩,
    ⟨hy', hy⟩, hz', hz⟩)

end TopologicalFour
