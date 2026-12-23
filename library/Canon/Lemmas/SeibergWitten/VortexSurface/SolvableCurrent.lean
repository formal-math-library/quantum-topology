/-
The linearised equation along the simple part of a regular current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.PositiveZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCylinder
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableUnion

/-!
# The linearised equation along a regular current

A current consists of a holomorphic curve and of cylinders over closed orbits. If the curve is
regular and the orbits are nondegenerate, the linearised equation of a normal section of the current
can be solved up to a small error where the current is simple.

## Main results

* `SeibergWitten.VortexSurface.IsSolvable.mono`: solvable equations on smaller parts of a curve.
* `SeibergWitten.VortexSurface.isClosed_of_isSectionAt`: surfaces of zeros are closed.
* `SeibergWitten.VortexSurface.exists_forall_mem_image`,
  `SeibergWitten.VortexSurface.exists_forall_notMem_image`: the surface near the cores.
* `SeibergWitten.VortexSurface.exists_isSolvable`: the solution for regular currents.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- A surface of simple zeros that does not meet the cores is closed. -/
theorem isClosed_of_isSectionAt {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {Z : Set (ℝ × Y)}
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ p, IsSectionAt he u v T k Z σ p)
    (hZ : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) : IsClosed Z := by
  have h0 (p : ℝ × Y) := (hσ p).eventually_eq_zero_iff.self_of_nhds
  refine isClosed_of_closure_subset fun p hp => ?_
  have h1 : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} := isClosed_eq (continuous_iff_continuousAt.2
    fun p => (hσ p).eventually_contMDiffAt.self_of_nhds.continuousAt) continuous_const
  refine ((h0 p).1 (closure_minimal (fun p hp => (h0 p).2 (.inl hp)) h1 hp)).resolve_right ?_
  rintro ⟨i, t, hi, hpi⟩
  obtain ⟨r, h2, hr, hrT⟩ := ((eventually_ne_zero_of_isMovingSectionAt (fun _ _ => hσ _) hi
    (|p.1| + 1)).and (Ioo_mem_nhdsGT (T i).radius_pos)).exists
  obtain ⟨q, ⟨hq1, x, hx, hq2⟩, hqZ⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem
    (continuous_fst.abs.continuousAt.eventually_lt_const (lt_add_one |p.1|))
    (continuous_snd.continuousAt.preimage_mem_nhds (((T i).isOpen_image he hrT.le).mem_nhds
      ⟨(t, 0), by simpa using hr, hpi.symm⟩)))
  by_cases hx0 : x.2 = 0
  · exact hZ q hqZ i x.1 hi (by rw [← hq2, ← hx0])
  · exact h2 q.1 x.1 (le_of_lt hq1) x.2 hx0 (le_of_lt hx) (by
      rw [Prod.mk.eta, hq2]
      exact (h0 q).2 (.inl hqZ))

/-- At late times the surface is near the cores. -/
private theorem eventually_mem_image {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m : ι → ℕ}
    {Z : Set (ℝ × Y)} {ε : ℝ} (hε : ε * ε = 1) {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k Z ε c) : ∀ᶠ s in atTop, ∀ y, (ε * s, y) ∈ Z →
      ∃ i, y ∈ (T i).image ((T i).radius / 4) := by
  filter_upwards [hc.eventually_notMem, eventually_all.2 hc.eventually_isSectionAt,
    eventually_all.2 fun i => eventually_norm_lt_of_endPolynomial_eq_zero (T := T i)
      (hc.exists_hasDecay i)] with s h1 h2 h3 y hy
  obtain ⟨i, p, hp, rfl⟩ : ∃ i, y ∈ (T i).image ((T i).radius / 2) := by
    by_contra! h
    exact h1 y h hy
  have hR := (T i).radius_pos
  have hp : ‖p.2‖ < (T i).radius := lt_trans hp (by linarith)
  have h4 := (h2 i p hp).eventually_eq_zero_iff.self_of_nhds.2 (.inl hy)
  have h5 : (T i).extend (fun q => orbitSpinor (endPolynomial (T i) (c i) (ε * (ε * s)) q))
      (T i p) = 0 := h4
  rw [(T i).extend_apply (fun t z => by simp only [endPolynomial, hc.periodic]) hp, ← mul_assoc, hε,
    one_mul, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h5
  exact ⟨i, p, (h3 i p hp h5).trans (by linarith), rfl⟩

/-- **At late times the surface is near the cores.** -/
theorem exists_forall_mem_image {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ}
    {Z : Set (ℝ × Y)} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k Z (-1) c) (hc' : IsPolynomialEnd he u v T k Z 1 c') :
    ∃ S₀ : ℝ, ∀ p ∈ Z, S₀ < |p.1| → ∃ i, p.2 ∈ (T i).image ((T i).radius / 4) := by
  obtain ⟨S₀, h1⟩ := eventually_atTop.1 ((eventually_mem_image (by norm_num) hc).and
    (eventually_mem_image (by norm_num) hc'))
  refine ⟨S₀, fun p hp h => ?_⟩
  obtain ⟨h2, h3⟩ := h1 |p.1| h.le
  rcases abs_choice p.1 with h4 | h4
  · exact h3 p.2 (by rwa [h4, one_mul])
  · exact h2 p.2 (by rwa [h4, neg_one_mul, neg_neg])

/-- **Up to each time the surface is off thin tubes about the cores.** -/
theorem exists_forall_notMem_image {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
    {Z : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ p, IsSectionAt he u v T k Z σ p)
    (hZ : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (S : ℝ) :
    ∃ r > 0, ∀ p ∈ Z, |p.1| ≤ S → ∀ i, k i ≠ 0 → p.2 ∉ (T i).image r := by
  obtain ⟨r, h1, hr⟩ := ((eventually_all.2 fun i : {i // k i ≠ 0} =>
    eventually_ne_zero_of_isMovingSectionAt (fun _ _ => hσ _) i.2 S).and
      (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)).exists
  refine ⟨r, hr, fun p hp hpS i hi => ?_⟩
  rintro ⟨x, hx : ‖x.2‖ < r, hxp⟩
  by_cases hx0 : x.2 = 0
  · exact hZ p hp i x.1 hi (by rw [← hxp, ← hx0])
  · exact h1 ⟨i, hi⟩ p.1 x.1 hpS x.2 hx0 hx.le (by
      rw [Prod.mk.eta, hxp]
      exact (hσ p).eventually_eq_zero_iff.self_of_nhds.2 (.inl hp))

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

/-- **Solvable equations** on smaller parts of a curve. -/
theorem IsSolvable.mono {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R) {A A' Z Z' : Set (ℝ × Y)}
    {K K' δ : ℝ} (h : IsSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot A)
      (curveRegion σ d foot A') K δ) (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    (hZA : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ A) (hA' : A' ⊆ Z') (hK : |K| ≤ K') :
    IsSolvable he u (fun _ => v) σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K'
      δ := by
  intro w hw hws hwc
  obtain ⟨η, w', h1, h2, h3, h4, h5, h6, h7⟩ := h w hw ⟨hws.1, hws.2.1,
    hws.2.2.trans fun p hp hpd => hZA _ (hp hpd) (hd.eq_zero p hpd)⟩ hwc
  refine ⟨η, w', h1, ⟨h2.1, h2.2.1, h2.2.2.trans fun p hp hpd => hA' (hp hpd)⟩, h3, h4, h5,
    h6.trans (mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) ?_), h7⟩
  · linarith [neg_abs_le K]
  · exact (le_abs_self K).trans hK
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  obtain ⟨d', -, hd', hc⟩ := hd.exists_coordinate hn hn1 hv' hvl (fun _ => hv1) hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1) hσ.imQ_mul
  obtain ⟨C, r₀, -, h8⟩ := exists_tendsto_curveIntegral hn hn1 hv' hvl (fun _ => hv1) hσ hd' hc
  refine (h8 (fun t y => ‖w t y‖ ^ 2) (hw.1.continuous.norm.pow 2)
    (hw.2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun t y => sq_nonneg _)
    ((closure_minimal (fun p hp => ?_) hZ).trans hZΩ)).1
  refine mem_of_tsupport_spread hd hws.2.2 hp.1 (subset_tsupport _ fun h => hp.2 ?_)
  have h9 : w p.1 p.2 = 0 := (spread_of_eq_zero hd hp.1).symm.trans h
  simp [h9]

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  [CompactSpace C.Domain] [T2Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain]
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ}
  {T₀ : C.Domain → ℂ →L[ℝ] ℂ} {A₀ : C.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) Y → Y}
  (hC : IsFramedCurve α J C ς q b X T₀ A₀) {r₁ : ℝ} {n : ℕ} {x₀ : Fin n → Y}
  {κ : Fin n → ℂ → C.Domain} {U : Fin n → Set ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) {f : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  (hfr : ∃ r' < r₁, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)
  {b₀ : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hWJ : HasComplexPlanes (leftMul he v) (moved E C (frameSection α J C b f ())))
  (hWi : InjOn W C.interior) {θ : C.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ C.interior)
  (hR : IsRegularTerm hC.isSurfaceField θ fun z =>
    fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z))

include hC hbox hcover hf hfr hW hT hTd hk hWJ hWi hθ hθs hR

/-- **The linearised equation of a regular current** can be solved where the current is simple. -/
theorem exists_isSolvable (hn : ∀ i, k i = 1 → (T i).IsNondegenerate) {σ₀ : ℝ → Y → ℍ[ℝ]}
    (hZ : ∀ p ∈ W '' C.interior, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0))
    (hσ₀ : ∀ p, IsSectionAt he u v T k (W '' C.interior) σ₀ p)
    {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k (W '' C.interior) (-1) c)
    (hc' : IsPolynomialEnd he u v T k (W '' C.interior) 1 c') :
    ∃ K l₀ S₁ : ℝ, ∀ l S, l₀ ≤ l → S₁ ≤ S → ∃ r₀ > 0, ∀ {r ε d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, r ≤ r₀ →
      VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ →
        IsSolvable he u (fun _ => v) σ P B d foot
          (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
          (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) := by
  set Z : Set (ℝ × Y) := W '' C.interior
  obtain ⟨S₀, hS₀⟩ := exists_forall_mem_image hc hc'
  -- the constants
  obtain ⟨K₁, hK₁⟩ := exists_isSolvable_graph (he := he) (ν := ν) (a := a) (a' := a') hu hu0 hv hv1
    hC hbox hcover hf hW hfr hWi hWJ hθ hθs hR hTd hk fun z hz => hS₀ _ ⟨z, hz, rfl⟩
  obtain ⟨l₁, hl₁⟩ := hK₁ (1 / 4) (by norm_num)
  choose K₂ hK₂ using fun i : {i // k i = 1} => exists_isSolvable_core (m := m) (m' := m') (ν := ν)
    (a := a) (a' := a') hu hu0 hv hv1 hT hTd i.2 (hn i i.2)
  choose l₂ hl₂ using fun i => hK₂ i (1 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i => |K₂ i|
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le l₂
  refine ⟨max |K₁| K, max 1 (max l₁ l₀), max 0 S₀, fun l S hl hS => ?_⟩
  obtain ⟨hl1, hl⟩ := max_le_iff.1 hl
  obtain ⟨hll₁, hll₀⟩ := max_le_iff.1 hl
  obtain ⟨hS0, hSS⟩ := max_le_iff.1 hS
  -- the surface is off the multiple cores
  have h0 (p : ℝ × Y) := (hσ₀ p).eventually_eq_zero_iff.self_of_nhds
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_notMem_image hσ₀ hZ (S + 2 * l)
  refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
  intro r ε d σ P B foot R hr hN hσ
  have hZr (p : ℝ × Y) (hp : p ∈ Z) (hpS : |p.1| ≤ S + 2 * l) (i : ι) (hi : 1 < k i) :
      p.2 ∉ (T i).image (2 * r) := by
    rintro ⟨x, hx : ‖x.2‖ < 2 * r, hxp⟩
    exact h1 p hp hpS i (by omega) ⟨x, (by linarith : ‖x.2‖ < r₀), hxp⟩
  set Ω := simpleRegion T k m m' (S + 2 * l) r (1 / 2)
  have hR' (i : ι) := (T i).radius_pos
  have hrT (i : ι) : 2 * r < (T i).radius := by linarith [hN.lt_radius i, hN.pos]
  have hRc (S : ℝ) : IsClosed (simpleRegion T k m m' S r (1 / 2)) :=
    VortexEnd.isClosed_simpleRegion he k m m' S (fun i => by linarith [hrT i, hN.pos]) (by norm_num)
  have hmono {S₁ S₂ : ℝ} (h : S₁ ≤ S₂) :
      simpleRegion T k m m' S₁ r (1 / 2) ⊆ simpleRegion T k m m' S₂ r (1 / 2) := fun p hp i =>
    ⟨(hp i).1, fun h1 h2 => (hp i).2.1 h1 (by linarith), fun h1 h2 => (hp i).2.2 h1 (by linarith)⟩
  -- the parts of the current
  let A (o : Option {i // k i = 1}) : Set (ℝ × Y) :=
    o.elim Z fun i => {p | ∃ t, p.2 = T i (t, 0)}
  have hA0 (o : Option {i // k i = 1}) (p : ℝ × Y) (hp : p ∈ A o) : σ₀ p.1 p.2 = 0 := by
    rcases o with - | i
    · exact (h0 p).2 (.inl hp)
    · exact (h0 p).2 (.inr ⟨i, hp.choose, by simp [i.2], hp.choose_spec⟩)
  have hcore (i : {i // k i = 1}) (p : ℝ × Y) (hp : p ∈ A (some i)) {ρ : ℝ} (hρ : 0 < ρ) :
      p.2 ∈ (T i).image ρ := by
    obtain ⟨t, ht⟩ := hp
    exact ⟨(t, 0), by simpa using hρ, ht.symm⟩
  have hAc (o : Option {i // k i = 1}) : IsClosed (A o) := by
    rcases o with - | i
    · exact isClosed_of_isSectionAt hσ₀ hZ
    · have h2 := (LinearTube.isClosed_image (T := T i) (hR' i)).preimage
        (continuous_snd : Continuous (Prod.snd : ℝ × Y → Y))
      convert h2 using 1
      ext p
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(t, 0), by simp, ht.symm⟩
      · rintro ⟨x, hx, hxp⟩
        exact ⟨x.1, by rw [← hxp, ← norm_le_zero_iff.1 hx]⟩
  have hAd (o o' : Option {i // k i = 1}) (ho : o ≠ o') : Disjoint (A o) (A o') := by
    rw [disjoint_left]
    rintro p hp hp'
    rcases o with - | i <;> rcases o' with - | i'
    · exact ho rfl
    · exact hZ p hp i' hp'.choose (by simp [i'.2]) hp'.choose_spec
    · exact hZ p hp' i hp.choose (by simp [i.2]) hp.choose_spec
    · exact disjoint_left.1 (hTd fun h => ho (congrArg some (Subtype.ext h))) (hcore i p hp (hR' i))
        (hcore i' p hp' (hR' i'))
  have hAΩ (o : Option {i // k i = 1}) :
      A o ∩ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2) ⊆ interior Ω := by
    rintro p ⟨hp, hpS⟩
    rcases o with - | i
    · exact mem_interior_simpleRegion he hTd hk hS₀ hN.pos hN.lt_radius hSS (by linarith) hZr hl1 hp
        hpS
    · refine mem_interior_simpleRegion he hTd hk (S₀ := 0) (Z := A (some i))
        (fun p hp _ => ⟨i, hcore i p hp (by linarith [hR' i])⟩) hN.pos hN.lt_radius hS0
        (by linarith) (fun p hp _ j hj h => ?_) hl1 hp hpS
      obtain ⟨x, hx, hxp⟩ := h
      exact disjoint_left.1 (hTd fun h : j = i => by rw [h, i.2] at hj; omega)
        ⟨x, lt_trans hx (hrT j), hxp⟩ (hcore i p hp (hR' i))
  have hAs (o : Option {i // k i = 1}) : IsSolvable he u (fun _ => v) σ P B d foot
      (curveRegion σ d foot (A o ∩ simpleRegion T k m m' (S + l) r (1 / 2)))
      (curveRegion σ d foot (A o ∩ simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2)))
      (max |K₁| K) (1 / 4) := by
    have h2 (p : ℝ × Y) (hp : p ∈ Ω) (hpA : p ∈ A o) : σ p.1 p.2 = 0 :=
      (hσ.eq_zero_iff hp).2 (hA0 o p hpA)
    have h3 : IsClosed (A o ∩ simpleRegion T k m m' (S + l) r (1 / 2)) :=
      (hAc o).inter (hRc _)
    have h4 : A o ∩ simpleRegion T k m m' (S + l) r (1 / 2) ⊆ Ω :=
      inter_subset_right.trans (hmono (by linarith))
    rcases o with - | i
    · exact (hl₁ hSS hll₁ hN h2 hZr).mono hu hu0 hv hv1 hN.isNormalSection hN.isRetraction h3 h4
        (fun p hp _ => hp) subset_rfl (le_max_left _ _)
    · exact (hl₂ i hS0 ((hl₀ i).trans hll₀) hN h2).mono hu hu0 hv hv1 hN.isNormalSection
        hN.isRetraction h3 h4 (fun p hp _ => hp) subset_rfl ((hK i).trans (le_max_right _ _))
  -- the union
  obtain ⟨N, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Option {i // k i = 1})
  have h2 := IsSolvable.iUnion hu hu0 hv hv1 hN.isNormalSection hN.isRetraction (fun j : Fin N =>
    ⟨(hAc (φ.symm j)).inter (hRc _),
      (hAc (φ.symm j)).inter (hRc _),
      inter_subset_inter_right _ (hmono (by linarith)), hAΩ (φ.symm j)⟩)
    (fun i j hij => (hAd _ _ fun h => hij (φ.symm.injective h)).mono inter_subset_left
      inter_subset_left) fun j => hAs (φ.symm j)
  refine h2.mono hu hu0 hv hv1 hN.isNormalSection hN.isRetraction (hRc _)
    (hmono (by linarith)) (fun p hp h3 => ?_) (iUnion_subset fun j => inter_subset_right)
    (abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))).le
  suffices h4 : ∃ o, p ∈ A o by
    obtain ⟨o, ho⟩ := h4
    exact mem_iUnion.2 ⟨φ o, by rwa [φ.symm_apply_apply], hp⟩
  rcases (h0 p).1 ((hσ.eq_zero_iff (hmono (by linarith) hp)).1 h3) with h4 | ⟨i, t, hi, hpi⟩
  · exact ⟨none, h4⟩
  · have h5 : ¬ 1 < k i := fun h5 => (hp i).1 h5 ⟨(t, 0), by simpa using hN.pos, hpi.symm⟩
    exact ⟨some ⟨i, by omega⟩, t, hpi⟩

end SeibergWitten.VortexSurface
