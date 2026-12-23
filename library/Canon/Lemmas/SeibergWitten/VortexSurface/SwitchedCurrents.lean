/-
Systems of equations along currents which become complex linear at more times.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurveSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSurfaces
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.SimpleBorders

/-!
# Systems along currents

The linearised equations of the surfaces of a current, complex linear at some times, are invertible
with unknowns and equations near the ends, and so they are with others when they become complex
linear at more times. Then the linearised equation of a normal section of the current can be solved
with the same unknowns and equations, and its lifts have the relative sign of the surfaces.

## Main result

* `SeibergWitten.VortexSurface.exists_hasSystemSign`
-/

open EmbeddedContact FarFloer.Taubes Filter Manifold Set Topology
open FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- The switches are continuous and have compact support. -/
private theorem continuous_switch (a b : ℝ) : Continuous (timeSwitch a b) ∧
    HasCompactSupport (timeSwitch a b) ∧ ∀ t, |timeSwitch a b t| ≤ 1 := by
  have h0 := Real.smoothTransition.continuous
  have h1 := Real.smoothTransition.nonneg
  have h2 := Real.smoothTransition.le_one
  refine ⟨(h0.comp (by fun_prop)).mul (h0.comp (by fun_prop)),
    .of_support_subset_isCompact (isCompact_Icc (a := a - 1) (b := b + 1)) fun t ht => ?_,
    fun t => ?_⟩
  · by_contra h
    refine ht ?_
    rcases not_and_or.1 h with h | h
    · rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (x := b + 1 - t) (by linarith), mul_zero]
  · rw [timeSwitch, abs_of_nonneg (mul_nonneg (h1 _) (h1 _))]
    exact mul_le_one₀ (h2 _) (h1 _) (h2 _)

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
  (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
    ((G j).map '' (G j).curve.interior)) (hB : ∀ δ k, ∃ K, ∀ z ∈ (G k).curve.interior,
  ‖graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function δ z‖ ≤ K)
  (δ : ℝ) {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, k i ≤ m i ∧ k i ≤ m' i) {Z : Set (ℝ × Y)} {σ₀ : ℝ → Y → ℍ[ℝ]}
  (hGZ : ⋃ j, (G j).map '' (G j).curve.interior = Z ∪ {p | ∃ i t, k i = 1 ∧ p.2 = T i (t, 0)})
  (hZ : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (hσ₀ : ∀ p, IsSectionAt he u v T k Z σ₀ p)
  {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
  (hc : IsPolynomialEnd he u v T k Z (-1) c) (hc' : IsPolynomialEnd he u v T k Z 1 c')

include hu hu0 hv hv1 hG hB hTd hk hGZ hZ hσ₀ hc hc'

/-- **Systems along a current** that become complex linear at more times have the relative sign of
the surfaces. -/
theorem exists_hasSystemSign {F₀ F₀' F₁ C : FunctionBorder Y} {χ : ℝ → Y → ℝ} {s₀ κ : ℝ} {ς : ℤ}
    (hF₀ : ∀ b ∈ ({F₀, F₀'} : Set (FunctionBorder Y)),
      let Ω := ⋃ i ∈ {i | m i = 1}, univ ×ˢ (T i).image (T i).radius
      (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i))
    (hF₁ : let Ω := ⋃ i ∈ {i | m' i = 1}, univ ×ˢ (T i).image (T i).radius
      (∀ i, IsTestField Ω (F₁.unknown i)) ∧ ∀ i, IsTestField Ω (F₁.equation i))
    (hn : F₀.n + F₀'.n = F₀.m + F₀'.m)
    (hχ : IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) χ)
    (hC : (∀ i, IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) (C.unknown i)) ∧
      ∀ i, IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) (C.equation i))
    (hs₀ : ∀ b ∈ ({F₀, F₀', F₁} : Set (FunctionBorder Y)), ∀ h ∈ range b.unknown ∪ range b.equation,
      ∀ t y, h t y ≠ 0 → |t| ≤ s₀) (hs : 0 ≤ s₀) (hκ : 0 < κ) :
    let before := (translationBorder v χ).before F₀ F₀'
    let after := F₁.after (C.double (-v)) F₀'
    let S θ (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ)) (b : FunctionBorder Y) :=
      b.lift (graphsOperator h) (functionVector G) (functionForm G) 0
    (∀ s s', s₀ ≤ s → s₀ ≤ s' →
      (∀ h, (S (timeSwitch (-s') s) h (after s s')).IsInvertible ∧
        ∀ x, κ * ‖x‖ ≤ ‖S (timeSwitch (-s') s) h (after s s') x‖) ∧
      (s + s₀ ≤ s' → ∀ h, (S (timeSwitch (-s') (-s)) h (before s s')).IsInvertible ∧
        ∀ x, κ * ‖x‖ ≤ ‖S (timeSwitch (-s') (-s)) h (before s s') x‖)) →
    (∀ h h', sign (S (timeSwitch (-2 * s₀) (-s₀)) h (before s₀ (2 * s₀)))
      (S (timeSwitch (-2 * s₀) s₀) h' (after s₀ (2 * s₀))) = ς) →
    ∃ (N : ℕ) (K l₀ S₁ : ℝ), ∀ l S, l₀ ≤ l → S₁ ≤ S → ∃ r₀ > 0, ∀ {r ε d : ℝ}
      {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, r ≤ r₀ →
      VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ →
        HasSystemSign v s₀ χ C F₀ F₀' F₁ ς
          (VortexEnd.IsCurveSystem he u v T k m m' S l r d σ P B foot N K δ) := by
  intro before after S hinv hsign
  have hk1 (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨hi.trans_le (hk i).1, hi.trans_le (hk i).2⟩
  obtain ⟨K₁, S₁, r₁, hr₁, h1⟩ := exists_isBounded_switch he hTd hv hk hF₀ hF₁ hχ hC hs₀
  obtain ⟨K₆, l₀, S₆, h6⟩ := exists_isBorderedSolvable_current (ν := ν) (a := a) (a' := a') hu hu0
    hv hv1 G hG (hB 0) δ hTd hk1 hGZ hZ hσ₀ hc hc'
  -- the surfaces are off the multiple cores
  set Ω : Set (ℝ × Y) := ⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ with hΩdef
  have hΩ : IsOpen Ω := isOpen_iInter_orbit _
  have hcore (i : ι) {r : ℝ} (hr : 0 < r) : (T i).orbit ⊆ (T i).image r := image_mono fun p hp => by
    have hp : p.2 = 0 := hp
    simpa [hp] using hr
  have hGΩ (j : Fin n) (z : (G j).curve.Domain) (hz : z ∈ (G j).curve.interior) :
      (G j).map z ∈ Ω := by
    refine mem_iInter₂.2 fun i hi hi' => ?_
    have hi : 1 < k i := hi
    obtain ⟨x, hx : x.2 = 0, hxT⟩ := hi'.2
    rcases hGZ.subset (mem_iUnion.2 ⟨j, z, hz, rfl⟩) with h | ⟨i', t, hi', ht⟩
    · exact hZ _ h i x.1 (by omega) (hxT.symm.trans (congrArg (T i) (Prod.ext rfl hx)))
    · refine disjoint_left.1 (hTd (i := i) (j := i') fun h => ?_)
        (hcore i (T i).radius_pos ⟨x, hx, hxT⟩) (hcore i' (T i').radius_pos ⟨(t, 0), rfl, ht.symm⟩)
      subst h
      omega
  have hregion {S r a : ℝ} (hr : 0 < r) : simpleRegion T k m m' S r a ⊆ Ω := fun p hp =>
    mem_iInter₂.2 fun i hi hi' => (hp i).1 hi (hcore i hr hi'.2)
  obtain ⟨ρ, hρT, hρ, hρ₁⟩ := ((eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (T i).radius_pos)).and (Ioc_mem_nhdsGT hr₁)).exists
  have hs2 : s₀ ≤ 2 * s₀ := by linarith
  have h2 := h1 (a := 2 / 3) le_rfl hρ₁ hρT (by norm_num) le_rfl hs2
  have htest {b : FunctionBorder Y} {Ω' : Set (ℝ × Y)} {K : ℝ} (h : b.IsBounded e Ω' K) :
      (∀ i, IsTestField Ω' (b.unknown i)) ∧ ∀ i, IsTestField Ω' (b.equation i) :=
    ⟨fun i => (h _ (.inl ⟨i, rfl⟩)).1, fun i => (h _ (.inr ⟨i, rfl⟩)).1⟩
  have hb (s s' : ℝ) : IsBoundedTerm (graphsCurve G) (graphsTerm G δ (timeSwitch s s')) :=
    isBoundedTerm_graphsTerm G (hB δ) hv (continuous_switch s s').1
      ⟨1, (continuous_switch s s').2.2⟩
  have hinv2 := hinv s₀ (2 * s₀) le_rfl hs2
  rw [← neg_mul] at hinv2
  obtain ⟨N, K₂, κ₂, Q, hκ₂, hQ, hQΩ, h3⟩ := exists_forall_sign_lift_eq.{u, 0} hv hv1 G hG (hB δ)
    hΩ hGΩ (continuous_switch _ _).1 (continuous_switch _ _).1 (continuous_switch _ _).2.1
    (continuous_switch _ _).2.1 (b₀ := before s₀ (2 * s₀)) (b₁ := after s₀ (2 * s₀))
    (htest ((h2 _ (.inl rfl)).mono (hregion hρ) le_rfl))
    (htest ((h2 _ (.inr rfl)).mono (hregion hρ) le_rfl)) (hb (-2 * s₀) (-s₀)) (hb (-2 * s₀) s₀)
    (hinv2.2 (by linarith) _).1 (hinv2.1 _).1
  obtain ⟨S₃, r₃, hr₃, h4⟩ := exists_forall_subset_simpleRegion (m := m) (m' := m') hQ hQΩ
  -- the constants
  set κ₁ := min κ κ₂
  have hκ₁ : 0 < κ₁ := lt_min hκ hκ₂
  set M := max N (max (before s₀ (2 * s₀)).m (after s₀ (2 * s₀)).m) with hM
  set K := max K₁ (max K₂ (|K₆| * (1 + M) / κ₁)) with hKdef
  have hK0 : |K₆| * (1 + M) / κ₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 ≤ K := le_trans (by positivity) hK0
  refine ⟨M, K, max l₀ 0, max S₆ (max S₁ S₃), fun l S hl hS => ?_⟩
  obtain ⟨hl₀, hl⟩ := max_le_iff.1 hl
  obtain ⟨hS₆, hS⟩ := max_le_iff.1 hS
  obtain ⟨hS₁, hS₃⟩ := max_le_iff.1 hS
  obtain ⟨r₆, hr₆, h7⟩ := h6 l S hl₀ hS₆
  refine ⟨min r₆ (min (r₁ / 2) (r₃ / 2)), lt_min hr₆ (lt_min (half_pos hr₁) (half_pos hr₃)), ?_⟩
  intro r ε d σ P B foot R hr hN hσ
  obtain ⟨hr₆, hr⟩ := le_min_iff.1 hr
  obtain ⟨hr₁, hr₃⟩ := le_min_iff.1 hr
  have hrT (i : ι) : 2 * r ≤ (T i).radius := by linarith [hN.lt_radius i, hN.pos]
  -- invertible operators give solvable equations
  have key {θ : ℝ → ℝ} (hθ : Continuous θ) (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
      {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ} (hbM : b.m ≤ M)
      (hbn : b.n = b.m + 1) (hbK : b.IsBounded e (simpleRegion T k m m' S (2 * r) (2 / 3)) K)
      (hX : ∀ i j, |X i j| ≤ K)
      (h8 : (b.lift (graphsOperator h) (functionVector G) (functionForm G) X).IsInvertible)
      (h9 : ∀ x, κ₁ * ‖x‖ ≤ ‖b.lift (graphsOperator h) (functionVector G) (functionForm G) X x‖) :
      VortexEnd.IsCurveSystem he u v T k m m' S l r d σ P B foot M K δ θ b X := by
    refine ⟨hbM, hbn, hbK, hX, (h7 hr₆ hN hσ (htest hbK).1 (htest hbK).2 hθ h hκ₁ h8 h9).mono hu hu0
      hv hv1 hN hl (le_trans ?_ hK0)⟩
    have h10 : (b.m : ℝ) ≤ M := Nat.cast_le.2 hbM
    rw [abs_div, abs_mul, abs_of_pos hκ₁, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + b.m)]
    gcongr
  have hm (s s' : ℝ) : (before s s').n = (before s s').m + 1 := by
    change 1 + F₀.n + F₀'.n = 0 + F₀.m + F₀'.m + 1
    omega
  have h0 {p q : ℕ} (i : Fin p) (j : Fin q) : |(0 : Matrix (Fin p) (Fin q) ℝ) i j| ≤ K := by
    simpa using hK
  have h5 {s s' : ℝ} := h1 (s := s) (s' := s') (a := 2 / 3) hS₁ (by linarith : 2 * r ≤ r₁) hrT
    (by norm_num)
  have hκκ₁ {W : Type _} [NormedAddCommGroup W] {x : W} {c : ℝ} (h : κ * ‖x‖ ≤ c) : κ₁ * ‖x‖ ≤ c :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)).trans h
  exact
    { nonneg := hs
      before {s s'} hs hss' := by
        have hs' : s₀ ≤ s' := by linarith
        obtain ⟨h8, h9⟩ := (hinv s s' hs hs').2 hss' (hb _ _)
        exact key (continuous_switch _ _).1 (hb _ _) ((le_max_left _ _).trans (le_max_right _ _))
          (hm s s') ((h5 hs hs' _ (.inl rfl)).mono subset_rfl (le_max_left _ _)) h0 h8
          fun x => hκκ₁ (h9 x)
      after {s s'} hs hs' := by
        obtain ⟨h8, h9⟩ := (hinv s s' hs hs').1 (hb _ _)
        refine key (continuous_switch _ _).1 (hb _ _) ((le_max_right _ _).trans (le_max_right _ _))
          ?_ ((h5 hs hs' _ (.inr rfl)).mono subset_rfl (le_max_left _ _)) h0 h8 fun x => hκκ₁ (h9 x)
        have h12 {θ : ℝ → ℝ} (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
            (b : FunctionBorder Y) : corner (b.lift (graphsOperator h) (functionVector G)
              (functionForm G) 0) = graphsOperator h := corner_borderedBy _ _ _ _
        have h13 := graphsOperator_sub_mem_approximable G hv (hb (-s') s) (hb (-2 * s₀) (-s₀))
          ((continuous_switch _ _).2.1.sub (continuous_switch _ _).2.1)
        rw [← h12 (hb (-s') s) (after s s'), ← h12 (hb (-2 * s₀) (-s₀)) (before s₀ (2 * s₀))] at h13
        have h14 := add_eq_add (hinv2.2 (by linarith) (hb _ _)).1 h8 h13
        have h15 := hm s₀ (2 * s₀)
        change (after s s').n = (after s s').m + 1
        omega
      sign_eq hD hDa hlin hsolv := by
        refine (h3 _ _ _ _ _ hD hDa hlin fun t ht b X h hbN hbn hbK hX => ?_).trans (hsign _ _)
        intro S' h8 h9
        have h10 := hm s₀ (2 * s₀)
        exact hsolv t ht b X (key ((continuous_const.mul (continuous_switch _ _).1).add
          (continuous_const.mul (continuous_switch _ _).1)) h (hbN.trans (le_max_left _ _))
          (by omega) (hbK.mono (h4 S (2 * r) (2 / 3) hS₃ (by linarith))
            ((le_max_left _ _).trans (le_max_right _ _)))
          (fun i j => (hX i j).trans ((le_max_left _ _).trans (le_max_right _ _))) h8
          fun x => (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)).trans (h9 x)) }

end SeibergWitten.VortexSurface
