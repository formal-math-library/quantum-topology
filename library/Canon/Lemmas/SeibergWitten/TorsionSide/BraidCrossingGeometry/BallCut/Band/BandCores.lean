/-
The band of a sum at two balls from coordinates near its ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.BandPolar
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.ChartTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.TubeMap
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumGluing

/-!
# The band of a sum at two balls from coordinates of its ends

Let the band of a sum at two balls be the circle times the plane less `0` and `1`, each of the
three punctured neighbourhoods being either the far part of the solid torus of one of the two
points, or a punctured neighbourhood of a circle in the new link, in both cases radially.  Tubes
of the new link taken along these circles then present the band in polar coordinates at all its
ends, so for any radially thinner tube it is matched with the pair of pants times the circle.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_bandTube_of_cores`: the tube and the
  matching.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {L' : Link (𝓡 3) Y m} {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The plane shrunk to a small disc. -/
private theorem isLocalDiffeomorph_smul_discShrink {ε : ℝ} (hε : ε ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w => ε • Clasper.discShrink w := fun w => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall (Clasper.contDiff_discShrink.const_smul ε).contMDiff) ?_
  have hi : Function.Injective ⇑(ε • fderiv ℝ Clasper.discShrink w) := fun a b h =>
    Clasper.injective_fderiv_discShrink w (smul_right_injective ℂ hε h)
  have hd : fderiv ℝ (fun w => ε • Clasper.discShrink w) w = ε • fderiv ℝ Clasper.discShrink w :=
    ((Clasper.contDiff_discShrink.differentiable (by simp) w).hasFDerivAt.const_smul ε).fderiv
  rw [mfderiv_eq_fderiv]
  show Function.Bijective ⇑(fderiv ℝ (fun w => ε • Clasper.discShrink w) w)
  rw [hd]
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (ε • fderiv ℝ Clasper.discShrink w).toLinearMap)).1 hi⟩

/-- A positive multiple has the same direction. -/
private theorem direction_pos_smul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    Pants.direction (c • z) = Pants.direction z := by
  conv_lhs => rw [← Pants.norm_smul_direction z, smul_smul]
  exact Pants.direction_smul (mul_pos hc (norm_pos_iff.2 hz)) _

/-- The direction of the conjugate. -/
private theorem direction_conj {z : ℂ} (hz : z ≠ 0) :
    Pants.direction ((starRingEnd ℂ) z) = (Pants.direction z)⁻¹ := by
  have h : (starRingEnd ℂ) z = ‖z‖ • (((Pants.direction z)⁻¹ : Circle) : ℂ) := by
    conv_lhs => rw [← Pants.norm_smul_direction z]
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Circle.coe_inv_eq_conj]
  rw [h, Pants.direction_smul (norm_pos_iff.2 hz)]

/-- A point in the bound of an end is neither `0` nor `1`. -/
private theorem centre_add_ne {e : Fin 3} {r : ℝ} (hr : 0 < r)
    (hb : (e = 0 → r < 1 / 4) ∧ (e = 1 → r < 1 / 2) ∧ (e = 2 → 2 < r)) (u : Circle) :
    (![1, 0, 0] e : ℂ) + r • (u : ℂ) ≠ 0 ∧ (![1, 0, 0] e : ℂ) + r • (u : ℂ) ≠ 1 := by
  have hn : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  fin_cases e
  · show (1 : ℂ) + r • (u : ℂ) ≠ 0 ∧ (1 : ℂ) + r • (u : ℂ) ≠ 1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show r • (u : ℂ) = -1 by linear_combination h, norm_neg, norm_one] at hn
      linarith [hb.1 rfl]
    · rw [show r • (u : ℂ) = 0 by linear_combination h, norm_zero] at hn
      linarith
  · show (0 : ℂ) + r • (u : ℂ) ≠ 0 ∧ (0 : ℂ) + r • (u : ℂ) ≠ 1
    rw [zero_add]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero] at hn
      linarith
    · rw [h, norm_one] at hn
      linarith [hb.2.1 rfl]
  · show (0 : ℂ) + r • (u : ℂ) ≠ 0 ∧ (0 : ℂ) + r • (u : ℂ) ≠ 1
    rw [zero_add]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero] at hn
      linarith
    · rw [h, norm_one] at hn
      linarith [hb.2.2 rfl]

omit [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A neighbourhood of the core contains a thinner solid torus. -/
private theorem exists_radius_core {V : Circle × ℂ → Y} {η : ℝ} (hη : 0 < η)
    (hV : ∀ p, ‖p.2‖ < η → ContinuousAt V p) {U : Set Y} (hU : IsOpen U)
    (hcore : ∀ a, V (a, 0) ∈ U) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∀ p, ‖p.2‖ < ε → V p ∈ U := by
  have hO : IsOpen ({p : Circle × ℂ | ‖p.2‖ < η} ∩ V ⁻¹' U) :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hV p hp).continuousWithinAt)
      (isOpen_lt continuous_snd.norm continuous_const) hU
  obtain ⟨U', W, -, hW, hU', hW0, hUW⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) isCompact_singleton hO
    (show univ ×ˢ ({0} : Set ℂ) ⊆ _ by
      rintro ⟨a, w⟩ ⟨-, rfl⟩
      exact ⟨by simpa using hη, hcore a⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
  exact ⟨min δ η, lt_min hδ hη, min_le_right _ _, fun p hp =>
    (@hUW (p.1, p.2) ⟨hU' (mem_univ _),
      hball (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩).2⟩

namespace BallSum

variable (S : BallSum T o L' oY)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- A solid torus of a component which misses the two points misses theirs. -/
private theorem notMem_tori {i : Fin n} (hi : ∀ k, S.comp k ≠ i) {x : M} (hx : x ∈ range (T i)) :
    x ∉ ⋃ k, range (T (S.comp k)) := fun h => by
  obtain ⟨k, q, hq⟩ := mem_iUnion.1 h
  obtain ⟨p, rfl⟩ := hx
  exact hi k (T.injective hq).1

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] in
/-- A circle of the new link over the solid tori of the two points is a component off the kept
ones, and conversely. -/
private theorem exists_coreComponent (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) {C : Fin 3 → Set Y} {free : Fin 3 → Prop}
    (hclosed : ∀ e, free e → IsClosed (C e))
    (hC : ∀ e, free e → C e ⊆ L'.carrier ∩
      S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls))
    (hcover : S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
      ⋃ (e) (_ : free e), C e)
    (hdisj : ∀ e e', free e → free e' → e ≠ e' → Disjoint (C e) (C e')) :
    (∀ j ∉ range kept, ∃ e, free e ∧ range (L' j) ⊆ C e) ∧
      ∀ e, free e → (C e).Nonempty → ∃ j ∉ range kept, range (L' j) ⊆ C e := by
  classical
  have hmem : ∀ j ∉ range kept, range (L' j) ⊆ ⋃ (e) (_ : free e), C e := by
    rintro j hj _ ⟨t, rfl⟩
    obtain ⟨x, hx, e⟩ := S.surjOn (mem_univ (L' j t))
    have hxB : x ∉ S.openBalls := fun h => by
      obtain ⟨k, X, hX, rfl⟩ := mem_iUnion.1 h
      fin_cases k
      · exact hx (Or.inl ⟨X, (show sizeSq X < 1 from hX).le, rfl⟩)
      · exact hx (Or.inr ⟨X, hX, rfl⟩)
    have hxc := (S.mem_carrier_iff x (S.notMem_halfBalls hxB)).1
      (e ▸ mem_iUnion.2 ⟨j, t, rfl⟩)
    rw [← e]
    refine hcover ⟨x, ⟨⟨?_, hxc⟩, hxB⟩, rfl⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxc
    by_contra h
    have hi : ∀ k, S.comp k ≠ i := fun k hk =>
      h (mem_iUnion.2 ⟨k, (u, 0), by rw [hk, T.core]⟩)
    rw [hkept ⟨i, hi⟩] at e
    exact hj ⟨⟨i, hi⟩, (L'.injective e).1⟩
  have hone : ∀ j ∉ range kept, ∃ e, free e ∧ range (L' j) ⊆ C e := fun j hj => by
    obtain ⟨e, he, h0⟩ := mem_iUnion₂.1 (hmem j hj ⟨0, rfl⟩)
    refine ⟨e, he, fun y hy => ?_⟩
    by_contra hne
    have hrest : IsClosed (⋃ e' : {e' // free e' ∧ e' ≠ e}, C e'.1) :=
      isClosed_iUnion_of_finite fun e' => hclosed _ e'.2.1
    have hsplit : ∀ z ∈ range (L' j),
        z ∈ C e ∨ z ∈ ⋃ e' : {e' // free e' ∧ e' ≠ e}, C e'.1 := fun z hz => by
      obtain ⟨e', he', h'⟩ := mem_iUnion₂.1 (hmem j hj hz)
      by_cases h : e' = e
      · exact Or.inl (h ▸ h')
      · exact Or.inr (mem_iUnion.2 ⟨⟨e', he', h⟩, h'⟩)
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (L'.contMDiff j).continuous) _ _ (hclosed e he) hrest hsplit
      ⟨_, ⟨0, rfl⟩, h0⟩ ⟨y, hy, (hsplit y hy).resolve_left hne⟩
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz'
    exact disjoint_left.1 (hdisj _ _ e'.2.1 he e'.2.2) he' hz
  refine ⟨hone, fun e he ⟨y, hy⟩ => ?_⟩
  obtain ⟨hyc, x, hx, hxy⟩ := hC e he hy
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hyc
  have hj : j ∉ range kept := by
    rintro ⟨i, rfl⟩
    exact S.apply_ne_of_notMem_tori hx.1 hx.2
      (S.notMem_tori i.2 ⟨(t, 0), T.core _ t⟩) ((hkept i t).trans (ht.trans hxy.symm))
  obtain ⟨e', he', hsub⟩ := hone j hj
  refine ⟨j, hj, ?_⟩
  obtain rfl : e' = e := by
    by_contra h
    exact disjoint_left.1 (hdisj _ _ he' he h) (hsub ⟨t, ht⟩) hy
  exact hsub

/-- **The tube of a band from coordinates of its ends.** -/
theorem exists_bandTube_of_cores
    (Tn : Tube L') (hTn : Tn.PreservesOrientation oY)
    (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) {Φ : Circle × ℂ → Y}
    (hΦ : ∀ p, p.2 ≠ 0 → p.2 ≠ 1 → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ p)
    (hinj : InjOn Φ {p | p.2 ≠ 0 ∧ p.2 ≠ 1})
    (himg : Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = S.toFun '' S.band)
    (src : Fin 3 → Option (Fin n)) (hsrc : ∀ e e', src e = src e' → (src e).isSome → e = e')
    (hsome : ∀ i, some i ∈ range src ↔ i ∈ range S.comp) (hnone : ∃ e, src e = none)
    (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (ρ : Fin 3 → ℝ → ℝ)
    (hseam : ∀ e i, src e = some i → ∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
      S.toFun (tubeMap T i 0 (a, w)) =
        Φ (Pants.direction w, (![1, 0, 0] e : ℂ) + ρ e ‖w‖ • (γ e a : ℂ)) ∧ 0 < ρ e ‖w‖ ∧
        ((e = 0 → ρ e ‖w‖ < 1 / 4) ∧ (e = 1 → ρ e ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < ρ e ‖w‖)))
    (V : Fin 3 → Circle × ℂ → Y) {η : ℝ} (hη : 0 < η)
    (hcore : ∀ e, src e = none →
      (∀ p, ‖p.2‖ < η → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V e) p) ∧
      InjOn (V e) {p | ‖p.2‖ < η} ∧
      (∀ a, V e (a, 0) ∈ L'.carrier ∧
        V e (a, 0) ∈ S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls)) ∧
      ∀ (a : Circle) (w : ℂ), w ≠ 0 → ‖w‖ < η →
        V e (a, w) = Φ (Pants.direction w, (![1, 0, 0] e : ℂ) + ρ e ‖w‖ • (γ e a : ℂ)) ∧
        0 < ρ e ‖w‖ ∧
        ((e = 0 → ρ e ‖w‖ < 1 / 4) ∧ (e = 1 → ρ e ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < ρ e ‖w‖)))
    (hcover : S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
      ⋃ (e) (_ : src e = none), range fun a => V e (a, 0))
    (hdisj : ∀ e e', src e = none → src e' = none → e ≠ e' →
      Disjoint (range fun a => V e (a, 0)) (range fun a => V e' (a, 0))) :
    ∃ T₁ : Tube L', T₁.PreservesOrientation oY ∧ (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      (∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) ∧
      ∀ (T' : Tube L'), T'.PreservesOrientation oY →
        (∀ j, ∃ σ : ℝ → ℝ, ∀ t w, 0 < σ ‖w‖ ∧ T' j (t, w) = T₁ j (t, σ ‖w‖ • w)) →
        ∀ (T₀ : Tube L₀) (B : TorusManifold)
          (G : TorusGluing (linkPiece T₀ o) B (linkPiece T' oY)),
        range G.slot₁ = range S.comp → (∀ k, G.seamMap k = Diffeomorph.refl _ _ _) →
        (∃ f : C(ℝ, ℝ), ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, f s < 0) ∧ ∀ k p,
          ((G.incl₁ (punctEnd T₀ (S.comp k) p)).1 : Y) =
            S.toFun (punctMap T (S.comp k) (p.1, f p.2))) →
        (∀ y : L'.complement, y ∈ range G.incl₂ ↔ (y : Y) ∈ S.toFun '' S.band) →
        ∀ c : (linkPiece T' oY).H →+ ℤ, (∀ j, c (linkMeridian T' oY j) = 1) →
          ∃ F : EndMatching B Pants.piece, (∃ R, F.IsLinear R) ∧
            IsUnit ((c.comp G.inclH₂)
              (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) := by
  classical
  obtain ⟨Tc, -, hTcn, hTck, hTcf⟩ := S.exists_thinTube Tn hTn kept hkept
  let core : Fin 3 → Set Y := fun e => range fun a => V e (a, 0)
  have hVc : ∀ e, src e = none → ∀ p, ‖p.2‖ < η → ContinuousAt (V e) p := fun e he p hp =>
    ((hcore e he).1 p hp).contMDiffAt.continuousAt
  have hclosed : ∀ e, src e = none → IsClosed (core e) := fun e he =>
    (isCompact_range (continuous_iff_continuousAt.2 fun a =>
      ContinuousAt.comp (f := fun a : Circle => (a, (0 : ℂ))) (hVc e he (a, 0) (by simpa using hη))
        (continuous_id.prodMk continuous_const).continuousAt)).isClosed
  obtain ⟨hfree, honto⟩ := S.exists_coreComponent kept hkept (C := core)
    (free := fun e => src e = none) hclosed
    (fun e he => range_subset_iff.2 fun a => (hcore e he).2.2.1 a) hcover hdisj
  -- the charts
  have hchart : ∀ j, ∃ P : Circle × ℂ → Y,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P ∧ Function.Injective P ∧
      range P ⊆ range (Tc j) ∧ (range (L' j) ⊆ range fun a => P (a, 0)) ∧
      (j ∉ range kept → ∃ e, src e = none ∧ range (L' j) = core e ∧ ∃ R : ℝ → ℝ,
        ∀ (a : Circle) (w : ℂ), w ≠ 0 →
          P (a, w) = Φ (Pants.direction w, (![1, 0, 0] e : ℂ) + R ‖w‖ • (γ e a : ℂ)) ∧
          0 < R ‖w‖ ∧
          ((e = 0 → R ‖w‖ < 1 / 4) ∧ (e = 1 → R ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < R ‖w‖))) := by
    intro j
    by_cases hj : j ∈ range kept
    · refine ⟨tubeMap Tc j 0, isLocalDiffeomorph_tubeMap Tc j 0,
        fun p q h => ((tubeMap_eq_iff Tc).1 h).2, (range_tubeMap Tc j 0).le, ?_,
        fun h => absurd hj h⟩
      rintro _ ⟨t, rfl⟩
      exact ⟨Circle.exp t, show tubeMap Tc j 0 (Circle.exp t, 0) = L' j t by
        rw [tubeMap_exp, zero_add, Tc.core]⟩
    obtain ⟨e, he, hsub⟩ := hfree j hj
    have hVi := (hcore e he).2.1
    obtain ⟨ε₀, hε₀, hε₀η, -⟩ := exists_radius_core hη (hVc e he) isOpen_univ fun _ => trivial
    -- the whole circle is the component
    have hD : ∀ {ε : ℝ}, 0 < ε → ε ≤ η →
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
          (fun p : Circle × ℂ => V e (p.1, ε • Clasper.discShrink p.2)) ∧
        Function.Injective (fun p : Circle × ℂ => V e (p.1, ε • Clasper.discShrink p.2)) ∧
        ∀ w, ‖ε • Clasper.discShrink w‖ < ε := by
      intro ε hε hεη
      have hnorm : ∀ w, ‖ε • Clasper.discShrink w‖ < ε := fun w => by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε (Clasper.norm_discShrink_lt_one w)
      refine ⟨fun p => IsLocalDiffeomorphAt.comp (𝓡 3) Y
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
          (isLocalDiffeomorph_smul_discShrink hε.ne') p)
        ((hcore e he).1 _ ((hnorm p.2).trans_le hεη)), fun p q h => ?_, hnorm⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (hVi ((hnorm p.2).trans_le hεη) ((hnorm q.2).trans_le hεη) h)
      exact Prod.ext h1 (Clasper.discShrink_injective (smul_right_injective ℂ hε.ne' h2))
    have hwhole : range (L' j) = core e := by
      obtain ⟨hl, hi, -⟩ := hD hε₀ hε₀η
      obtain ⟨β, hβ⟩ := exists_circleDiffeo hl hi (i := j) (hsub.trans (range_subset_iff.2
        fun a => ⟨a, show V e (a, ε₀ • Clasper.discShrink 0) = V e (a, 0) by
          rw [Clasper.discShrink_zero, smul_zero]⟩))
      refine hsub.antisymm (range_subset_iff.2 fun a => ?_)
      obtain ⟨t, ht⟩ := Circle.exp_surjective (β.symm a)
      refine ⟨t, (hβ t).trans ?_⟩
      show V e (β (Circle.exp t), ε₀ • Clasper.discShrink 0) = _
      rw [ht, β.apply_symm_apply, Clasper.discShrink_zero, smul_zero]
    have hU : ∀ a, V e (a, 0) ∈ range (Tc j) := fun a => by
      obtain ⟨t, ht⟩ : V e (a, 0) ∈ range (L' j) := hwhole ▸ mem_range_self a
      exact ⟨(t, 0), (Tc.core j t).trans ht⟩
    obtain ⟨ε, hε, hεη, hεU⟩ :=
      exists_radius_core hη (hVc e he) (Tc.isOpenMap j).isOpen_range hU
    obtain ⟨hl, hi, hnorm⟩ := hD hε hεη
    refine ⟨_, hl, hi, range_subset_iff.2 fun p => hεU _ (hnorm p.2), ?_,
      fun _ => ⟨e, he, hwhole, fun r => ρ e (ε * ((√(1 + r ^ 2))⁻¹ * r)), fun a w hw => ?_⟩⟩
    · rintro _ h
      obtain ⟨a, rfl⟩ := hsub h
      exact ⟨a, show V e (a, ε • Clasper.discShrink 0) = V e (a, 0) by
        rw [Clasper.discShrink_zero, smul_zero]⟩
    have hk : 0 < ε * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    have hsm : ε • Clasper.discShrink w = (ε * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
      rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
    have hn : ‖ε • Clasper.discShrink w‖ = ε * ((√(1 + ‖w‖ ^ 2))⁻¹ * ‖w‖) := by
      rw [hsm, norm_smul, Real.norm_of_nonneg hk.le, mul_assoc]
    have h := (hcore e he).2.2.2 a (ε • Clasper.discShrink w)
      (by rw [hsm]; exact smul_ne_zero hk.ne' hw) ((hnorm w).trans_le hεη)
    rwa [hn, show Pants.direction (ε • Clasper.discShrink w) = Pants.direction w by
      rw [hsm, direction_pos_smul hk hw]] at h
  choose P hPd hPi hPr hPc hPf using hchart
  obtain ⟨T₁, hT₁, hT₁P, hT₁f⟩ := exists_chartTube oY P hPd (fun i j p q h => by
    obtain ⟨⟨s, v⟩, hv⟩ := hPr i ⟨p, rfl⟩
    obtain ⟨⟨t, v'⟩, hv'⟩ := hPr j ⟨q, rfl⟩
    obtain rfl := (Tc.injective (hv.trans (h.trans hv'.symm))).1
    exact ⟨rfl, hPi i h⟩) hPc
  have hT₁c : ∀ i, range (T₁ i) ⊆ range (Tc i) := fun i => (hT₁P i).trans (hPr i)
  refine ⟨T₁, hT₁, fun i => (hT₁c i).trans (hTcn i), fun i => (hT₁c _).trans (hTck i),
    fun j hj => (hT₁c j).trans (hTcf j hj), fun T' _ hrad T₀ B G hslot hseam' hf hband c hc => ?_⟩
  -- the free ends of the thinner tube in polar coordinates
  have hpolarEnd : ∀ j ∉ range kept, ∃ e, src e = none ∧ range (L' j) = core e ∧
      ∃ (δ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (fl : Bool) (R : ℝ → ℝ),
        ∀ (a : Circle) (w : ℂ), w ≠ 0 →
          tubeMap T' j 0 (a, w) =
            Φ (if fl then (Pants.direction w)⁻¹ else Pants.direction w,
              (![1, 0, 0] e : ℂ) + R ‖w‖ • (δ a : ℂ)) ∧ 0 < R ‖w‖ ∧
          ((e = 0 → R ‖w‖ < 1 / 4) ∧ (e = 1 → R ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < R ‖w‖)) := by
    intro j hj
    obtain ⟨e, he, hwhole, R, hR⟩ := hPf j hj
    obtain ⟨β, fl, hβ⟩ := hT₁f j
    obtain ⟨σ, hσ⟩ := hrad j
    refine ⟨e, he, hwhole, β.trans (γ e), fl, fun r => R (σ r * r), fun a w hw => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    obtain ⟨hσ0, hT'⟩ := hσ t w
    have hsw := smul_ne_zero hσ0.ne' hw
    have hn : ‖σ ‖w‖ • w‖ = σ ‖w‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hσ0.le]
    rw [tubeMap_exp, zero_add, hT', hβ]
    cases fl
    · have h := hR (β (Circle.exp t)) _ hsw
      rw [hn, direction_pos_smul hσ0 hw] at h
      exact h
    · have h := hR (β (Circle.exp t)) ((starRingEnd ℂ) (σ ‖w‖ • w))
        ((map_ne_zero (starRingEnd ℂ)).2 hsw)
      rw [Complex.norm_conj, hn, direction_conj hsw, direction_pos_smul hσ0 hw] at h
      exact h
  choose endOf hendOf hendC δ fl R hR using hpolarEnd
  have huniq : ∀ j j', range (L' j) = range (L' j') → j = j' := fun j j' h => by
    obtain ⟨t, ht⟩ := h ▸ mem_range_self (f := L' j) 0
    exact (L'.injective ht).1.symm
  have hend : ∀ e, ∃ (x : Fin n ⊕ Fin m) (γ' : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (fl' : Bool)
      (ρ' : ℝ → ℝ),
      (∀ i, x = Sum.inl i → src e = some i ∧ γ' = γ e ∧ fl' = false ∧ ρ' = ρ e) ∧
      (∀ i, src e = some i → x = Sum.inl i) ∧
      ∀ j, x = Sum.inr j → src e = none ∧ ∃ hj : j ∉ range kept,
        endOf j hj = e ∧ γ' = δ j hj ∧ fl' = fl j hj ∧ ρ' = R j hj := fun e => by
    cases he : src e with
    | some i =>
      refine ⟨Sum.inl i, γ e, false, ρ e, fun i' h => ⟨?_, rfl, rfl, rfl⟩, fun i' h => ?_,
        fun j h => absurd h Sum.inl_ne_inr⟩
      · rw [Sum.inl_injective h]
      · rw [Option.some_injective _ h]
    | none =>
      obtain ⟨j, hj, hsub⟩ := honto e he ⟨_, mem_range_self (1 : Circle)⟩
      refine ⟨Sum.inr j, δ j hj, fl j hj, R j hj, fun i h => absurd h Sum.inr_ne_inl,
        fun i h => absurd h (by simp), fun j' h => ?_⟩
      obtain rfl := Sum.inr_injective h
      refine ⟨rfl, hj, ?_, rfl, rfl, rfl⟩
      by_contra hne
      exact disjoint_left.1 (hdisj _ _ (hendOf j hj) he hne)
        ((hendC j hj).le (mem_range_self 0)) (hsub (mem_range_self 0))
  choose x γ' fl' ρ' hl hl' hr using hend
  have hband' : ∀ j, (∃ e, x e = Sum.inr j) ↔ tubeMap T' j 0 (1, 1) ∈ S.toFun '' S.band := by
    intro j
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨-, hj, -⟩ := hr e j he
      obtain ⟨h1, h2, h3⟩ := hR j hj 1 1 one_ne_zero
      rw [h1, ← himg]
      exact ⟨_, centre_add_ne h2 h3 _, rfl⟩
    · intro h
      by_cases hj : j ∈ range kept
      · obtain ⟨i, rfl⟩ := hj
        obtain ⟨σ, hσ⟩ := hrad (kept i)
        obtain ⟨a, ⟨-, ha⟩, hae⟩ := ((hT₁c _).trans (hTck i))
          (show tubeMap T' (kept i) 0 (1, 1) ∈ range (T₁ (kept i)) from
            ⟨_, (hσ _ _).2.symm⟩)
        obtain ⟨y, ⟨hy, hyB⟩, hye⟩ := h
        exact absurd (hae.trans hye.symm) (S.apply_ne_of_notMem_tori
          (iUnion_mono (fun _ => image_subset_range _ _) hy) hyB (S.notMem_tori i.2 ha))
      · refine ⟨endOf j hj, ?_⟩
        obtain ⟨j', hj'⟩ : ∃ j', x (endOf j hj) = Sum.inr j' := by
          cases hx : x (endOf j hj) with
          | inl i => exact absurd ((hl _ i hx).1.symm.trans (hendOf j hj)) (by simp)
          | inr j' => exact ⟨j', rfl⟩
        obtain ⟨-, hj'', he, -⟩ := hr _ _ hj'
        rw [hj', huniq j j' ((hendC j hj).trans (by rw [← he, hendC j' hj'']))]
  obtain ⟨F, hF, hFc⟩ := S.exists_endMatching_of_polar T' G hslot hseam'
    (hf.imp fun _ h => h.2.2) hband hΦ hinj himg x (fun e e' h => by
      cases hx : x e with
      | inl i =>
        exact hsrc e e' ((hl e i hx).1.trans (hl e' i (h.symm.trans hx)).1.symm)
          (by rw [(hl e i hx).1]; rfl)
      | inr j =>
        obtain ⟨-, hj, he, -⟩ := hr e j hx
        obtain ⟨-, hj', he', -⟩ := hr e' j (h.symm.trans hx)
        exact he.symm.trans he')
    (fun i => ⟨fun ⟨e, he⟩ => (hsome i).1 ⟨e, (hl e i he).1⟩, fun h =>
      ((hsome i).2 h).imp fun e he => hl' e i he⟩)
    hband' γ' fl' ρ' (fun e i he a w hw => by
      obtain ⟨hs, h1, h2, h3⟩ := hl e i he
      rw [h1, h2, h3]
      exact hseam e i hs a w hw)
    (fun e j he a w hw _ => by
      obtain ⟨-, hj, rfl, h1, h2, h3⟩ := hr e j he
      rw [h1, h2, h3]
      exact hR j hj a w hw)
    (hnone.imp fun e he => by
      cases hx : x e with
      | inl i => exact absurd ((hl e i hx).1.symm.trans he) (by simp)
      | inr j => exact ⟨j, rfl⟩)
  exact ⟨F, hF, hFc c hc⟩

end BallSum

end SeibergWitten.TorsionSide.BallCut

end
