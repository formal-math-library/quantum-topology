/-
Circle-valued angle maps of a component of a link that vanish near the other components.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Knot.SolidAngleSmooth
import Canon.Lemmas.Knot.TubeAngleLift
import Canon.Lemmas.Knot.TubeAngleMap
import Canon.Lemmas.Knot.TubeAngleSmooth

/-!
# Angle maps that avoid the other components

Let `T` be a tube of a link in `ℝ³` whose components are pairwise unlinked and let `i` be a
component whose parallel in `T` does not link it.  The solid angle of the component is changed
near all components to a map to the circle `ℝ / 4π`, smooth off the component, that is twice the
angle of the tube near the component, zero near every other component, and close to zero far
away.  A regular level away from zero is then a spanning surface that misses the other tubes.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_lift_solidAngleAt_tube`: the solid angle of a curve
  has a smooth real lift on a tube whose core it does not link.
* `TopologicalFour.SolvableAlgebraic.exists_map_eq_zero_of_lift`: a circle-valued map with a real
  lift on a solid torus is changed to vanish near its core.
* `TopologicalFour.SolvableAlgebraic.exists_angleMap_avoiding`: the angle map.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter AddCircle Knot

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The solid angle of a closed curve has a smooth real lift on a solid torus that misses the
curve and whose core does not link it. -/
theorem exists_lift_solidAngleAt_tube (T : Tube L) (j : Fin n)
    {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C (2 * Real.pi)) (hne : ∀ p, T j p ∉ range C)
    (hlk : linkingIntegral C (L j) = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ u (range (T j)) ∧
      ∀ p, (u (T j p) : AddCircle (4 * Real.pi)) = solidAngleAt C (T j p) := by
  have hC1 : ContDiff ℝ 1 C := hC.of_le (by simp)
  have hΩ : ContinuousOn (solidAngleAt C) (range C)ᶜ := continuousOn_solidAngleAt hC1 hp
  let g : C(ℝ × ℂ, AddCircle (4 * Real.pi)) :=
    ⟨fun p => solidAngleAt C (T j p), hΩ.comp_continuous (T.continuous j) hne⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g (0, 0) e₀ he₀
  have hGΩ : ∀ p, (G p : AddCircle (4 * Real.pi)) = solidAngleAt C (T j p) := fun p =>
    congrFun hG p
  -- the lift has period `2π`, as the core does not link the curve
  have hper : ∀ (t : ℝ) (w : ℂ), G (t + 2 * Real.pi, w) = G (t, w) := by
    intro t w
    have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1 + 2 * Real.pi, p.2)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGΩ, hGΩ, T.periodic j, sub_self])
      (mem_univ (t, w)) (mem_univ (0, 0))
    have hγ : ContDiff ℝ 1 (L j) := (contMDiff_iff_contDiff.1 (L.contMDiff j)).of_le (by simp)
    have h2 := sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hC1 hp (γ := L j) hγ
      (fun u t h => hne (t, 0) ⟨u, by rw [h, T.core j t]⟩)
      (φ := fun v => G (v, 0)) (by fun_prop)
      (fun v => by rw [hGΩ, T.core j v])
    simp only [zero_add] at h1 h2
    linarith
  have hfac : ∀ p q, T j p = T j q → G p = G q := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain ⟨-, rfl, k, hk⟩ := T.injective h
    have hP : Function.Periodic (fun s => G (s, w)) (2 * Real.pi) := fun s => hper s w
    rw [show t = t' + k * (2 * Real.pi) by linarith]
    exact hP.int_mul k t'
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := Function.extend (T j) G 0
  have huT : ∀ p, u (T j p) = G p := fun p =>
    Function.FactorsThrough.extend_apply (fun p q h => hfac p q h) 0 p
  have huc : ∀ p, ContinuousAt u (T j p) := by
    intro p
    refine Tendsto.mono_left ?_ ((T.isOpenMap j).nhds_le p)
    rw [tendsto_map'_iff, huT]
    exact (G.continuous.tendsto _).congr fun q => (huT q).symm
  have hl : HasSmoothLiftsOn (solidAngleAt C) (range C)ᶜ := hasSmoothLiftsOn_solidAngleAt hC hp
  refine ⟨u, ?_, fun p => by rw [huT, hGΩ]⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨U, hU, hxU, f, hf, hfψ⟩ := hl _ (hne p)
  have hfc : ContinuousAt f (T j p) := hf.continuousOn.continuousAt (hU.mem_nhds hxU)
  have hev := AddCircle.eventually_sub_eq_of_coe_eq (p := 4 * Real.pi) hfc (huc p) (by
    filter_upwards [hU.mem_nhds hxU, (T.isOpen_range j).mem_nhds (mem_range_self p)] with y hy hy'
    obtain ⟨q, rfl⟩ := hy'
    rw [hfψ _ hy, huT, hGΩ])
  have hsm : ContDiffAt ℝ ∞ (fun y => f y - (f (T j p) - u (T j p))) (T j p) :=
    (hf.contDiffAt (hU.mem_nhds hxU)).sub contDiffAt_const
  refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev] with y hy
  linarith

/-- A circle-valued map with a smooth real lift on the solid torus `j` of a tube can be changed
inside the solid torus of radius `2` so as to vanish on the solid torus of radius `1`, without
losing smoothness anywhere. -/
theorem exists_map_eq_zero_of_lift (T : Tube L) (j : Fin n)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ ∞ u (range (T j)))
    (h : ∀ p, (u (T j p) : AddCircle (4 * Real.pi)) = ψ (T j p)) :
    ∃ ψ' : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi),
      (∀ s, HasSmoothLiftsOn ψ s → HasSmoothLiftsOn ψ' s) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ψ' (T j (t, w)) = 0) ∧
      ∀ x, x ∉ T j '' (univ ×ˢ closedBall (0 : ℂ) 2) → ψ' x = ψ x := by
  classical
  have hCc : IsClosed (T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2))) :=
    (T.isCompact_image_prod j (isCompact_closedBall _ _)).isClosed
  have hP : IsOpen (range (T j)) := T.isOpen_range j
  have hb : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((9 - 4 * s) / 5) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const 5)
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if x ∈ T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)) then
      Real.smoothTransition ((9 - 4 * ‖T.discCoordE j x‖ ^ 2) / 5) else 0 with hχ
  have hχin : ∀ x ∈ range (T j),
      χ x = Real.smoothTransition ((9 - 4 * ‖T.discCoordE j x‖ ^ 2) / 5) := by
    rintro _ ⟨⟨t, w⟩, rfl⟩
    by_cases hw : ‖w‖ ≤ 3 / 2
    · exact if_pos ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    · have hnot : T j (t, w) ∉ T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)) := by
        rintro ⟨⟨s, w'⟩, ⟨-, hw'⟩, he⟩
        rw [(T.injective he).2.1] at hw'
        exact hw (mem_closedBall_zero_iff.1 hw')
      rw [hχ]
      simp only [if_neg hnot]
      rw [T.discCoordE_apply, Real.smoothTransition.zero_of_nonpos]
      nlinarith [not_le.1 hw]
  refine ⟨fun x => ψ x - ((χ x * u x : ℝ) : AddCircle (4 * Real.pi)), fun s hs x hx => ?_,
    fun t w hw => ?_, fun x hx => ?_⟩
  · obtain ⟨U₀, hU₀, hxU₀, f₀, hf₀, hfψ⟩ := hs x hx
    by_cases hxC : x ∈ T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2))
    · refine ⟨U₀ ∩ range (T j), hU₀.inter hP, ⟨hxU₀, image_subset_range _ _ hxC⟩,
        fun y => f₀ y - Real.smoothTransition ((9 - 4 * ‖T.discCoordE j y‖ ^ 2) / 5) * u y,
        ?_, ?_⟩
      · have hN : ContDiffOn ℝ ∞ (fun y => ‖T.discCoordE j y‖ ^ 2) (U₀ ∩ range (T j)) :=
          (contDiff_norm_sq ℝ).comp_contDiffOn ((T.contDiffOn_discCoordE j).mono inter_subset_right)
        exact (hf₀.mono inter_subset_left).sub
          ((hb.comp_contDiffOn hN).mul (hu.mono inter_subset_right))
      · rintro y ⟨hyU, hyP⟩
        beta_reduce
        rw [hχin y hyP, AddCircle.coe_sub, hfψ y hyU]
    · refine ⟨U₀ ∩ (T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)))ᶜ, hU₀.inter hCc.isOpen_compl,
        ⟨hxU₀, hxC⟩, f₀, hf₀.mono inter_subset_left, ?_⟩
      rintro y ⟨hyU, hyC⟩
      beta_reduce
      rw [hχ]
      simp only [if_neg (show y ∉ _ from hyC)]
      rw [zero_mul, AddCircle.coe_zero, sub_zero, hfψ y hyU]
  · show ψ (T j (t, w)) - ((χ (T j (t, w)) * u (T j (t, w)) : ℝ) : AddCircle (4 * Real.pi)) = 0
    rw [hχin _ (mem_range_self _), T.discCoordE_apply,
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]), one_mul, h, sub_self]
  · have hxC : x ∉ T j '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)) := fun hxC =>
      hx (image_mono (prod_mono Subset.rfl (closedBall_subset_closedBall (by norm_num))) hxC)
    show ψ x - ((χ x * u x : ℝ) : AddCircle (4 * Real.pi)) = ψ x
    rw [hχ]
    simp only [if_neg hxC]
    rw [zero_mul, AddCircle.coe_zero, sub_zero]

/-- **The angle map of a component that avoids the other components.**  For the component `i` of a
link with a tube `T`, whose parallel does not link it and which is linked with no other
component, some map to the circle `ℝ / 4π` is smooth off the component, is twice the angle up to a
sign on its unit solid torus, is zero on the other unit solid tori, and is close to zero far
away. -/
theorem exists_angleMap_avoiding (T : Tube L) (i : Fin n)
    (hself : linkingIntegral (L i) (fun t => T i (t, 1)) = 0)
    (hpair : ∀ j, j ≠ i → linkingIntegral (L i) (L j) = 0) :
    ∃ (σ : ℤ) (ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)) (R : ℝ),
      (σ = 1 ∨ σ = -1) ∧ HasSmoothLiftsOn ψ (range (L i))ᶜ ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
        ψ (T i (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi))) ∧
      (∀ j, j ≠ i → ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ψ (T j (t, w)) = 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
        ∃ s : ℝ, |s| < 1 ∧ (s : AddCircle (4 * Real.pi)) = ψ x := by
  classical
  set K := L.component i
  set T₁ : Tube K := T.componentTube i
  have hKr : K.carrier = range (L i) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨a, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hC : ContDiff ℝ ∞ (L i) := contMDiff_iff_contDiff.1 (L.contMDiff i)
  have hmiss : ∀ j, j ≠ i → ∀ p, T j p ∉ range (L i) := by
    rintro j hj p ⟨t, h⟩
    rw [← T.core i t] at h
    exact hj (T.injective h).1.symm
  have h1 : HasSmoothLiftsOn (solidAngleAt (L i)) K.carrierᶜ := by
    rw [hKr]
    exact hasSmoothLiftsOn_solidAngleAt hC (L.periodic i)
  have hpunct : T₁ 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}) ⊆ K.carrierᶜ := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hKr]
    exact T₁.apply_mem_compl_range 0 t hw
  obtain ⟨σ, hσ, u, hu, hΩu⟩ := T₁.exists_continuousOn_solidAngleAt_eq_arg_add hself
  have hu' := T₁.contDiffOn_of_eq_arg_add (h1.mono hpunct) hu hΩu
  obtain ⟨ψ₁, hψ₁, hψ₁T, hψ₁far⟩ := T₁.exists_angleMap_of_eq_arg_add h1 hu' hΩu
  -- kill the map near the components of a finite set, one after the other
  have key : ∀ s : Finset (Fin n), i ∉ s →
      ∃ ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi),
        HasSmoothLiftsOn ψ (range (L i))ᶜ ∧
        (∀ j ∈ s, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ψ (T j (t, w)) = 0) ∧
        ∀ x, (∀ j ∈ s, x ∉ T j '' (univ ×ˢ closedBall (0 : ℂ) 2)) → ψ x = ψ₁ x := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨ψ₁, hKr ▸ hψ₁, by simp, fun x _ => rfl⟩
    | @insert j s hjs ih =>
      intro his
      rw [Finset.mem_insert, not_or] at his
      obtain ⟨ψ, hψ, hψ0, hψout⟩ := ih his.2
      have hji : j ≠ i := fun h => his.1 h.symm
      obtain ⟨v, hv, hvΩ⟩ := exists_lift_solidAngleAt_tube T j hC (L.periodic i) (hmiss j hji)
        (hpair j hji)
      have heq : ∀ p, (v (T j p) : AddCircle (4 * Real.pi)) = ψ (T j p) := by
        intro p
        rw [hvΩ, hψout, hψ₁far]
        · rintro ⟨⟨t, w⟩, -, h⟩
          exact hji (T.injective h).1.symm
        · rintro k hk ⟨⟨t, w⟩, -, h⟩
          exact hjs ((T.injective h).1 ▸ hk)
      obtain ⟨ψ', hψ'l, hψ'0, hψ'out⟩ := exists_map_eq_zero_of_lift T j hv heq
      refine ⟨ψ', hψ'l _ hψ, fun k hk t w hw => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hψ'0 t w hw
        · rw [hψ'out _ ?_, hψ0 k hk t w hw]
          rintro ⟨⟨t', w'⟩, -, h⟩
          exact hjs ((T.injective h).1 ▸ hk)
      · rw [hψ'out _ (hx j (Finset.mem_insert_self j s)),
          hψout x fun k hk => hx k (Finset.mem_insert_of_mem hk)]
  obtain ⟨ψ, hψ, hψ0, hψout⟩ := key (Finset.univ.erase i) (Finset.notMem_erase i _)
  obtain ⟨R₀, hR₀⟩ := exists_forall_solidAngleAt_eq_coe_of_le_norm
    (hC.of_le (by simp)) (L.periodic i) one_pos
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, (⋃ j, T j '' (univ ×ˢ closedBall (0 : ℂ) 2)) ⊆ closedBall 0 R₁ :=
    (isCompact_iUnion fun j =>
      T.isCompact_image_prod j (isCompact_closedBall _ _)).isBounded.subset_closedBall 0
  refine ⟨σ, ψ, max R₀ (R₁ + 1), hσ, hψ, fun t w hw hw1 => ?_,
    fun j hj => hψ0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), fun x hx => ?_⟩
  · rw [hψout _ ?_]
    · exact hψ₁T t w hw hw1
    · rintro j hj ⟨⟨t', w'⟩, -, h⟩
      exact (Finset.mem_erase.1 hj).1 (T.injective h).1
  · have hxo : ∀ j, x ∉ T j '' (univ ×ˢ closedBall (0 : ℂ) 2) := by
      intro j hj
      have := hR₁ (mem_iUnion.2 ⟨j, hj⟩)
      rw [mem_closedBall_zero_iff] at this
      linarith [le_trans (le_max_right R₀ (R₁ + 1)) hx]
    obtain ⟨s, hs, hsx⟩ := hR₀ x (le_trans (le_max_left _ _) hx)
    exact ⟨s, hs, by rw [hsx, hψout x fun j _ => hxo j, hψ₁far x (hxo i)]⟩

end TopologicalFour.SolvableAlgebraic
