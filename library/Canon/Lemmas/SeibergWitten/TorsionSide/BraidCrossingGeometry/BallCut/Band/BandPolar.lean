/-
The band of a sum at balls as a pair of pants times a circle, from polar coordinates.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.TubeMap
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Coordinates

/-!
# The band in polar coordinates

Let coordinates from the circle times the plane less `0` and `1` fill the band of a sum at two
balls, in which the solid tori of the two points beyond their unit tubes and those of the new
components inside theirs run radially into the three punctures.  Then the band piece of a gluing
cut out of the sum is matched to the pair of pants times a circle, and a class which is one on
every meridian of the new link is a unit on the fibre.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_endMatching_of_polar`: the matching.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of an end are those of the solid torus at the parameter zero. -/
theorem punctMap_eq_tubeMap (T : Tube L₀) (i : Fin n) (a b : Circle) (s : ℝ) :
    punctMap T i ((a, b), s) = tubeMap T i 0 (a, Real.exp (-s) • (b : ℂ)) := by
  rw [punctMap, tubeMap, Circle.exp_zero, one_mul]

namespace BallSum

/-- **The band in polar coordinates is a pair of pants times a circle.** -/
theorem exists_endMatching_of_polar (S : BallSum T o L' oY) (T' : Tube L') {T₀ : Tube L₀}
    {B : TorusManifold} (G : TorusGluing (linkPiece T₀ o) B (linkPiece T' oY))
    (hslot : range G.slot₁ = range S.comp) (hseam : ∀ k, G.seamMap k = Diffeomorph.refl _ _ _)
    (hf : ∃ f : C(ℝ, ℝ), (∀ s, f s < 0) ∧ ∀ k p,
      ((G.incl₁ (punctEnd T₀ (S.comp k) p)).1 : Y) =
        S.toFun (punctMap T (S.comp k) (p.1, f p.2)))
    (hband : ∀ y : L'.complement, y ∈ range G.incl₂ ↔ (y : Y) ∈ S.toFun '' S.band)
    {Φ : Circle × ℂ → Y}
    (hΦ : ∀ p, p.2 ≠ 0 → p.2 ≠ 1 → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ p)
    (hinj : InjOn Φ {p | p.2 ≠ 0 ∧ p.2 ≠ 1})
    (himg : Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = S.toFun '' S.band)
    (src : Fin 3 → Fin n ⊕ Fin m) (hsrc : Injective src)
    (h₁ : ∀ i, Sum.inl i ∈ range src ↔ i ∈ range S.comp)
    (h₂ : ∀ j, Sum.inr j ∈ range src ↔ tubeMap T' j 0 (1, 1) ∈ S.toFun '' S.band)
    (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (flip : Fin 3 → Bool) (ρ : Fin 3 → ℝ → ℝ)
    (hseamEnd : ∀ e i, src e = Sum.inl i → ∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
      S.toFun (tubeMap T i 0 (a, w)) =
        Φ (if flip e then (Pants.direction w)⁻¹ else Pants.direction w,
          (![1, 0, 0] e : ℂ) + ρ e ‖w‖ • (γ e a : ℂ)) ∧ 0 < ρ e ‖w‖ ∧
        ((e = 0 → ρ e ‖w‖ < 1 / 4) ∧ (e = 1 → ρ e ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < ρ e ‖w‖)))
    (hfreeEnd : ∀ e j, src e = Sum.inr j → ∀ (a : Circle) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
      tubeMap T' j 0 (a, w) =
        Φ (if flip e then (Pants.direction w)⁻¹ else Pants.direction w,
          (![1, 0, 0] e : ℂ) + ρ e ‖w‖ • (γ e a : ℂ)) ∧ 0 < ρ e ‖w‖ ∧
        ((e = 0 → ρ e ‖w‖ < 1 / 4) ∧ (e = 1 → ρ e ‖w‖ < 1 / 2) ∧ (e = 2 → 2 < ρ e ‖w‖)))
    (hfree : ∃ e j, src e = Sum.inr j) :
    ∃ F : EndMatching B Pants.piece, (∃ L, F.IsLinear L) ∧
      ∀ c : (linkPiece T' oY).H →+ ℤ, (∀ j, c (linkMeridian T' oY j) = 1) →
        IsUnit ((c.comp G.inclH₂)
          (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) := by
  classical
  obtain ⟨f, hf, hend⟩ := hf
  set U : Set (Circle × ℂ) := {p | p.2 ≠ 0 ∧ p.2 ≠ 1} with hU
  -- the ends of the band piece
  let key : Fin B.numEnds → Fin n ⊕ Fin m := fun i =>
    if h : i ∈ range G.slot₂ then Sum.inl (G.slot₁ h.choose)
    else Sum.inr (G.endEquiv (Sum.inr ⟨i, h⟩))
  have hkey₁ : ∀ k, key (G.slot₂ k) = Sum.inl (G.slot₁ k) := fun k => by
    have h : G.slot₂ k ∈ range G.slot₂ := ⟨k, rfl⟩
    simp only [key, dif_pos h, G.slot₂.injective h.choose_spec]
    rfl
  have hkey₂ : ∀ i (h : i ∉ range G.slot₂), key i = Sum.inr (G.endEquiv (Sum.inr ⟨i, h⟩)) :=
    fun i h => dif_neg h
  have hkeyinj : Injective key := fun i i' h => by
    by_cases hi : i ∈ range G.slot₂ <;> by_cases hi' : i' ∈ range G.slot₂
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨k', rfl⟩ := hi'
      rw [hkey₁, hkey₁] at h
      exact congrArg G.slot₂ (G.slot₁.injective (Sum.inl_injective h))
    · obtain ⟨k, rfl⟩ := hi
      rw [hkey₁, hkey₂ _ hi'] at h
      exact absurd h Sum.inl_ne_inr
    · obtain ⟨k', rfl⟩ := hi'
      rw [hkey₁, hkey₂ _ hi] at h
      exact absurd h Sum.inr_ne_inl
    · rw [hkey₂ _ hi, hkey₂ _ hi'] at h
      exact congrArg Subtype.val (Sum.inr_injective (G.endEquiv.injective (Sum.inr_injective h)))
  have hfreeMap : ∀ i (h : i ∉ range G.slot₂) a b s,
      ((G.incl₂ (B.torusEnd i ((a, b), s))).1 : Y) =
        tubeMap T' (G.endEquiv (Sum.inr ⟨i, h⟩)) 0 (a, Real.exp (-s) • (b : ℂ)) :=
    fun i h a b s => (congrArg Subtype.val (G.incl₂_torusEnd ⟨i, h⟩ ((a, b), s))).trans
      (punctMap_eq_tubeMap T' _ a b s)
  have hkeysrc : range key = range src := by
    refine Subset.antisymm (range_subset_iff.2 fun i => ?_) (range_subset_iff.2 fun e => ?_)
    · by_cases hi : i ∈ range G.slot₂
      · obtain ⟨k, rfl⟩ := hi
        rw [hkey₁]
        exact (h₁ _).2 (hslot.le ⟨k, rfl⟩)
      · rw [hkey₂ i hi]
        refine (h₂ _).2 ?_
        have h := hfreeMap i hi 1 1 0
        rw [neg_zero, Real.exp_zero, one_smul, Circle.coe_one] at h
        exact h ▸ (hband _).1 (mem_range_self _)
    · rcases h : src e with i | j
      · obtain ⟨k, rfl⟩ := hslot.ge ((h₁ i).1 ⟨e, h⟩)
        exact ⟨_, hkey₁ k⟩
      · have hj := (h₂ j).1 ⟨e, h⟩
        obtain ⟨i | i, rfl⟩ := G.endEquiv.surjective j
        · exfalso
          let p : Torus × ℝ := (((1 : Circle), (1 : Circle)), 0)
          have e₁ : ((G.incl₁ (punctEnd T₀ i.1 p)).1 : Y) =
              tubeMap T' (G.endEquiv (Sum.inl i)) 0 (1, 1) := by
            refine (congrArg Subtype.val (G.incl₁_torusEnd i p)).trans ?_
            refine (punctMap_eq_tubeMap T' (G.endEquiv (Sum.inl i)) 1 1 0).trans ?_
            simp
          rw [← e₁] at hj
          obtain ⟨k, x, ⟨p', rfl⟩, hx⟩ := mem_iUnion.1
            (G.range_inter.le ⟨mem_range_self _, (hband _).2 hj⟩)
          have h' := G.isOpenEmbedding_incl₁.injective hx
          exact i.2 ⟨k, (punctMap_injective T₀ (congrArg Subtype.val h')).1⟩
        · exact ⟨i.1, hkey₂ i.1 i.2⟩
  choose g hg using fun e => hkeysrc.ge (mem_range_self e)
  let ends : Fin 3 ≃ Fin B.numEnds := Equiv.ofBijective g
    ⟨fun e e' h => hsrc (by rw [← hg, ← hg, h]), fun i => by
      obtain ⟨e, he⟩ := hkeysrc.le (mem_range_self i)
      exact ⟨e, hkeyinj ((hg e).trans he)⟩⟩
  have hends : ∀ e, key (ends e) = src e := hg
  -- the coordinates
  have hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun b => ((G.incl₂ b).1 : Y) :=
    (Manifold.isLocalDiffeomorph_subtype_val L'.complement).comp' G.isLocalDiffeomorph_incl₂
  have hιinj : Injective fun b => ((G.incl₂ b).1 : Y) :=
    Subtype.val_injective.comp G.isOpenEmbedding_incl₂.injective
  let Ψ : B.carrier → Circle × ℂ := fun b => invFunOn Φ U ((G.incl₂ b).1 : Y)
  have hmem : ∀ b, ((G.incl₂ b).1 : Y) ∈ Φ '' U := fun b =>
    himg ▸ (hband _).1 (mem_range_self b)
  have hΨ : ∀ b, Ψ b ∈ U ∧ Φ (Ψ b) = (G.incl₂ b).1 := fun b =>
    ⟨invFunOn_mem (hmem b), invFunOn_eq (hmem b)⟩
  have hΨΦ : ∀ b p, p ∈ U → ((G.incl₂ b).1 : Y) = Φ p → Ψ b = p := fun b p hp h =>
    hinj (hΨ b).1 hp ((hΨ b).2.trans h)
  have hUo : IsOpen U :=
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have hΨd : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Ψ := fun b => by
    have hl := hΦ _ (hΨ b).1.1 (hΨ b).1.2
    have hinv : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ hl.localInverse
        ((G.incl₂ b).1 : Y) := (hΨ b).2 ▸ hl.localInverse_isLocalDiffeomorphAt
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (hι b) hinv) ?_
    have hr : ∀ᶠ y in 𝓝 ((G.incl₂ b).1 : Y), Φ (hl.localInverse y) = y :=
      (hΨ b).2 ▸ hl.localInverse_eventuallyEq_right
    have hU' : ∀ᶠ y in 𝓝 ((G.incl₂ b).1 : Y), hl.localInverse y ∈ U := by
      refine hinv.contMDiffAt.continuousAt.preimage_mem_nhds (hUo.mem_nhds ?_)
      rw [← (hΨ b).2, hl.localInverse_left_inv hl.localInverse_mem_target]
      exact (hΨ b).1
    filter_upwards [(hι b).contMDiffAt.continuousAt.eventually (hr.and hU')] with x hx
    exact (hΨΦ x _ hx.2 hx.1.symm).symm
  have hrange : range Ψ = U := by
    refine Subset.antisymm (range_subset_iff.2 fun b => (hΨ b).1) fun p hp => ?_
    obtain ⟨x, hx, e⟩ := himg.le (mem_image_of_mem Φ hp)
    obtain ⟨b, hb⟩ := (hband ⟨_, S.apply_mem_complement_of_mem_band hx⟩).2 ⟨x, hx, rfl⟩
    exact ⟨b, hΨΦ b p hp ((congrArg Subtype.val hb).trans e)⟩
  -- the ends in the coordinates
  let R : Fin 3 → ℝ → ℝ := fun e s =>
    ρ e (if ends e ∈ range G.slot₂ then Real.exp (-f (-s)) else Real.exp (-s))
  have hdir : ∀ (b : Circle) {r : ℝ}, 0 < r → Pants.direction (r • (b : ℂ)) = b := fun b _ hr =>
    Pants.direction_smul hr b
  have hnorm : ∀ (b : Circle) (r : ℝ), ‖Real.exp (-r) • (b : ℂ)‖ = Real.exp (-r) := fun b r =>
    norm_exp_smul r b
  have hcases : ∀ e a b s, 0 ≤ s →
      ((G.incl₂ (B.torusEnd (ends e) ((a, b), s))).1 : Y) =
        Φ (if flip e then b⁻¹ else b, (![1, 0, 0] e : ℂ) + R e s • (γ e a : ℂ)) ∧ 0 < R e s ∧
      ((e = 0 → R e s < 1 / 4) ∧ (e = 1 → R e s < 1 / 2) ∧ (e = 2 → 2 < R e s)) := by
    intro e a b s hs
    by_cases h : ends e ∈ range G.slot₂
    · obtain ⟨k, hk⟩ := h
      obtain ⟨k', hk'⟩ := hslot.le (mem_range_self k)
      have hk2 : src e = Sum.inl (S.comp k') := by
        rw [← hends, ← hk, hkey₁, hk']
        rfl
      have h1 : (1 : ℝ) ≤ ‖Real.exp (-f (-s)) • (b : ℂ)‖ := by
        rw [hnorm]
        exact Real.one_le_exp (neg_nonneg.2 (hf _).le)
      have := hseamEnd e _ hk2 a _ h1
      rw [hnorm, hdir b (Real.exp_pos _)] at this
      have hmem' : ends e ∈ range G.slot₂ := ⟨k, hk⟩
      have hRe : R e s = ρ e (Real.exp (-f (-s))) := by simp only [R, if_pos hmem']
      rw [hRe]
      refine ⟨?_, this.2⟩
      rw [← this.1, ← hk]
      have hs' := congrArg Subtype.val (G.incl_seam k (a, b) (-s))
      rw [hseam, neg_neg, Diffeomorph.coe_refl, id_eq, ← hk'] at hs'
      rw [← punctMap_eq_tubeMap]
      exact hs'.symm.trans (hend k' ((a, b), -s))
    · have hj : src e = Sum.inr (G.endEquiv (Sum.inr ⟨ends e, h⟩)) := by rw [← hends, hkey₂ _ h]
      have := hfreeEnd e _ hj a (Real.exp (-s) • (b : ℂ))
        (smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero b))
        (by rw [hnorm]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
      rw [hnorm, hdir b (Real.exp_pos _)] at this
      have hRe : R e s = ρ e (Real.exp (-s)) := by simp only [R, if_neg h]
      rw [hRe]
      exact ⟨(hfreeMap _ h a b s).trans this.1, this.2⟩
  have hR : ∀ e s, 0 ≤ s → 0 < R e s := fun e s hs => (hcases e 1 1 s hs).2.1
  have hR₀ : ∀ s, 0 ≤ s → R 0 s < 1 / 4 := fun s hs => (hcases 0 1 1 s hs).2.2.1 rfl
  have hR₁ : ∀ s, 0 ≤ s → R 1 s < 1 / 2 := fun s hs => (hcases 1 1 1 s hs).2.2.2.1 rfl
  have hR₂ : ∀ s, 0 ≤ s → 2 < R 2 s := fun s hs => (hcases 2 1 1 s hs).2.2.2.2 rfl
  have hUmem : ∀ e (a b : Circle) s, 0 ≤ s → (if flip e then b⁻¹ else b,
      (![1, 0, 0] e : ℂ) + R e s • (γ e a : ℂ)) ∈ U := fun e a b s hs => by
    have hp := hR e s hs
    have hn : ‖R e s • (γ e a : ℂ)‖ = R e s := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hp]
    have h₀ := hR₀ s hs
    have h₁ := hR₁ s hs
    have h₂ := hR₂ s hs
    fin_cases e <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_add, add_eq_left] at h hn hp
    · rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hn
      linarith
    all_goals
      rw [h] at hn
      norm_num at hn
      linarith
  obtain ⟨F, hlin, hunit⟩ := Pants.exists_endMatching_of_coordinates B Ψ hΨd
    (fun b b' h => hιinj ((hΨ b).2.symm.trans ((congrArg Φ h).trans (hΨ b').2))) hrange ends γ
    flip R hR hR₀ hR₁ hR₂ fun e a b s hs => hΨΦ _ _ (hUmem e a b s hs) (hcases e a b s hs).1
  refine ⟨F, hlin, fun c hc => ?_⟩
  obtain ⟨e, j, he⟩ := hfree
  have hn : ends e ∉ range G.slot₂ := fun ⟨k, hk⟩ => by
    have := hends e
    rw [← hk, hkey₁, he] at this
    exact Sum.inl_ne_inr this
  refine hunit (c.comp G.inclH₂) e (Int.isUnit_iff.2 (Or.inl ?_))
  rw [AddMonoidHom.comp_apply, TorusGluing.inclH₂, TorusManifold.mapH_classMap,
    ← integralH1.map_comp_apply,
    show G.incl₂.comp (B.torus (ends e)) =
        (linkPiece T' oY).torus (G.endEquiv (Sum.inr ⟨ends e, hn⟩)) from
      ContinuousMap.ext fun _ => G.incl₂_torusEnd ⟨_, hn⟩ _]
  exact hc _

end BallSum

end SeibergWitten.TorsionSide.BallCut

end
