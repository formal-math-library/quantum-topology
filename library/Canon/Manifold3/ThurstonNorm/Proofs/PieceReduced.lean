/-
A fibre cut along a minimal second one has no piece of positive weight.
-/
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Compress
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideMap
import Canon.Manifold3.ThurstonNorm.Proofs.MinimalPair

/-!
# Pieces of positive weight

The fibre over one of `f` is cut by the set where the real part of `g` is at most `cos (2πw)`. The
weight of a piece is twice its Euler characteristic less that of the curves along which it is cut.
The fibre is piece reduced when for small widths no piece that is cut has positive weight; in a
side model this is reducedness of the corresponding sheets. Surgery along a piece of positive
weight of a fibre lowers the crossing of a pair, so a minimal pair has none.

## Main definitions

* `Manifold3.IsPieceReduced`

## Main results

* `Manifold3.DoubleSum.IsSideModel.isPieceReduced_iff`
* `Manifold3.DoubleSum.IsSideModel.isCrossing`,
  `Manifold3.DoubleSum.IsSideModel.isTransversePair`
* `Manifold3.IsMinimalPair.isPieceReduced`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N]

/-- For all small widths no component of the fibre of `f` over one, cut by `g`, that reaches the
cut has positive weight. -/
def IsPieceReduced (f g : C(N, Circle)) : Prop :=
  ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε, ∀ x,
    let P := connectedComponentIn {y | f y = 1 ∧ (g y : ℂ).re ≤ cos (2 * π * w)} x
    (P ∩ {y | (g y : ℂ).re = cos (2 * π * w)}).Nonempty → ∀ a c : ℤ, Canon.HasEulerChar P a →
      Canon.HasEulerChar ↥(P ∩ {y | (g y : ℂ).re = cos (2 * π * w)}) c → 2 * a ≤ c

namespace DoubleSum

open Canon Canon.Sutured

variable [ChartedSpace (EuclideanHalfSpace 3) N]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {h : X → ℝ} {s : N → X} {r : X → N}

variable (hs : IsSideModel h s r)
include hs

/-- A side model is injective. -/
theorem IsSideModel.injective : Injective s :=
  LeftInverse.injective hs.retract_apply

/-- A side model carries components to components. -/
theorem IsSideModel.image_connectedComponentIn (D : Set N) (x : N) :
    s '' connectedComponentIn D x = connectedComponentIn (s '' D) (s x) := by
  by_cases hx : x ∈ D
  · refine Subset.antisymm
      (hs.contMDiff.continuous.continuousOn.image_connectedComponentIn_subset hx) ?_
    have hr : ContinuousOn r (s '' D) := hs.contMDiffOn_retract.continuousOn.mono
      (image_subset_iff.2 fun y _ => hs.mem_side y)
    have h1 := hr.image_connectedComponentIn_subset (mem_image_of_mem s hx)
    rw [← image_comp, show r ∘ s = id from funext hs.retract_apply, image_id, hs.retract_apply]
      at h1
    intro z hz
    obtain ⟨y, -, rfl⟩ := connectedComponentIn_subset _ _ hz
    exact ⟨y, by simpa [hs.retract_apply] using h1 (mem_image_of_mem r hz), rfl⟩
  · rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty]
    rwa [hs.injective.mem_set_image]

variable [CompactSpace N] [T2Space X] {f g : C(N, Circle)} {φ ψ : X → ℂ}

/-- A set and its image in the side are homeomorphic. -/
theorem IsSideModel.nonempty_homeomorph_image (A : Set N) : Nonempty (A ≃ₜ ↥(s '' A)) :=
  ⟨(hs.contMDiff.continuous.isClosedEmbedding hs.injective).isEmbedding.homeomorphImage A⟩

omit [CompactSpace N] [T2Space X] in
/-- The sheet is the image of the fibre. -/
theorem IsSideModel.sheet_eq_image (hφ : ∀ y, φ (s y) = (f y : ℂ)) :
    sheet h φ = s '' (f ⁻¹' {1}) := by
  ext z
  refine ⟨fun ⟨hz, hz1⟩ => ⟨r z, ?_, hs.apply_retract z hz⟩, ?_⟩
  · rw [← hs.apply_retract z hz, hφ] at hz1
    exact Circle.coe_eq_one.1 hz1
  · rintro ⟨y, hy : f y = 1, rfl⟩
    exact ⟨hs.mem_side y, by rw [hφ, hy, Circle.coe_one]⟩

/-- In a side model piece reduced fibres are reduced sheets. -/
theorem IsSideModel.isPieceReduced_iff (hφ : ∀ y, φ (s y) = (f y : ℂ))
    (hψ : ∀ y, ψ (s y) = (g y : ℂ)) : IsPieceReduced f g ↔ IsReduced h φ ψ := by
  have hcut : ∀ w : ℝ, sheet h φ ∩ {z | 0 ≤ gap ψ w z} =
      s '' {y | f y = 1 ∧ (g y : ℂ).re ≤ cos (2 * π * w)} := fun w => by
    rw [hs.sheet_eq_image hφ, ← image_inter_preimage]
    exact congrArg (s '' ·) (Set.ext fun y => and_congr_right fun _ => by simp [gap, hψ])
  have hzero : ∀ (w : ℝ) (P : Set N), s '' P ∩ {z | gap ψ w z = 0} =
      s '' (P ∩ {y | (g y : ℂ).re = cos (2 * π * w)}) := fun w P => by
    rw [← image_inter_preimage]
    exact congrArg (s '' ·) (Set.ext fun y => and_congr_right fun _ => by
      simp [gap, hψ, sub_eq_zero, eq_comm (a := cos (2 * π * w))])
  refine exists_congr fun ε => and_congr_right fun _ => forall₂_congr fun w _ => ?_
  constructor
  · intro hN z hz hne m hm
    rw [hcut] at hz hne hm
    obtain ⟨y, -, rfl⟩ := hz
    rw [← hs.image_connectedComponentIn, hzero, image_nonempty] at hne
    obtain ⟨a, c, ha, hc, rfl⟩ := hm
    rw [← hs.image_connectedComponentIn] at ha hc
    rw [hzero] at hc
    have := hN y hne a c (ha.of_homeomorph (hs.nonempty_homeomorph_image _).some.symm)
      (hc.of_homeomorph (hs.nonempty_homeomorph_image _).some.symm)
    linarith
  · intro hX y P hne a c ha hc
    have hy : y ∈ {y | f y = 1 ∧ (g y : ℂ).re ≤ cos (2 * π * w)} := by
      by_contra hy
      simp [P, connectedComponentIn_eq_empty hy] at hne
    have hP := hs.image_connectedComponentIn {y | f y = 1 ∧ (g y : ℂ).re ≤ cos (2 * π * w)} y
    have := hX (s y) (hcut w ▸ mem_image_of_mem s hy)
      (by rw [hcut, ← hP, hzero, image_nonempty]; exact hne) (2 * a - c)
      ⟨a, c, by rw [hcut, ← hP]; exact ha.of_homeomorph (hs.nonempty_homeomorph_image _).some,
        by rw [hcut, ← hP, hzero]
           exact hc.of_homeomorph (hs.nonempty_homeomorph_image _).some, rfl⟩
    linarith

omit [CompactSpace N] [T2Space X] in
/-- Transverse fibres give crossing sheets. -/
theorem IsSideModel.isCrossing [IsManifold (𝓡∂ 3) ∞ N] (hφm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hφn : ∀ x, ‖φ x‖ = 1) (hφ : ∀ y, φ (s y) = (f y : ℂ))
    (hψm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hψn : ∀ x, ‖ψ x‖ = 1)
    (hψ : ∀ y, ψ (s y) = (g y : ℂ)) (hfg : Circle.IsTransversePair f g) :
    IsCrossing h φ ψ := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => nearTurn (φ z)) x := fun x =>
    ((contDiff_nearTurn.contMDiff.comp hφm) x).mdifferentiableAt hd
  have hG : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => nearTurn (ψ z)) x := fun x =>
    ((contDiff_nearTurn.contMDiff.comp hψm) x).mdifferentiableAt hd
  have key : ∀ x ∈ sheet h φ ∩ sheet h ψ, ∃ v w : TangentSpace (𝓡 3) x,
      (mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x v ≠ 0 ∧
        mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) x v = 0 ∧
        mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) x w ≠ 0 ∧
        mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x w = 0) ∧
      (h x = 0 → mvfderiv (𝓡 3) h x v = 0 ∧ mvfderiv (𝓡 3) h x w = 0) := by
    rintro x ⟨⟨hx, hx1⟩, -, hx2⟩
    obtain ⟨y, rfl⟩ : ∃ y, s y = x := ⟨r x, hs.apply_retract x hx⟩
    have hfy : f y = 1 := Subtype.ext ((hφ y).symm.trans hx1)
    have hgy : g y = 1 := Subtype.ext ((hψ y).symm.trans hx2)
    obtain ⟨A, hA0, hAf, hAg⟩ := hfg.exists_pos_left y hfy
    obtain ⟨B, hB0, hBg, hBf⟩ := hfg.exists_pos_right y hgy
    have h2π : (2 * π) ≠ 0 := by positivity
    have ef : ∀ V, Circle.angularSpeed (𝓡∂ 3) f y V = 2 * π *
        mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y V) :=
      fun V => (angularSpeed_eq_mfderiv_im hfy V).trans (hs.mfderiv_im_restrict hφm hφn hφ hfy V)
    have eg : ∀ V, Circle.angularSpeed (𝓡∂ 3) g y V = 2 * π *
        mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y V) :=
      fun V => (angularSpeed_eq_mfderiv_im hgy V).trans (hs.mfderiv_im_restrict hψm hψn hψ hgy V)
    refine ⟨mfderiv (𝓡∂ 3) (𝓡 3) s y A, mfderiv (𝓡∂ 3) (𝓡 3) s y B,
      ⟨fun e => hAf.ne' (by rw [ef, e, mul_zero]),
        (mul_eq_zero.1 ((eg A).symm.trans (hAg hgy))).resolve_left h2π,
        fun e => hBg.ne' (by rw [eg, e, mul_zero]),
        (mul_eq_zero.1 ((ef B).symm.trans (hBf hfy))).resolve_left h2π⟩, fun h0 => ?_⟩
    have hb := (hs.edge_iff y).1 h0
    exact ⟨(hs.apply_zero_iff hb A).2 (hA0 hb), (hs.apply_zero_iff hb B).2 (hB0 hb)⟩
  refine ⟨hs.isSideSheet hφm hφn hφ fun y hy => ?_, hs.isSideSheet hψm hψn hψ fun y hy => ?_,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨A, hA0, hA, -⟩ := hfg.exists_pos_left y hy
    exact ⟨A, hA0, fun e => hA.ne' ((angularSpeed_eq_mfderiv_im hy A).trans e)⟩
  · obtain ⟨A, hA0, hA, -⟩ := hfg.exists_pos_right y hy
    exact ⟨A, hA0, fun e => hA.ne' ((angularSpeed_eq_mfderiv_im hy A).trans e)⟩
  · obtain ⟨v, w, ⟨hv, hv0, hw, -⟩, -⟩ := key x hx
    exact surjective_pair_of_vectors (hF x) (hG x) hv hv0 hw
  · obtain ⟨v, w, ⟨hv, hv0, hw, hw0⟩, he⟩ := key x hx
    obtain ⟨hvh, hwh⟩ := he h0
    obtain ⟨u, hu⟩ := exists_vector_ne_zero (hs.isCompactSide.regular x h0)
    refine (surjective_mfderiv_triple_iff (hF x) (hG x)
      ((hs.isCompactSide.contMDiff x).mdifferentiableAt hd)).2 fun a b c => ?_
    set k := c / mvfderiv (𝓡 3) h x u
    refine ⟨k • u + (((a - k * mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x u) /
        mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) x v) • v +
      ((b - k * mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) x u) /
        mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) x w) • w), ?_, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, hw0, div_mul_cancel₀ _ hv]
      ring
    · simp only [map_add, map_smul, smul_eq_mul, hv0, div_mul_cancel₀ _ hw]
      ring
    · simp only [map_add, map_smul, smul_eq_mul, hvh, hwh, k, div_mul_cancel₀ _ hu]
      ring

omit [CompactSpace N] [T2Space X] in
/-- The turned map is forward along a vector that keeps the other one where both are one. -/
private theorem IsSideModel.exists_pos [IsManifold (𝓡∂ 3) ∞ N]
    (hφ : ∀ y, φ (s y) = (f y : ℂ)) (hψ : ∀ y, ψ (s y) = (g y : ℂ)) (hc : IsCrossing h φ ψ)
    (y : N) (hfy : f y = 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint y → A 0 = 0) ∧
      0 < Circle.angularSpeed (𝓡∂ 3) f y A ∧
        (g y = 1 → Circle.angularSpeed (𝓡∂ 3) g y A = 0) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ef := fun V => (angularSpeed_eq_mfderiv_im hfy V).trans
    (hs.mfderiv_im_restrict hc.left.contMDiff hc.left.norm_eq_one hφ hfy V)
  by_cases hgy : g y = 1
  · have eg := fun V => (angularSpeed_eq_mfderiv_im hgy V).trans
      (hs.mfderiv_im_restrict hc.right.contMDiff hc.right.norm_eq_one hψ hgy V)
    have hx : s y ∈ sheet h φ ∩ sheet h ψ :=
      ⟨⟨hs.mem_side y, by rw [hφ, hfy, Circle.coe_one]⟩, hs.mem_side y,
        by rw [hψ, hgy, Circle.coe_one]⟩
    have hF := (hc.left.contMDiff_nearTurn (s y)).mdifferentiableAt hd
    have hG := (hc.right.contMDiff_nearTurn (s y)).mdifferentiableAt hd
    obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v : TangentSpace (𝓡 3) (s y),
        mvfderiv (𝓡 3) (fun z => nearTurn (φ z)) (s y) v = 1 ∧
        mvfderiv (𝓡 3) (fun z => nearTurn (ψ z)) (s y) v = 0 ∧
        (h (s y) = 0 → mvfderiv (𝓡 3) h (s y) v = 0) := by
      by_cases h0 : h (s y) = 0
      · obtain ⟨v, v1, v2, v3⟩ := exists_triple_vector hF hG
          ((hs.isCompactSide.contMDiff _).mdifferentiableAt hd) (hc.triple _ hx h0) 1 0 0
        exact ⟨v, v1, v2, fun _ => v3⟩
      · obtain ⟨v, v1, v2⟩ := exists_pair_vector hF hG (hc.pair _ hx) 1 0
        exact ⟨v, v1, v2, fun e => absurd e h0⟩
    obtain ⟨A, rfl⟩ : ∃ A : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) (𝓡 3) s y A = v :=
      (hs.bijective_mfderiv y).2 v
    refine ⟨A, fun hb => (hs.apply_zero_iff hb A).1 (hv3 ((hs.edge_iff y).2 hb)), ?_, fun _ => ?_⟩
    · rw [ef, hv1]
      positivity
    · rw [eg, hv2, mul_zero]
  · obtain ⟨A, hA0, hA⟩ := hs.regular_fibre hφ hc.left hfy
    refine ⟨Circle.angularSpeed (𝓡∂ 3) f y A • A, fun hb => by simp [hA0 hb], ?_,
      fun e => absurd e hgy⟩
    rw [Circle.angularSpeed_smul]
    exact mul_self_pos.2 fun e => hA ((angularSpeed_eq_mfderiv_im hfy A).symm.trans e)

omit [CompactSpace N] [T2Space X] in
/-- Crossing sheets restrict to transverse fibres. -/
theorem IsSideModel.isTransversePair [IsManifold (𝓡∂ 3) ∞ N]
    (hφ : ∀ y, φ (s y) = (f y : ℂ)) (hψ : ∀ y, ψ (s y) = (g y : ℂ)) (hc : IsCrossing h φ ψ) :
    Circle.IsTransversePair f g :=
  ⟨(funext hφ : φ ∘ s = fun y => (f y : ℂ)) ▸ hc.left.contMDiff.comp hs.contMDiff,
    (funext hψ : ψ ∘ s = fun y => (g y : ℂ)) ▸ hc.right.contMDiff.comp hs.contMDiff,
    hs.exists_pos hφ hψ hc, hs.exists_pos hψ hφ hc.symm⟩

omit hs [ChartedSpace (EuclideanHalfSpace 3) N] [CompactSpace N] [T2Space X] in
/-- The components of a subset are as many as its connected components. -/
theorem card_connectedComponents_eq_ncard (A : Set N) :
    Nat.card (ConnectedComponents A) = (componentSet A).ncard := by
  rw [componentSet_eq_image, ncard_image_of_injective _ Subtype.val_injective.image_injective,
    ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x => ⟨connectedComponent x, mem_range_self x⟩) fun a b e => Subtype.ext e)
    ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ e
    exact Quotient.sound (congrArg Subtype.val e)
  · rintro ⟨_, x, rfl⟩
    exact ⟨ConnectedComponents.mk x, rfl⟩

/-- The crossings in the side are as many as those of the fibres. -/
theorem IsSideModel.crossingCount_eq [IsManifold (𝓡 3) ∞ X] (hφ : ∀ y, φ (s y) = (f y : ℂ))
    (hψ : ∀ y, ψ (s y) = (g y : ℂ)) :
    crossingCount h φ ψ = Nat.card (ConnectedComponents {y | f y = 1 ∧ g y = 1}) := by
  rw [card_connectedComponents_eq_ncard, crossingCount, hs.sheet_eq_image hφ,
    hs.sheet_eq_image hψ, ← image_inter hs.injective]
  rw [← card_connectedComponents_eq_ncard, ← card_connectedComponents_eq_ncard]
  let e := (hs.nonempty_homeomorph_image (f ⁻¹' {1} ∩ g ⁻¹' {1})).some
  refine Nat.card_congr ⟨e.symm.continuous.connectedComponentsMap,
    e.continuous.connectedComponentsMap, ?_, ?_⟩
  all_goals
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  · exact congrArg ConnectedComponents.mk (e.apply_symm_apply x)
  · exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)

end DoubleSum

variable [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {β : FundamentalGroup N x₀ →* Multiplicative ℤ}
  {f g : C(N, Circle)} {b : Circle}

open DoubleSum Canon.Sutured in
/-- **A minimal pair is piece reduced.**  Otherwise surgery along a piece of positive weight of
the fibre would give a pair of the same class and norm with fewer crossings. -/
theorem IsMinimalPair.isPieceReduced (o : Manifold.Orientation (𝓡∂ 3) N)
    (hmin : IsMinimalPair β f b g) : IsPieceReduced (f * ContinuousMap.const N b⁻¹) g := by
  obtain ⟨⟨hfg, hwind, c, hchi, hnorm⟩, hle⟩ := hmin
  have : Nonempty N := ⟨x₀⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  set f' := f * ContinuousMap.const N b⁻¹
  obtain ⟨X, _, _, _, _, _, _, h, s, r, φ, ψ, hs, hX, hφm, hφn, hφ, hψm, hψn, hψ⟩ :=
    exists_isSideModel_pair o hfg.contMDiff_left hfg.contMDiff_right
  have hc := hs.isCrossing hφm hφn hφ hψm hψn hψ hfg
  rw [hs.isPieceReduced_iff hφ hψ]
  by_contra hred
  have hb : EulerBound (sheet h ψ) c :=
    EulerBound.of_hasChiMinus (hchi.of_homeomorph (hs.sheetHomeomorph hψ).symm)
  obtain ⟨v, hv, hc', hb', hlt⟩ := hc.exists_fewer hX hred hb
  -- the surgered map on the manifold
  let g' : C(N, Circle) := ⟨fun y => g y * Circle.exp (2 * π * v (s y)),
    g.continuous.mul (Circle.exp.continuous.comp
      (continuous_const.mul (hv.continuous.comp hs.contMDiff.continuous)))⟩
  have hg' : ∀ y, turn ψ v (s y) = (g' y : ℂ) := fun y => by
    show ψ (s y) * _ = _
    rw [hψ]
    rfl
  have hfg' := hs.isTransversePair hφ hg' hc'
  have hhom : g'.Homotopic g :=
    ⟨{  toFun := fun q => g q.2 * Circle.exp ((1 - (q.1 : ℝ)) * (2 * π * v (s q.2)))
        continuous_toFun := (g.continuous.comp continuous_snd).mul (Circle.exp.continuous.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_const.mul
              ((hv.continuous.comp hs.contMDiff.continuous).comp continuous_snd))))
        map_zero_left := fun y => by simp [g']
        map_one_left := fun y => by simp }⟩
  have hwind' : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g' x₀) (FundamentalGroup.map g' x₀ γ) = β γ := fun γ =>
    (Circle.windingNumber_eq_of_homotopic_maps hhom γ).trans (hwind γ)
  obtain ⟨c', hchi', hle'⟩ := exists_thurstonNormOfHom_le_of_regular o hfg'.contMDiff_right 1
    (fun y hy => by
      obtain ⟨A, hA0, hA, -⟩ := hfg'.exists_pos_right y hy
      exact ⟨A, hA0, hA.ne'⟩) hwind'
  have hcc : c' ≤ c := hb'.le_of_hasChiMinus hc'.right.isCompact_sheet
    (hchi'.of_homeomorph (hs.sheetHomeomorph hg').symm)
  have hnorm' : thurstonNormOfHom β = c' :=
    le_antisymm hle' (by rw [hnorm]; exact_mod_cast hcc)
  refine (hle b g' ⟨hfg', hwind', c', hchi', hnorm'⟩).not_gt (Prod.Lex.toLex_lt_toLex.2 (.inl ?_))
  have hset : ∀ k : C(N, Circle), {y | f' y = 1 ∧ k y = 1} = {y | f y = b ∧ k y = 1} :=
    fun k => Set.ext fun y => and_congr_left fun _ => mul_inv_eq_one
  rw [← hset, ← hset, ← hs.crossingCount_eq hφ hg', ← hs.crossingCount_eq hφ hψ]
  exact hlt

end Manifold3

end
