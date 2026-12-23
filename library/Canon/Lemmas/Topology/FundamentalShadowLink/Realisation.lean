/-
Cone metrics realise the periphery.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisEnd
import Canon.Lemmas.Hyperbolic.LinkConeAngle
import Canon.Lemmas.Topology.FundamentalShadowLink.EndSystem
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceRigidity

/-!
# A cone metric realises the periphery

For small parameters a complete cone metric on the space of a fundamental shadow link without its
cusps, with a developing map of the universal cover of the complement, gives a realisation of the
peripheral structure: an end for every index, the axes in the singular set and the horoballs off
it, permuted by the deck transformations, and a holonomy homomorphism.

## Main results

* `FundamentalShadowLink.Periphery.exists_stabiliser`: over every singular point passes one axis.
* `FundamentalShadowLink.Periphery.exists_isEnd_fixed`: **the axes**.
* `FundamentalShadowLink.exists_holonomyHom`: the holonomy.
* `FundamentalShadowLink.Periphery.exists_isRealisation`: **the realisation**.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.Branched
open Hyperbolic.Branched.LiftedSpace (proj extend)
open UniformSpace (Completion)

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
  {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}
  (hcone : IsConeManifold Y (singularSet e) (deformedLinkVolume.angle D.link a ∘ e.symm))
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → D.Complement}
  {hp : IsCoveringMap p} (hsurj : Function.Surjective p)
  (h : IsLiftCover (smoothInclusion e ∘ p))

omit [SimplyConnectedSpace E] [CompleteSpace Y] in
/-- The angle at a point of an edge is that of its strand. -/
theorem angle_blockPoint (v : Fin g) (b : Bool) (q : D.OpenBlock a v) {i j : Fin 4} (hij : i ≠ j)
    (hq : ∀ k, k ≠ i → k ≠ j → q.1.1 k = 0) :
    a (D.strand v (strandBetween i j)) ≠ 0 ∧
      deformedLinkVolume.angle D.link a (e.symm (blockPoint e v b q)) =
        2 * Real.pi * |a (D.strand v (strandBetween i j))| := by
  have hl : Quot.mk D.Glued (v, q.1, b) ∈ D.link := (D.mk_mem_link_iff _).2 (by
    revert hij hq
    generalize q.1.1 = f
    intro hij hq
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ : ∃ k l : Fin 4,
        k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      clear hq
      revert hij
      revert i j
      decide
    exact ⟨k, l, hkl, hq k hki hkj, hq l hli hlj⟩)
  have hc := D.component_of_eq_zero v q.1 b hij hq hl
  refine ⟨fun h0 => D.notMem_cusps_layer a q b ⟨hl, hc ▸ h0⟩, ?_⟩
  rw [show e.symm (blockPoint e v b q) = ⟨_, D.notMem_cusps_layer a q b⟩ from
    e.symm_apply_apply _, ← hc]
  exact dif_pos hl

namespace Periphery

variable {ι : Type*} (P : D.Periphery hp ι)

include P in
/-- The meridians of the pieces have infinite order. -/
theorem not_isOfFinOrder_meridian (L : D.PieceLift p) (k l : Fin 4) (hkl : k ≠ l) :
    ¬IsOfFinOrder (PieceLift.meridian hp L k l) := by
  obtain ⟨i, hi, -⟩ := P.exists_isIndex L hkl
  rw [isOfFinOrder_iff_zpow_eq_one]
  rintro ⟨n, hn, he⟩
  rcases hi with e | e <;> rw [e] at he
  · exact hn (P.zpow_mer_eq_one i n he)
  · rw [inv_zpow'] at he
    exact hn (neg_eq_zero.1 (P.zpow_mer_eq_one i (-n) he))

omit [CompleteSpace Y] in
include hcone hsurj in
/-- The singular points have charts about which the loop has infinite order. -/
theorem exists_chart (P : D.Periphery hp ι) {h : IsLiftCover (smoothInclusion e ∘ p)} {y : Y}
    (hy : y ∈ singularSet e) :
    ∃ C : AxisChart Y (singularSet e) y, MeridianFree C (smoothInclusion e ∘ p) :=
  exists_meridianFree_chart e hcone hp h (range_smoothInclusion_comp e hsurj)
    P.not_isOfFinOrder_meridian hy

omit [CompleteSpace Y] in
/-- If the meridian of an index and a turn fix one point the meridian is the turn or its inverse. -/
theorem eq_or_eq_inv_of_isTurn {i : ι} {x : Completion (LiftedSpace h)}
    {τ : deckTransformations (smoothInclusion e ∘ p)} (hτ : IsTurn h x τ)
    (hi : deckHom h (P.mer i) x = x) :
    deckInclusion e p (P.mer i) = τ ∨ deckInclusion e p (P.mer i) = τ⁻¹ := by
  obtain ⟨n, hn⟩ := (hτ.mem_zpowers_iff (deckInclusion e p (P.mer i))).1 hi
  simp only at hn
  set t := (deckInclusion e p).symm τ
  have ht : t ^ n = P.mer i := by
    rw [← map_zpow, hn, MulEquiv.symm_apply_apply]
  obtain ⟨s, hs⟩ := P.mem_zpowers_of_zpow i t n ht
  simp only at hs
  have h1 : τ ^ (n * s - 1) = 1 := by
    rw [zpow_sub_one, zpow_mul, hn, ← map_zpow, hs, MulEquiv.apply_symm_apply, mul_inv_cancel]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.1 (hτ.zpow_eq_one _ h1)) with
    rfl | rfl
  · left; rw [← hn, zpow_one]
  · right; rw [← hn, zpow_neg, zpow_one]

variable [LocallyPathConnectedSpace E]

include hcone hsurj in
/-- **Over every singular point passes one axis**, whose meridian has a power in common with
every deck transformation that fixes the point. -/
theorem exists_stabiliser (x : Completion (LiftedSpace h)) (hx : x ∈ Branched.singularSet h) :
    ∃ j, a (P.comp j) ≠ 0 ∧ deckHom h (P.mer j) x = x ∧
      ∀ φ, deckHom h φ x = x → ∃ k : ℤ, k ≠ 0 ∧ φ ^ k ∈ Subgroup.zpowers (P.mer j) := by
  have hrange := range_smoothInclusion_comp e hsurj (p := p)
  obtain ⟨L, q, k, l, hkl, hk, hl, rfl⟩ :=
    exists_extendPiece_eq e hcone hp h hrange P.not_isOfFinOrder_meridian x hx
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 1 = l := by
    revert hkl
    clear hk hl
    revert k l
    decide
  obtain ⟨j, hc, hj⟩ := P.exists_index L σ
  have hq : ∀ m, m ≠ σ 2 → m ≠ σ 3 → q.1.1 m = 0 := fun m h2 h3 => by
    obtain ⟨n, rfl⟩ := σ.surjective m
    fin_cases n
    exacts [hk, hl, absurd rfl h2, absurd rfl h3]
  have hfix : deckHom h (P.mer j) (extendPiece e h L q) = extendPiece e h L q := by
    have h1 : deckHom h (PieceLift.meridian hp L (σ 0) (σ 1)) (extendPiece e h L q) =
        extendPiece e h L q :=
      deckIsometry_meridian_extendPiece e hcone hp h hrange P.not_isOfFinOrder_meridian L q hk hl _
    rcases hj with hj | hj <;> rw [hj] at h1
    · exact h1
    · rw [map_inv] at h1
      conv_lhs => rw [← h1]
      exact IsometryEquiv.apply_inv_self _ _
  refine ⟨j, hc ▸ (angle_blockPoint (e := e) L.vertex L.layer q (σ.injective.ne (by decide)) hq).1,
    hfix,
    fun φ hφ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_isTurn hrange (fun y hy => P.exists_chart hcone hsurj (h := h) hy) hx
  obtain ⟨r, hr⟩ := (hτ.mem_zpowers_iff (deckInclusion e p φ)).1 hφ
  simp only at hr
  refine ⟨1, one_ne_zero, ?_⟩
  rw [zpow_one]
  rcases P.eq_or_eq_inv_of_isTurn h hτ hfix with hm | hm
  · exact ⟨r, (deckInclusion e p).injective (by
      show deckInclusion e p (P.mer j ^ r) = _
      rw [map_zpow, hm, hr])⟩
  · exact ⟨-r, (deckInclusion e p).injective (by
      show deckInclusion e p (P.mer j ^ (-r)) = _
      rw [map_zpow, hm, inv_zpow', neg_neg, hr])⟩

include hcone hsurj in
/-- **The axis of an index**: the fixed set of its meridian is an end. -/
theorem exists_isEnd_fixed {dev : E → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
      dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))
    {i : ι} (hi : a (P.comp i) ≠ 0) (hle : |a (P.comp i)| ≤ 1 / 2) :
    ∃ hol, IsEnd (extend dev) (Branched.singularSet h)
      ⟨{x | deckHom h (P.mer i) x = x}, deckHom h (P.mer i), hol,
        |Real.sin (Real.pi * a (P.comp i))| / 2, |Real.sin (Real.pi * a (P.comp i))| / 2⟩ := by
  have hrange := range_smoothInclusion_comp e hsurj (p := p)
  obtain ⟨L, σ, hc, hL⟩ := P.exists_piece i
  have hne : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  -- a point of the edge
  set q₀ : Block := segmentPoint hne ⟨1 / 2, by norm_num, by norm_num⟩
  have hq₀ : ∀ m, m ≠ σ 2 → m ≠ σ 3 → q₀.1 m = 0 := fun m h2 h3 => by
    simp [q₀, segmentPoint, h2, h3]
  have hopen : q₀ ∈ D.openBlock a L.vertex := fun ⟨hmem, h0⟩ => by
    rw [D.component_of_eq_zero L.vertex q₀ false hne hq₀ hmem, ← hc] at h0
    exact hi h0
  set q : D.OpenBlock a L.vertex := ⟨q₀, hopen⟩
  set x := extendPiece e h L q
  have hk : q.1.1 (σ 0) = 0 := hq₀ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hl : q.1.1 (σ 1) = 0 := hq₀ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hfix : deckHom h (P.mer i) x = x := by
    have h1 : deckHom h (PieceLift.meridian hp L (σ 0) (σ 1)) x = x :=
      deckIsometry_meridian_extendPiece e hcone hp h hrange P.not_isOfFinOrder_meridian L q hk hl _
    rcases hL with hj | hj <;> rw [hj] at h1
    · exact h1
    · rw [map_inv] at h1
      conv_lhs => rw [← h1]
      exact IsometryEquiv.apply_inv_self _ _
  have hx : x ∈ Branched.singularSet h := P.mem_singularSet_of_fixed h hfix
  have hS : ∀ y ∈ singularSet e, ∃ C : AxisChart Y (singularSet e) y,
      MeridianFree C (smoothInclusion e ∘ p) := fun y hy => P.exists_chart hcone hsurj (h := h) hy
  have hproj : proj x = blockPoint e L.vertex L.layer q :=
    proj_extendPiece e hcone hp h hrange P.not_isOfFinOrder_meridian L q
  obtain ⟨C, hC⟩ := exists_axisChart_singular e hcone
    ((mem_singularSet_cover_iff h hsurj).1 hx)
  rw [Function.comp_apply] at hC
  rw [show deformedLinkVolume.angle D.link a (e.symm (proj x)) = 2 * Real.pi * |a (P.comp i)| by
    rw [hproj, (angle_blockPoint L.vertex L.layer q hne hq₀).2, hc]] at hC
  have hsin : |Real.sin (C.angle / 2)| = |Real.sin (Real.pi * a (P.comp i))| := by
    rw [hC, show 2 * Real.pi * |a (P.comp i)| / 2 = Real.pi * |a (P.comp i)| by ring]
    rcases abs_choice (a (P.comp i)) with ha | ha <;> rw [ha]
    rw [mul_neg, Real.sin_neg, abs_neg]
  obtain ⟨τ, hτ⟩ := exists_isTurn hrange hS hx
  have hmer : IsTurn h x (deckInclusion e p (P.mer i)) := by
    rcases P.eq_or_eq_inv_of_isTurn h hτ hfix with hm | hm <;> rw [hm]
    · exact hτ
    · exact ⟨fun φ => by rw [Subgroup.zpowers_inv]; exact hτ.mem_zpowers_iff φ,
        fun n hn => by
          rw [inv_zpow'] at hn
          exact neg_eq_zero.1 (hτ.zpow_eq_one _ hn)⟩
  obtain ⟨hol, hend⟩ := exists_isEnd hrange hS hx
    (meridianFree e hp h hrange P.not_isOfFinOrder_meridian
      ((mem_singularSet_cover_iff h hsurj).1 hx) C)
    (by rw [hC]; nlinarith [Real.pi_pos]) hdev hmer
  refine ⟨hol, ?_⟩
  rw [hsin, ← fixedPoints_deckAction hrange hS hx (φ := deckInclusion e p (P.mer i))
    (fun h1 => one_ne_zero (P.zpow_mer_eq_one i 1 (by
      rw [zpow_one]; exact (deckInclusion e p).map_eq_one_iff.1 h1))) hfix] at hend
  exact hend

end Periphery

omit [SimplyConnectedSpace E] in
/-- **The holonomy** of a developing map as a homomorphism. -/
theorem exists_holonomyHom [Nonempty E] {dev : E → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
      dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂))) :
    ∃ ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ φ x, extend (h := h) dev (deckHom h φ x) = ρ φ (extend (h := h) dev x) := by
  choose G hG using fun φ : deckTransformations p =>
    LiftedSpace.exists_holonomy (h := h) hdev φ.1 (fun q => congrFun (deckInclusion e p φ).2 q)
  set x₀ : Completion (LiftedSpace h) :=
    ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (Classical.arbitrary E)
  obtain ⟨ε, hε, -, -, himg⟩ := (LiftedSpace.isDeveloping_extension (h := h) hdev).chart x₀
    (notMem_compl_iff.2 ⟨_, rfl⟩)
  have huniq : ∀ G₁ G₂ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      (∀ x, G₁ (extend (h := h) dev x) = G₂ (extend (h := h) dev x)) → G₁ = G₂ :=
    fun G₁ G₂ he => by
    rw [← inv_mul_eq_one]
    refine Hyperbolic.eq_one_of_forall_mem_apply_eq_self (isOpen_ball (x := extend dev x₀) (ε := ε))
      ⟨_, mem_ball_self hε⟩ fun u hu => ?_
    obtain ⟨x, -, rfl⟩ := himg.symm.subset hu
    rw [IsometryEquiv.mul_apply, ← he, IsometryEquiv.inv_apply_self]
  refine ⟨MonoidHom.mk' G fun φ ψ => huniq _ _ fun x => ?_, hG⟩
  rw [IsometryEquiv.mul_apply, ← hG ψ, ← hG φ, ← hG (φ * ψ)]
  exact congrArg (extend (h := h) dev) (DFunLike.congr_fun (map_mul (deckHom h) φ ψ) x)

namespace Periphery

variable {ι : Type*} (P : D.Periphery hp ι) [CompactSpace D.Space]
  [Finite (ConnectedComponents D.link)] [Nonempty E]
  {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
    dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))
  (hsmall : ∀ c, |a c| ≤ Real.exp (-10000) / 80)

include hcone hsurj hdev hsmall in
/-- **The realisation**: the ends, the holonomy, and how the deck transformations move the
ends. -/
theorem exists_isRealisation : ∃ (ρ : deckTransformations p →*
      Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (En : ι → EndData (Completion (LiftedSpace h))) (t₁ : ℝ),
      P.IsRealisation a (deckHom h) ρ (extend dev) (Branched.singularSet h) En t₁ ∧
      (∀ φ i, ∃ j, (En j).carrier = deckHom h φ '' (En i).carrier ∧
        (En j).outer = (En i).outer ∧ (En j).inner = (En i).inner ∧
        (φ * P.mer i * φ⁻¹ = P.mer j ∨ φ * P.mer i * φ⁻¹ = (P.mer j)⁻¹)) ∧
      (∀ i, a (P.comp i) ≠ 0 → (En i).carrier ⊆ Branched.singularSet h) ∧
      ∀ i, a (P.comp i) = 0 → Disjoint (En i).carrier (Branched.singularSet h) := by
  have : LocallyPathConnectedSpace E := hp.locallyPathConnectedSpace
  have hrange := range_smoothInclusion_comp e hsurj (p := p)
  have hS : ∀ y ∈ singularSet e, ∃ C : AxisChart Y (singularSet e) y,
      MeridianFree C (smoothInclusion e ∘ p) := fun y hy => P.exists_chart hcone hsurj (h := h) hy
  have hX : ∀ (x : Completion (LiftedSpace h)) (r : ℝ), 0 < r → HypConvex.IsHypBall x r :=
    fun x r hr => isHypBall_completion hrange hS x r hr
  have he1 : Real.exp (-10000) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hsin : ∀ c, |Real.sin (Real.pi * a c)| / 2 ≤ Real.exp (-10000) / 40 := fun c => by
    have h1 := Real.abs_sin_le_abs (x := Real.pi * a c)
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (a c)), hsmall c]
  obtain ⟨En, t₁, δ, c, hsys, hmer, hperm, hax, hcu⟩ := P.exists_endSystem h hsurj hS
    (fun x hx => P.exists_stabiliser hcone hsurj h x hx) hX hdev hsin fun i hi =>
      P.exists_isEnd_fixed hcone hsurj h hdev hi (by linarith [hsmall (P.comp i)])
  obtain ⟨ρ, hρ⟩ := exists_holonomyHom h hdev
  refine ⟨ρ, En, t₁, ⟨hsys, hX, ?_, hρ, hmer, fun i => ?_⟩, hperm, fun i hi x hx => ?_,
    fun i hi => ?_⟩
  · exact ⟨((↑) : LiftedSpace h → Completion (LiftedSpace h)) (Classical.arbitrary E),
      fun hS => hS ⟨_, rfl⟩⟩
  · by_cases hi : a (P.comp i) = 0
    · simp [(hcu i hi).2.1, hi]
    · rw [(hax i hi).2.1, (hax i hi).2.2, ← sq_abs (Real.sin _)]
      ring
  · rw [(hax i hi).1] at hx
    exact P.mem_singularSet_of_fixed h hx
  · refine (hsys.isEnd i).disjoint_or.resolve_right fun h0 => ?_
    have := (hsys.isEnd i).outer_pos
    rw [(hcu i hi).2.1] at h0
    linarith

end Periphery

end FundamentalShadowLink
