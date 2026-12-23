/-
The ends of a cone metric on the space of a fundamental shadow link.
-/
import Canon.Lemmas.Hyperbolic.Branched.System
import Canon.Lemmas.Topology.FundamentalShadowLink.CuspEnds

/-!
# The end system of a cone metric

In the completed universal cover of the complement of a fundamental shadow link with a complete
cone metric each index of the peripheral structure has an end: the fixed set of its meridian where
the parameter is not zero, and a deep horoball of its cusp function where it is zero, all cusps cut
at one depth.  For small parameters these ends form an end system.

## Main results

* `FundamentalShadowLink.Periphery.exists_axis_gap`: the axes are uniformly apart.
* `FundamentalShadowLink.Periphery.exists_endSystem`: **the end system**, carried to itself by
  every deck transformation.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.Branched
open Hyperbolic.Branched.LiftedSpace (proj)
open UniformSpace (Completion)
open Real (exp log)

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
  {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → D.Complement}

variable (h : IsLiftCover (smoothInclusion e ∘ p))

namespace Periphery

variable {hp : IsCoveringMap p} {ι : Type*} (P : D.Periphery hp ι)
  (hsurj : Function.Surjective p)
  (haxes : ∀ y ∈ singularSet e,
    ∃ C : AxisChart Y (singularSet e) y, MeridianFree C (smoothInclusion e ∘ p))
  (hstab : ∀ x ∈ Branched.singularSet h, ∃ j, a (P.comp j) ≠ 0 ∧ deckHom h (P.mer j) x = x ∧
    ∀ φ, deckHom h φ x = x → ∃ k : ℤ, k ≠ 0 ∧ φ ^ k ∈ Subgroup.zpowers (P.mer j))

omit [CompleteSpace Y] in
/-- A meridian fixes no smooth point. -/
theorem mem_singularSet_of_fixed {i : ι} {x : Completion (LiftedSpace h)}
    (hx : deckHom h (P.mer i) x = x) : x ∈ Branched.singularSet h := by
  by_contra hS
  obtain ⟨q, rfl⟩ := notMem_compl_iff.1 hS
  rw [deckHom_coe] at hx
  have h1 := PieceLift.deck_ext hp (φ := P.mer i) (ψ := 1) (show E from q)
    (Completion.coe_injective (LiftedSpace h) hx)
  exact one_ne_zero (P.zpow_mer_eq_one i 1 (by rw [zpow_one, h1]))

omit [CompleteSpace Y] in
include hstab in
/-- A point is fixed by one meridian only. -/
theorem eq_of_fixed {i j : ι} {x : Completion (LiftedSpace h)} (hi : deckHom h (P.mer i) x = x)
    (hj : deckHom h (P.mer j) x = x) : i = j := by
  obtain ⟨l, -, -, hl⟩ := hstab x (P.mem_singularSet_of_fixed h hi)
  have key : ∀ i, deckHom h (P.mer i) x = x → l = i := fun i hi => by
    obtain ⟨k, hk, r, hr⟩ := hl _ hi
    simp only at hr
    refine (P.eq_of_zpow i l k 0 r (by rw [zpow_zero, mul_one, hr])).2 fun hr0 => hk ?_
    rw [hr0, zpow_zero] at hr
    exact P.zpow_mer_eq_one i k hr.symm
  exact (key i hi).symm.trans (key j hj)

variable [CompactSpace D.Space] [Finite (ConnectedComponents D.link)]

omit [SimplyConnectedSpace E] [Finite (ConnectedComponents D.link)] [CompleteSpace Y] in
/-- The axes form a compact set. -/
theorem isCompact_axes [Finite (ConnectedComponents D.link)] :
    IsCompact (singularSet e) := by
  set F : Set D.Space :=
    Subtype.val '' ((ConnectedComponents.mk : D.link → _) ⁻¹' {c | a c ≠ 0})
  have hF : IsCompact F := by
    have : CompactSpace D.link := isCompact_iff_compactSpace.1 D.isClosed_link.isCompact
    refine (IsClosed.isCompact ?_).image continuous_subtype_val
    rw [← Set.biUnion_preimage_singleton]
    refine (Set.toFinite _).isClosed_biUnion fun c _ => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hsub : F ⊆ (deformedLinkVolume.cusps D.link a)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨_, h0⟩
    exact hz h0
  have heq : {z : ↥(deformedLinkVolume.cusps D.link a)ᶜ | (z : D.Space) ∈ D.link} =
      Subtype.val ⁻¹' F := Set.ext fun z =>
    ⟨fun hz => ⟨⟨z.1, hz⟩, fun h0 => z.2 ⟨hz, h0⟩, rfl⟩, fun ⟨w, _, hw⟩ => by
      show (z : D.Space) ∈ D.link
      rw [← hw]
      exact w.2⟩
  rw [singularSet, heq]
  exact (IsEmbedding.subtypeVal.isCompact_preimage' hF (by rwa [Subtype.range_coe])).image
    e.continuous

include hsurj haxes hstab in
/-- **The axes are uniformly apart.** -/
theorem exists_axis_gap : ∃ ρ > 0, ∀ i j, i ≠ j → ∀ x y : Completion (LiftedSpace h),
    deckHom h (P.mer i) x = x → deckHom h (P.mer j) y = y → ρ ≤ dist x y := by
  by_contra hne
  push Not at hne
  choose i j hij x y hx hy hd using fun n : ℕ => hne (1 / (n + 1)) (by positivity)
  obtain ⟨y₀, hy₀, s, hs, hlim⟩ := isCompact_axes.tendsto_subseq fun n =>
    (mem_singularSet_cover_iff h hsurj).1 (P.mem_singularSet_of_fixed h (hx n))
  obtain ⟨C, hC⟩ := haxes y₀ hy₀
  obtain ⟨ε, hε, hsep⟩ := eq_of_axisFibre_near (h := h) C (range_smoothInclusion_comp e hsurj) hC
  obtain ⟨η, hη, hlift⟩ := exists_axisFibre_near (h := h) C (range_smoothInclusion_comp e hsurj) hC
    (show (0 : ℝ) < ε / 4 by positivity)
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hlim η hη).and
    (h0.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  obtain ⟨z, hz, hzx⟩ := hlift _ hn1
  simp only [Function.comp_apply] at hn2
  have hfix : ∀ (k : ι) (w : Completion (LiftedSpace h)),
      deckHom h (P.mer k) w = w → dist w z < ε / 2 →
      deckHom h (P.mer k) z = z := fun k w hw hwz => by
    refine hsep _ _ ((proj_deckHom h _ z).trans hz) hz ?_
    have h1 := dist_triangle (deckHom h (P.mer k) z) (deckHom h (P.mer k) w) z
    rw [(deckHom h (P.mer k)).isometry.dist_eq, hw, dist_comm z w] at h1
    linarith
  refine hij (s n) (P.eq_of_fixed h hstab (x := z) (hfix _ _ (hx _) (hzx.trans (by linarith)))
    (hfix _ _ (hy _) ?_))
  linarith [dist_triangle (y (s n)) (x (s n)) z, dist_comm (x (s n)) (y (s n)), hd (s n)]

variable (hX : ∀ (x : Completion (LiftedSpace h)) (r : ℝ), 0 < r → HypConvex.IsHypBall x r)
  {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
    dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))
  (hsmall : ∀ c, |Real.sin (Real.pi * a c)| / 2 ≤ exp (-10000) / 40)
  (hend : ∀ i, a (P.comp i) ≠ 0 → ∃ hol, IsEnd (LiftedSpace.extend dev) (Branched.singularSet h)
    ⟨{x | deckHom h (P.mer i) x = x}, deckHom h (P.mer i), hol,
      |Real.sin (Real.pi * a (P.comp i))| / 2, |Real.sin (Real.pi * a (P.comp i))| / 2⟩)

include hsurj haxes hstab hX hdev hsmall hend in
/-- **The end system** of a cone metric: axes are the fixed sets of their meridians, cusps the
sublevels of their cusp functions, all at one depth. -/
theorem exists_endSystem [Nonempty E] :
    ∃ (En : ι → EndData (Completion (LiftedSpace h))) (t₁ δ c : ℝ),
    IsEndSystem (LiftedSpace.extend dev) (Branched.singularSet h) En t₁ ∧
      (∀ i, (En i).mer = deckHom h (P.mer i)) ∧
      (∀ φ i, ∃ j, (En j).carrier = deckHom h φ '' (En i).carrier ∧
        (En j).outer = (En i).outer ∧ (En j).inner = (En i).inner ∧
        (φ * P.mer i * φ⁻¹ = P.mer j ∨ φ * P.mer i * φ⁻¹ = (P.mer j)⁻¹)) ∧
      (∀ i, a (P.comp i) ≠ 0 → (En i).carrier = {x | deckHom h (P.mer i) x = x} ∧
        (En i).outer = |Real.sin (Real.pi * a (P.comp i))| / 2 ∧
        (En i).inner = |Real.sin (Real.pi * a (P.comp i))| / 2) ∧
      ∀ i, a (P.comp i) = 0 → (En i).outer = exp c / 2 ∧ (En i).inner = 0 ∧
        ∃ k, IsCuspFun (deckHom h (P.mer i)) δ k ∧ (En i).carrier = {x | k x ≤ c} := by
  classical
  obtain ⟨δ, hδ, hcusp⟩ := P.exists_cuspFun h hsurj haxes hstab hX hdev
  obtain ⟨ρ, hρ, hgap⟩ := P.exists_axis_gap h hsurj haxes hstab
  choose k holC hk hktube hkEnd using hcusp
  choose holA hAEnd using hend
  -- the least size of an axis
  obtain ⟨A, hA, hAle⟩ : ∃ A > 0, ∀ i, a (P.comp i) ≠ 0 →
      A ≤ |Real.sin (Real.pi * a (P.comp i))| / 2 := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    set f : ConnectedComponents D.link → ℝ := fun c =>
      if 0 < |Real.sin (Real.pi * a c)| / 2 then |Real.sin (Real.pi * a c)| / 2 else 1
    have : Nonempty (ConnectedComponents D.link) := ⟨P.comp i₀⟩
    obtain ⟨c₁, hc₁⟩ := Finite.exists_min f
    refine ⟨f c₁, ?_, fun i hi => (hc₁ (P.comp i)).trans_eq (if_pos (hAEnd i hi).outer_pos)⟩
    simp only [f]
    split_ifs with h0
    exacts [h0, one_pos]
  -- the levels
  set r₀ := min δ ρ / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hδ hρ)
  set c₀ := log (δ / 8)
  have hc₀ : exp c₀ < δ / 4 := by rw [Real.exp_log (by linarith)]; linarith
  set t₁ := min (1 / 20) (min (exp c₀ / 2) (2 * A * Real.sinh r₀))
  have ht₁ : 0 < t₁ := lt_min (by norm_num)
    (lt_min (by positivity) (mul_pos (by positivity) (Real.sinh_pos_iff.2 hr₀)))
  set c := min c₀ (min (log (t₁ / 4)) (log (exp (-10000) / 20)))
  have hc : exp c < δ / 4 := (Real.exp_le_exp.2 (min_le_left _ _)).trans_lt hc₀
  have hct : exp c ≤ t₁ / 4 :=
    (Real.exp_le_exp.2 ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (Real.exp_log (by positivity))
  have hce : exp c ≤ exp (-10000) / 20 :=
    (Real.exp_le_exp.2 ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
      (Real.exp_log (by positivity))
  set En : ι → EndData (Completion (LiftedSpace h)) := fun i => if hi : a (P.comp i) = 0
    then ⟨{x | k i hi x ≤ c}, deckHom h (P.mer i), holC i hi, exp c / 2, 0⟩
    else ⟨{x | deckHom h (P.mer i) x = x}, deckHom h (P.mer i), holA i hi,
      |Real.sin (Real.pi * a (P.comp i))| / 2, |Real.sin (Real.pi * a (P.comp i))| / 2⟩
  have hEc : ∀ i (hi : a (P.comp i) = 0),
      En i = ⟨{x | k i hi x ≤ c}, deckHom h (P.mer i), holC i hi, exp c / 2, 0⟩ :=
    fun i hi => dif_pos hi
  have hEa : ∀ i (hi : a (P.comp i) ≠ 0),
      En i = ⟨{x | deckHom h (P.mer i) x = x}, deckHom h (P.mer i), holA i hi,
        |Real.sin (Real.pi * a (P.comp i))| / 2, |Real.sin (Real.pi * a (P.comp i))| / 2⟩ :=
    fun i hi => dif_neg hi
  have hmer : ∀ i, (En i).mer = deckHom h (P.mer i) := fun i => by
    by_cases hi : a (P.comp i) = 0
    · rw [hEc i hi]
    · rw [hEa i hi]
  have hperm : ∀ φ i, ∃ j, (En j).carrier = deckHom h φ '' (En i).carrier ∧
      (En j).outer = (En i).outer ∧ (En j).inner = (En i).inner ∧
      (φ * P.mer i * φ⁻¹ = P.mer j ∨ φ * P.mer i * φ⁻¹ = (P.mer j)⁻¹) := fun φ i => by
    obtain ⟨l, hl, hconj⟩ := P.exists_conj φ i
    have hconj' : deckHom h φ * deckHom h (P.mer i) * (deckHom h φ)⁻¹ = deckHom h (P.mer l) ∨
        deckHom h φ * deckHom h (P.mer i) * (deckHom h φ)⁻¹ = (deckHom h (P.mer l))⁻¹ :=
      hconj.imp (fun e => by rw [← map_inv, ← map_mul, ← map_mul, e])
        (fun e => by rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, e])
    refine ⟨l, ?_, ?_, ?_, hconj⟩ <;> by_cases hi : a (P.comp i) = 0
    · rw [hEc i hi, hEc l (hl ▸ hi)]
      exact ((hk i hi).image_sublevel (hk l (hl ▸ hi)) hconj' c).symm
    · rw [hEa i hi, hEa l (hl ▸ hi)]
      set G := deckHom h φ
      set M := deckHom h (P.mer i)
      set N := deckHom h (P.mer l)
      have hfix : ∀ x, (G * M * G⁻¹) x = x ↔ N x = x := fun x => by
        rcases hconj' with e | e <;> rw [e]
        constructor <;> intro hx <;> conv_lhs => rw [← hx]
        · exact N.apply_inv_self x
        · exact N.inv_apply_self x
      ext x
      refine ⟨fun hx => ⟨G⁻¹ x, ?_, G.apply_inv_self x⟩, ?_⟩
      · have h1 := (hfix x).2 hx
        rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at h1
        exact G.injective (h1.trans (G.apply_inv_self x).symm)
      · rintro ⟨y, hy, rfl⟩
        refine (hfix _).1 ?_
        rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
        exact congrArg G hy
    · rw [hEc i hi, hEc l (hl ▸ hi)]
    · rw [hEa i hi, hEa l (hl ▸ hi)]
      simp [hl]
    · rw [hEc i hi, hEc l (hl ▸ hi)]
    · rw [hEa i hi, hEa l (hl ▸ hi)]
      simp [hl]
  refine ⟨En, t₁, δ, c, ⟨LiftedSpace.isDeveloping_extension (h := h) hdev, fun i => ?_,
    fun y hy => ?_, fun i j => ?_, ht₁, min_le_left _ _, fun i => ?_, fun i => ?_,
    fun i j hij u hu v hv => ?_⟩, hmer, hperm, fun i hi => by simp [hEa i hi],
    fun i hi => ⟨by rw [hEc i hi], by rw [hEc i hi], k i hi, hk i hi, by rw [hEc i hi]⟩⟩
  · by_cases hi : a (P.comp i) = 0
    · rw [hEc i hi]; exact hkEnd i hi c hc
    · rw [hEa i hi]; exact hAEnd i hi
  · obtain ⟨j, hj, hjy, -⟩ := hstab y hy
    exact ⟨j, by rw [hEa j hj]; exact hjy⟩
  · obtain ⟨l, hcar, hout, hin, hconj⟩ := hperm (P.mer i) j
    exact ⟨l, hcar.trans (by rw [hmer]), hout, hin,
      fun hij hlj => hij (P.eq_of_conj i j (by rwa [hlj] at hconj))⟩
  · by_cases hi : a (P.comp i) = 0
    · rw [hEc i hi]; show exp c / 2 ≤ _; linarith
    · rw [hEa i hi]; exact hsmall _
  · by_cases hi : a (P.comp i) = 0
    · rw [hEc i hi]; show exp c / 2 - 0 ≤ _; linarith
    · rw [hEa i hi]; show _ - _ ≤ _; rw [sub_self]; positivity
  · -- radii of the tubes
    have hRc : ∀ i (hi : a (P.comp i) = 0), (En i).radius t₁ ≤ c₀ - c := fun i hi => by
      refine EndData.radius_le (by rw [hEc i hi]; positivity) (by rw [hEc i hi]) ht₁ ?_
      rw [hEc i hi]
      show t₁ ≤ exp c / 2 * exp (c₀ - c) - 0 * _
      rw [zero_mul, sub_zero, div_mul_eq_mul_div, ← Real.exp_add,
        show c + (c₀ - c) = c₀ by ring]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hRa : ∀ i (hi : a (P.comp i) ≠ 0), (En i).radius t₁ ≤ r₀ := fun i hi => by
      refine EndData.radius_le (by rw [hEa i hi]; exact (hAEnd i hi).outer_pos)
        (by rw [hEa i hi]; exact (hAEnd i hi).inner_nonneg) ht₁ ?_
      rw [hEa i hi]
      show t₁ ≤ _ * exp r₀ - _ * exp (-r₀)
      refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
      have h1 := mul_le_mul_of_nonneg_right (hAle i hi) (Real.sinh_pos_iff.2 hr₀).le
      rw [Real.sinh_eq] at h1 ⊢
      linarith
    have hmix : ∀ i (hi : a (P.comp i) = 0) j (hj : a (P.comp j) ≠ 0)
        {u v : Completion (LiftedSpace h)}, u ∈ (En i).carrier → v ∈ (En j).carrier →
          (En i).radius t₁ + (En j).radius t₁ ≤ dist u v := fun i hi j hj u v hu hv => by
      rw [hEc i hi] at hu
      rw [hEa j hj] at hv
      have hu' : k i hi u ≤ c := hu
      have h1 := (hk i hi).le_dist_sing hX (fun x hx => (hktube i hi x hx).1)
        (hu'.trans (min_le_left _ _)) (P.mem_singularSet_of_fixed h hv)
      linarith [hRc i hi, hRa j hj, show r₀ ≤ δ / 2 from
        div_le_div_of_nonneg_right (min_le_left δ ρ) zero_le_two]
    by_cases hi : a (P.comp i) = 0 <;> by_cases hj : a (P.comp j) = 0
    · have hu' : k i hi u ≤ c := by rw [hEc i hi] at hu; exact hu
      have hv' : k j hj v ≤ c := by rw [hEc j hj] at hv; exact hv
      have h1 := (hk i hi).le_dist hX (hk j hj) (fun x hx hx' => hij <| by
        obtain ⟨-, q, hq, rfl⟩ := hktube i hi x hx
        obtain ⟨-, q', hq', rfl⟩ := hktube j hj x hx'
        rw [Completion.coe_injective (LiftedSpace h) (hq.trans hq'.symm)])
        (hu'.trans (min_le_left _ _)) (hv'.trans (min_le_left _ _))
      linarith [hRc i hi, hRc j hj]
    · exact hmix i hi j hj hu hv
    · rw [dist_comm, add_comm]; exact hmix j hj i hi hv hu
    · rw [hEa i hi] at hu
      rw [hEa j hj] at hv
      linarith [hRa i hi, hRa j hj, show r₀ ≤ ρ / 2 from
        div_le_div_of_nonneg_right (min_le_right δ ρ) zero_le_two, hgap i j hij u v hu hv]

end Periphery

end FundamentalShadowLink
