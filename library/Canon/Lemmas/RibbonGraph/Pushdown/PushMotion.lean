/-
The isotopy that pushes the coupons of a ribbon diagram down tubes.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Carry
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Pushing coupons down tubes

Let tubes with disjoint images, embedded in the open cube and orientation keeping, one for each
coupon of a diagram, carry the square of the coordinate plane `x = 0` to the coupon, and let the
vertical direction go up in them. Pushes inside the tubes are an isotopy of the diagram.

## Main results

* `RibbonGraphB.Diagram.exists_pushed`: the pushed diagram.
-/

open Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open CategoryTheory MonoidalCategory Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The tangent vector and the framing vector at a point of the figure of a diagram are
independent. -/
private theorem linearIndependent_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    LinearIndependent ℝ ![z.2.1, z.2.2.1] := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  have ho : a * outward (D.graph.dir r) ≠ 0 :=
    mul_ne_zero ha.ne' (by cases D.graph.dir r <;> norm_num [outward])
  have h := LinearIndependent.pair_iff.1 (D.framing_independent r s hs)
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  obtain ⟨h1, h2⟩ := h (x * (a * outward (D.graph.dir r)) + y * c) (y * b) (by
    rw [← hxy]
    simp only [smul_add, smul_smul, add_smul]
    abel)
  have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
  subst hy
  refine ⟨(mul_eq_zero.1 ?_).resolve_right ho, rfl⟩
  simpa using h1

/-- **Coupons are pushed down tubes by an isotopy.** Let `Φ c` be injective and orientation
keeping on an open set `Ω c`, with values in the open cube, carry the vertical direction to upward
vectors, and be the square of the coupon `c` on `{0} × [0, 1] × [0, 1]`, and let these images be
disjoint and meet no other coupon. Then the pushes with supports in the sets `Ω c` give a diagram
isomorphic to the given one, whose figure is the image of the figure. -/
theorem exists_pushed (E : Diagram A B)
    {Φ : Fin E.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {Ω : Fin E.graph.coupons → Set (ℝ × ℝ × ℝ)} (hΩ : ∀ c, IsOpen (Ω c))
    (hΦ : ∀ c, ContDiff ℝ ∞ (Φ c)) (hinj : ∀ c, InjOn (Φ c) (Ω c))
    (hcube : ∀ c, MapsTo (Φ c) (Ω c) openCube)
    (hdet : ∀ c, ∀ v ∈ Ω c, 0 < det3 (fderiv ℝ (Φ c) v (1, 0, 0)) (fderiv ℝ (Φ c) v (0, 1, 0))
      (fderiv ℝ (Φ c) v (0, 0, 1)))
    (hup : ∀ c, ∀ v ∈ Ω c, 0 < (fderiv ℝ (Φ c) v (0, 0, 1)).2.2)
    (hdisj : ∀ c c', c ≠ c' → Disjoint (Φ c '' Ω c) (Φ c' '' Ω c'))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, E.plaque c =ᶠ[𝓝 q] fun q => Φ c (0, q))
    (hmem : ∀ c, ∀ q ∈ unitSquare, ((0 : ℝ), q) ∈ Ω c)
    (P : Fin E.graph.coupons → PushSizes) {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ c, (P c).pushSupport ε ⊆ Ω c) :
    ∃ E' : Diagram A B, E.Isomorphic E' ∧
      E'.figure = E.figure.map (carryAll Φ Ω fun c => (P c).pushMap ε 1) := by
  set G : ℝ → Fin E.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun t c => (P c).pushMap ε t with hG
  set H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => carryAll Φ Ω (G t) with hH
  have hfix : ∀ t c, ∀ v ∈ Ω c, v ∉ (P c).pushSupport ε → G t c v = v :=
    fun t c v _ hv => (P c).pushMap_eq_self hε hv
  have himage : ∀ c, IsOpen (Φ c '' Ω c) := fun c => isOpen_iff_forall_mem_open.2 <| by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨O, inv, hO, hvO, -, -, hright⟩ := exists_inverse_near (hΩ c) (hΦ c) (hdet c) hv
    exact ⟨O, fun y hy => ⟨inv y, hright y hy⟩, hO, hvO⟩
  have himc : ∀ c, IsCompact (Φ c '' (P c).pushSupport ε) := fun c =>
    (P c).isCompact_pushSupport.image (hΦ c).continuous
  have hnear := carryAll_eventually (H := G) himage hdisj himc hL hfix
  -- smoothness
  have hone : ∀ c, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => carry (Φ c) (Ω c) (G z.1 c) z.2 :=
    fun c => contDiff_carry (hΩ c) (hΦ c) (hinj c) (hdet c) ((P c).contDiff_pushMap ε)
      (P c).isCompact_pushSupport (fun t => hfix t c) (hL c)
  have hsmooth : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 := by
    refine contDiff_iff_contDiffAt.2 fun ⟨t, p⟩ => ?_
    rcases hnear p with ⟨c, -, h⟩ | ⟨-, h⟩
    · exact (hone c).contDiffAt.congr_of_eventuallyEq
        ((continuous_snd.tendsto (t, p)).eventually h |>.mono fun z hz => hz z.1)
    · exact contDiffAt_snd.congr_of_eventuallyEq
        ((continuous_snd.tendsto (t, p)).eventually h |>.mono fun z hz => hz z.1)
  -- the push does not reach the faces
  set S : Set (ℝ × ℝ × ℝ) := ⋃ c, Φ c '' (P c).pushSupport ε with hS
  have hid : ∀ t, ∀ p ∉ S, H t p = p := fun t p hp =>
    carryAll_eq_self (hfix t) fun c hc => hp (mem_iUnion.2 ⟨c, hc⟩)
  have hScube : S ⊆ openCube := iUnion_subset fun c => by
    rintro _ ⟨v, hv, rfl⟩
    exact hcube c (hL c hv)
  have hout : ∀ t, ∀ p ∉ openCube, H t p = p := fun t p hp => hid t p fun h => hp (hScube h)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > (0 : ℝ), ∀ p ∈ S, δ < p.2.2 ∧ p.2.2 < 1 - δ := by
    have hSc : IsCompact S := isCompact_iUnion himc
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact hp.elim⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn h continuous_snd.snd.continuousOn
    obtain ⟨p₁, hp₁, hmax⟩ := hSc.exists_isMaxOn h continuous_snd.snd.continuousOn
    have h0 := hScube hp₀
    have h1 := hScube hp₁
    refine ⟨min p₀.2.2 (1 - p₁.2.2) / 2,
      half_pos (lt_min h0.2.1 (sub_pos.2 h1.2.2)), fun p hp => ?_⟩
    have e0 := (isMinOn_iff.1 hmin) p hp
    have e1 := (isMaxOn_iff.1 hmax) p hp
    have := min_le_left p₀.2.2 (1 - p₁.2.2)
    have := min_le_right p₀.2.2 (1 - p₁.2.2)
    have : 0 < min p₀.2.2 (1 - p₁.2.2) := lt_min h0.2.1 (sub_pos.2 h1.2.2)
    constructor <;> linarith
  -- the conditions at each time
  have hcond : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) E.support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ E.support, p ∈ openCube → H t p ∈ openCube) ∧
      (∀ z ∈ E.figure.1,
        LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (H t) (E.plaque c q) (1, 0, 0))
        (fderiv ℝ (H t) (E.plaque c q) (0, 1, 0)) (fderiv ℝ (H t) (E.plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (fderiv ℝ (H t) (E.plaque c q) (fderiv ℝ (E.plaque c) q (0, 1))).2.2 := by
    intro t ht
    have hmaps : ∀ c, MapsTo (G t c) (Ω c) (Ω c) := fun c => (P c).mapsTo_pushMap hε ht (hL c)
    have hpos : ∀ p, 0 < det3 (fderiv ℝ (H t) p (1, 0, 0)) (fderiv ℝ (H t) p (0, 1, 0))
        (fderiv ℝ (H t) p (0, 0, 1)) := fun p => by
      rcases hnear p with ⟨c, -, h⟩ | ⟨-, h⟩
      · have he : H t =ᶠ[𝓝 p] carry (Φ c) (Ω c) (G t c) := h.mono fun p' hp' => hp' t
        rw [he.fderiv_eq]
        exact det3_fderiv_carry_pos (hΩ c) (hΦ c) (hinj c) (hdet c) ((P c).contDiff_pushMap ε)
          (P c).isCompact_pushSupport (fun t => hfix t c) (hL c) (hmaps c)
          (fun v _ => (P c).det3_fderiv_pushMap_pos hε ht v) p
      · have he : H t =ᶠ[𝓝 p] id := h.mono fun p' hp' => hp' t
        rw [he.fderiv_eq, fderiv_id]
        simp [det3]
    refine ⟨(carryAll_injective hinj hdisj (fun c => ((P c).pushMap_injective hε ht).injOn)
        hmaps).injOn, ⟨δ, hδ, fun p hp => hid t p fun hp' => ?_⟩, fun p _ hp => ?_, fun z hz => ?_,
      fun c q _ => hpos _, fun c q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := hδ' p hp'
      rcases hp with hp | hp <;> linarith
    · by_cases hm : ∃ c, p ∈ Φ c '' Ω c
      · obtain ⟨c, v, hv, rfl⟩ := hm
        simp only [hH, carryAll_eq_carry hdisj (mem_image_of_mem (Φ c) hv),
          carry_apply (hinj c) hv]
        exact hcube c (hmaps c hv)
      · rwa [show H t p = p from dif_neg hm]
    · refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1
        (E.linearIndependent_of_mem_figure hz) x y (injective_of_det3_pos _ (hpos z.1) ?_)
      rwa [map_add, map_smul, map_smul, map_zero]
    · obtain ⟨d, hd, hGd'⟩ := (P c).exists_fderiv_pushMap_up hε ht hq
      have hΦd : Differentiable ℝ (Φ c) := (hΦ c).differentiable (by simp)
      have hv : Φ c (0, q) ∈ Φ c '' Ω c := mem_image_of_mem _ (hmem c q hq)
      have hev : H t =ᶠ[𝓝 (Φ c (0, q))] carry (Φ c) (Ω c) (G t c) :=
        Filter.eventually_of_mem ((himage c).mem_nhds hv) fun p hp => carryAll_eq_carry hdisj hp
      have h1 : fderiv ℝ (E.plaque c) q (0, 1) = fderiv ℝ (Φ c) (0, q) (0, 0, 1) := by
        rw [(hplaque c q hq).fderiv_eq]
        have hJ : HasFDerivAt (fun q : ℝ × ℝ => ((0 : ℝ), q))
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q :=
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).hasFDerivAt
        rw [show fderiv ℝ (fun q => Φ c (0, q)) q = _ from
          ((hΦd _).hasFDerivAt.comp q hJ).fderiv]
        simp
      have hc : DifferentiableAt ℝ (carry (Φ c) (Ω c) (G t c)) (Φ c (0, q)) :=
        (((hone c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
      have hGd : Differentiable ℝ (G t c) :=
        (((P c).contDiff_pushMap ε).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp)
      rw [h1, (hplaque c q hq).self_of_nhds, hev.fderiv_eq,
        fderiv_carry (hΩ c) (hΦ c) (hinj c) hGd (hmem c q hq) hc, hGd',
        show ((0 : ℝ), (0 : ℝ), d) = d • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul]
      exact mul_pos hd (hup c _ (hmaps c (hmem c q hq)))
  obtain ⟨hi, hf, hc, hs, hd, hu⟩ := hcond 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨E', hE'⟩ := E.exists_map (hsmooth.comp (contDiff_const.prodMk contDiff_id)) hi hf hc hs
    hd hu
  refine ⟨E', Relation.EqvGen.rel _ _ (isotopic_of_maps hsmooth ?_ hout hcond hE'), hE'⟩
  intro p
  by_cases hp : ∃ c, p ∈ Φ c '' Ω c
  · obtain ⟨c, v, hv, rfl⟩ := hp
    simp only [hH, carryAll_eq_carry hdisj (mem_image_of_mem (Φ c) hv), carry_apply (hinj c) hv,
      hG, (P c).pushMap_zero]
  · exact dif_neg hp

end Diagram

end RibbonGraphB

end
