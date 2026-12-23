/-
A diffeomorphism of a surface, made the identity near the boundary along a motion of the boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.StatementNotions.OpenModuli.CollarStraighten

/-!
# Straightening a diffeomorphism near the boundary

If a motion of the boundary of a compact oriented surface ends with a diffeomorphism of the surface,
then diffeomorphisms that begin with the identity undo it near the boundary. They move boundary
points back along the motion, up to homotopy, and fix the boundary points that do not move, with a
neighbourhood if nothing moves near them.

## Main results

* `StatementNotions.OpenModuli.exists_straightening`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : EuclideanHalfSpace 1 × Circle → S}

/-- A motion of the boundary turns a boundary circle by a continuous angle. -/
theorem exists_turning_angle (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    (hinj : Injective c) {h : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S} (hh : Continuous h)
    (h0 : ∀ x, h (0, x) = x) :
    ∃ θ : I × Circle → ℝ, Continuous θ ∧ (∀ y, θ (0, y) = 0) ∧
      (∀ y (b : (𝓡∂ 2).boundary S), (b : S) = c (halfLineMk 0, y) → ∀ t,
        (h (t, b) : S) = c (halfLineMk 0, Circle.exp (θ (t, y)) * y)) ∧
      ∀ y (b : (𝓡∂ 2).boundary S), (b : S) = c (halfLineMk 0, y) → (∀ t, h (t, b) = b) →
        ∀ t, θ (t, y) = 0 := by
  set e : Circle → (𝓡∂ 2).boundary S := fun y => ⟨c (halfLineMk 0, y), isBoundaryPoint_end hc y⟩
    with he
  have hec : Continuous e := (hc.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  have hei : Injective e := fun y y' h => congrArg Prod.snd (hinj (congrArg Subtype.val h))
  choose k hk using fun w : I × Circle => exists_eq_end hc (T := I)
    (k := fun t => (h (t, e w.2) : S))
    (continuous_subtype_val.comp (hh.comp (continuous_id.prodMk continuous_const)))
    (fun t => (h (t, e w.2)).2) (t₀ := 0) (y := w.2) (by rw [h0]) w.1
  have hk' : ∀ w, h (w.1, e w.2) = e (k w) := fun w => Subtype.ext (hk w)
  have hkc : Continuous k := by
    rw [(hec.isClosedEmbedding hei).isInducing.continuous_iff]
    exact (hh.comp (continuous_fst.prodMk (hec.comp continuous_snd))).congr hk'
  have hcov := Circle.isCoveringMap_exp
  let r : C(I × Circle, Circle) := ⟨fun w => k w * w.2⁻¹, hkc.mul continuous_snd.inv⟩
  have hr0 : ∀ y, r (0, y) = Circle.exp ((0 : C(Circle, ℝ)) y) := fun y => by
    have h1 : k (0, y) = y := hei ((hk' (0, y)).symm.trans (h0 _))
    show k (0, y) * y⁻¹ = Circle.exp 0
    rw [h1, mul_inv_cancel, Circle.exp_zero]
  set L := hcov.liftHomotopy r 0 hr0
  have hL : ∀ w, Circle.exp (L w) = k w * w.2⁻¹ := fun w =>
    congrFun (hcov.liftHomotopy_lifts r 0 hr0) w
  have hL0 : ∀ y, L (0, y) = 0 := fun y => hcov.liftHomotopy_zero r 0 hr0 y
  have hb : ∀ {y} {b : (𝓡∂ 2).boundary S}, (b : S) = c (halfLineMk 0, y) → b = e y :=
    fun h => Subtype.ext h
  refine ⟨L, L.continuous, hL0, fun y b hyb t => ?_, fun y b hyb hfix => ?_⟩
  · rw [hL, inv_mul_cancel_right, hb hyb]
    exact hk (t, y)
  · rw [hb hyb] at hfix
    refine congrFun (hcov.eq_of_comp_eq (g₁ := fun t => L (t, y)) (g₂ := fun _ => 0)
      (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun t => ?_) 0 (hL0 y))
    have h1 : k (t, y) = y := hei ((hk' (t, y)).symm.trans (hfix t))
    show Circle.exp (L (t, y)) = Circle.exp 0
    rw [hL, h1, mul_inv_cancel, Circle.exp_zero]

variable [CompactSpace S]

/-- **Straightening near the boundary.** -/
theorem exists_straightening [IsManifold (𝓡∂ 2) ∞ S] (o : Orientation (𝓡∂ 2) S)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {h : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S}
    (hh : Continuous h) (h0 : ∀ x, h (0, x) = x) (h1 : ∀ x, (h (1, x) : S) = φ x) :
    ∃ N : Move (𝓡∂ 2) ℝ S, (∀ x, N.toFun (0, x) = x) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, N.toFun (1, φ x) = x) ∧
      (∀ b : (𝓡∂ 2).boundary S, ∃ G : C(I × I, S),
        (∀ t : I, G (0, t) = N.toFun (t, h (t, b))) ∧ (∀ t, G (1, t) = b) ∧
        ∀ s, G (s, 0) = b ∧ G (s, 1) = b) ∧
      (∀ b : (𝓡∂ 2).boundary S, (∀ t, h (t, b) = b) → ∀ s, N.toFun (s, b) = b) ∧
      ∀ b ∈ (𝓡∂ 2).boundary S, (∀ᶠ x in 𝓝 b, φ x = x ∧
        ∀ (hx : x ∈ (𝓡∂ 2).boundary S) t, h (t, ⟨x, hx⟩) = ⟨x, hx⟩) →
          ∀ᶠ x in 𝓝 b, ∀ s, N.toFun (s, x) = x := by
  obtain ⟨c, hc, hinj, hdisj, hcover⟩ := exists_circle_collars o
  have := finite_connectedComponents_boundary (S := S)
  -- the motion turns the circles, and the diffeomorphism is its end
  choose θ hθ hθ0 hθh hθfix using fun i => exists_turning_angle (hc i) (hinj i) hh h0
  have hφc : ∀ i y, φ (c i (halfLineMk 0, y)) = c i (halfLineMk 0, Circle.exp (θ i (1, y)) * y) :=
    fun i y => (h1 ⟨_, isBoundaryPoint_end (hc i) y⟩).symm.trans (hθh i y _ rfl 1)
  choose N ε hε hN0 hN1 hNoff hNend hNfix using fun i =>
    exists_move_eq_self_near_end (hc i) (hinj i)
      (constMove (EuclideanSpace ℝ (Fin 0)) φ) (R := 1)
      (fun p x hp => by
        rw [Subsingleton.elim p 0, norm_zero] at hp
        exact (not_le.2 one_pos hp).elim)
      (v := fun w => θ i (1, w.2)) ((hθ i).comp (continuous_const.prodMk continuous_snd))
      fun _ => hφc i
  -- the straightenings of all circles act together
  obtain ⟨F, hF, hFoff⟩ := exists_move_of_disjoint hdisj (fun i => (N i).comap (fun s : ℝ => (s, 0))
    (contDiff_id.prodMk contDiff_const)) fun i s => hNoff i (s, 0)
  replace hF : ∀ i s z, F.toFun (s, c i z) = (N i).toFun ((s, 0), c i z) := fun i s z =>
    hF i s _ (mem_range_self z)
  have hnhds : ∀ i y {q : S → Prop}, (∀ᶠ x in 𝓝 (c i (halfLineMk 0, y)), q x) ↔
      ∀ᶠ z in 𝓝 (halfLineMk 0, y), q (c i z) := fun i y q => by
    rw [← (hc i).isLocalHomeomorph.map_nhds_eq, eventually_map]
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨F, fun x => ?_, fun b hb => ?_, fun b => ?_, fun b hfix s => ?_, fun b hb hev => ?_⟩
  · by_cases h : ∃ i, x ∈ range (c i)
    · obtain ⟨i, z, rfl⟩ := h
      exact (hF i 0 z).trans (hN0 i _ _)
    · exact hFoff 0 x (not_exists.1 h)
  · obtain ⟨i, y, rfl⟩ := hcover b hb
    have h2 : ∀ᶠ x in 𝓝 (c i (halfLineMk 0, y)), φ x ∈ range (c i) :=
      φ.continuous.continuousAt.preimage_mem_nhds
        ((hc i).isOpen_range.mem_nhds ⟨_, (hφc i y).symm⟩)
    rw [hnhds] at h2 ⊢
    have h3 : ∀ᶠ z : EuclideanHalfSpace 1 × Circle in 𝓝 (halfLineMk 0, y),
        halfLineCoord z.1 < ε i := (continuous_halfLineCoord.comp continuous_fst).continuousAt
      |>.eventually_lt_const (by rw [comp_apply, hzero]; exact hε i)
    filter_upwards [h2, h3] with z ⟨z', hz'⟩ hz
    rw [← hz', hF, hz']
    exact hN1 i 0 z hz
  · obtain ⟨i, y, hy⟩ := hcover b b.2
    set ρ : ℝ → ℝ := SmoothReparam.step 0 1 with hρ
    have hρ0 : ρ 0 = 0 := SmoothReparam.step_of_le zero_lt_one le_rfl
    have hρ1 : ρ 1 = 1 := SmoothReparam.step_of_ge zero_lt_one le_rfl
    have hend : ∀ s, F.toFun (s, c i (halfLineMk 0, Circle.exp (ρ s * θ i (1, y)) * y)) = b :=
      fun s => (hF i s _).trans ((hNend i s 0 y).trans hy)
    have hθi := hθ i
    have hρc : Continuous ρ := (SmoothReparam.contDiff_step 0 1).continuous
    refine ⟨⟨fun w => F.toFun (w.2, c i (halfLineMk 0, Circle.exp ((1 - w.1) * θ i (w.2, y) +
      w.1 * (ρ w.2 * θ i (1, y))) * y)), F.contMDiff_toFun.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk ((hc i).contMDiff.continuous.comp
          (continuous_const.prodMk (by fun_prop))))⟩, fun t => ?_, fun t => ?_,
      fun s => ⟨?_, ?_⟩⟩ <;> rw [ContinuousMap.coe_mk]
    · rw [hθh i y b hy.symm t]
      simp
    · simpa using hend t
    · simpa [hρ0, hθ0] using hend 0
    · simpa [hρ1, ← add_mul] using hend 1
  · obtain ⟨i, y, hy⟩ := hcover b b.2
    have h2 := hNend i s 0 y
    rw [hθfix i y b hy.symm hfix 1, mul_zero, Circle.exp_zero, one_mul] at h2
    rw [← hy, hF, h2]
  · obtain ⟨i, y, rfl⟩ := hcover b hb
    rw [hnhds] at hev ⊢
    filter_upwards [eventually_forall_le hev] with z hz s
    rw [hF]
    refine hNfix i 0 z.1 z.2 (hθfix i z.2 ⟨_, isBoundaryPoint_end (hc i) z.2⟩ rfl
      (fun t => (hz (halfLineMk 0) (hzero.trans_le (halfLineCoord_nonneg _))).2 _ t) 1)
      (fun t ht => (hz t ht).1) s

end StatementNotions.OpenModuli
