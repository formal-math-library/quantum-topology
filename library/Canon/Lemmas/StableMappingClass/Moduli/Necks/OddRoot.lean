/-
The odd square root on a double cover of a disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.FiniteCover

/-!
# The square root separating the sheets of a double cover

On a double cover `F` of a disc with simple critical values `c` there is a holomorphic function
`W` with `W ^ 2 = ∏ (F - c)` that takes different values at two points of one fibre.  It is built
from square roots over small discs, two of which agree or differ by a sign over their common
part, so that they fit together as the disc grows.

## Main results

* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_isOddRoot`: the square root exists.
-/

open Set Metric Filter Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

variable {X : Type*} {F : X → ℂ} {P : Finset X}

/-- The polynomial whose zeros are the values of `F` at the points of `P`. -/
def branchProd (F : X → ℂ) (P : Finset X) (z : ℂ) : ℂ :=
  ∏ x ∈ P, (z - F x)

theorem differentiable_branchProd (F : X → ℂ) (P : Finset X) :
    Differentiable ℂ (branchProd F P) := by
  unfold branchProd
  fun_prop

theorem branchProd_eq_zero_iff {z : ℂ} : branchProd F P z = 0 ↔ z ∈ F '' (P : Set X) := by
  simp [branchProd, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := z)]

variable [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X} {U V V' : Set ℂ}
  {W W' : X → ℂ}

/-- The function `W` over the part `V` of the values is holomorphic, squares to the polynomial of
the critical values at `F`, and together with `F` it separates the points. -/
structure IsOddRoot (F : X → ℂ) (S : Set X) (P : Finset X) (V : Set ℂ) (W : X → ℂ) : Prop where
  /-- The root is holomorphic over `V`. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) W (S ∩ F ⁻¹' V)
  /-- It squares to the polynomial of the critical values. -/
  sq_eq : ∀ x ∈ S ∩ F ⁻¹' V, W x ^ 2 = branchProd F P (F x)
  /-- With the function it separates points. -/
  injOn : InjOn (fun x => (F x, W x)) (S ∩ F ⁻¹' V)

namespace IsOddRoot

omit [RiemannSurface X] in
theorem mono (h : IsOddRoot F S P V W) (hVV : V' ⊆ V) : IsOddRoot F S P V' W where
  mdifferentiableOn := h.mdifferentiableOn.mono (inter_subset_inter_right _ (preimage_mono hVV))
  sq_eq x hx := h.sq_eq x ⟨hx.1, hVV hx.2⟩
  injOn := h.injOn.mono (inter_subset_inter_right _ (preimage_mono hVV))

omit [RiemannSurface X] in
theorem neg (h : IsOddRoot F S P V W) : IsOddRoot F S P V (fun x => -W x) where
  mdifferentiableOn := h.mdifferentiableOn.neg
  sq_eq x hx := by rw [neg_sq, h.sq_eq x hx]
  injOn x hx y hy he := h.injOn hx hy <| by
    simp only [Prod.mk.injEq, neg_inj] at he ⊢
    exact he

omit [RiemannSurface X] in
theorem ne_zero (h : IsOddRoot F S P V W) {x : X} (hx : x ∈ S ∩ F ⁻¹' V)
    (hxP : F x ∉ F '' (P : Set X)) : W x ≠ 0 := fun h0 =>
  hxP (branchProd_eq_zero_iff.1 (by rw [← h.sq_eq x hx, h0, zero_pow two_ne_zero]))

omit [RiemannSurface X] in
theorem eq_neg_of_ne (h : IsOddRoot F S P V W) {x y : X} (hx : x ∈ S ∩ F ⁻¹' V)
    (hy : y ∈ S ∩ F ⁻¹' V) (hF : F x = F y) (hne : x ≠ y) : W y = -W x := by
  have hsq : W y ^ 2 = W x ^ 2 := by rw [h.sq_eq x hx, h.sq_eq y hy, hF]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left fun e =>
    hne (h.injOn hx hy (Prod.ext hF e.symm))

omit [RiemannSurface X] in
/-- Two roots that agree at a point that is not over a critical value agree near it. -/
theorem isOpen_setOf_eq (h : IsOddRoot F S P V W) (h' : IsOddRoot F S P V W')
    (hF : IsFiniteCover F S U P 2) (hV : IsOpen V) :
    IsOpen {x ∈ S ∩ F ⁻¹' (V \ F '' (P : Set X)) | W x = W' x} := by
  have ho : IsOpen (S ∩ F ⁻¹' (V \ F '' (P : Set X))) :=
    hF.mdifferentiableOn.continuousOn.isOpen_inter_preimage hF.isOpen
      (hV.sdiff (P.finite_toSet.image F).isClosed)
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, heq⟩
  have hx' : x ∈ S ∩ F ⁻¹' V := ⟨hx.1, hx.2.1⟩
  have hsub : S ∩ F ⁻¹' (V \ F '' (P : Set X)) ⊆ S ∩ F ⁻¹' V := fun y hy => ⟨hy.1, hy.2.1⟩
  have hne : W x + W' x ≠ 0 := by
    rw [← heq, ← two_mul]
    exact mul_ne_zero two_ne_zero (h.ne_zero hx' hx.2.2)
  have hc : ContinuousAt (fun y => W y + W' y) x :=
    ((h.mdifferentiableOn.continuousOn.mono hsub).continuousAt (ho.mem_nhds hx)).add
      ((h'.mdifferentiableOn.continuousOn.mono hsub).continuousAt (ho.mem_nhds hx))
  filter_upwards [ho.mem_nhds hx, hc.eventually_ne hne] with y hy hy2
  refine ⟨hy, (mul_eq_zero.1 ?_).elim sub_eq_zero.1 fun e => absurd e hy2⟩
  linear_combination h.sq_eq y (hsub hy) - h'.sq_eq y (hsub hy)

/-- Two roots over a convex open set agree or differ by the sign. -/
theorem eqOn_or_eqOn_neg (h : IsOddRoot F S P V W) (h' : IsOddRoot F S P V W')
    (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U) (hV : IsOpen V)
    (hVc : Convex ℝ V) (hVU : V ⊆ U) :
    EqOn W W' (S ∩ F ⁻¹' V) ∨ EqOn W (fun x => -W' x) (S ∩ F ⁻¹' V) := by
  have hP : ∀ T ⊆ S ∩ F ⁻¹' (V \ F '' (P : Set X)), IsOpen T → IsOpen (F '' T) :=
    fun T hT ho => hF.isOpen_image ho (fun x hx => (hT hx).1)
      (disjoint_left.2 fun x hx hxP => (hT hx).2.2 (mem_image_of_mem F hxP))
  have hop₁ := hP _ (fun x hx => hx.1) (h.isOpen_setOf_eq h' hF hV)
  have hop₂ := hP _ (fun x hx => hx.1) (h.isOpen_setOf_eq h'.neg hF hV)
  set T₁ := {x ∈ S ∩ F ⁻¹' (V \ F '' (P : Set X)) | W x = W' x}
  set T₂ := {x ∈ S ∩ F ⁻¹' (V \ F '' (P : Set X)) | W x = -W' x}
  have hmem : ∀ x ∈ S ∩ F ⁻¹' (V \ F '' (P : Set X)), x ∈ T₁ ∨ x ∈ T₂ := fun x hx =>
    (sq_eq_sq_iff_eq_or_eq_neg.1 ((h.sq_eq x ⟨hx.1, hx.2.1⟩).trans
      (h'.sq_eq x ⟨hx.1, hx.2.1⟩).symm)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  have hdisj : ∀ x ∈ T₁, ∀ y ∈ T₂, F x ≠ F y := by
    intro x hx y hy he
    have hx' : x ∈ S ∩ F ⁻¹' V := ⟨hx.1.1, hx.1.2.1⟩
    have hy' : y ∈ S ∩ F ⁻¹' V := ⟨hy.1.1, hy.1.2.1⟩
    have h0 := h.ne_zero hx' hx.1.2.2
    obtain rfl | hne := eq_or_ne x y
    · exact h0 (by linear_combination (hx.2 + hy.2) / 2)
    · have h1 := h.eq_neg_of_ne hx' hy' he hne
      have h2 := h'.eq_neg_of_ne hx' hy' he hne
      exact h0 (by linear_combination (hx.2 - hy.2 + h1 + h2) / 2)
  have hcov : V \ F '' (P : Set X) ⊆ F '' T₁ ∪ F '' T₂ := fun z hz => by
    obtain ⟨a, b, -, hab⟩ := hF.fibre_eq_pair hU hUc (hVU hz.1) hz.2
    have ha : a ∈ S ∩ F ⁻¹' {z} := by rw [hab]; exact mem_insert _ _
    exact (hmem a ⟨ha.1, by rw [mem_preimage, ha.2]; exact hz⟩).imp (fun h => ⟨a, h, ha.2⟩)
      (fun h => ⟨a, h, ha.2⟩)
  have hcrit : ∀ x ∈ S ∩ F ⁻¹' V, F x ∈ F '' (P : Set X) → W x = 0 ∧ W' x = 0 :=
    fun x hx hxP => ⟨pow_eq_zero_iff two_ne_zero |>.1
      ((h.sq_eq x hx).trans (branchProd_eq_zero_iff.2 hxP)), pow_eq_zero_iff two_ne_zero |>.1
      ((h'.sq_eq x hx).trans (branchProd_eq_zero_iff.2 hxP))⟩
  obtain h1 | h2 := isPreconnected_iff_subset_of_disjoint.1
    (isPreconnected_sdiff_finite hVc hV (P.finite_toSet.image F)) _ _ hop₁ hop₂ hcov
    (eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨-, ⟨x, hx, rfl⟩, y, hy, he⟩ := hz
      exact hdisj x hx y hy he.symm)
  · refine Or.inl fun x hx => ?_
    by_cases hxP : F x ∈ F '' (P : Set X)
    · rw [(hcrit x hx hxP).1, (hcrit x hx hxP).2]
    · obtain ⟨y, hy, he⟩ := h1 ⟨hx.2, hxP⟩
      exact ((hmem x ⟨hx.1, hx.2, hxP⟩).resolve_right fun hx2 => hdisj y hy x hx2 he).2
  · refine Or.inr fun x hx => ?_
    by_cases hxP : F x ∈ F '' (P : Set X)
    · simp [(hcrit x hx hxP).1, (hcrit x hx hxP).2]
    · obtain ⟨y, hy, he⟩ := h2 ⟨hx.2, hxP⟩
      exact ((hmem x ⟨hx.1, hx.2, hxP⟩).resolve_left fun hx1 => hdisj x hx1 y hy he.symm).2

/-- Two roots over a convex open set that agree over a non-empty open part of it are equal. -/
theorem eqOn_of_eqOn (h : IsOddRoot F S P V W) (h' : IsOddRoot F S P V W')
    (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U) (hV : IsOpen V)
    (hVc : Convex ℝ V) (hVU : V ⊆ U) {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOV : O ⊆ V) (he : EqOn W W' (S ∩ F ⁻¹' O)) : EqOn W W' (S ∩ F ⁻¹' V) := by
  refine (h.eqOn_or_eqOn_neg h' hF hU hUc hV hVc hVU).resolve_right fun hneg => ?_
  obtain ⟨z, hz, hzP⟩ := ((infinite_of_mem_nhds hOne.some (hO.mem_nhds hOne.some_mem)).sdiff
    (P.finite_toSet.image F)).nonempty
  obtain ⟨a, b, -, hab⟩ := hF.fibre_eq_pair hU hUc (hVU (hOV hz)) hzP
  have ha : a ∈ S ∩ F ⁻¹' {z} := by rw [hab]; exact mem_insert _ _
  have haO : a ∈ S ∩ F ⁻¹' O := ⟨ha.1, by rw [mem_preimage, ha.2]; exact hz⟩
  have haV : a ∈ S ∩ F ⁻¹' V := ⟨haO.1, hOV haO.2⟩
  refine h.ne_zero haV (by rw [show F a = z from ha.2]; exact hzP) ?_
  linear_combination (he haO + hneg haV) / 2

end IsOddRoot

namespace IsFiniteCover

/-- A root exists over a small disc about each value. -/
theorem exists_isOddRoot_ball (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U)
    {z : ℂ} (hz : z ∈ U) : ∃ δ > 0, ball z δ ⊆ U ∧ ∃ W, IsOddRoot F S P (ball z δ) W := by
  by_cases hzP : z ∈ F '' (P : Set X)
  · -- over a critical value the coordinate at the critical point gives the root
    classical
    obtain ⟨x, hx, rfl⟩ := hzP
    obtain ⟨-, N, ζ, hNo, hxN, hNS, hζ, hinj, hζ0, hsq⟩ := hF.exists_square hU hUc le_rfl hx
    have hfib : S ∩ F ⁻¹' {F x} ⊆ N := by
      rw [hF.fibre_eq_singleton hU hUc hx]
      exact singleton_subset_iff.2 hxN
    obtain ⟨δ₁, hδ₁, hδ₁U, hδ₁N⟩ := hF.exists_ball_subset hU hz hNo hfib
    have hG0 : branchProd F (P.erase x) (F x) ≠ 0 := fun h0 => by
      obtain ⟨y, hy, hyx⟩ := branchProd_eq_zero_iff.1 h0
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      exact hy.1 (hF.injOn_critical hU hUc hy.2 hx hyx)
    obtain ⟨δ, hδ, hδsub, r, hrd, hr⟩ := exists_root two_ne_zero isOpen_ball (mem_ball_self hδ₁)
      (differentiable_branchProd F (P.erase x)).differentiableOn hG0
    have hsubN : S ∩ F ⁻¹' ball (F x) δ ⊆ N := fun y hy => hδ₁N ⟨hy.1, hδsub hy.2⟩
    refine ⟨δ, hδ, hδsub.trans hδ₁U, fun y => ζ y * r (F y), ?_, fun y hy => ?_, ?_⟩
    · exact (hζ.mono hsubN).mul ((mdifferentiableOn_iff_differentiableOn.2 hrd).comp
        (hF.mdifferentiableOn.mono inter_subset_left) fun y hy => hy.2)
    · rw [mul_pow, (hr _ hy.2).1, branchProd, branchProd,
        ← Finset.mul_prod_erase P _ hx, hsq y (hsubN hy), add_sub_cancel_left]
    · intro y hy y' hy' he
      simp only [Prod.mk.injEq] at he
      rw [he.1] at he
      exact hinj (hsubN hy) (hsubN hy') (mul_right_cancel₀ (hr _ hy'.2).2 he.2)
  · -- over a regular value the two sheets take the two square roots
    obtain ⟨a, b, hab, hfib⟩ := hF.fibre_eq_pair hU hUc hz hzP
    have ha : a ∈ S ∩ F ⁻¹' {z} := by rw [hfib]; exact mem_insert _ _
    have hb : b ∈ S ∩ F ⁻¹' {z} := by rw [hfib]; exact mem_insert_of_mem _ rfl
    obtain ⟨Na, hNa, hinja⟩ := hF.exists_injOn a ha.1 fun h => hzP ⟨a, h, ha.2⟩
    obtain ⟨Nb, hNb, hinjb⟩ := hF.exists_injOn b hb.1 fun h => hzP ⟨b, h, hb.2⟩
    obtain ⟨Da, Db, hDa, hDb, haD, hbD, hd⟩ := t2_separation hab
    obtain ⟨Va, hVa, hVao, haV⟩ := mem_nhds_iff.1 (inter_mem hNa (hDa.mem_nhds haD))
    obtain ⟨Vb, hVb, hVbo, hbV⟩ := mem_nhds_iff.1 (inter_mem hNb (hDb.mem_nhds hbD))
    have hdis : Disjoint Va Vb :=
      hd.mono (fun y hy => (hVa hy).2) fun y hy => (hVb hy).2
    obtain ⟨δ₁, hδ₁, hδ₁U, hδ₁N⟩ := hF.exists_ball_subset hU hz (hVao.union hVbo)
      (by rw [hfib]; simp [insert_subset_iff, haV, hbV])
    have hq0 : branchProd F P z ≠ 0 := fun h0 => hzP (branchProd_eq_zero_iff.1 h0)
    obtain ⟨δ, hδ, hδsub, r, hrd, hr⟩ := exists_root two_ne_zero isOpen_ball (mem_ball_self hδ₁)
      (differentiable_branchProd F P).differentiableOn hq0
    have hsub : S ∩ F ⁻¹' ball z δ ⊆ Va ∪ Vb := fun y hy => hδ₁N ⟨hy.1, hδsub hy.2⟩
    have hrF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => r (F y)) (S ∩ F ⁻¹' ball z δ) :=
      (mdifferentiableOn_iff_differentiableOn.2 hrd).comp
        (hF.mdifferentiableOn.mono inter_subset_left) fun y hy => hy.2
    classical
    refine ⟨δ, hδ, hδsub.trans hδ₁U, fun y => if y ∈ Va then r (F y) else -r (F y),
      fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rcases hsub hy with hyV | hyV
      · refine (hrF y hy).congr_of_eventuallyEq ?_ (by simp [hyV])
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVao.mem_nhds hyV)] with w hw
        simp [hw]
      · refine (hrF.neg y hy).congr_of_eventuallyEq ?_
          (by simp [disjoint_right.1 hdis hyV])
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVbo.mem_nhds hyV)] with w hw
        simp [disjoint_right.1 hdis hw]
    · split_ifs
      · exact (hr _ hy.2).1
      · rw [neg_sq, (hr _ hy.2).1]
    · intro y hy y' hy' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      have hr0 := (hr _ hy'.2).2
      rw [he1] at he2
      by_cases hya : y ∈ Va <;> by_cases hya' : y' ∈ Va <;> simp only [hya, hya', if_true,
        if_false] at he2
      · exact hinja (hVa hya).1 (hVa hya').1 he1
      · exact absurd (self_eq_neg.1 he2) hr0
      · exact absurd (neg_eq_self.1 he2) hr0
      · exact hinjb (hVb ((hsub hy).resolve_left hya)).1
          (hVb ((hsub hy').resolve_left hya')).1 he1

/-- A root over a disc extends over a slightly larger concentric disc, once there are roots over
discs of a fixed radius about the points of its boundary circle. -/
theorem exists_isOddRoot_grow (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U)
    {m : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hloc : ∀ c ∈ sphere m r, ball c δ ⊆ U ∧ ∃ W, IsOddRoot F S P (ball c δ) W)
    (hW : IsOddRoot F S P (ball m r) W) :
    ∃ W', IsOddRoot F S P (ball m (r + δ / 2)) W' ∧ EqOn W' W (S ∩ F ⁻¹' ball m r) := by
  have hmeet : ∀ c ∈ sphere m r, (ball c δ ∩ ball m r).Nonempty := fun c hc => by
    have hc' : c ∈ closure (ball m r) := by
      rw [closure_ball m hr.ne']
      exact sphere_subset_closedBall hc
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hc' δ hδ
    exact ⟨w, by rwa [mem_ball, dist_comm], hw⟩
  have hloc' : ∀ c ∈ sphere m r, ∃ Wc, IsOddRoot F S P (ball c δ) Wc ∧
      EqOn Wc W (S ∩ F ⁻¹' (ball c δ ∩ ball m r)) := by
    intro c hc
    obtain ⟨hcU, Wc, hWc⟩ := hloc c hc
    rcases (hWc.mono inter_subset_left).eqOn_or_eqOn_neg (hW.mono inter_subset_right) hF hU hUc
      (isOpen_ball.inter isOpen_ball) ((convex_ball c δ).inter (convex_ball m r))
      (inter_subset_left.trans hcU) with he | he
    · exact ⟨Wc, hWc, he⟩
    · exact ⟨fun x => -Wc x, hWc.neg, fun x hx => by simp [he hx]⟩
  choose! R hR hReq using hloc'
  -- two of the roots about the circle agree where both are defined
  have hcompat : ∀ c ∈ sphere m r, ∀ c' ∈ sphere m r,
      EqOn (R c) (R c') (S ∩ F ⁻¹' (ball c δ ∩ ball c' δ)) := by
    intro c hc c' hc'
    obtain h0 | ⟨w, hw⟩ := (ball c δ ∩ ball c' δ).eq_empty_or_nonempty
    · simp [h0]
    have hcc : dist c c' < 2 * δ := by
      linarith [dist_triangle_right c c' w, mem_ball'.1 hw.1, mem_ball'.1 hw.2]
    have hmid : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c' ∈ closure (ball m r) := by
      rw [closure_ball m hr.ne']
      exact convex_closedBall m r (sphere_subset_closedBall hc) (sphere_subset_closedBall hc')
        (by norm_num) (by norm_num) (by norm_num)
    have hboth : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c' ∈ ball c δ ∩ ball c' δ := by
      constructor <;> rw [mem_ball, dist_eq_norm, real_smul, real_smul]
      · rw [show ((1 / 2 : ℝ) : ℂ) * c + ((1 / 2 : ℝ) : ℂ) * c' - c = (c' - c) / 2 by
          push_cast; ring, norm_div, RCLike.norm_two, ← dist_eq_norm, dist_comm]
        linarith
      · rw [show ((1 / 2 : ℝ) : ℂ) * c + ((1 / 2 : ℝ) : ℂ) * c' - c' = (c - c') / 2 by
          push_cast; ring, norm_div, RCLike.norm_two, ← dist_eq_norm]
        linarith
    obtain ⟨v, hv, hvr⟩ := mem_closure_iff.1 hmid _ (isOpen_ball.inter isOpen_ball) hboth
    refine ((hR c hc).mono inter_subset_left).eqOn_of_eqOn
      ((hR c' hc').mono inter_subset_right) hF hU hUc (isOpen_ball.inter isOpen_ball)
      ((convex_ball c δ).inter (convex_ball c' δ)) (inter_subset_left.trans (hloc c hc).1)
      (O := ball c δ ∩ ball c' δ ∩ ball m r) ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
      ⟨v, hv, hvr⟩ inter_subset_left fun x hx => ?_
    rw [hReq c hc ⟨hx.1, hx.2.1.1, hx.2.2⟩, hReq c' hc' ⟨hx.1, hx.2.1.2, hx.2.2⟩]
  -- radial projection to the circle
  set π : ℂ → ℂ := fun z => m + (r / ‖z - m‖ : ℝ) • (z - m) with hπdef
  have hπ : ∀ z : ℂ, r ≤ dist z m → dist z m < r + δ / 2 →
      π z ∈ sphere m r ∧ z ∈ ball (π z) δ := by
    intro z hz1 hz2
    rw [dist_eq_norm] at hz1 hz2
    have hpos : 0 < ‖z - m‖ := hr.trans_le hz1
    constructor
    · rw [mem_sphere, dist_eq_norm, hπdef, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    · rw [mem_ball, dist_eq_norm, hπdef, ← sub_sub, show z - m - (r / ‖z - m‖ : ℝ) • (z - m) =
        (1 - r / ‖z - m‖ : ℝ) • (z - m) by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hpos]; exact hz1), sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']
      linarith
  classical
  set W' : X → ℂ := fun x => if dist (F x) m < r then W x else R (π (F x)) x with hW'def
  have hloc'' : ∀ c ∈ sphere m r,
      EqOn W' (R c) (S ∩ F ⁻¹' (ball c δ ∩ ball m (r + δ / 2))) := by
    intro c hc x hx
    simp only [hW'def]
    split_ifs with hlt
    · exact (hReq c hc ⟨hx.1, hx.2.1, hlt⟩).symm
    · obtain ⟨h1, h2⟩ := hπ (F x) (not_lt.1 hlt) hx.2.2
      exact hcompat _ h1 c hc ⟨hx.1, h2, hx.2.1⟩
  have hin : EqOn W' W (S ∩ F ⁻¹' ball m r) := fun x hx => if_pos hx.2
  have hopen : ∀ O : Set ℂ, IsOpen O → IsOpen (S ∩ F ⁻¹' O) := fun O hO =>
    hF.mdifferentiableOn.continuousOn.isOpen_inter_preimage hF.isOpen hO
  refine ⟨W', ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy he => ?_⟩, hin⟩
  · by_cases hlt : dist (F x) m < r
    · refine ((((hW.mdifferentiableOn x ⟨hx.1, hlt⟩).mdifferentiableAt
        ((hopen _ isOpen_ball).mem_nhds ⟨hx.1, hlt⟩)).congr_of_eventuallyEq
        ?_)).mdifferentiableWithinAt
      filter_upwards [(hopen _ isOpen_ball).mem_nhds ⟨hx.1, hlt⟩] with y hy
      exact hin hy
    · obtain ⟨h1, h2⟩ := hπ (F x) (not_lt.1 hlt) hx.2
      refine (((((hR _ h1).mdifferentiableOn x ⟨hx.1, h2⟩).mdifferentiableAt
        ((hopen _ isOpen_ball).mem_nhds ⟨hx.1, h2⟩)).congr_of_eventuallyEq
        ?_)).mdifferentiableWithinAt
      filter_upwards [(hopen _ (isOpen_ball.inter isOpen_ball)).mem_nhds ⟨hx.1, h2, hx.2⟩]
        with y hy
      exact hloc'' _ h1 hy
  · by_cases hlt : dist (F x) m < r
    · rw [hin ⟨hx.1, hlt⟩, hW.sq_eq x ⟨hx.1, hlt⟩]
    · obtain ⟨h1, h2⟩ := hπ (F x) (not_lt.1 hlt) hx.2
      rw [hloc'' _ h1 ⟨hx.1, h2, hx.2⟩, (hR _ h1).sq_eq x ⟨hx.1, h2⟩]
  · simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    by_cases hlt : dist (F x) m < r
    · have hlt' : dist (F y) m < r := he1 ▸ hlt
      rw [hin ⟨hx.1, hlt⟩, hin ⟨hy.1, hlt'⟩] at he2
      exact hW.injOn ⟨hx.1, hlt⟩ ⟨hy.1, hlt'⟩ (Prod.ext he1 he2)
    · obtain ⟨h1, h2⟩ := hπ (F x) (not_lt.1 hlt) hx.2
      have h2' : F y ∈ ball (π (F x)) δ := he1 ▸ h2
      rw [hloc'' _ h1 ⟨hx.1, h2, hx.2⟩, hloc'' _ h1 ⟨hy.1, h2', hy.2⟩] at he2
      exact (hR _ h1).injOn ⟨hx.1, h2⟩ ⟨hy.1, h2'⟩ (Prod.ext he1 he2)

/-- On a double cover of a disc the separating square root exists. -/
theorem exists_isOddRoot {m : ℂ} {ρ : ℝ} (hF : IsFiniteCover F S (ball m ρ) P 2) (hρ : 0 < ρ) :
    ∃ W, IsOddRoot F S P (ball m ρ) W := by
  have hUc := convex_ball m ρ
  choose! d hd hdU hdW using fun z (hz : z ∈ ball m ρ) =>
    hF.exists_isOddRoot_ball isOpen_ball hUc hz
  obtain ⟨W₀, hW₀⟩ := hdW m (mem_ball_self hρ)
  have hm : m ∈ ball m ρ := mem_ball_self hρ
  set a := min (d m) ρ
  have ha : 0 < a := lt_min (hd m hm) hρ
  have hgrow : ∀ r, a ≤ r → r < ρ →
      ∃ W, IsOddRoot F S P (ball m r) W ∧ EqOn W W₀ (S ∩ F ⁻¹' ball m a) := by
    intro r har hrρ
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall m r)
      (c := fun z : closedBall m r => ball (z : ℂ) (d z)) (fun _ => isOpen_ball)
      fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hd z (closedBall_subset_ball hrρ hz))⟩
    have hstep : ∀ n : ℕ, ∃ W, IsOddRoot F S P (ball m (min r (a + n * (δ / 2)))) W ∧
        EqOn W W₀ (S ∩ F ⁻¹' ball m a) := by
      intro n
      induction n with
      | zero =>
        exact ⟨W₀, hW₀.mono (ball_subset_ball (by simp [har, a])), fun x _ => rfl⟩
      | succ n ih =>
        obtain ⟨W, hW, hWe⟩ := ih
        set r' := min r (a + n * (δ / 2))
        have har' : a ≤ r' := le_min har (le_add_of_nonneg_right (by positivity))
        obtain ⟨W', hW', he⟩ := hF.exists_isOddRoot_grow isOpen_ball hUc (ha.trans_le har') hδ
          (fun c hc => by
            obtain ⟨i, hi⟩ := hleb c ((closedBall_subset_closedBall (min_le_left _ _))
              (sphere_subset_closedBall hc))
            have hiU := closedBall_subset_ball hrρ i.2
            obtain ⟨V, hV⟩ := hdW i hiU
            exact ⟨hi.trans (hdU i hiU), V, hV.mono hi⟩) hW
        refine ⟨W', hW'.mono (ball_subset_ball ?_), fun x hx => ?_⟩
        · push_cast
          rcases min_choice r (a + n * (δ / 2)) with h | h <;>
          · change _ ≤ min r (a + n * (δ / 2)) + δ / 2
            rw [h]
            first
              | exact (min_le_left _ _).trans (by linarith)
              | exact (min_le_right _ _).trans (by linarith)
        · rw [he ⟨hx.1, ball_subset_ball har' hx.2⟩]
          exact hWe hx
    obtain ⟨n, hn⟩ := exists_nat_ge ((r - a) / (δ / 2))
    obtain ⟨W, hW, hWe⟩ := hstep n
    rw [div_le_iff₀ (half_pos hδ)] at hn
    rw [min_eq_left (by linarith)] at hW
    exact ⟨W, hW, hWe⟩
  choose! G hG hGe using hgrow
  -- the roots over the smaller discs agree where both are defined
  have hagree : ∀ r s, a ≤ r → r ≤ s → s < ρ → EqOn (G s) (G r) (S ∩ F ⁻¹' ball m r) := by
    intro r s har hrs hs
    refine ((hG s (har.trans hrs) hs).mono (ball_subset_ball hrs)).eqOn_of_eqOn
      (hG r har (hrs.trans_lt hs)) hF isOpen_ball hUc isOpen_ball (convex_ball m r)
      (ball_subset_ball (hrs.trans hs.le)) isOpen_ball (nonempty_ball.2 ha)
      (ball_subset_ball har) fun x hx => ?_
    rw [hGe s (har.trans hrs) hs hx, hGe r har (hrs.trans_lt hs) hx]
  by_cases haρ : a = ρ
  · exact ⟨W₀, hW₀.mono (ball_subset_ball (haρ ▸ min_le_left _ _))⟩
  have haρ' : a < ρ := (min_le_right _ _).lt_of_ne haρ
  set rad : X → ℝ := fun x => max a ((dist (F x) m + ρ) / 2)
  have hrad : ∀ x ∈ S ∩ F ⁻¹' ball m ρ, a ≤ rad x ∧ rad x < ρ ∧ dist (F x) m < rad x := by
    intro x hx
    have : dist (F x) m < ρ := hx.2
    exact ⟨le_max_left _ _, max_lt haρ' (by linarith), lt_max_of_lt_right (by linarith)⟩
  have hval : ∀ x ∈ S ∩ F ⁻¹' ball m ρ, ∀ r, a ≤ r → r < ρ → dist (F x) m < r →
      G (rad x) x = G r x := by
    intro x hx r har hrρ hxr
    obtain ⟨h1, h2, h3⟩ := hrad x hx
    rcases le_total r (rad x) with h | h
    · exact hagree r (rad x) har h h2 ⟨hx.1, hxr⟩
    · exact (hagree (rad x) r h1 h hrρ ⟨hx.1, h3⟩).symm
  refine ⟨fun x => G (rad x) x, fun x hx => ?_, fun x hx => ?_, fun x hx y hy he => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrad x hx
    have ho := (hF.mdifferentiableOn.continuousOn.isOpen_inter_preimage hF.isOpen
      (isOpen_ball (x := m) (ε := rad x))).mem_nhds ⟨hx.1, h3⟩
    refine ((((hG _ h1 h2).mdifferentiableOn x ⟨hx.1, h3⟩).mdifferentiableAt
      ho).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [ho] with y hy
    exact hval y ⟨hy.1, ball_subset_ball h2.le hy.2⟩ _ h1 h2 hy.2
  · obtain ⟨h1, h2, h3⟩ := hrad x hx
    exact (hG _ h1 h2).sq_eq x ⟨hx.1, h3⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨h1, h2, h3⟩ := hrad x hx
    have h3' : dist (F y) m < rad x := he1 ▸ h3
    rw [hval y hy _ h1 h2 h3'] at he2
    exact (hG _ h1 h2).injOn ⟨hx.1, h3⟩ ⟨hy.1, h3'⟩ (Prod.ext he1 he2)

end IsFiniteCover

end StableMappingClass.Moduli.Necks
