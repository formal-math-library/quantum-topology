import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingBall
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.StrandSwitch

/-!
# A crossing change by a full twist

After an ambient isotopy a full twist changes one self-crossing of a link in general position: the
twisted link is isotopic, parameters kept, to the link with the same shadow in which the heights at
the two visits of the crossing are exchanged, the heights at the other crossings and the other
components being as they were. The two branches may run through the twist in either relative
direction.

## Main results

* `Canon.Link.exists_twisted_switch`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Link} {i : Fin M.numComponents} {t₀ u₀ c : ℝ} {σ m : ℤ}

lemma point_mem_cylinder (hm : m = 1 ∨ m = -1) {P : ℂ} (hP : ‖P‖ ≤ 1) {z : ℝ} (hz : |z| ≤ 2) :
    point m P z ∈ cylinder :=
  ⟨by rw [radius_point hm]; nlinarith [norm_nonneg P], by rwa [point_apply_two]⟩

/-- The slab coordinates of a point over `P` at the height `z`. -/
lemma toSlab_point (hm : m = 1 ∨ m = -1) (P : ℂ) (z : ℝ) : toSlab σ m (point m P z) =
    !₂[σ * (z / 32 + P.im / 8), 3 * P.re + 3 / 2, z / 32 - P.im / 8] := by
  rw [toSlab_apply]
  rcases hm with rfl | rfl <;> ext j <;> fin_cases j <;> simp [point] <;> (try left) <;> ring

/-- The shadow of the coordinates at a crossing along the first branch. -/
lemma window_first (hm : m = 1 ∨ m = -1) {P : ℂ} {z : ℝ}
    (hP : P.im = -(z / 4)) :
    window M i t₀ u₀ c σ m (point m P z) = !₂[M.curve i (t₀ + c * z / 16) 0,
      M.curve i (t₀ + c * z / 16) 1, M.curve i (t₀ + c * z / 16) 2 +
        (M.curve i u₀ 2 - M.curve i t₀ 2) * ((3 * P.re + 3 / 2) / 3)] := by
  rw [window, toSlab_point hm, hP, Link.crossingLift]
  ext j
  fin_cases j <;> simp <;> ring_nf

/-- The shadow of the coordinates at a crossing along the second branch. -/
lemma window_second (hm : m = 1 ∨ m = -1) (hs : M.shadow i t₀ = M.shadow i u₀) {P : ℂ} {z : ℝ}
    (hP : P.im = z / 4) :
    window M i t₀ u₀ c σ m (point m P z) = !₂[M.curve i (u₀ + c * ((σ : ℝ) * z) / 16) 0,
      M.curve i (u₀ + c * ((σ : ℝ) * z) / 16) 1, M.curve i t₀ 2 +
        (M.curve i (u₀ + c * ((σ : ℝ) * z) / 16) 2 - M.curve i t₀ 2) *
          ((3 * P.re + 3 / 2) / 3)] := by
  have h0 : M.curve i t₀ 0 = M.curve i u₀ 0 := congrArg Prod.fst hs
  have h1 : M.curve i t₀ 1 = M.curve i u₀ 1 := congrArg Prod.snd hs
  rw [window, toSlab_point hm, hP, Link.crossingLift]
  ext j
  fin_cases j <;> simp
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero, h0, ← mul_div_assoc, ← mul_div_assoc]
    ring
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero, h1, ← mul_div_assoc, ← mul_div_assoc]
    ring
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero]
    ring_nf

end Canon.CrossingModel

namespace Canon.Link

open CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- At a self-crossing of a link in general position a full twist, after an ambient isotopy, gives
the link with the heights exchanged at this crossing and kept at the others, the second branch
running through the twist in the direction `σ`. -/
theorem exists_twisted_switch {M : Link} (hM : M.IsGeneric) (i : Fin M.numComponents) {t₀ u₀ : ℝ}
    (hne : ¬SameParam (i, t₀) (i, u₀)) (hs : M.shadow i t₀ = M.shadow i u₀) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ (f : ℝ → ℝ) (m : ℤ) (c : ℝ) (ψ χ : AmbientIsotopy), ContDiff ℝ ∞ f ∧
      Periodic f 1 ∧ f t₀ = M.curve i u₀ 2 ∧ f u₀ = M.curve i t₀ 2 ∧
      (∀ (t : ℝ) (q : Fin M.numComponents × ℝ), ¬SameParam (i, t) q →
        M.shadow i t = M.shadow q.1 q.2 → ¬SameParam (i, t) (i, t₀) →
          ¬SameParam (i, t) (i, u₀) → f t = M.curve i t 2) ∧
      IsThrough σ m ((M.move ψ).curve i) t₀ u₀ c ∧
      (∀ k ≠ i, ∀ t, ¬((M.move ψ).curve k t 0 ^ 2 + (M.move ψ).curve k t 1 ^ 2 ≤ 1 ∧
        |(M.move ψ).curve k t 2| ≤ 3 / 2)) ∧
      (∀ t, χ.toFun 1 !₂[M.curve i t 0, M.curve i t 1, f t] =
        fullTwist m ((M.move ψ).curve i t)) ∧
      ∀ k ≠ i, ∀ t, χ.toFun 1 (M.curve k t) = fullTwist m ((M.move ψ).curve k t) := by
  obtain ⟨c, hch, hc1⟩ := ((M.eventually_isCrossingChart hM hne hs).and
    (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨m, hm, ψ, hψ⟩ := exists_ball hch hσ
  set C : ℝ → E := fun t => ψ.toFun 1 (M.curve i t)
  have hCs : ContDiff ℝ ∞ C := (ψ.smooth_at 1).comp (M.smooth i)
  have hre : ∀ z, (straight z / 2).re = 1 / 2 ∧ (straight z / 2).im = z / 4 := fun z =>
    ⟨by simp [straight], by simp [straight]; ring⟩
  have hnorm : ∀ z, |z| ≤ 2 → ‖straight z / 2‖ ≤ 1 ∧ ‖switched z / 2‖ ≤ 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := sq_norm_straight_le hz
    simp only [norm_div, Complex.norm_ofNat, div_le_one (by norm_num : (0 : ℝ) < 2)]
    exact ⟨by nlinarith [norm_nonneg (straight z)], by nlinarith [norm_nonneg (switched z)]⟩
  have hall : ∀ k t, (M.move ψ).curve k t 0 ^ 2 + (M.move ψ).curve k t 1 ^ 2 ≤ 1 →
      |(M.move ψ).curve k t 2| ≤ 3 / 2 → k = i ∧
        ∃ j : ℤ, t = t₀ + c * (M.move ψ).curve k t 2 / 16 + j ∨
          t = u₀ + c * ((σ : ℝ) * (M.move ψ).curve k t 2) / 16 + j := by
    intro k t h1 h2
    set p := (M.move ψ).curve k t
    have hp : p ∈ cylinder := ⟨h1, h2.trans (by norm_num)⟩
    have hq := toSlab_mem_crossingSlab hσ hm fun j =>
      (abs_le_two_of_mem_cylinder hp j).trans_lt (by norm_num)
    rcases hch.inter _ hq k t (ψ.injective_at 1 (hψ p hp).symm) with
      ⟨hk', h0, -, j, hj⟩ | ⟨hk', -, h0, j, hj⟩ <;> rw [toSlab_apply] at h0 hj <;>
        simp at h0 hj <;> refine ⟨hk', j, ?_⟩
    · have h0' := h0.resolve_left (by rcases hσ with rfl | rfl <;> simp)
      exact .inl (by linear_combination hj + (-c) * h0')
    · exact .inr (by linear_combination hj + (-c * σ) * h0)
  have hmeets : ∀ t, C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 → |C t 2| ≤ 3 / 2 →
      ∃ j : ℤ, t = t₀ + c * C t 2 / 16 + j ∨ t = u₀ + c * ((σ : ℝ) * C t 2) / 16 + j :=
    fun t h1 h2 => (hall i t h1 h2).2
  have hoff : ∀ k ≠ i, ∀ t, ¬((M.move ψ).curve k t 0 ^ 2 + (M.move ψ).curve k t 1 ^ 2 ≤ 1 ∧
      |(M.move ψ).curve k t 2| ≤ 3 / 2) := fun k hk t ht => hk (hall k t ht.1 ht.2).1
  have h : IsThrough σ m C t₀ u₀ c :=
    { dir := hσ
      sign := hm
      pos := hch.pos
      small := hc1.2
      smooth := hCs
      periodic := fun t => congrArg (ψ.toFun 1) (M.periodic i t)
      deriv_ne_zero := fun t e => M.deriv_ne_zero i t <| by
        have hd : HasDerivAt (fun s => ψ.invFun 1 (C s))
            (fderiv ℝ (ψ.invFun 1) (C t) (deriv C t)) t :=
          ((ψ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            (hCs.differentiable (by simp) t).hasDerivAt
        rw [e, map_zero] at hd
        simp only [C, ψ.left_inv] at hd
        exact hd.deriv
      inj := fun s t e => (M.eq_imp i i s t (ψ.injective_at 1 e)).2
      first := fun z hz => by
        rw [← hψ _ (point_mem_cylinder hm (by rw [norm_neg]; exact (hnorm z hz).1) hz),
          window_first hm (by rw [Complex.neg_im, (hre z).2])]
        exact congrArg (ψ.toFun 1) (by ext j; fin_cases j <;> norm_num [(hre z).1] <;> rfl)
      second := fun z hz => by
        rw [← hψ _ (point_mem_cylinder hm (hnorm z hz).1 hz), window_second hm hs (hre z).2]
        exact congrArg (ψ.toFun 1) (by ext j; fin_cases j <;> simp [(hre z).1] <;> ring)
      meets := hmeets }
  obtain ⟨χ, hχ, hχo⟩ := h.exists_isotopy (L := M.move ψ) (i := i) rfl hoff
  set N : ℝ → E := fun t => ψ.invFun 1 (family σ m C t₀ u₀ c 1 t)
  have hN : ∀ {z : ℝ}, |z| ≤ 2 → ∀ j : ℤ,
      N (t₀ + c * z / 16 + j) = window M i t₀ u₀ c σ m (point m (-(switched z / 2)) z) ∧
      N (u₀ + c * ((σ : ℝ) * z) / 16 + j) = window M i t₀ u₀ c σ m (point m (switched z / 2) z)
          := fun {z} hz j => by
    simp only [N, h.family_first hz, h.family_second hz, between_one]
    constructor
    · conv_lhs =>
        rw [← hψ _ (point_mem_cylinder hm (by rw [norm_neg]; exact (hnorm z hz).2) hz)]
      exact ψ.left_inv 1 _
    · conv_lhs => rw [← hψ _ (point_mem_cylinder hm (hnorm z hz).2 hz)]
      exact ψ.left_inv 1 _
  have hout : ∀ t, ¬(C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2) → N t = M.curve i t :=
    fun t ht => by
      show ψ.invFun 1 _ = _
      rw [h.family_eq_self 1 ht]
      exact ψ.left_inv 1 _
  have him : ∀ z, (switched z / 2).im = z / 4 := fun z => by simp [switched]; ring
  have hsh : ∀ t, N t 0 = M.curve i t 0 ∧ N t 1 = M.curve i t 1 := fun t => by
    by_cases ht : C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2
    · obtain ⟨j, hj⟩ := hmeets t ht.1 ht.2
      have hz : |C t 2| ≤ 2 := ht.2.trans (by norm_num)
      rcases hj with hj | hj <;> rw [hj]
      · rw [(hN hz j).1, window_first hm (by rw [Complex.neg_im, him]), M.curve_add_int]
        simp
      · rw [(hN hz j).2, window_second hm hs (him _), M.curve_add_int]
        simp
    · simp [hout t ht]
  have hmid : (switched 0 / 2).re = -1 / 2 := by simp [switched, side_zero]
  refine ⟨fun t => N t 2, m, c, ψ, (ψ.trans χ.symm), ?_, fun t => ?_, ?_, ?_, ?_,
    h, hoff, fun t => ?_, fun k hk t => ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp ((ψ.smooth_inv_at 1).comp
      (ContDiff.comp (g := uncurry (family σ m C t₀ u₀ c)) (f := fun s : ℝ => ((1 : ℝ), s))
        h.contDiff_family (contDiff_const.prodMk contDiff_id)))
  · show ψ.invFun 1 _ 2 = _
    rw [h.family_periodic 1 t]
  · have e := (hN (z := 0) (by norm_num) 0).1
    rw [window_first hm (by rw [Complex.neg_im, him])] at e
    simp [hmid] at e
    simp [e]
    ring
  · have e := (hN (z := 0) (by norm_num) 0).2
    rw [window_second hm hs (him _)] at e
    simp [hmid] at e
    simp [e]
    norm_num
  · intro t q hq hsq ht0 hu0
    refine congrArg (fun p : E => p 2) (hout t fun ht => ?_)
    obtain ⟨j, hj⟩ := hmeets t ht.1 ht.2
    have hz : |C t 2| ≤ 2 := ht.2.trans (by norm_num)
    rcases hj with hj | hj
    · have hmem := toSlab_mem_crossingSlab hσ hm fun l => (abs_le_two_of_mem_cylinder
        (point_mem_cylinder hm (P := -(straight (C t 2) / 2))
          (by rw [norm_neg]; exact (hnorm _ hz).1) hz) l).trans_lt (by norm_num)
      have e := window_first (M := M) (i := i) (t₀ := t₀) (u₀ := u₀) (c := c) (σ := σ) hm
        (P := -(straight (C t 2) / 2)) (z := C t 2) (by rw [Complex.neg_im, (hre _).2])
      rcases hch.shadow_inter _ hmem q.1 q.2 (by
        rw [← hsq]
        conv_lhs => rw [hj, M.shadow_add_int]
        exact Prod.ext (congrArg (fun p : E => p 0) e).symm
          (congrArg (fun p : E => p 1) e).symm) with ⟨ha, -, k, hk⟩ | ⟨-, h2, -⟩
      · refine hq ⟨ha.symm, k - j, ?_⟩
        rw [toSlab_point hm] at hk
        simp [(hre _).2] at hk
        show q.2 = t + ((k - j : ℤ) : ℝ)
        push_cast
        linear_combination hk - hj
      · rw [toSlab_point hm] at h2
        simp [(hre _).2] at h2
        refine ht0 ⟨rfl, -j, ?_⟩
        have h0 : C t 2 = 0 := by linarith
        rw [h0] at hj
        push_cast
        simp at hj
        linarith
    · have hmem := toSlab_mem_crossingSlab hσ hm fun l => (abs_le_two_of_mem_cylinder
        (point_mem_cylinder hm (P := straight (C t 2) / 2) (hnorm _ hz).1 hz) l).trans_lt
          (by norm_num)
      have e := window_second (M := M) (i := i) (t₀ := t₀) (u₀ := u₀) (c := c) (σ := σ) hm hs
        (P := straight (C t 2) / 2) (z := C t 2) (hre _).2
      rcases hch.shadow_inter _ hmem q.1 q.2 (by
        rw [← hsq]
        conv_lhs => rw [hj, M.shadow_add_int]
        exact Prod.ext (congrArg (fun p : E => p 0) e).symm
          (congrArg (fun p : E => p 1) e).symm) with ⟨-, h2, -⟩ | ⟨ha, -, k, hk⟩
      · rw [toSlab_point hm] at h2
        simp [(hre _).2] at h2
        replace h2 := h2.resolve_left (by rcases hσ with rfl | rfl <;> simp)
        refine hu0 ⟨rfl, -j, ?_⟩
        have h0 : C t 2 = 0 := by linarith
        rw [h0] at hj
        push_cast
        simp at hj
        linarith
      · refine hq ⟨ha.symm, k - j, ?_⟩
        rw [toSlab_point hm] at hk
        simp [(hre _).2] at hk
        show q.2 = t + ((k - j : ℤ) : ℝ)
        push_cast
        linear_combination hk - hj
  · show χ.invFun 1 (ψ.toFun 1 _) = _
    have e : (!₂[M.curve i t 0, M.curve i t 1, N t 2] : E) = N t := by
      ext l; fin_cases l <;> simp [(hsh t).1, (hsh t).2]
    rw [e, show ψ.toFun 1 (N t) = family σ m C t₀ u₀ c 1 t from ψ.right_inv 1 _, ← hχ t]
    exact χ.left_inv 1 _
  · show χ.invFun 1 (ψ.toFun 1 _) = _
    conv_lhs => rw [show ψ.toFun 1 (M.curve k t) = (M.move ψ).curve k t from rfl, ← hχo k hk t]
    exact χ.left_inv 1 _

end Canon.Link
