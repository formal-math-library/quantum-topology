import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLTopology.Decompositions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Moving points by small isotopies

A point in the interior of a compact piecewise-linear manifold is taken to every point near it by an
isotopy that is constant outside a given neighbourhood.

## Main results

* `PLBlob.exists_isotopy`: moving one point.
-/

open Set Filter Topology

noncomputable section

namespace PLBlob

/-! ### Moving a point of a cube -/

section Push

variable {m : ℕ} (c v : Fin m → ℝ) (r : ℝ)

/-- The height of a bump at `c` with radius `r`, cut off at `t`. -/
def bump (t : ℝ) (y : Fin m → ℝ) : ℝ := min t (max 0 (1 - r⁻¹ * ‖y - c‖))

/-- The map that moves `c` by `v` at time `t = 1`. -/
def push (t : ℝ) (y : Fin m → ℝ) : Fin m → ℝ := y + bump c r t y • v

variable {c v r}

theorem bump_eq_zero (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {y : Fin m → ℝ} (h : r ≤ ‖y - c‖) :
    bump c r t y = 0 := by
  have h' : 1 ≤ r⁻¹ * ‖y - c‖ := (one_le_inv_mul₀ hr).2 h
  rw [bump, max_eq_left (by linarith), min_eq_right ht]

theorem push_eq_self (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {y : Fin m → ℝ} (h : r ≤ ‖y - c‖) :
    push c v r t y = y := by
  rw [push, bump_eq_zero hr ht h, zero_smul, add_zero]

theorem push_zero (y : Fin m → ℝ) : push c v r 0 y = y := by
  rw [push, bump, min_eq_left (le_max_left _ _), zero_smul, add_zero]

theorem push_one_self : push c v r 1 c = c + v := by
  simp [push, bump]

theorem abs_bump_sub_le (hr : 0 < r) (t : ℝ) (y z : Fin m → ℝ) :
    |bump c r t y - bump c r t z| ≤ r⁻¹ * ‖y - z‖ := by
  have h0 (a b : ℝ) : |a - a| ≤ |b| := by rw [sub_self, abs_zero]; exact abs_nonneg b
  refine (abs_min_sub_min_le_max t _ t _).trans ((max_le (h0 _ _) le_rfl).trans
    ((abs_max_sub_max_le_max 0 _ 0 _).trans ((max_le (h0 _ _) le_rfl).trans ?_)))
  have h3 := abs_norm_sub_norm_le (z - c) (y - c)
  rw [sub_sub_sub_cancel_right, norm_sub_rev z y] at h3
  calc |1 - r⁻¹ * ‖y - c‖ - (1 - r⁻¹ * ‖z - c‖)| = r⁻¹ * |‖z - c‖ - ‖y - c‖| := by
        rw [← abs_of_pos (inv_pos.2 hr), ← abs_mul, abs_of_pos (inv_pos.2 hr)]
        ring_nf
    _ ≤ r⁻¹ * ‖y - z‖ := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hr).le

theorem approximatesLinearOn_push (hr : 0 < r) (t : ℝ) : ApproximatesLinearOn (push c v r t)
    (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) univ
      ⟨r⁻¹ * ‖v‖, by positivity⟩ := fun y _ z _ => by
  have h : push c v r t y - push c v r t z - (y - z) = (bump c r t y - bump c r t z) • v := by
    rw [push, push, sub_smul]
    abel
  show ‖push c v r t y - push c v r t z - (y - z)‖ ≤ r⁻¹ * ‖v‖ * ‖y - z‖
  rw [h, norm_smul, Real.norm_eq_abs]
  calc _ ≤ r⁻¹ * ‖y - z‖ * ‖v‖ := mul_le_mul_of_nonneg_right (abs_bump_sub_le hr t y z)
        (norm_nonneg _)
    _ = _ := by ring

theorem bijective_push (hv : ‖v‖ < r) (t : ℝ) : Function.Bijective (push c v r t) := by
  have hr : 0 < r := (norm_nonneg v).trans_lt hv
  have hc : Subsingleton (Fin m → ℝ) ∨ (⟨r⁻¹ * ‖v‖, by positivity⟩ : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)).symm : (Fin m → ℝ) →L[ℝ] Fin m → ℝ)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Fin m → ℝ) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [show ((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ)).symm : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) =
        ContinuousLinearMap.id ℝ _ from rfl, ContinuousLinearMap.nnnorm_id, inv_one]
      exact (inv_mul_lt_one₀ hr).2 hv
  exact ⟨injOn_univ.1 ((approximatesLinearOn_push hr t).injOn hc),
    (approximatesLinearOn_push hr t).surjective hc⟩

theorem bump_cases (t : ℝ) (y : Fin m → ℝ) : bump c r t y = t ∨ bump c r t y = 0 ∨
    bump c r t y = 1 ∨ ∃ i, bump c r t y = 1 - r⁻¹ * (y i - c i) ∨
      bump c r t y = 1 + r⁻¹ * (y i - c i) := by
  rcases min_choice t (max 0 (1 - r⁻¹ * ‖y - c‖)) with h | h
  · exact Or.inl h
  rcases max_choice 0 (1 - r⁻¹ * ‖y - c‖) with h' | h'
  · exact Or.inr (Or.inl (h.trans h'))
  refine Or.inr (Or.inr ?_)
  rcases (norm_nonneg (y - c)).eq_or_lt' with h0 | h0
  · exact Or.inl ((h.trans h').trans (by rw [h0, mul_zero, sub_zero]))
  obtain ⟨i, hi⟩ : ∃ i, ‖y - c‖ ≤ ‖(y - c) i‖ := by
    by_contra! hlt
    exact ((pi_norm_lt_iff h0).2 hlt).false
  replace hi := hi.antisymm (norm_le_pi_norm _ i)
  refine Or.inr ⟨i, ?_⟩
  rw [show bump c r t y = _ from h.trans h', hi, Real.norm_eq_abs]
  rcases abs_choice ((y - c) i) with h1 | h1 <;> rw [h1]
  · exact Or.inl rfl
  · exact Or.inr (by rw [mul_neg, sub_neg_eq_add]; rfl)

theorem isPL_push {C : Set (Fin m → ℝ)} (h : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (push c v r t) C C) :
    IsPL fun p : (C ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (⟨push c v r p.1.2 p.1.1, h _ p.2.2 p.2.1⟩ : C) := by
  classical
  let a (i : Fin m) : (Fin m → ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    r⁻¹ • ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp AffineMap.fst -
      AffineMap.const ℝ _ (c i))
  let S : Finset ((Fin m → ℝ) × ℝ →ᵃ[ℝ] ℝ) :=
    {AffineMap.snd, AffineMap.const ℝ _ 0, AffineMap.const ℝ _ 1} ∪
      (Finset.univ.image (fun i => AffineMap.const ℝ _ 1 - a i) ∪
        Finset.univ.image fun i => AffineMap.const ℝ _ 1 + a i)
  let A (s : (Fin m → ℝ) × ℝ →ᵃ[ℝ] ℝ) : (Fin m → ℝ) × ℝ →ᵃ[ℝ] Fin m → ℝ :=
    AffineMap.fst + (LinearMap.toSpanSingleton ℝ _ v).toAffineMap.comp s
  have hc : Continuous fun p : (C ×ˢ Icc (0 : ℝ) 1 : Set _) => push c v r p.1.2 p.1.1 := by
    unfold push bump
    fun_prop
  refine isPL_iff.2 ⟨hc.subtype_mk _, fun _ => ⟨univ, univ_mem, S.image A, fun p _ => ?_⟩⟩
  have key : ∃ s ∈ S, bump c r p.1.2 p.1.1 = s p.1 := by
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    rcases bump_cases (c := c) (r := r) p.1.2 p.1.1 with h | h | h | ⟨i, h | h⟩
    exacts [⟨_, Or.inl (Or.inl rfl), h⟩, ⟨_, Or.inl (Or.inr (Or.inl rfl)), h⟩,
      ⟨_, Or.inl (Or.inr (Or.inr rfl)), h⟩, ⟨_, Or.inr (Or.inl ⟨i, rfl⟩), h⟩,
      ⟨_, Or.inr (Or.inr ⟨i, rfl⟩), h⟩]
  obtain ⟨s, hs, h⟩ := key
  refine ⟨A s, Finset.mem_image_of_mem _ hs, ?_⟩
  show p.1.1 + bump c r p.1.2 p.1.1 • v = p.1.1 + s p.1 • v
  rw [h]

/-- The map preserves a set that contains the ball in which it moves points. -/
theorem push_mem_iff (hv : ‖v‖ < r) {t : ℝ} (ht : 0 ≤ t) {C : Set (Fin m → ℝ)}
    (hC : Metric.closedBall c r ⊆ C) {y : Fin m → ℝ} : push c v r t y ∈ C ↔ y ∈ C := by
  have hr : 0 < r := (norm_nonneg v).trans_lt hv
  have hout {z : Fin m → ℝ} (hz : z ∉ C) : push c v r t z = z :=
    push_eq_self hr ht (not_lt.1 fun h => hz (hC (mem_closedBall_iff_norm.2 h.le)))
  constructor <;> intro h <;> by_contra h'
  · exact h' (hout h' ▸ h)
  · exact h' (((bijective_push hv t).1 (hout h')).symm ▸ h)

end Push

/-! ### Moving a point of a manifold -/

/-- Piecewise linearity is a local property. -/
theorem isPL_of_forall_nhdsWithin {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Set V} {Q : Set W} {f : P → Q}
    (h : ∀ x : P, ∃ B, ∃ hB : B ⊆ P, B ∈ 𝓝[P] (x : V) ∧ IsPL fun y : B => f ⟨y, hB y.2⟩) :
    IsPL f := by
  refine isPL_iff.2 ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_⟩
  · obtain ⟨B, hB, hBx, hf⟩ := h x
    refine ContinuousOn.continuousAt (s := Subtype.val ⁻¹' B) ?_
      (preimage_coe_mem_nhds_subtype.2 hBx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.comp (f := fun z : (Subtype.val ⁻¹' B : Set P) => (⟨z.1.1, z.2⟩ : B))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · obtain ⟨B, hB, hBx, hf⟩ := h x
    obtain ⟨u, hu, A, hA⟩ := (isPL_iff.1 hf).2 ⟨x, mem_of_mem_nhdsWithin x.2 hBx⟩
    obtain ⟨O, hO, hOu⟩ := mem_nhds_subtype _ _ _ |>.1 hu
    refine ⟨Subtype.val ⁻¹' (O ∩ B), inter_mem (preimage_coe_mem_nhds_subtype.2
      (mem_nhdsWithin_of_mem_nhds hO)) (preimage_coe_mem_nhds_subtype.2 hBx), A, fun y hy => ?_⟩
    exact hA ⟨y, hy.2⟩ (hOu hy.1)

/-- **Moving a point**: a point in the interior is taken to every point near it by an isotopy that
is constant outside a given neighbourhood. -/
theorem exists_isotopy {k : ℕ} {W : Manifold (k + 1)} {q : W} (hq : q ∉ range W.incl)
    {U : Set W} (hU : U ∈ 𝓝 q) : ∀ᶠ q' in 𝓝 q, ∃ H : Icc (0 : ℝ) 1 → W.Homeo W,
      IsPL (fun p : (W.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) => H ⟨p.1.2, p.2.2⟩ ⟨p.1.1, p.2.1⟩) ∧
        (∀ x, H 0 x = x) ∧ H 1 q = q' ∧ ∀ t, ∀ x, x ∉ U ∨ x ∈ range W.incl → H t x = x := by
  have hcl : IsClosed (range W.incl) := (isCompact_range W.isPL_incl.continuous).isClosed
  obtain ⟨B, hB, hBq, ⟨φ⟩⟩ := (W.isLocallyCube q q.2).exists_subset q.2
    (mem_nhds_subtype_iff_nhdsWithin.1 (inter_mem hU (hcl.isOpen_compl.mem_nhds hq)))
  have hBW : B ⊆ W.carrier := fun x hx => (hB hx).1
  have hBU {x : W} (hx : x.1 ∈ B) : x ∈ U ∧ x ∉ range W.incl := by
    obtain ⟨y, hy, hyx⟩ := (hB hx).2
    exact Subtype.ext hyx ▸ hy
  have hqB : q.1 ∈ B := mem_of_mem_nhdsWithin q.2 hBq
  obtain ⟨c, hc⟩ : ∃ c : cube (k + 1), φ ⟨q, hqB⟩ = c := ⟨_, rfl⟩
  have hci : cube (k + 1) ∈ 𝓝 c.1 := by
    rw [← mem_interior_iff_mem_nhds, interior_Icc_pi]
    have h : ¬ ∃ i, c.1 i = 0 ∨ c.1 i = 1 := fun h => hq <| by
      rw [Manifold.mem_range_incl_iff, ← mem_boundarySet_iff]
      refine (mem_boundarySet_iff_of_germ hBW subset_rfl φ.toHomeomorph ⟨q, hqB⟩ hBq
        self_mem_nhdsWithin).2 ?_
      exact hc ▸ (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) c.2).2 h
    push Not at h
    exact fun i => ⟨(c.2.1 i).lt_of_ne' (h i).1, (c.2.2 i).lt_of_ne (h i).2⟩
  have hcs : φ.symm c = ⟨q, hqB⟩ := by rw [← hc, PLHomeo.symm_apply_apply]
  obtain ⟨r, hr, hrC, hrB⟩ : ∃ r > 0, Metric.closedBall c.1 r ⊆ cube (k + 1) ∧
      ∀ z : cube (k + 1), z.1 ∈ Metric.closedBall c.1 r → B ∈ 𝓝[W.carrier] (φ.symm z).1 := by
    have h : Tendsto (fun z : cube (k + 1) => (φ.symm z).1) (𝓝 c) (𝓝[W.carrier] q.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun z => hBW (φ.symm z).2⟩
      have := (continuous_subtype_val.comp (map_continuous φ.symm)).tendsto c
      rwa [Function.comp_apply, hcs] at this
    obtain ⟨O, hO, hOB⟩ := (mem_nhds_subtype _ _ _).1
      (h.eventually (eventually_eventually_nhdsWithin.2 hBq))
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hci hO)
    exact ⟨r, hr, h.trans inter_subset_left, fun z hz => hOB (h hz).2⟩
  have hev : ∀ᶠ q' : W in 𝓝 q, ∃ h : q'.1 ∈ B, ‖(φ ⟨q', h⟩).1 - c.1‖ < r := by
    have h : {x : B | ‖(φ x).1 - c.1‖ < r} ∈ 𝓝 (⟨q, hqB⟩ : B) := by
      refine (isOpen_lt (((continuous_subtype_val.comp (map_continuous φ)).sub
        continuous_const).norm) continuous_const).mem_nhds ?_
      show ‖(φ ⟨q, hqB⟩).1 - c.1‖ < r
      rwa [hc, sub_self, norm_zero]
    obtain ⟨O, hO, hO'⟩ := (mem_nhds_subtype _ _ _).1 h
    filter_upwards [preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hO),
      preimage_coe_mem_nhds_subtype.2 hBq] with q' h h'
    exact ⟨h', hO' (a := ⟨q', h'⟩) h⟩
  filter_upwards [hev] with q' ⟨hq'B, hv⟩
  obtain ⟨v, hvq⟩ : ∃ v, (φ ⟨q', hq'B⟩).1 - c.1 = v := ⟨_, rfl⟩
  rw [hvq] at hv
  have hpm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      MapsTo (push c.1 v r t) (cube (k + 1)) (cube (k + 1)) :=
    fun z hz => (push_mem_iff hv ht.1 hrC).2 hz
  let F (t : Icc (0 : ℝ) 1) (x : B) : B := φ.symm ⟨push c.1 v r t (φ x), hpm t.2 (φ x).2⟩
  have hF (t : Icc (0 : ℝ) 1) {x : B} (hx : r ≤ ‖(φ x).1 - c.1‖) : F t x = x := by
    conv_rhs => rw [← φ.symm_apply_apply x]
    exact congrArg φ.symm (Subtype.ext (push_eq_self hr t.2.1 hx))
  classical
  let G (t : Icc (0 : ℝ) 1) (x : W) : W :=
    if h : x.1 ∈ B then ⟨F t ⟨x, h⟩, hBW (F t ⟨x, h⟩).2⟩ else x
  have hGB (t : Icc (0 : ℝ) 1) {x : W} (h : x.1 ∈ B) : G t x = ⟨F t ⟨x, h⟩, hBW (F t ⟨x, h⟩).2⟩ :=
    dif_pos h
  have hGn (t : Icc (0 : ℝ) 1) {x : W} (h : x.1 ∉ B) : G t x = x := dif_neg h
  have hFb (t : Icc (0 : ℝ) 1) : Function.Bijective (F t) := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 := congrArg Subtype.val (EquivLike.injective φ.symm h)
      exact EquivLike.injective φ (Subtype.ext ((bijective_push hv t).1 h1))
    · obtain ⟨z, hz⟩ := (bijective_push hv t).2 (φ y).1
      refine ⟨φ.symm ⟨z, (push_mem_iff hv t.2.1 hrC).1 (hz ▸ (φ y).2)⟩, ?_⟩
      conv_rhs => rw [← φ.symm_apply_apply y]
      refine congrArg φ.symm (Subtype.ext ?_)
      rw [φ.apply_symm_apply]
      exact hz
  have hGb (t : Icc (0 : ℝ) 1) : Function.Bijective (G t) := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x.1 ∈ B <;> by_cases hy : y.1 ∈ B
      · rw [hGB t hx, hGB t hy] at h
        have h' : F t ⟨x, hx⟩ = F t ⟨y, hy⟩ := Subtype.ext (congrArg (fun z : W => z.1) h)
        exact Subtype.ext (congrArg (fun z : B => z.1) ((hFb t).1 h'))
      · rw [hGB t hx, hGn t hy] at h
        exact (hy (h ▸ (F t ⟨x, hx⟩).2)).elim
      · rw [hGn t hx, hGB t hy] at h
        exact (hx (h ▸ (F t ⟨y, hy⟩).2)).elim
      · rwa [hGn t hx, hGn t hy] at h
    · by_cases hy : y.1 ∈ B
      · obtain ⟨x, hx⟩ := (hFb t).2 ⟨y, hy⟩
        exact ⟨⟨x, hBW x.2⟩, (hGB t x.2).trans (Subtype.ext (congrArg (fun z : B => z.1) hx))⟩
      · exact ⟨y, hGn t hy⟩
  have hG : IsPL fun p : (W.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      G ⟨p.1.2, p.2.2⟩ ⟨p.1.1, p.2.1⟩ := by
    refine isPL_of_forall_nhdsWithin fun p => ?_
    by_cases hp : ∃ h : p.1.1 ∈ B, ‖(φ ⟨p.1.1, h⟩).1 - c.1‖ ≤ r
    · obtain ⟨hpB, hpr⟩ := hp
      have hB' : B ∈ 𝓝[W.carrier] p.1.1 := by
        have h := hrB (φ ⟨p.1.1, hpB⟩) (mem_closedBall_iff_norm.2 hpr)
        rwa [φ.symm_apply_apply] at h
      refine ⟨B ×ˢ Icc 0 1, prod_mono hBW subset_rfl, ?_, ?_⟩
      · rw [nhdsWithin_prod_eq]
        exact prod_mem_prod hB' self_mem_nhdsWithin
      · have h1 : IsPL fun y : (B ×ˢ Icc (0 : ℝ) 1 : Set _) => F ⟨y.1.2, y.2.2⟩ ⟨y.1.1, y.2.1⟩ :=
          φ.symm.isPL.comp ((isPL_push fun t ht => hpm ht).comp
            ((φ.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd))
        refine (isPL_iff_val fun y => ?_).1 h1
        exact (congrArg (fun z : W => z.1)
          (hGB ⟨y.1.2, y.2.2⟩ (x := ⟨y.1.1, hBW y.2.1⟩) y.2.1)).symm
    · let K : Set (Fin W.ambientDim → ℝ) :=
        (fun z => (φ.symm z).1) '' {z : cube (k + 1) | ‖z.1 - c.1‖ ≤ r}
      have hK : IsClosed K := by
        have : CompactSpace (cube (k + 1)) := isCompact_iff_compactSpace.1 isCompact_Icc
        exact ((isClosed_le ((continuous_subtype_val.sub continuous_const).norm)
          continuous_const).isCompact.image
            (continuous_subtype_val.comp (map_continuous φ.symm))).isClosed
      have hGK (t : Icc (0 : ℝ) 1) {x : W} (hx : x.1 ∉ K) : G t x = x := by
        by_cases h : x.1 ∈ B
        · exact (hGB t h).trans (Subtype.ext (congrArg (fun z : B => z.1) (hF t (le_of_not_ge
            fun h' => hx ⟨φ ⟨x, h⟩, h', congrArg Subtype.val (φ.symm_apply_apply ⟨x, h⟩)⟩))))
        · exact hGn t h
      have hpK : p.1.1 ∉ K := by
        rintro ⟨z, hz, hzp⟩
        refine hp ⟨hzp ▸ (φ.symm z).2, ?_⟩
        rw [show (⟨p.1.1, hzp ▸ (φ.symm z).2⟩ : B) = φ.symm z from Subtype.ext hzp.symm,
          φ.apply_symm_apply]
        exact hz
      refine ⟨(W.carrier ∩ Kᶜ) ×ˢ Icc 0 1, prod_mono inter_subset_left subset_rfl, ?_, ?_⟩
      · rw [nhdsWithin_prod_eq]
        exact prod_mem_prod (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hpK))) self_mem_nhdsWithin
      · have h1 : IsPL fun y : ((W.carrier ∩ Kᶜ) ×ˢ Icc (0 : ℝ) 1 : Set _) =>
            (⟨y.1.1, y.2.1⟩ : ↑(W.carrier ∩ Kᶜ)) := isPL_prod_fst
        refine (isPL_iff_val fun y => ?_).1 h1
        exact congrArg Subtype.val (hGK ⟨y.1.2, y.2.2⟩ (x := ⟨y.1.1, y.2.1.1⟩) y.2.1.2).symm
  have hGt (t : Icc (0 : ℝ) 1) : IsPL (G t) :=
    hG.comp (f := fun x : W => (⟨(x.1, t.1), x.2, t.2⟩ : (W.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)))
      (isPL_id.prodMk (isPL_of_affine (Q := Icc (0 : ℝ) 1) (f := fun _ : W => t) continuous_const
        (AffineMap.const ℝ _ t.1) fun _ => rfl))
  choose H hH using fun t => PLTopology.exists_homeo_of_bijective (hGt t) (hGb t)
  refine ⟨H, ?_, fun x => ?_, ?_, fun t x hx => ?_⟩
  · simp only [hH]
    exact hG
  · refine (congrFun (hH 0) x).trans ?_
    by_cases h : x.1 ∈ B
    · refine (hGB 0 h).trans (Subtype.ext ?_)
      refine (congrArg (fun z => (φ.symm z).1) (Subtype.ext (push_zero _))).trans
        (congrArg Subtype.val (φ.symm_apply_apply ⟨x, h⟩))
    · exact hGn 0 h
  · refine (congrFun (hH 1) q).trans ((hGB 1 hqB).trans (Subtype.ext ?_))
    have h : push c.1 v r 1 (φ ⟨q, hqB⟩) = φ ⟨q', hq'B⟩ := by
      rw [hc, push_one_self, ← hvq, add_sub_cancel]
    exact (congrArg (fun z => (φ.symm z).1) (Subtype.ext h)).trans
      (congrArg Subtype.val (φ.symm_apply_apply ⟨q', hq'B⟩))
  · exact (congrFun (hH t) x).trans (hGn t fun h => hx.elim (fun hx => hx (hBU h).1) (hBU h).2)

end PLBlob

end
