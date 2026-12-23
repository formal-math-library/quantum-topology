import Canon.Models.InvarianceOfDomain.Header

noncomputable section

open Set Metric

namespace InvarianceOfDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cube `[0, 1]ᵏ` has nonempty interior. -/
theorem nonempty_interior_cube (k : ℕ) : (interior (Icc (0 : Fin k → ℝ) 1)).Nonempty := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]
  exact univ_pi_nonempty_iff.2 fun _ => nonempty_Ioo.2 zero_lt_one

/-- A closed ball of positive radius in a space of dimension `k` is an embedded `k`-cell: a linear
equivalence carries the cube to a convex body, and gauge rescaling carries that body onto the
ball. -/
theorem isCell_closedBall [FiniteDimensional ℝ E] {k : ℕ} (hE : Module.finrank ℝ E = k) (x : E)
    {r : ℝ} (hr : 0 < r) : IsCell k (closedBall x r) := by
  let L : (Fin k → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hE])
  have hsc : IsCompact (L '' Icc 0 1) := isCompact_Icc.image L.continuous
  have hsi : (interior (L '' Icc 0 1)).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_interior_cube k
    refine ⟨L z, interior_maximal (image_mono interior_subset)
      (L.toHomeomorph.isOpenMap _ isOpen_interior) (mem_image_of_mem L hz)⟩
  have hti : (interior (closedBall x r)).Nonempty :=
    ⟨x, isOpen_ball.subset_interior_iff.2 ball_subset_closedBall (mem_ball_self hr)⟩
  have hcv : Convex ℝ (L '' Icc 0 1) :=
    (convex_Icc (0 : Fin k → ℝ) 1).linear_image (L : (Fin k → ℝ) →ₗ[ℝ] E)
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_eq hcv hsi
    (NormedSpace.isVonNBounded_of_isBounded ℝ hsc.isBounded) (convex_closedBall x r) hti
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
  rw [hsc.isClosed.closure_eq, closure_closedBall] at hg
  refine ⟨g ∘ L, (g.continuous.comp L.continuous).continuousOn,
    (g.injective.comp L.injective).injOn, ?_⟩
  rw [image_comp, hg]

/-- A point of the unit sphere is not zero. -/
theorem ne_zero_of_mem_sphere_one {F : Type} [NormedAddCommGroup F] {u : F}
    (hu : u ∈ sphere (0 : F) 1) : u ≠ 0 := by
  rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 hu]
  exact one_ne_zero

/-- A sphere of positive radius in a space of dimension `k + 1` is an embedded `k`-sphere: the
unit sphere of `ℝᵏ⁺¹`, carried over by a linear equivalence, is projected radially onto it. -/
theorem isSphere_sphere [FiniteDimensional ℝ E] {k : ℕ} (hE : Module.finrank ℝ E = k + 1)
    (x : E) {r : ℝ} (hr : 0 < r) : IsSphere k (sphere x r) := by
  let L : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  have hL : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 < ‖L u‖ := fun u hu =>
    norm_pos_iff.2 ((L.map_ne_zero_iff).2 (ne_zero_of_mem_sphere_one hu))
  refine ⟨fun u => x + (r / ‖L u‖) • L u, ?_, ?_, ?_⟩
  · refine continuousOn_const.add (ContinuousOn.smul ?_ L.continuous.continuousOn)
    exact continuousOn_const.div L.continuous.norm.continuousOn fun u hu => (hL u hu).ne'
  · intro u hu v hv huv
    have h1 : (r / ‖L u‖) • L u = (r / ‖L v‖) • L v := add_left_cancel huv
    have h2 : (r / ‖L u‖) • u = (r / ‖L v‖) • v := by
      apply L.injective
      rw [map_smul, map_smul, h1]
    have h3 : r / ‖L u‖ = r / ‖L v‖ := by
      have := congrArg norm h2
      rwa [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 hu, mem_sphere_zero_iff_norm.1 hv,
        mul_one, mul_one, Real.norm_of_nonneg (div_pos hr (hL u hu)).le,
        Real.norm_of_nonneg (div_pos hr (hL v hv)).le] at this
    rw [h3] at h2
    exact smul_right_injective _ (div_pos hr (hL v hv)).ne' h2
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hr (hL u hu)).le, div_mul_cancel₀ _ (hL u hu).ne']
    · intro hy
      have hyx : ‖y - x‖ = r := mem_sphere_iff_norm.1 hy
      set w := L.symm (y - x)
      have hw : 0 < ‖w‖ := norm_pos_iff.2 ((L.symm.map_ne_zero_iff).2
        (norm_ne_zero_iff.1 (hyx ▸ hr.ne')))
      have hLu : L (‖w‖⁻¹ • w) = ‖w‖⁻¹ • (y - x) := by
        rw [map_smul, L.apply_symm_apply]
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw.ne']
      · have hn : ‖L (‖w‖⁻¹ • w)‖ = ‖w‖⁻¹ * r := by
          rw [hLu, norm_smul, norm_inv, norm_norm, hyx]
        show x + (r / ‖L (‖w‖⁻¹ • w)‖) • L (‖w‖⁻¹ • w) = y
        have hc : r / (‖w‖⁻¹ * r) * ‖w‖⁻¹ = 1 := by
          field_simp
        rw [hn, hLu, smul_smul, hc, one_smul, add_sub_cancel]

/-- The point of `ℝᵐ⁺¹` with first coordinates `v` and last coordinate `t`. -/
def euclidSnoc {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => v i) t)

/-- The first `m` coordinates of a point of `ℝᵐ⁺¹`. -/
def euclidInit {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => u (Fin.castSucc i))

/-- The last coordinate of `euclidSnoc v t` is `t`. -/
theorem euclidSnoc_last {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    euclidSnoc v t (Fin.last m) = t :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The first coordinates of `euclidSnoc v t` are those of `v`. -/
theorem euclidSnoc_castSucc {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) (i : Fin m) :
    euclidSnoc v t (Fin.castSucc i) = v i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

/-- A point of `ℝᵐ⁺¹` is its first coordinates followed by its last. -/
theorem euclidSnoc_euclidInit {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    euclidSnoc (euclidInit u) (u (Fin.last m)) = u := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [euclidSnoc_last]
  · rw [euclidSnoc_castSucc]
    rfl

/-- `euclidSnoc` is injective in both arguments. -/
theorem euclidSnoc_inj {m : ℕ} {v v' : EuclideanSpace ℝ (Fin m)} {t t' : ℝ}
    (h : euclidSnoc v t = euclidSnoc v' t') : v = v' ∧ t = t' := by
  refine ⟨?_, by rw [← euclidSnoc_last v t, h, euclidSnoc_last]⟩
  ext i
  rw [← euclidSnoc_castSucc v t i, h, euclidSnoc_castSucc]

/-- `‖(v, t)‖² = ‖v‖² + t²`. -/
theorem norm_euclidSnoc_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖euclidSnoc v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [euclidSnoc_castSucc, euclidSnoc_last]

/-- `euclidSnoc` of continuous maps is continuous. -/
theorem continuous_euclidSnoc {m : ℕ} {X : Type} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin m)} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => euclidSnoc (f y) (g y) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact hg
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hf)

/-- A norm whose square is `1` is `1`. -/
theorem norm_eq_one_of_sq {F : Type} [NormedAddCommGroup F] {u : F} (h : ‖u‖ ^ 2 = 1) :
    ‖u‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg u) zero_le_one two_ne_zero).1 (by rw [h, one_pow])

/-- A closed hemisphere `{u ∈ Sᵏ⁺¹ | 0 ≤ s u_last}`, `s = ±1`, is an embedded `(k+1)`-cell: it is
the graph `v ↦ (v, s √(1 - ‖v‖²))` over the closed unit ball of `ℝᵏ⁺¹`. -/
theorem isCell_hemisphere {k : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsCell (k + 1)
      {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ 0 ≤ s * u (Fin.last (k + 1))} := by
  have hB := isCell_closedBall (E := EuclideanSpace ℝ (Fin (k + 1))) finrank_euclideanSpace_fin 0
    one_pos
  have hs2 : s * s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  let φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun v => euclidSnoc v (s * √(1 - ‖v‖ ^ 2))
  have hφ : Continuous φ := continuous_euclidSnoc continuous_id
    (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)).sqrt)
  have hφi : Function.Injective φ := fun v v' h => (euclidSnoc_inj h).1
  have himg : φ '' closedBall 0 1 =
      {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ 0 ≤ s * u (Fin.last (k + 1))} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 : ‖v‖ ^ 2 ≤ 1 := by
        rw [mem_closedBall_zero_iff] at hv
        nlinarith [norm_nonneg v]
      refine ⟨mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sq ?_), ?_⟩
      · show ‖euclidSnoc v (s * √(1 - ‖v‖ ^ 2))‖ ^ 2 = 1
        rw [norm_euclidSnoc_sq, mul_pow, Real.sq_sqrt (sub_nonneg.2 hv1), sq s, hs2]
        ring
      · show 0 ≤ s * euclidSnoc v (s * √(1 - ‖v‖ ^ 2)) (Fin.last (k + 1))
        rw [euclidSnoc_last, ← mul_assoc, hs2, one_mul]
        exact Real.sqrt_nonneg _
    · rintro ⟨hu, hsu⟩
      have hn := norm_euclidSnoc_sq (euclidInit u) (u (Fin.last (k + 1)))
      rw [euclidSnoc_euclidInit, mem_sphere_zero_iff_norm.1 hu] at hn
      refine ⟨euclidInit u, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (euclidInit u), sq_nonneg (u (Fin.last (k + 1)))]
      · have ht : s * √(1 - ‖euclidInit u‖ ^ 2) = u (Fin.last (k + 1)) := by
          have h1 : 1 - ‖euclidInit u‖ ^ 2 = u (Fin.last (k + 1)) ^ 2 := by linarith
          rw [h1, Real.sqrt_sq_eq_abs]
          rcases hs with rfl | rfl
          · rw [one_mul, abs_of_nonneg (by linarith)]
          · rw [abs_of_nonpos (by linarith), neg_one_mul, neg_neg]
        show euclidSnoc (euclidInit u) (s * √(1 - ‖euclidInit u‖ ^ 2)) = u
        rw [ht, euclidSnoc_euclidInit]
  rw [← himg]
  exact hB.image hφ.continuousOn hφi.injOn

/-- The equator `{u ∈ Sᵏ⁺¹ | u_last = 0}` is an embedded `k`-sphere. -/
theorem isSphere_equator {k : ℕ} :
    IsSphere k
      {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ u (Fin.last (k + 1)) = 0} := by
  have hS := isSphere_sphere (E := EuclideanSpace ℝ (Fin (k + 1))) finrank_euclideanSpace_fin 0
    one_pos
  have hφ : Continuous fun w : EuclideanSpace ℝ (Fin (k + 1)) => euclidSnoc w 0 :=
    continuous_euclidSnoc continuous_id continuous_const
  have himg : (fun w : EuclideanSpace ℝ (Fin (k + 1)) => euclidSnoc w 0) '' sphere 0 1 =
      {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ u (Fin.last (k + 1)) = 0} := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sq ?_), euclidSnoc_last w 0⟩
      rw [norm_euclidSnoc_sq, mem_sphere_zero_iff_norm.1 hw]
      norm_num
    · rintro ⟨hu, h0⟩
      have hn := norm_euclidSnoc_sq (euclidInit u) (u (Fin.last (k + 1)))
      rw [euclidSnoc_euclidInit, mem_sphere_zero_iff_norm.1 hu, h0] at hn
      refine ⟨euclidInit u, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sq (by linarith)), ?_⟩
      show euclidSnoc (euclidInit u) 0 = u
      rw [← h0, euclidSnoc_euclidInit]
  rw [← himg]
  exact hS.image hφ.continuousOn fun w _ w' _ h => (euclidSnoc_inj h).1

/-- An embedded `(k+1)`-sphere is the union of two embedded `(k+1)`-cells, its hemispheres, which
meet in an embedded `k`-sphere, its equator (the decomposition used in Hatcher, Proposition
2B.1(b)). -/
theorem sphere_split {k : ℕ} {K : Set E} (hK : IsSphere (k + 1) K) :
    ∃ A B S : Set E, IsCell (k + 1) A ∧ IsCell (k + 1) B ∧ IsSphere k S ∧ A ∪ B = K ∧
      A ∩ B = S := by
  obtain ⟨h, hc, hi, rfl⟩ := hK
  set U := {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ 0 ≤ 1 * u (Fin.last (k + 1))}
  set D := {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ 0 ≤ -1 * u (Fin.last (k + 1))}
  set Q := {u : EuclideanSpace ℝ (Fin (k + 2)) | u ∈ sphere 0 1 ∧ u (Fin.last (k + 1)) = 0}
  have hU : U ⊆ sphere 0 1 := fun u hu => hu.1
  have hD : D ⊆ sphere 0 1 := fun u hu => hu.1
  have hQ : Q ⊆ sphere 0 1 := fun u hu => hu.1
  refine ⟨h '' U, h '' D, h '' Q, (isCell_hemisphere (Or.inl rfl)).image (hc.mono hU) (hi.mono hU),
    (isCell_hemisphere (Or.inr rfl)).image (hc.mono hD) (hi.mono hD),
    isSphere_equator.image (hc.mono hQ) (hi.mono hQ), ?_, ?_⟩
  · rw [← image_union]
    congr 1
    ext u
    constructor
    · rintro (hu | hu)
      exacts [hu.1, hu.1]
    · intro hu
      rcases le_total 0 (u (Fin.last (k + 1))) with h0 | h0
      · exact Or.inl ⟨hu, by linarith⟩
      · exact Or.inr ⟨hu, by linarith⟩
  · rw [← hi.image_inter hU hD]
    congr 1
    ext u
    constructor
    · rintro ⟨⟨hu, h1⟩, -, h2⟩
      exact ⟨hu, by linarith⟩
    · rintro ⟨hu, h0⟩
      exact ⟨⟨hu, by rw [h0, mul_zero]⟩, hu, by rw [h0, mul_zero]⟩

omit [NormedSpace ℝ E] in
/-- An embedded `0`-sphere is two distinct points. -/
theorem sphere_zero {K : Set E} (hK : IsSphere 0 K) : ∃ p q : E, p ≠ q ∧ K = {p, q} := by
  obtain ⟨h, -, hi, rfl⟩ := hK
  have hsph :
      sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 = {euclidSnoc 0 1, euclidSnoc 0 (-1)} := by
    ext u
    constructor
    · intro hu
      have hn := norm_euclidSnoc_sq (euclidInit u) (u (Fin.last 0))
      have h0 : euclidInit u = 0 := by
        ext i
        exact Fin.elim0 i
      rw [euclidSnoc_euclidInit, mem_sphere_zero_iff_norm.1 hu, h0, norm_zero] at hn
      have ht : u (Fin.last 0) = 1 ∨ u (Fin.last 0) = -1 := by
        have hm : (u (Fin.last 0) - 1) * (u (Fin.last 0) + 1) = 0 := by linear_combination -hn
        rcases mul_eq_zero.1 hm with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [← euclidSnoc_euclidInit u, h0]
      rcases ht with ht | ht
      · rw [ht]
        exact Or.inl rfl
      · rw [ht]
        exact Or.inr rfl
    · rintro (rfl | rfl) <;>
        refine mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sq ?_) <;>
        rw [norm_euclidSnoc_sq, norm_zero] <;> norm_num
  have hab : euclidSnoc (0 : EuclideanSpace ℝ (Fin 0)) 1 ≠ euclidSnoc 0 (-1) := fun h => by
    have := (euclidSnoc_inj h).2
    norm_num at this
  refine ⟨h (euclidSnoc 0 1), h (euclidSnoc 0 (-1)), fun he => hab (hi ?_ ?_ he), ?_⟩
  rotate_right
  · rw [hsph, image_pair]
  · exact hsph ▸ Or.inl rfl
  · exact hsph ▸ Or.inr rfl

/-- Closed balls are cells and spheres are spheres; an embedded sphere is two hemispheres meeting in
an equator; an embedded `0`-sphere is two points (the shapes of Hatcher 2B.1 and 2B.3). -/
theorem shapes : Shapes :=
  ⟨fun _ _ _ _ _ hE x _ hr => ⟨isCell_closedBall hE x hr, isSphere_sphere hE x hr⟩,
    fun _ _ _ _ _ hK => sphere_split hK, fun _ _ _ _ hK => sphere_zero hK⟩

end InvarianceOfDomain
