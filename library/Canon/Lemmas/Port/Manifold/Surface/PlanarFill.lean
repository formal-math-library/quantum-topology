import Canon.Lemmas.Port.Manifold.Surface.PlanarGlue

/-!
# A boundary circle of a planar region inside an embedded disc

Such a circle bounds a smaller disc in the embedded one. Either the whole region lies in that
smaller disc, or the smaller disc fills the hole and leaves a planar region with one hole fewer.
An embedded disc is itself planar.
-/

noncomputable section

open Complex Set Metric Function Bornology
open scoped Topology Real

namespace Port

/-- The point of the upper or lower hemisphere over a point of the disc. -/
def hemispherePoint (σ : ℝ) (hσ : σ ^ 2 = 1) (z : closedBall (0 : ℂ) 1) : TwoSphere :=
  ⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)], by
    have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    simp only [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_eq_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, hσ, Real.sq_sqrt (by nlinarith [norm_nonneg (z : ℂ)]), h2]
    ring⟩

/-- The map from the disc to a hemisphere is continuous. -/
lemma continuous_hemispherePoint (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Continuous (hemispherePoint σ hσ) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _
  fin_cases j <;> simp <;> fun_prop

/-- The map from the disc to a hemisphere is injective. -/
lemma hemispherePoint_injective (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Injective (hemispherePoint σ hσ) := fun z w h ↦ by
  have h' : ∀ i, (hemispherePoint σ hσ z : EuclideanSpace ℝ (Fin 3)) i =
      (hemispherePoint σ hσ w : EuclideanSpace ℝ (Fin 3)) i := fun i ↦ by rw [h]
  exact Subtype.ext (Complex.ext (by simpa [hemispherePoint] using h' 0)
    (by simpa [hemispherePoint] using h' 1))

/-- Every point of a hemisphere is in the image of the disc. -/
lemma exists_hemispherePoint_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {y : TwoSphere}
    (hy : 0 ≤ σ * (y : EuclideanSpace ℝ (Fin 3)) 2) : ∃ z, hemispherePoint σ hσ z = y := by
  set v : EuclideanSpace ℝ (Fin 3) := ↑y
  have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := mem_sphere_zero_iff_norm.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
    simpa [sq_abs] using this
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  refine ⟨⟨⟨v 0, v 1⟩, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext (PiLp.ext fun j ↦ ?_)⟩
  · nlinarith [norm_nonneg (⟨v 0, v 1⟩ : ℂ)]
  · have hrt : σ * √(1 - ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2) = v 2 := by
      rw [hn, show 1 - (v 0 ^ 2 + v 1 ^ 2) = (σ * v 2) ^ 2 by rw [mul_pow, hσ]; linarith,
        Real.sqrt_sq hy, ← mul_assoc, ← sq, hσ, one_mul]
    fin_cases j <;> simp [hemispherePoint, hrt, v]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {f : S → TwoSphere}
  {ι : Type} [Finite ι] {g : ι → ℂ → TwoSphere} {p : ℂ → S}

omit [Nonempty S] in
/-- An embedded closed disc is planar, with one hole. -/
lemma IsDiscMap.isPlanar (hp : IsDiscMap p) : IsPlanar (p '' closedBall 0 1) := by
  classical
  set d : ℂ → closedBall (0 : ℂ) 1 := fun z ↦
    if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, by simp⟩
  have hd : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → (d z : ℂ) = z := fun {z} h ↦ by
    simp only [d, dif_pos h]
  have hdc : ContinuousOn d (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun z ↦ Subtype.ext (hd z.2).symm
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  set inv := invFunOn p (closedBall (0 : ℂ) 1)
  refine ⟨fun x ↦ hemispherePoint 1 h1 (d (inv x)), Unit, inferInstance,
    fun _ ↦ hemispherePoint (-1) h2 ∘ d,
    { isCompact := hp.isCompact_image
      continuousOn := (continuous_hemispherePoint 1 h1).comp_continuousOn (hdc.comp
        (continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn)
        fun x hx ↦ invFunOn_mem hx)
      injOn := ?_
      isDiscMap := fun _ ↦ ⟨(continuous_hemispherePoint _ h2).comp_continuousOn hdc,
        fun z hz w hw h ↦ by rw [← hd hz, hemispherePoint_injective _ h2 h, hd hw]⟩
      disjoint := fun a b h ↦ absurd (Subsingleton.elim a b) h
      image_eq := ?_ }⟩
  · intro x hx y hy h
    have := congrArg Subtype.val (hemispherePoint_injective _ h1 h)
    rw [hd (invFunOn_mem hx), hd (invFunOn_mem hy)] at this
    rw [← invFunOn_eq hx, this, invFunOn_eq hy]
  · have h3 : ∀ {σ : ℝ} (hσ : σ ^ 2 = 1) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 →
        (hemispherePoint σ hσ (d z) : EuclideanSpace ℝ (Fin 3)) 2 = σ * √(1 - ‖z‖ ^ 2) :=
      fun hσ z hz ↦ by simp [hemispherePoint, hd hz]
    ext y
    simp only [mem_compl_iff, mem_iUnion, exists_const, mem_image, not_exists, not_and]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩ w hw h
      have hw' := ball_subset_closedBall hw
      have := congrArg (fun v : TwoSphere ↦ (v : EuclideanSpace ℝ (Fin 3)) 2) h
      simp only [comp_apply, h3 h2 w hw', inv, hp.injOn.leftInvOn_invFunOn hz, h3 h1 z hz] at this
      have hpos : 0 < √(1 - ‖w‖ ^ 2) := Real.sqrt_pos.2 (by
        nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w])
      linarith [Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]
    · intro h
      by_cases hy : 0 ≤ (1 : ℝ) * (y : EuclideanSpace ℝ (Fin 3)) 2
      · obtain ⟨z, hz⟩ := exists_hemispherePoint_eq h1 hy
        refine ⟨p z, ⟨z, z.2, rfl⟩, ?_⟩
        simp only [inv, hp.injOn.leftInvOn_invFunOn z.2]
        rw [← hz]
        exact congrArg _ (Subtype.ext (hd z.2))
      · obtain ⟨z, hz⟩ := exists_hemispherePoint_eq h2 (y := y) (by linarith)
        have hlt : ‖(z : ℂ)‖ < 1 := by
          refine (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h' ↦ hy ?_
          rw [← hz]
          simp [hemispherePoint, h']
        refine absurd ?_ (h z (mem_ball_zero_iff.2 hlt))
        rw [comp_apply, ← hz]
        exact congrArg _ (Subtype.ext (hd z.2))

omit [Finite ι] [T2Space S] in
/-- A boundary circle of a planar region, parametrised by the angle. -/
lemma IsPlanarRegion.exists_circle_param (h : IsPlanarRegion K f g) (i : ι) :
    ∃ γ : ℂ → S, ContinuousOn γ (sphere 0 1) ∧ InjOn γ (sphere 0 1) ∧
      γ '' sphere 0 1 = IsPlanarRegion.circle K f g i ∧
      ∀ z ∈ sphere (0 : ℂ) 1, f (γ z) = g i z := by
  have hmem : ∀ z ∈ sphere (0 : ℂ) 1, g i z ∈ f '' K := fun z hz ↦
    h.mem_image_of_mem_sphere i (mem_sphere_zero_iff_norm.1 hz)
  refine ⟨fun z ↦ invFunOn f K (g i z),
    h.continuousOn_inv.comp ((h.isDiscMap i).continuousOn.mono sphere_subset_closedBall) hmem,
    fun z hz w hw e ↦ (h.isDiscMap i).injOn (sphere_subset_closedBall hz)
      (sphere_subset_closedBall hw) (by
        rw [← invFunOn_eq (hmem z hz), show invFunOn f K (g i z) = invFunOn f K (g i w) from e,
          invFunOn_eq (hmem w hw)]),
    Subset.antisymm ?_ ?_, fun z hz ↦ invFunOn_eq (hmem z hz)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨invFunOn_mem (hmem z hz), z, hz, (invFunOn_eq (hmem z hz)).symm⟩
  · rintro x ⟨hx, z, hz, hzx⟩
    exact ⟨z, hz, by simp only; rw [hzx, h.injOn.leftInvOn_invFunOn hx]⟩

/-- **Filling a hole**: a boundary circle inside an embedded disc either encloses the region in
the disc, or bounds a disc in it which fills the hole. -/
theorem IsPlanarRegion.exists_fill (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p) {i : ι} (hi : IsPlanarRegion.circle K f g i ⊆ p '' closedBall 0 1) :
    K ⊆ p '' closedBall 0 1 ∨
      ∃ (T : Set S) (f' : S → TwoSphere) (ι' : Type) (_ : Finite ι') (g' : ι' → ℂ → TwoSphere),
        IsPlanarRegion (K ∪ T) f' g' ∧ Nat.card ι' < Nat.card ι := by
  have hfinv := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hp.continuousOn hp.injOn
  obtain ⟨γ, hγc, hγi, hγim, hγg⟩ := h.exists_circle_param i
  have hγp : ∀ u : Circle, γ u ∈ p '' closedBall 0 1 := fun u ↦
    hi (hγim ▸ mem_image_of_mem γ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))
  set J : Circle → ℂ := fun u ↦ invFunOn p (closedBall 0 1) (γ u)
  have hJc : Continuous J := hfinv.comp_continuous (hγc.comp_continuous continuous_subtype_val
    fun u ↦ mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)) hγp
  have hJi : Injective J := fun u v e ↦ Circle.ext (hγi (mem_sphere_zero_iff_norm.2
    (Circle.norm_coe u)) (mem_sphere_zero_iff_norm.2 (Circle.norm_coe v))
    (by rw [← invFunOn_eq (hγp u), ← invFunOn_eq (hγp v)]; exact congrArg p e))
  obtain ⟨F, hFc, hFi, hFS, -, hΩb, -, hfr⟩ := exists_jordan_disc hJc hJi
  have hJB : ∀ u, J u ∈ closedBall (0 : ℂ) 1 := fun u ↦ invFunOn_mem (hγp u)
  have hFm : MapsTo F (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with hlt | heq
    · by_contra hout
      rw [mem_closedBall_zero_iff, not_le] at hout
      set R := (fun t : ℝ ↦ t • F z) '' Ici 1
      have hRout : ∀ y ∈ R, 1 < ‖y‖ := by
        rintro _ ⟨t, ht, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)]
        nlinarith [mem_Ici.1 ht, norm_nonneg (F z)]
      have hsub : R ⊆ F '' ball 0 1 := by
        refine (isPreconnected_Ici.image _ (by fun_prop)).subset_left_of_subset_union
          (v := (closure (F '' ball 0 1))ᶜ) ?_ isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) (fun y hy ↦ ?_)
          ⟨F z, ⟨1, le_refl (1 : ℝ), one_smul ℝ (F z)⟩,
            mem_image_of_mem F (mem_ball_zero_iff.2 hlt)⟩
        · exact (IsDiscMap.mk hFc hFi).isOpen_image_ball hasPlaneCharts_plane
        · by_cases hyc : y ∈ closure (F '' ball 0 1)
          · refine Or.inl (by_contra fun hyF ↦ ?_)
            have hfy : y ∈ frontier (F '' ball 0 1) :=
              ⟨hyc, fun h' ↦ hyF (interior_subset h')⟩
            rw [hfr] at hfy
            obtain ⟨u, rfl⟩ := hfy
            exact (hRout _ hy).not_ge (mem_closedBall_zero_iff.1 (hJB u))
          · exact Or.inr hyc
      obtain ⟨C, hC⟩ := hΩb.exists_norm_le
      have hC' := hC _ (hsub ⟨max 1 (C + 1), le_max_left 1 (C + 1), rfl⟩)
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at hC'
      nlinarith [le_max_right (1 : ℝ) (C + 1), le_max_left (1 : ℝ) (C + 1)]
    · obtain ⟨u, hu⟩ : F z ∈ range J := hFS ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 heq)
      exact hu ▸ hJB u
  set q := p ∘ F
  have hq : IsDiscMap q := hp.comp ⟨hFc, hFi⟩ hFm
  have hqp : q '' closedBall 0 1 ⊆ p '' closedBall 0 1 := by
    rw [image_comp]; exact image_mono hFm.image_subset
  have hqS : q '' sphere 0 1 = IsPlanarRegion.circle K f g i := by
    rw [image_comp, hFS, ← hγim]
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), (invFunOn_eq (hγp u)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨J ⟨z, hz⟩, mem_range_self _, invFunOn_eq (hγp ⟨z, hz⟩)⟩
  have hsplit : ∀ z ∈ closedBall (0 : ℂ) 1, q z ∉ q '' ball 0 1 →
      q z ∈ IsPlanarRegion.circle K f g i := fun z hz hzb ↦ hqS ▸ mem_image_of_mem q
    (mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm
      (not_lt.1 fun hlt ↦ hzb (mem_image_of_mem q (mem_ball_zero_iff.2 hlt)))))
  by_cases hin : (interior K ∩ q '' ball 0 1).Nonempty
  · refine Or.inl ?_
    have hsub : interior K ⊆ q '' ball 0 1 :=
      (h.isPreconnected_interior hS).subset_left_of_subset_union
      (hq.isOpen_image_ball hS) hq.isCompact_image.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun x hx ↦ ?_) hin
    · rw [← h.closure_interior hS]
      exact (closure_minimal (hsub.trans (image_mono ball_subset_closedBall))
        hq.isCompact_image.isClosed).trans hqp
    · by_cases hxq : x ∈ q '' closedBall 0 1
      · obtain ⟨z, hz, rfl⟩ := hxq
        refine Or.inl (by_contra fun hzb ↦ ?_)
        exact (h.mem_interior_iff hS (interior_subset hx)).1 hx i (hsplit z hz hzb)
      · exact Or.inr hxq
  refine Or.inr ⟨q '' closedBall 0 1, ?_⟩
  have hdis : Disjoint (q '' ball 0 1) K := by
    rw [← h.closure_interior hS]
    exact (disjoint_left.2 fun x hx hx' ↦ hin ⟨x, hx', hx⟩).closure_right (hq.isOpen_image_ball hS)
  have hqK : ∀ z ∈ closedBall (0 : ℂ) 1, q z ∈ K ↔ ‖z‖ = 1 := fun z hz ↦
    ⟨fun hzK ↦ (mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun hlt ↦
      disjoint_left.1 hdis (mem_image_of_mem q (mem_ball_zero_iff.2 hlt)) hzK),
      fun h1 ↦ (hqS ▸ mem_image_of_mem q (mem_sphere_zero_iff_norm.2 h1) :
        q z ∈ IsPlanarRegion.circle K f g i).1⟩
  have hmem : ∀ z : sphere (0 : ℂ) 1, f (q z) ∈ g i '' sphere 0 1 := fun z ↦
    (hqS ▸ mem_image_of_mem q z.2 : q z ∈ IsPlanarRegion.circle K f g i).2
  have hgi : InjOn (g i) (sphere 0 1) := (h.isDiscMap i).injOn.mono sphere_subset_closedBall
  let κ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z ↦
    ⟨invFunOn (g i) (sphere 0 1) (f (q z)), invFunOn_mem (hmem z)⟩
  have hκc : Continuous κ := Continuous.subtype_mk
    ((continuousOn_invFunOn (isCompact_sphere _ _) ((h.isDiscMap i).continuousOn.mono
      sphere_subset_closedBall) hgi).comp_continuous ((h.continuousOn.comp_continuous
        (hq.continuousOn.comp_continuous continuous_subtype_val fun z ↦
          sphere_subset_closedBall z.2)
        fun z ↦ (hqK z (sphere_subset_closedBall z.2)).2 (mem_sphere_zero_iff_norm.1 z.2))) hmem) _
  have hκg : ∀ z, g i (κ z) = f (q z) := fun z ↦ invFunOn_eq (hmem z)
  have hκb : Bijective κ := by
    refine ⟨fun z w e ↦ Subtype.ext (hq.injOn (sphere_subset_closedBall z.2)
      (sphere_subset_closedBall w.2) (h.injOn
        ((hqK z (sphere_subset_closedBall z.2)).2 (mem_sphere_zero_iff_norm.1 z.2))
        ((hqK w (sphere_subset_closedBall w.2)).2 (mem_sphere_zero_iff_norm.1 w.2))
        (by rw [← hκg, ← hκg, e]))), fun w ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∈ q '' sphere 0 1 ∧ f x = g i w := by
      have := mem_image_of_mem (g i) w.2
      rw [← h.image_circle i, ← hqS] at this
      exact this
    obtain ⟨⟨z, hz, rfl⟩, hzw⟩ := hx
    exact ⟨⟨z, hz⟩, Subtype.ext (hgi (κ _).2 w.2 ((hκg ⟨z, hz⟩).trans hzw))⟩
  let R := radialHomeomorph (hκc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb))
  have hR : ∀ z, ‖R z‖ = ‖z‖ := fun z ↦ norm_radialHomeomorph _ z
  have hRm : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hR]; exact mem_closedBall_zero_iff.1 hz
  obtain ⟨f', hf', -, -⟩ := h.glue hq i ⟨R.continuous.continuousOn, R.injective.injOn⟩ hRm
    (fun z hz hzK ↦ by
      rw [show R z = κ ⟨z, mem_sphere_zero_iff_norm.2 ((hqK z hz).1 hzK)⟩ from
        radialHomeomorph_coe _ ⟨z, _⟩, hκg])
    (fun z hz h1 ↦ (hqK z hz).2 (hR z ▸ h1)) (κ := Empty) (c := fun e ↦ e.elim)
    (fun e ↦ e.elim) (fun e ↦ e.elim) (fun e ↦ e.elim) (by
      rw [iUnion_of_empty, eq_comm, sdiff_eq_empty]
      exact fun z hz ↦ ⟨R.symm z, mem_closedBall_zero_iff.2 (by
        rw [← hR, R.apply_symm_apply]; exact (mem_ball_zero_iff.1 hz).le), R.apply_symm_apply z⟩)
  refine ⟨f', _, inferInstance, _, hf', ?_⟩
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_empty,
    add_zero]
  exact Fintype.card_subtype_lt (x := i) (by simp)

end Port

end
