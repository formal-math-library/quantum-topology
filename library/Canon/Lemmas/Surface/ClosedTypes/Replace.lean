/-
Replacing a piece of a glued surface.
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.ClosedTypes.Join
import Canon.Lemmas.Surface.ClosedTypes.Split

/-!
# Replacing a piece of a glued surface

If every closed surface obtained from a surface of type `(g₀, a₀ + 2 b₀, 0)` by gluing `a₀`
boundary circles antipodally and the others in pairs is also so obtained with the numbers
`(g₀', a₀', b₀')`, then the same change may be made inside every larger gluing.

* `Surface.isPlanarAt_coe_iff_of_mem_nhds`: planarity in a neighbourhood of the point.
* `Surface.IsOfType.exists_cap`: a boundary circle capped by a disc.
* `Surface.IsClosedGluing.exists_disc`: a given disc of a glued surface may be taken among the
  planar points of the surface that is glued.
* `Surface.IsClosedGluing.exists_replace`, `Surface.IsClosedGluing.replace`: the replacement.
-/

open Set Function Metric Topology

namespace Surface

/-- Planarity at a point of a subset which is a neighbourhood of the point. -/
theorem isPlanarAt_coe_iff_of_mem_nhds {Y : Type*} [TopologicalSpace Y] {A : Set Y} {x : A}
    (h : A ∈ 𝓝 (x : Y)) : IsPlanarAt (x : Y) ↔ IsPlanarAt x := by
  have hx : (x : Y) ∈ interior A := mem_interior_iff_mem_nhds.2 h
  refine ⟨fun hp => IsPlanarAt.of_mem_interior hx hp, fun hp => ?_⟩
  have hemb : IsOpenEmbedding (inclusion (interior_subset : interior A ⊆ A)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    exact isOpen_interior.preimage continuous_subtype_val
  exact (isPlanarAt_subtype_iff isOpen_interior).2
    ((isPlanarAt_iff_of_isOpenEmbedding hemb (x := ⟨x, hx⟩)).1 hp)

/-- **Capping a boundary circle.**  A surface of type `(g, k + 1, 0)` embeds into a compact
surface of type `(g, k, 0)` as the complement of an open disc, with the circle going to the
boundary of the disc; the other boundary points stay boundary points and are off the chart. -/
theorem IsOfType.exists_cap {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {g k : ℕ} (hS : IsOfType S g (k + 1) 0) {c : Circle → S} (hc : Continuous c)
    (hci : Injective c) (hcb : ∀ z, ¬ IsPlanarAt (c z)) :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : CompactSpace S₀) (_ : T2Space S₀) (G : S → S₀)
      (cap : EuclideanSpace ℝ (Fin 2) → S₀),
      IsOfType S₀ g k 0 ∧ Continuous G ∧ Injective G ∧ IsOpenEmbedding cap ∧
      range G = (cap '' ball 0 1)ᶜ ∧ (∀ z, G (c z) ∈ cap '' sphere 0 1) ∧
      ∀ x, ¬ IsPlanarAt x → x ∉ range c → ¬ IsPlanarAt (G x) ∧ G x ∉ range cap := by
  classical
  obtain ⟨E, hE, hEd, -, -⟩ := exists_isOfType g (1 + k)
  have hS' : IsOfType S g (1 + k) 0 := by
    rw [add_comm]
    exact hS
  obtain ⟨H, ε, hH⟩ := hS'.exists_homeomorph_compl_discs_of_circles (k := 1) (m := k)
    (γ := fun _ => c) (fun _ => hc) (fun _ => hci) (fun _ z => hcb z)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ⟨Homeomorph.refl _⟩ hE hEd
  let E₁ : Fin k → EuclideanSpace ℝ (Fin 2) → standard g := fun j => E (Fin.natAdd 1 j)
  set T : Set (standard g) := (⋃ j, E₁ j '' ball 0 1)ᶜ with hT
  have hTc : IsClosed T := (isOpen_iUnion fun j => (hE _).isOpenMap _ isOpen_ball).isClosed_compl
  have hcs : CompactSpace ↥(standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : CompactSpace T := isCompact_iff_compactSpace.1 (IsClosed.isCompact hTc)
  set O : Set (standard g) := (⋃ j, E₁ j '' closedBall 0 1)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall 0 1).image (hE _).continuous).isClosed).isOpen_compl
  have hOT : O ⊆ T :=
    compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall)
  have h01 : ∀ j : Fin k, Fin.castAdd k (0 : Fin 1) ≠ Fin.natAdd 1 j := fun j h => by
    simp [Fin.ext_iff] at h
    omega
  obtain ⟨D, hD, hDO, -, hDb, -, hDs⟩ := exists_isOpenEmbedding_range_subset (hE (Fin.castAdd k 0))
    hOo (fun y hy h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hEd (h01 j)) hy hj)
  let cap : EuclideanSpace ℝ (Fin 2) → T := fun v => ⟨D v, hOT (hDO (mem_range_self v))⟩
  have hcap : IsOpenEmbedding cap := by
    refine .of_continuous_injective_isOpenMap (hD.continuous.subtype_mk _)
      (fun v w h => hD.injective (congrArg Subtype.val h)) fun U hU => ?_
    rw [show cap '' U = Subtype.val ⁻¹' (D '' U) from Set.ext fun y =>
      ⟨fun ⟨v, hv, hvy⟩ => ⟨v, hv, congrArg Subtype.val hvy⟩,
        fun ⟨v, hv, hvy⟩ => ⟨v, hv, Subtype.ext hvy⟩⟩]
    exact (hD.isOpenMap U hU).preimage continuous_subtype_val
  have hHT : ∀ x, (H x : standard g) ∈ T := fun x h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (H x).2 (mem_iUnion.2 ⟨_, hj⟩)
  let G : S → T := fun x => ⟨H x, hHT x⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, G, cap,
    ⟨E₁, ∅, fun j => hE _, fun i j hij => hEd fun h => hij (Fin.natAdd_injective _ _ h),
      fun j => by simp, rfl, ⟨Homeomorph.setCongr (by simp [T])⟩⟩,
    (continuous_subtype_val.comp H.continuous).subtype_mk _,
    fun x y h => H.injective (Subtype.ext (congrArg (fun t : T => (t : standard g)) h)), hcap,
    ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨v, hv, hvx⟩
      have h1 : D v ∈ D '' ball 0 1 := mem_image_of_mem D hv
      rw [hDb, show D v = (H x : standard g) from congrArg Subtype.val hvx] at h1
      exact (H x).2 (mem_iUnion.2 ⟨_, h1⟩)
    · intro hy
      have h1 : (y : standard g) ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
        intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        induction j using Fin.addCases with
        | left i =>
          rw [Subsingleton.elim i 0, ← hDb] at hj
          obtain ⟨v, hv, hvy⟩ := hj
          exact hy ⟨v, hv, Subtype.ext hvy⟩
        | right i => exact y.2 (mem_iUnion.2 ⟨i, hj⟩)
      exact ⟨H.symm ⟨y, h1⟩, Subtype.ext (by simp [G])⟩
  · intro z
    have h1 : (H (c z) : standard g) ∈ D '' sphere 0 1 := by
      rw [hDs, hH 0 z]
      exact ⟨_, by rw [mem_sphere_zero_iff_norm, norm_circlePlane], rfl⟩
    obtain ⟨v, hv, hvz⟩ := h1
    exact ⟨v, hv, Subtype.ext hvz⟩
  · intro x hx hxc
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((not_isPlanarAt_compl_iUnion_iff
      (StandardModel.exists_chart g) (fun j => (hE j).continuous) (H x)).1
        ((not_congr (isPlanarAt_homeomorph_iff H)).2 hx))
    induction j using Fin.addCases with
    | left i =>
      rw [Subsingleton.elim i 0, ← range_circlePlane] at hj
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hj
      refine absurd ⟨w ^ (ε 0 : ℤ), H.injective (Subtype.ext ?_)⟩ hxc
      rw [hH, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      exact hw
    | right i =>
      refine ⟨(not_isPlanarAt_compl_iUnion_iff (D := E₁) (StandardModel.exists_chart g)
        (fun j => (hE _).continuous) (G x)).2 (mem_iUnion.2 ⟨i, hj⟩), ?_⟩
      rintro ⟨v, hv⟩
      exact hDO ⟨v, congrArg Subtype.val hv⟩
        (mem_iUnion.2 ⟨i, image_mono sphere_subset_closedBall hj⟩)

/-- **A given disc among the planar points.**  A gluing of a space `Y` can be changed so that
the closed disc of a chart is the image of a closed disc of planar points. -/
theorem IsClosedGluing.exists_disc {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g a b : ℕ}
    (hY : IsClosedGluing Y g a b) {cap : EuclideanSpace ℝ (Fin 2) → Y}
    (hcap : IsOpenEmbedding cap) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (γf : Fin a → Circle → P) (γt : Fin b → Bool → Circle → P) (q : P → Y)
      (d : EuclideanSpace ℝ (Fin 2) → P),
      IsOfType P g (a + 2 * b) 0 ∧ IsCircleGluing γf γt (fun i : Fin 0 => i.elim0) q ∧
      Surjective q ∧ IsOpenEmbedding d ∧ (∀ v, IsPlanarAt (d v)) ∧
      (∀ v x, q x = q (d v) → x = d v) ∧
      q '' (d '' ball 0 1) = cap '' ball 0 1 ∧ q '' (d '' sphere 0 1) = cap '' sphere 0 1 := by
  classical
  obtain ⟨P, _, _, _, γf, γt, q, hP, hq, hqs⟩ := hY
  -- a planar point has a fibre of one point
  have hsingle : ∀ {x y}, IsPlanarAt x → q y = q x → y = x := by
    intro x y hx h
    rcases (hq.eq_iff y x).1 h with h | ⟨i, z, -, rfl⟩ | ⟨i, s, z, -, rfl⟩
    · exact h
    · exact absurd hx (hq.not_isPlanarAt (Sum.inl i) _)
    · exact absurd hx (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, !s))) _)
  set C : Set P := ⋃ k, range (gluingCircles γf γt (fun i : Fin 0 => i.elim0) k) with hC
  have hCc : IsClosed C :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hq.continuous_circle k)).isClosed
  set O : Set Y := (q '' C)ᶜ with hO
  have hOo : IsOpen O := (hCc.isCompact.image hq.continuous).isClosed.isOpen_compl
  obtain ⟨x₀, hx₀U, hx₀⟩ := hP.exists_isPlanarAt_mem
    (U := q ⁻¹' (cap '' ball 0 1)) ((hcap.isOpenMap _ isOpen_ball).preimage hq.continuous)
    ⟨(hqs (cap 0)).choose, 0, mem_ball_self one_pos, (hqs (cap 0)).choose_spec.symm⟩
  obtain ⟨w, hw, hwx⟩ := hx₀U
  have hx₀O : cap w ∈ O := by
    rintro ⟨y, hy, hyx⟩
    obtain rfl := hsingle hx₀ (hyx.trans hwx)
    obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hy
    exact hq.not_isPlanarAt k z hx₀
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (isOpen_ball.mem_nhds hw) ((hOo.preimage hcap.continuous).mem_nhds hx₀O))
  let σ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft w)
  have hσ : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, σ v ∈ closedBall w r := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    simp only [σ, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply,
      Homeomorph.coe_addLeft, mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hv
  obtain ⟨T, hT, -⟩ := exists_homeomorph_image_chart_ball hcap isClosed_empty (disjoint_empty _)
    (γ := σ) σ.continuous.continuousOn σ.injective.injOn
    (fun v hv => ball_subset_closedBall (hrs (hσ v hv)).1) one_pos le_rfl
  obtain ⟨D, hD, hDO, -, hDb, hDc, hDs⟩ := exists_isOpenEmbedding_range_subset
    (hcap.comp σ.isOpenEmbedding) hOo (by
      rintro _ ⟨v, hv, rfl⟩
      exact (hrs (hσ v hv)).2)
  -- the lift of the chart
  have hsec : ∀ v, ∃ x, q x = D v ∧ IsPlanarAt x := by
    intro v
    obtain ⟨x, hx⟩ := hqs (D v)
    refine ⟨x, hx, by_contra fun hp => hDO (mem_range_self v) ⟨x, ?_, hx⟩⟩
    let e : Fin (a + 2 * b) ≃ Fin a ⊕ (Fin b × Bool) ⊕ Fin 0 :=
      (Fintype.equivFinOfCardEq (by simp; ring)).symm
    obtain ⟨i, z, hiz⟩ := hP.exists_eq_of_not_isPlanarAt
      (γ := fun i => gluingCircles γf γt (fun i : Fin 0 => i.elim0) (e i))
      (fun i => hq.continuous_circle _) (fun i => hq.injective_circle _)
      (fun i z => hq.not_isPlanarAt _ z)
      (fun i j h => hq.pairwise_disjoint fun h' => h (e.injective h')) hp
    exact mem_iUnion.2 ⟨e i, z, hiz.symm⟩
  choose d hdq hdp using hsec
  have hdc : Continuous d := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    rw [show d ⁻¹' K = D ⁻¹' (q '' K) from Set.ext fun v =>
      ⟨fun h => ⟨d v, h, hdq v⟩, fun ⟨y, hy, hyv⟩ => by
        rw [mem_preimage, ← hsingle (hdp v) (hyv.trans (hdq v).symm)]
        exact hy⟩]
    exact (hK.isCompact.image hq.continuous).isClosed.preimage hD.continuous
  have hd : IsOpenEmbedding d := by
    refine .of_continuous_injective_isOpenMap hdc
      (fun v u h => hD.injective (by rw [← hdq v, ← hdq u, h])) fun U hU => ?_
    rw [show d '' U = q ⁻¹' (D '' U) from Set.ext fun y => ⟨?_, ?_⟩]
    · exact (hD.isOpenMap U hU).preimage hq.continuous
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hdq v).symm⟩
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, hv, (hsingle (hdp v) (hvy.symm.trans (hdq v).symm)).symm⟩
  have himage : ∀ K, q '' (d '' K) = D '' K := fun K => by
    rw [image_image]
    exact image_congr fun v _ => hdq v
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hTb : T '' (D '' ball 0 1) = cap '' ball 0 1 := by
    rw [hDb, image_comp]
    exact hT
  have hTc : T '' (D '' closedBall 0 1) = cap '' closedBall 0 1 := by
    have h1 : ∀ {f : EuclideanSpace ℝ (Fin 2) → Y}, Continuous f →
        f '' closedBall 0 1 = closure (f '' ball 0 1) := by
      intro f hf
      rw [← hcl]
      exact image_closure_of_isCompact (hcl ▸ isCompact_closedBall 0 1) hf.continuousOn
    rw [h1 hD.continuous, T.image_closure, hTb, ← h1 hcap.continuous]
  refine ⟨P, inferInstance, inferInstance, inferInstance, γf, γt, T ∘ q, d, hP,
    { hq with
      continuous := T.continuous.comp hq.continuous
      eq_iff := fun x y => T.injective.eq_iff.trans (hq.eq_iff x y) },
    T.surjective.comp hqs, hd, hdp, fun v x h => hsingle (hdp v) (T.injective h), ?_, ?_⟩
  · rw [image_comp, himage, hTb]
  · rw [image_comp, himage, ← closedBall_sdiff_ball, image_sdiff hD.injective,
      image_sdiff T.injective, hTb, hTc, image_sdiff hcap.injective]

/-- **Replacing a piece**, by one of the possible replacements. -/
theorem IsClosedGluing.exists_replace {g₀ a₀ b₀ : ℕ} {Q : ℕ → ℕ → ℕ → Prop}
    (hrep : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y],
      IsClosedGluing Y g₀ a₀ b₀ → ∃ g a b, Q g a b ∧ IsClosedGluing Y g a b)
    {X : Type*} [TopologicalSpace X] [T2Space X] {g₁ a₁ b₁ : ℕ}
    (hX : IsClosedGluing X (g₀ + g₁) (a₀ + a₁) (b₀ + b₁)) :
    ∃ g a b, Q g a b ∧ IsClosedGluing X (g + g₁) (a + a₁) (b + b₁) := by
  classical
  obtain ⟨P, _, _, _, γf, γt, q, hP, hq, hqs⟩ := hX
  -- the circles of the piece and of the rest
  let αf : Fin a₀ → Circle → P := fun i => γf (Fin.castAdd a₁ i)
  let αt : Fin b₀ → Bool → Circle → P := fun i => γt (Fin.castAdd b₁ i)
  let βf : Fin a₁ → Circle → P := fun i => γf (Fin.natAdd a₀ i)
  let βt : Fin b₁ → Bool → Circle → P := fun i => γt (Fin.natAdd b₀ i)
  let ι₀ := Fin a₀ ⊕ (Fin b₀ × Bool) ⊕ Fin 0
  let ι₁ := Fin a₁ ⊕ (Fin b₁ × Bool) ⊕ Fin 0
  let e₀ : Fin (a₀ + 2 * b₀) ≃ ι₀ := (Fintype.equivFinOfCardEq (by simp [ι₀]; ring)).symm
  let e₁ : Fin (a₁ + 2 * b₁) ≃ ι₁ := (Fintype.equivFinOfCardEq (by simp [ι₁]; ring)).symm
  let incl : ι₀ ⊕ ι₁ → Fin (a₀ + a₁) ⊕ (Fin (b₀ + b₁) × Bool) ⊕ Fin 0 :=
    Sum.elim (Sum.map (Fin.castAdd a₁) (Sum.map (Prod.map (Fin.castAdd b₁) id) id))
      (Sum.map (Fin.natAdd a₀) (Sum.map (Prod.map (Fin.natAdd b₀) id) id))
  let incl' : Fin (a₀ + a₁) ⊕ (Fin (b₀ + b₁) × Bool) ⊕ Fin 0 → ι₀ ⊕ ι₁ :=
    Sum.elim (Fin.addCases (fun i => Sum.inl (Sum.inl i)) fun i => Sum.inr (Sum.inl i))
      (Sum.elim (fun p => Fin.addCases (fun i => Sum.inl (Sum.inr (Sum.inl (i, p.2))))
        (fun i => Sum.inr (Sum.inr (Sum.inl (i, p.2)))) p.1) fun i => i.elim0)
  have hincl : Injective incl := LeftInverse.injective (g := incl') (by
    rintro ((i | ⟨i, s⟩ | i) | (i | ⟨i, s⟩ | i)) <;>
      first | exact i.elim0 | simp [incl, incl'])
  have hα : ∀ k, gluingCircles αf αt (fun i : Fin 0 => i.elim0) k =
      gluingCircles γf γt (fun i : Fin 0 => i.elim0) (incl (Sum.inl k)) := by
    rintro (i | ⟨i, s⟩ | i) <;> rfl
  have hβ : ∀ k, gluingCircles βf βt (fun i : Fin 0 => i.elim0) k =
      gluingCircles γf γt (fun i : Fin 0 => i.elim0) (incl (Sum.inr k)) := by
    rintro (i | ⟨i, s⟩ | i) <;> rfl
  let e : Fin ((a₀ + 2 * b₀) + (a₁ + 2 * b₁)) → Fin (a₀ + a₁) ⊕ (Fin (b₀ + b₁) × Bool) ⊕ Fin 0 :=
    fun i => incl (Fin.addCases (fun i => Sum.inl (e₀ i)) (fun i => Sum.inr (e₁ i)) i)
  have he : Injective e := by
    refine hincl.comp fun i j h => ?_
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp_all
  have hk : a₀ + a₁ + 2 * (b₀ + b₁) = (a₀ + 2 * b₀) + (a₁ + 2 * b₁) := by omega
  rw [hk] at hP
  obtain ⟨A, B, c, hA, hB, hAB, hint, hc, hci, hBt, hAt, hcB, hcA, hαA, hβB⟩ :=
    hP.exists_split (γ := fun i => gluingCircles γf γt (fun i : Fin 0 => i.elim0) (e i))
      (fun i => hq.continuous_circle _) (fun i => hq.injective_circle _)
      (fun i z => hq.not_isPlanarAt _ z) (fun i j h => hq.pairwise_disjoint fun h' => h (he h'))
  have hαA' : ∀ k z, gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z ∉ A := by
    intro k z
    simpa [e, hα] using hαA (e₀.symm k) z
  have hβB' : ∀ k z, gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z ∉ B := by
    intro k z
    simpa [e, hβ] using hβB (e₁.symm k) z
  have hαB : ∀ k z, gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z ∈ B := fun k z =>
    (hAB ▸ mem_univ _ : _ ∈ A ∪ B).resolve_left (hαA' k z)
  have hβA : ∀ k z, gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z ∈ A := fun k z =>
    (hAB ▸ mem_univ _ : _ ∈ A ∪ B).resolve_right (hβB' k z)
  have hcmA : ∀ z, c z ∈ A := fun z => (hint ▸ mem_range_self z : c z ∈ A ∩ B).1
  have hcmB : ∀ z, c z ∈ B := fun z => (hint ▸ mem_range_self z : c z ∈ A ∩ B).2
  have hBn : ∀ {x}, x ∉ A → B ∈ 𝓝 x := fun {x} hx =>
    Filter.mem_of_superset (hA.isOpen_compl.mem_nhds hx)
      fun y hy => (hAB ▸ mem_univ y : y ∈ A ∪ B).resolve_left hy
  have hAn : ∀ {x}, x ∉ B → A ∈ 𝓝 x := fun {x} hx =>
    Filter.mem_of_superset (hB.isOpen_compl.mem_nhds hx)
      fun y hy => (hAB ▸ mem_univ y : y ∈ A ∪ B).resolve_right hy
  -- how the map glues on the two sides
  have hqc : ∀ {x y}, q x = q y → x = y ∨
      (∃ k z w, x = gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z ∧
        ∃ k', y = gluingCircles αf αt (fun i : Fin 0 => i.elim0) k' w) ∨
      ∃ k z w, x = gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z ∧
        ∃ k', y = gluingCircles βf βt (fun i : Fin 0 => i.elim0) k' w := by
    intro x y h
    rcases (hq.eq_iff x y).1 h with h | ⟨i, z, rfl, rfl⟩ | ⟨i, s, z, rfl, rfl⟩
    · exact Or.inl h
    · induction i using Fin.addCases with
      | left i => exact Or.inr (Or.inl ⟨Sum.inl i, z, -z, rfl, Sum.inl i, rfl⟩)
      | right i => exact Or.inr (Or.inr ⟨Sum.inl i, z, -z, rfl, Sum.inl i, rfl⟩)
    · induction i using Fin.addCases with
      | left i => exact Or.inr (Or.inl
          ⟨Sum.inr (Sum.inl (i, s)), z, z, rfl, Sum.inr (Sum.inl (i, !s)), rfl⟩)
      | right i => exact Or.inr (Or.inr
          ⟨Sum.inr (Sum.inl (i, s)), z, z, rfl, Sum.inr (Sum.inl (i, !s)), rfl⟩)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let cA' : Circle → A := fun z => ⟨c z, hcmA z⟩
  let cB' : Circle → B := fun z => ⟨c z, hcmB z⟩
  -- the piece, capped and glued
  obtain ⟨S₀, _, _, _, G, cap, hS₀, hGc, hGi, hcap, hGr, hGcirc, hGb⟩ :=
    hBt.exists_cap (c := cB') (hc.subtype_mk _) (fun z w h => hci (congrArg Subtype.val h))
      (fun z => hcB _ ⟨z, rfl⟩)
  have hαb : ∀ k z, ¬ IsPlanarAt (G ⟨_, hαB k z⟩) ∧ G ⟨_, hαB k z⟩ ∉ range cap := by
    intro k z
    refine hGb _ ((not_congr (isPlanarAt_coe_iff_of_mem_nhds (hBn (hαA' k z)))).1 ?_) ?_
    · show ¬ IsPlanarAt (gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z)
      rw [hα]
      exact hq.not_isPlanarAt _ _
    · rintro ⟨w, hw⟩
      have h1 : c w = gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z := congrArg Subtype.val hw
      exact hαA' k z (h1 ▸ hcmA w)
  let σf : Fin a₀ → Circle → S₀ := fun i z => G ⟨_, hαB (Sum.inl i) z⟩
  let σt : Fin b₀ → Bool → Circle → S₀ := fun i s z => G ⟨_, hαB (Sum.inr (Sum.inl (i, s))) z⟩
  have hσ : ∀ k z, gluingCircles σf σt (fun i : Fin 0 => i.elim0) k z = G ⟨_, hαB k z⟩ := by
    rintro (i | ⟨i, s⟩ | i) z <;> first | rfl | exact i.elim0
  have hσc : ∀ k, Continuous (gluingCircles σf σt (fun i : Fin 0 => i.elim0) k) := fun k => by
    rw [funext (hσ k)]
    exact hGc.comp (((hα k).symm ▸ hq.continuous_circle _).subtype_mk _)
  have hσi : ∀ k, Injective (gluingCircles σf σt (fun i : Fin 0 => i.elim0) k) := fun k z w h => by
    rw [hσ, hσ] at h
    have h1 : gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z =
        gluingCircles αf αt (fun i : Fin 0 => i.elim0) k w := congrArg Subtype.val (hGi h)
    rw [hα] at h1
    exact hq.injective_circle _ h1
  have hσd : Pairwise fun k l =>
      Disjoint (range (gluingCircles σf σt (fun i : Fin 0 => i.elim0) k))
        (range (gluingCircles σf σt (fun i : Fin 0 => i.elim0) l)) := fun k l hkl => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    rw [hσ, hσ] at hw
    have h1 : gluingCircles αf αt (fun i : Fin 0 => i.elim0) l w =
        gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z := congrArg Subtype.val (hGi hw)
    rw [hα, hα] at h1
    exact disjoint_left.1 (hq.pairwise_disjoint
      fun h : incl (Sum.inl l) = incl (Sum.inl k) => hkl (Sum.inl_injective (hincl h)).symm)
        ⟨w, rfl⟩ ⟨z, h1.symm⟩
  obtain ⟨Y, _, _, _, qY, hqYc, hqYs, hqY⟩ := exists_circle_gluing σf σt hσc hσi hσd
  have hY : IsClosedGluing Y g₀ a₀ b₀ :=
    ⟨S₀, inferInstance, inferInstance, inferInstance, σf, σt, qY, hS₀,
      ⟨hσc, hσi, fun k z => (hσ k z).symm ▸ (hαb k z).1, hσd, hqYc, hqY⟩, hqYs⟩
  have hYsingle : ∀ {v x}, qY x = qY (cap v) → x = cap v := by
    intro v x h
    rcases (hqY x (cap v)).1 h with h | ⟨i, z, -, h⟩ | ⟨i, s, z, -, h⟩
    · exact h
    · exact absurd ⟨v, h⟩ (hαb (Sum.inl i) _).2
    · exact absurd ⟨v, h⟩ (hαb (Sum.inr (Sum.inl (i, !s))) _).2
  have hcapY : IsOpenEmbedding (qY ∘ cap) := by
    refine .of_continuous_injective_isOpenMap (hqYc.comp hcap.continuous)
      (fun v w h => hcap.injective (hYsingle h)) fun U hU => ?_
    refine ((IsClosedMap.isQuotientMap hqYc.isClosedMap hqYc hqYs).isOpen_preimage).1 ?_
    rw [show qY ⁻¹' ((qY ∘ cap) '' U) = cap '' U from Set.ext fun x =>
      ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (hYsingle h.symm).symm⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ rfl⟩⟩]
    exact hcap.isOpenMap U hU
  obtain ⟨g₀', a₀', b₀', hQ, hY'⟩ := hrep Y hY
  refine ⟨g₀', a₀', b₀', hQ, ?_⟩
  obtain ⟨P', _, _, _, δf, δt, q', d, hP', hq', hq's, hd, hdp, hdsingle, hdb, hds⟩ :=
    hY'.exists_disc hcapY
  -- the new piece
  have : CompactSpace ↥(d '' ball 0 1)ᶜ := isCompact_iff_compactSpace.1
    (hd.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hδoff : ∀ k z, gluingCircles δf δt (fun i : Fin 0 => i.elim0) k z ∉ range d := by
    rintro k z ⟨v, hv⟩
    exact hq'.not_isPlanarAt k z (hv ▸ hdp v)
  have hδmem : ∀ k z, gluingCircles δf δt (fun i : Fin 0 => i.elim0) k z ∈ (d '' ball 0 1)ᶜ :=
    fun k z h => hδoff k z (image_subset_range _ _ h)
  let εf : Fin a₀' → Circle → ↥(d '' ball 0 1)ᶜ := fun i z => ⟨_, hδmem (Sum.inl i) z⟩
  let εt : Fin b₀' → Bool → Circle → ↥(d '' ball 0 1)ᶜ := fun i s z =>
    ⟨_, hδmem (Sum.inr (Sum.inl (i, s))) z⟩
  have hε : ∀ k z, gluingCircles εf εt (fun i : Fin 0 => i.elim0) k z = ⟨_, hδmem k z⟩ := by
    rintro (i | ⟨i, s⟩ | i) z <;> first | rfl | exact i.elim0
  -- the map of the new piece
  have hW : ∀ x : ↥(d '' ball 0 1)ᶜ, ∃ u : B, qY (G u) = q' x := by
    intro x
    obtain ⟨s, hs⟩ := hqYs (q' x)
    have hsG : s ∈ range G := by
      rw [hGr]
      rintro ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ : q' x ∈ q' '' (d '' ball 0 1) := hdb ▸ ⟨v, hv, hs⟩
      exact x.2 ⟨u, hu, (hdsingle u x hux.symm).symm⟩
    obtain ⟨u, rfl⟩ := hsG
    exact ⟨u, hs⟩
  choose u hu using hW
  have hfib : ∀ x y : B, qY (G x) = qY (G y) ↔ q x = q y := by
    intro x y
    rw [hqY]
    constructor
    · rintro (h | ⟨i, z, h1, h2⟩ | ⟨i, s, z, h1, h2⟩)
      · rw [hGi h]
      · rw [hGi h1, hGi h2]
        exact (hq.eq_iff _ _).2 (Or.inr (Or.inl ⟨Fin.castAdd a₁ i, z, rfl, rfl⟩))
      · rw [hGi h1, hGi h2]
        exact (hq.eq_iff _ _).2 (Or.inr (Or.inr ⟨Fin.castAdd b₁ i, s, z, rfl, rfl⟩))
    · intro h
      rcases (hq.eq_iff _ _).1 h with h | ⟨i, z, h1, h2⟩ | ⟨i, s, z, h1, h2⟩
      · exact Or.inl (congrArg G (Subtype.ext h))
      · induction i using Fin.addCases with
        | left i => exact Or.inr (Or.inl ⟨i, z, congrArg G (Subtype.ext h1),
            congrArg G (Subtype.ext h2)⟩)
        | right i =>
          have h3 := x.2
          rw [h1] at h3
          exact absurd h3 (hβB' (Sum.inl i) z)
      · induction i using Fin.addCases with
        | left i => exact Or.inr (Or.inr ⟨i, s, z, congrArg G (Subtype.ext h1),
            congrArg G (Subtype.ext h2)⟩)
        | right i =>
          have h3 := x.2
          rw [h1] at h3
          exact absurd h3 (hβB' (Sum.inr (Sum.inl (i, s))) z)
  let r : ↥(d '' ball 0 1)ᶜ → X := fun x => q (u x)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ↥(range fun x : B => qY (G x)) ≃ₜ ↥(range fun x : B => q x),
      ∀ x, Φ ⟨_, x, rfl⟩ = ⟨_, x, rfl⟩ :=
    exists_homeomorph_of_fibres_eq
      (q := fun x : B => (⟨qY (G x), x, rfl⟩ : ↥(range fun x : B => qY (G x))))
      (r := fun x : B => (⟨q x, x, rfl⟩ : ↥(range fun x : B => q x)))
      ((hqYc.comp hGc).subtype_mk _) (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
      (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
      (fun x y => by simpa [Subtype.ext_iff] using hfib x y)
  have hrc : Continuous r := by
    have h1 : r = fun x : ↥(d '' ball 0 1)ᶜ => (Φ ⟨q' x, u x, hu x⟩ : X) := funext fun x => by
      rw [show (⟨q' x, u x, hu x⟩ : ↥(range fun x : B => qY (G x))) = ⟨_, u x, rfl⟩ from
        Subtype.ext (hu x).symm, hΦ]
    rw [h1]
    exact continuous_subtype_val.comp (Φ.continuous.comp
      ((hq'.continuous.comp continuous_subtype_val).subtype_mk _))
  have hr : ∀ x y, r x = r y ↔ q' x = q' y := fun x y => by
    rw [← hu x, ← hu y]
    exact (hfib _ _).symm
  -- the circle on the new piece
  have hcmem : ∀ z, ∃ x : ↥(d '' sphere 0 1), q' x = qY (G (cB' z)) := by
    intro z
    obtain ⟨v, hv, hvz⟩ := hGcirc z
    obtain ⟨x, hx, hxv⟩ : qY (G (cB' z)) ∈ q' '' (d '' sphere 0 1) := hds ▸ ⟨v, hv, congrArg qY hvz⟩
    exact ⟨⟨x, hx⟩, hxv⟩
  choose δ₀ hδ₀ using hcmem
  have hsphball : d '' sphere 0 1 ⊆ (d '' ball 0 1)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    rw [hd.injective hwv, mem_ball_zero_iff] at hw
    rw [mem_sphere_zero_iff_norm] at hv
    exact hw.ne hv
  let δ : Circle → ↥(d '' ball 0 1)ᶜ := fun z => ⟨δ₀ z, hsphball (δ₀ z).2⟩
  have hq'inj : ∀ (x : ↥(d '' sphere 0 1)) y, q' y = q' x → y = x := by
    intro x y h
    obtain ⟨v, -, hv⟩ := x.2
    rw [← hv] at h ⊢
    exact hdsingle v y h
  have hδc : Continuous δ := by
    have : CompactSpace ↥(d '' sphere 0 1) :=
      isCompact_iff_compactSpace.1 ((isCompact_sphere 0 1).image hd.continuous)
    have hemb : IsEmbedding fun x : ↥(d '' sphere 0 1) => q' x :=
      ((hq'.continuous.comp continuous_subtype_val).isClosedEmbedding
        fun x y h => Subtype.ext (hq'inj y x h)).isEmbedding
    refine (continuous_subtype_val.comp (hemb.continuous_iff.2 ?_)).subtype_mk _
    exact (hqYc.comp (hGc.comp (hc.subtype_mk _))).congr fun z => (hδ₀ z).symm
  have hrδ : ∀ z, r (δ z) = q (c z) := fun z =>
    (hfib (u (δ z)) (cB' z)).1 ((hu (δ z)).trans (hδ₀ z))
  have hcfib : ∀ {x z}, q x = q (c z) → x = c z := by
    intro x z h
    rcases hqc h with h | ⟨k, z', w, -, k', h⟩ | ⟨k, z', w, -, k', h⟩
    · exact h
    · exact absurd (h ▸ hcmA z) (hαA' k' w)
    · exact absurd (h ▸ hcmB z) (hβB' k' w)
  have hδi : Injective δ := fun z w h =>
    hci (hcfib (by rw [← hrδ z, ← hrδ w, h]))
  have hδb : ∀ z, ¬ IsPlanarAt (δ z) := by
    intro z
    obtain ⟨v, hv, hvz⟩ := (δ₀ z).2
    have hpl : IsPlanarAt (δ₀ z : P') := hvz ▸ hdp v
    refine not_isPlanarAt_of_mem_closure_compl (hsphball (δ₀ z).2) hpl ?_
    rw [compl_compl, ← hvz]
    refine image_closure_subset_closure_image hd.continuous ⟨v, ?_, rfl⟩
    rw [closure_ball 0 one_ne_zero]
    exact sphere_subset_closedBall hv
  -- the rest
  let θf : Fin a₁ → Circle → A := fun i z => ⟨_, hβA (Sum.inl i) z⟩
  let θt : Fin b₁ → Bool → Circle → A := fun i s z => ⟨_, hβA (Sum.inr (Sum.inl (i, s))) z⟩
  have hθ : ∀ k z, gluingCircles θf θt (fun i : Fin 0 => i.elim0) k z = ⟨_, hβA k z⟩ := by
    rintro (i | ⟨i, s⟩ | i) z <;> first | rfl | exact i.elim0
  refine IsClosedGluing.of_pieces (rA := r) (rB := fun x : A => q x) (αf := εf) (αt := εt)
    (βf := θf) (βt := θt) (hP'.compl_image_ball hd hdp) hAt ⟨?_, ?_, ?_, ?_, hrc, ?_⟩
    ⟨?_, ?_, ?_, ?_, hq.continuous.comp continuous_subtype_val, ?_⟩
    (cA := δ) (cB := cA') hδc (hc.subtype_mk _) hδi (fun z w h => hci (congrArg Subtype.val h))
    hδb (fun z => hcA _ ⟨z, rfl⟩) ?_ ?_ hrδ ?_ ?_
  · intro k
    rw [funext (hε k)]
    exact (hq'.continuous_circle k).subtype_mk _
  · intro k z w h
    rw [hε, hε] at h
    exact hq'.injective_circle k (congrArg Subtype.val h)
  · intro k z
    rw [hε]
    refine (not_congr (isPlanarAt_coe_iff_of_mem_nhds ?_)).1 (hq'.not_isPlanarAt k z)
    refine Filter.mem_of_superset ((((isCompact_closedBall 0 1).image
      hd.continuous).isClosed.isOpen_compl).mem_nhds fun h => hδoff k z (image_subset_range _ _ h))
      (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    rw [hε, hε] at hw
    exact disjoint_left.1 (hq'.pairwise_disjoint hkl) ⟨z, rfl⟩ ⟨w, congrArg Subtype.val hw⟩
  · intro x y
    rw [hr, hq'.eq_iff]
    refine or_congr Subtype.ext_iff.symm (or_congr ?_ ?_)
    · exact exists₂_congr fun i z => and_congr
        (by rw [Subtype.ext_iff]; rfl) (by rw [Subtype.ext_iff]; rfl)
    · exact exists₃_congr fun i s z => and_congr
        (by rw [Subtype.ext_iff]; rfl) (by rw [Subtype.ext_iff]; rfl)
  · intro k
    rw [funext (hθ k)]
    exact ((hβ k).symm ▸ hq.continuous_circle _).subtype_mk _
  · intro k z w h
    rw [hθ, hθ] at h
    have h1 : gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z =
        gluingCircles βf βt (fun i : Fin 0 => i.elim0) k w := congrArg Subtype.val h
    rw [hβ] at h1
    exact hq.injective_circle _ h1
  · intro k z
    rw [hθ]
    refine (not_congr (isPlanarAt_coe_iff_of_mem_nhds (hAn (hβB' k z)))).1 ?_
    show ¬ IsPlanarAt (gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z)
    rw [hβ]
    exact hq.not_isPlanarAt _ _
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    rw [hθ, hθ] at hw
    have h1 : gluingCircles βf βt (fun i : Fin 0 => i.elim0) l w =
        gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z := congrArg Subtype.val hw
    rw [hβ, hβ] at h1
    exact disjoint_left.1 (hq.pairwise_disjoint
      fun h : incl (Sum.inr l) = incl (Sum.inr k) => hkl (Sum.inr_injective (hincl h)).symm)
        ⟨w, rfl⟩ ⟨z, h1.symm⟩
  · intro x y
    constructor
    · intro h
      rcases (hq.eq_iff _ _).1 h with h | ⟨i, z, h1, h2⟩ | ⟨i, s, z, h1, h2⟩
      · exact Or.inl (Subtype.ext h)
      · induction i using Fin.addCases with
        | left i =>
          have h3 := x.2
          rw [h1] at h3
          exact absurd h3 (hαA' (Sum.inl i) z)
        | right i => exact Or.inr (Or.inl ⟨i, z, Subtype.ext h1, Subtype.ext h2⟩)
      · induction i using Fin.addCases with
        | left i =>
          have h3 := x.2
          rw [h1] at h3
          exact absurd h3 (hαA' (Sum.inr (Sum.inl (i, s))) z)
        | right i => exact Or.inr (Or.inr ⟨i, s, z, Subtype.ext h1, Subtype.ext h2⟩)
    · rintro (rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, s, z, rfl, rfl⟩)
      · rfl
      · exact (hq.eq_iff _ _).2 (Or.inr (Or.inl ⟨Fin.natAdd a₀ i, z, rfl, rfl⟩))
      · exact (hq.eq_iff _ _).2 (Or.inr (Or.inr ⟨Fin.natAdd b₀ i, s, z, rfl, rfl⟩))
  · intro k z w h
    rw [hε] at h
    have h1 := congrArg Subtype.val h
    obtain ⟨v, -, hvw⟩ := (δ₀ w).2
    exact hδoff k z ⟨v, hvw.trans h1.symm⟩
  · intro k z w h
    rw [hθ] at h
    have h1 : gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z = c w := congrArg Subtype.val h
    exact hβB' k z (h1 ▸ hcmB w)
  · intro x y h
    rcases hqc h with h | ⟨k, z, w, -, k', hy⟩ | ⟨k, z, w, hx, -⟩
    · obtain ⟨z, hz⟩ : (y : P) ∈ range c := hint ▸ ⟨y.2, h ▸ (u x).2⟩
      refine ⟨z, Subtype.ext (hq'inj (δ₀ z) x ?_), Subtype.ext hz.symm⟩
      rw [hδ₀, ← hu x, show u x = cB' z from Subtype.ext (h.trans hz.symm)]
    · exact absurd (hy ▸ y.2) (hαA' k' w)
    · exact absurd (hx ▸ (u x).2) (hβB' k z)
  · intro p
    obtain ⟨y, rfl⟩ := hqs p
    rcases (hAB ▸ mem_univ y : y ∈ A ∪ B) with hy | hy
    · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
    · have hnot : qY (G ⟨y, hy⟩) ∉ (qY ∘ cap) '' ball 0 1 := by
        rintro ⟨v, hv, h⟩
        have h1 : G ⟨y, hy⟩ ∈ range G := mem_range_self _
        rw [hGr] at h1
        exact h1 ⟨v, hv, (hYsingle h.symm).symm⟩
      obtain ⟨x, hx⟩ := hq's (qY (G ⟨y, hy⟩))
      have hxB : x ∈ (d '' ball 0 1)ᶜ := fun h => hnot (hdb ▸ ⟨x, h, hx⟩)
      exact Or.inl ⟨⟨x, hxB⟩, (hfib _ ⟨y, hy⟩).1 ((hu _).trans hx)⟩

/-- **Replacing a piece.** -/
theorem IsClosedGluing.replace {g₀ a₀ b₀ g₀' a₀' b₀' : ℕ}
    (hrep : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y],
      IsClosedGluing Y g₀ a₀ b₀ → IsClosedGluing Y g₀' a₀' b₀')
    {X : Type*} [TopologicalSpace X] [T2Space X] {g₁ a₁ b₁ : ℕ}
    (hX : IsClosedGluing X (g₀ + g₁) (a₀ + a₁) (b₀ + b₁)) :
    IsClosedGluing X (g₀' + g₁) (a₀' + a₁) (b₀' + b₁) := by
  obtain ⟨g, a, b, ⟨rfl, rfl, rfl⟩, h⟩ :=
    hX.exists_replace (Q := fun g a b => g = g₀' ∧ a = a₀' ∧ b = b₀')
      fun Y _ _ _ hY => ⟨g₀', a₀', b₀', ⟨rfl, rfl, rfl⟩, hrep Y hY⟩
  exact h

end Surface
