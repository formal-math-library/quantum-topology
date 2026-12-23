/-
The zero surgery on an infected knot as a splice.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Pieces

/-!
# The zero surgery on an infection

The zero surgery on the infection of `R` along the axis by `J` is the union of the zero surgery on
`R` without an open solid torus about the axis and the zero surgery on `J` without the new solid
torus, that is the exterior of `J`, glued by the identity of the parameters.

## Main results

* `TopologicalFour.InfiniteRank.Infection.exists_infection_splice`: the splice.
-/

open Set Metric Function Filter Topology Knot Knot.SphereTube
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteRank.Infection

open CappedTube (Sphere₃ linkPoint)

variable {r : ℝ} {R J : Link (𝓡 3) Sphere₃ 1}

/-- The image tube lies in the open tube of `J` of radius a half. -/
theorem exists_eq_of_infectTube (T₂ : Tube J) (hr : 0 < r) {T₁ : Tube R} (h : IsNarrow T₁ r)
    (p : ℝ × ℂ) : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 / 2 ∧ infectTube T₂ hr.ne' T₁ h 0 p = T₂ 0 q := by
  obtain ⟨q, hq, hq'⟩ := h.exists_axisChart_eq hr p
  exact ⟨q, hq', by rw [infectTube_apply, ← hq, infect_axisChart T₂ hr.ne']⟩

/-- The exterior of `J` lies in the exterior of the infection. -/
theorem mem_exterior_infectTube (T₂ : Tube J) (hr : 0 < r) {T₁ : Tube R} (h : IsNarrow T₁ r)
    {x : Sphere₃} (hx : x ∈ T₂.exterior) : x ∈ (infectTube T₂ hr.ne' T₁ h).exterior := fun hmem => by
  obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hmem
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨q, hq, e'⟩ := exists_eq_of_infectTube T₂ hr h p
  rw [← e, e'] at hx
  have := T₂.apply_mem_exterior_iff.1 hx
  linarith

/-- The image of a point of the exterior of `R` off the axis is in the exterior of the
infection. -/
theorem infect_mem_exterior (T₂ : Tube J) (hr : 0 < r) {T₁ : Tube R} (h : IsNarrow T₁ r)
    {x : Sphere₃} (hx : x ∈ T₁.exterior) (hz : zCoord x.1 ≠ 0) :
    infect T₂ r x ∈ (infectTube T₂ hr.ne' T₁ h).exterior := fun hmem => by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hmem
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [infectTube_apply] at e
  obtain rfl := injOn_infect T₂ hr.ne' (h.zCoord_ne_zero p) hz e
  exact hx (mem_iUnion.2 ⟨0, p, hp, rfl⟩)

/-- A point with `|w| ≤ r |z|` is off the axis. -/
theorem zCoord_ne_zero_of_le (x : Sphere₃) (hx : ‖wCoord x.1‖ ≤ r * ‖zCoord x.1‖) :
    zCoord x.1 ≠ 0 := fun e => by
  have h1 := CappedTube.norm_sq_zCoord_add x
  rw [e, norm_zero, mul_zero] at hx
  rw [e, norm_zero, le_antisymm hx (norm_nonneg _)] at h1
  norm_num at h1

/-- **The zero surgery on an infection is a splice.** -/
theorem exists_infection_splice (T₁ : Tube R) (T₂ : Tube J) (hr : 0 < r) (h : IsNarrow T₁ r)
    (hz₂ : T₂.IsZeroFramed) :
    ∃ (z₁ : C(Circle × ℂ, T₁.ZeroSurgerySpace)) (z₂ : C(Circle × ℂ, T₂.ZeroSurgerySpace))
      (a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, (infectTube T₂ hr.ne' T₁ h).ZeroSurgerySpace))
      (a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, (infectTube T₂ hr.ne' T₁ h).ZeroSurgerySpace))
      (c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)),
      IsOpenEmbedding z₁ ∧ IsOpenEmbedding z₂ ∧
      (∀ φ : Circle, ∃ x : T₁.exterior, (x : Sphere₃) = linkPoint φ 0 ∧
        z₁ (φ, 0) = T₁.toSurgery x) ∧
      (∀ u, (c₂ u : T₂.ZeroSurgerySpace) = z₂ (u, 1)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)) ∧
      IsClosedEmbedding a₁ ∧ IsClosedEmbedding a₂ ∧
      range a₁ ∪ range a₂ = univ ∧
      ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1 := by
  obtain ⟨z₁, hz₁, hz₁val, hin₁, hnew₁⟩ := exists_axisTorus h hr
  obtain ⟨z₂, c₂, hz₂o, hz₂val, hcompl, hc₂, hH₂, hC₂⟩ := exists_newTorus T₂ hz₂
  set T := infectTube T₂ hr.ne' T₁ h with hT
  -- the piece of `R`
  let E := {x : T₁.exterior // ‖wCoord x.1.1‖ ≤ r * ‖zCoord x.1.1‖}
  let P₁ := ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ
  have hE : CompactSpace (E ⊕ closedBall (0 : ℂ) 1 × Circle) := by
    have : CompactSpace T₁.exterior :=
      isCompact_iff_compactSpace.1 T₁.isClosed_exterior.isCompact
    have : CompactSpace E := (isClosed_le
      (CappedTube.wCoord_continuous.comp continuous_subtype_val).norm
      (continuous_const.mul (CappedTube.zCoord_continuous.comp continuous_subtype_val).norm)
        ).isClosedEmbedding_subtypeVal.compactSpace
    infer_instance
  have : CompactSpace P₁ := isCompact_iff_compactSpace.1
    (hz₁.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl.isCompact
  have hP : ∀ x : E, T₁.toSurgery x.1 ∈ (z₁ '' {u | ‖u.2‖ < 1})ᶜ := fun x hm =>
    not_lt.2 x.2 ((hin₁ x.1).1 hm)
  have hN : ∀ p, T₁.newTorus p ∈ (z₁ '' {u | ‖u.2‖ < 1})ᶜ := fun p hm =>
    hnew₁ p (image_subset_range _ _ hm)
  let proj : C(E ⊕ closedBall (0 : ℂ) 1 × Circle, P₁) :=
    ⟨Sum.elim (fun x => ⟨T₁.toSurgery x.1, hP x⟩) fun p => ⟨T₁.newTorus p, hN p⟩,
      continuous_sumElim.2 ⟨(T₁.toSurgery.continuous.comp continuous_subtype_val).subtype_mk _,
        T₁.newTorus.continuous.subtype_mk _⟩⟩
  have hzE : ∀ x : E, zCoord x.1.1.1 ≠ 0 := fun x => zCoord_ne_zero_of_le _ x.2
  let g : C(E ⊕ closedBall (0 : ℂ) 1 × Circle, T.ZeroSurgerySpace) :=
    ⟨Sum.elim (fun x => T.toSurgery ⟨_, infect_mem_exterior T₂ hr h x.1.2 (hzE x)⟩)
      fun p => T.newTorus p, continuous_sumElim.2
      ⟨T.toSurgery.continuous.comp ((continuous_iff_continuousAt.2 fun x =>
        (contMDiffAt_infect T₂ hr.ne' (hzE x)).continuousAt.comp
          (f := fun y : E => y.1.1)
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt).subtype_mk fun x =>
            infect_mem_exterior T₂ hr h x.1.2 (hzE x)),
        T.newTorus.continuous⟩⟩
  have hmixed : ∀ (x : E) p, proj (Sum.inl x) = proj (Sum.inr p) ↔
      g (Sum.inl x) = g (Sum.inr p) := by
    intro x p
    rw [Subtype.ext_iff]
    show T₁.toSurgery x.1 = T₁.newTorus p ↔ T.toSurgery _ = T.newTorus p
    rw [T₁.toSurgery_eq_newTorus_iff, T.toSurgery_eq_newTorus_iff]
    constructor
    · rintro ⟨t, hx, hp⟩
      exact ⟨t, congrArg (infect T₂ r) hx, hp⟩
    · rintro ⟨t, hx, hp⟩
      exact ⟨t, injOn_infect T₂ hr.ne' (hzE x) (h.zCoord_ne_zero _) hx, hp⟩
  have key : ∀ u v, proj u = proj v ↔ g u = g v := by
    rintro (x | p) (y | q)
    · rw [Subtype.ext_iff]
      show T₁.toSurgery x.1 = T₁.toSurgery y.1 ↔ T.toSurgery _ = T.toSurgery _
      rw [T₁.isClosedEmbedding_toSurgery.injective.eq_iff,
        T.isClosedEmbedding_toSurgery.injective.eq_iff]
      exact ⟨fun e => Subtype.ext (congrArg (fun z : T₁.exterior => infect T₂ r z.1) e),
        fun e => Subtype.ext (injOn_infect T₂ hr.ne' (hzE x) (hzE y) (congrArg Subtype.val e))⟩
    · exact hmixed x q
    · rw [eq_comm, hmixed y p, eq_comm]
    · rw [Subtype.ext_iff]
      exact T₁.isClosedEmbedding_newTorus.injective.eq_iff.trans
        T.isClosedEmbedding_newTorus.injective.eq_iff.symm
  have hsurj : Surjective proj := by
    rintro ⟨m, hm⟩
    obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := T₁.surgery_cases m
    · exact ⟨Sum.inl ⟨x, not_lt.1 fun hlt => hm ((hin₁ x).2 hlt)⟩, rfl⟩
    · exact ⟨Sum.inr p, rfl⟩
  have hq : IsQuotientMap proj := proj.continuous.isClosedMap.isQuotientMap proj.continuous hsurj
  have hfac : FactorsThrough g proj := fun u v e => (key u v).1 e
  set a₁ := hq.lift g hfac
  have ha : ∀ u, a₁ (proj u) = g u := fun u => DFunLike.congr_fun (hq.lift_comp g hfac) u
  have ha₁ : IsClosedEmbedding a₁ := a₁.continuous.isClosedEmbedding fun m n e => by
    obtain ⟨u, rfl⟩ := hsurj m
    obtain ⟨v, rfl⟩ := hsurj n
    rw [ha, ha] at e
    exact (key u v).2 e
  -- the piece of `J`
  let ψ := T₂.isClosedEmbedding_toSurgery.isEmbedding.toHomeomorph
  let back : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, T₂.exterior) :=
    ⟨fun m => ψ.symm ⟨m.1, (hcompl m.1).1 m.2⟩,
      ψ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hback : ∀ m, T₂.toSurgery (back m) = m.1 := fun m => by
    have e := congrArg Subtype.val (ψ.apply_symm_apply ⟨m.1, (hcompl m.1).1 m.2⟩)
    exact e
  let inc : C(T₂.exterior, T.exterior) := ⟨fun x => ⟨x.1, mem_exterior_infectTube T₂ hr h x.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, T.ZeroSurgerySpace) := T.toSurgery.comp (inc.comp back)
  have : CompactSpace ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ := isCompact_iff_compactSpace.1
    (hz₂o.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl.isCompact
  have ha₂ : IsClosedEmbedding a₂ := a₂.continuous.isClosedEmbedding fun m n e => by
    have e'' := congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective e)
    have e' : (back m : Sphere₃) = back n := e''
    exact Subtype.ext (by rw [← hback m, ← hback n, Subtype.ext e'])
  refine ⟨z₁, z₂, a₁, a₂, c₂, hz₁, hz₂o, fun φ => ?_, hc₂, hH₂, hC₂, ha₁, ha₂, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := hz₁val φ 0
    exact ⟨x, by rw [hx, axisProfile, smul_zero], e⟩
  · refine eq_univ_of_forall fun m => ?_
    rcases T.surgery_cases m with ⟨⟨x, hx⟩, rfl⟩ | ⟨p, rfl⟩
    · by_cases hJ : x ∈ T₂.exterior
      · refine Or.inr ⟨⟨T₂.toSurgery ⟨x, hJ⟩, (hcompl _).2 (mem_range_self _)⟩,
          congrArg T.toSurgery (Subtype.ext ?_)⟩
        show (back _ : Sphere₃) = x
        exact congrArg Subtype.val (T₂.isClosedEmbedding_toSurgery.injective
          (hback ⟨T₂.toSurgery ⟨x, hJ⟩, (hcompl _).2 (mem_range_self _)⟩))
      · obtain ⟨i, q, ⟨-, hq'⟩, e⟩ := mem_iUnion.1 (not_not.1 hJ : x ∈ T₂.openTube)
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [mem_ball_zero_iff] at hq'
        have hle : ‖wCoord (axisChart r q).1‖ ≤ r * ‖zCoord (axisChart r q).1‖ := by
          rw [norm_wCoord_axisChart hr]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        have hx₀ : axisChart r q ∈ T₁.exterior := fun hm => by
          obtain ⟨i, p, hp, e₀⟩ := mem_iUnion.1 hm
          obtain rfl : i = 0 := Subsingleton.elim _ _
          refine hx (mem_iUnion.2 ⟨0, p, hp, ?_⟩)
          rw [infectTube_apply, e₀, infect_axisChart T₂ hr.ne', e]
        refine Or.inl ⟨proj (Sum.inl ⟨⟨_, hx₀⟩, hle⟩), (ha _).trans
          (congrArg T.toSurgery (Subtype.ext ?_))⟩
        show infect T₂ r (axisChart r q) = x
        rw [infect_axisChart T₂ hr.ne', e]
    · exact Or.inl ⟨proj (Sum.inr p), ha _⟩
  · intro x y
    obtain ⟨s, rfl⟩ := hsurj x
    rw [ha]
    -- a point of the seam by its angles
    have seam : ∀ t θ : ℝ, ∃ (x₀ : T₁.exterior) (y₀ : T₂.exterior),
        (x₀ : Sphere₃) = axisChart r (t, Complex.exp (θ * Complex.I)) ∧
        (y₀ : Sphere₃) = T₂ 0 (t, Complex.exp (θ * Complex.I)) ∧
        z₁ (Circle.exp θ, Complex.exp (t * Complex.I)) = T₁.toSurgery x₀ ∧
        z₂ (Circle.exp θ, Complex.exp (t * Complex.I)) = T₂.toSurgery y₀ := by
      intro t θ
      have hn := Complex.norm_exp_ofReal_mul_I t
      obtain ⟨x₀, hx₀, e₁⟩ := hz₁val (Circle.exp θ) (Complex.exp (t * Complex.I))
      refine ⟨x₀, ⟨_, T₂.apply_mem_exterior_iff.2 (Complex.norm_exp_ofReal_mul_I θ).ge⟩, ?_, rfl,
        e₁, ?_⟩
      · rw [hx₀, axisProfile_of_norm_eq_one r hn, linkPoint_eq_axisChart hr]
      · rw [hz₂val _ _ hn.le]
        refine (T₂.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, rfl⟩).symm
        show T₂ 0 _ = T₂ 0 (t, (Circle.exp θ : ℂ))
        rw [Circle.coe_exp]
    constructor
    · intro e
      rcases s with x₀ | p
      · have e'' := congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective e)
        have e' : infect T₂ r x₀.1.1 = (back y : Sphere₃) := e''
        obtain ⟨⟨t, v⟩, hq⟩ : ∃ q, axisChart r q = x₀.1.1 := ⟨_, axisChart_arg hr.ne' (hzE x₀)⟩
        rw [← hq, infect_axisChart T₂ hr.ne'] at e'
        have h1 : 1 ≤ ‖v‖ := T₂.apply_mem_exterior_iff.1 (e' ▸ (back y).2)
        have h2 := x₀.2
        rw [← hq, norm_wCoord_axisChart hr, mul_le_mul_iff_of_pos_right
          (norm_pos_iff.2 (zCoord_axisChart_ne_zero r _))] at h2
        obtain ⟨θ, rfl⟩ := CappedTube.exists_eq_exp_of_norm_eq_one
          (show ‖v‖ = 1 from le_antisymm (by nlinarith [show r * ‖v‖ ≤ r from h2]) h1)
        obtain ⟨x₁, y₁, hx₁, hy₁, e₁, e₂⟩ := seam t θ
        refine ⟨(Circle.exp θ, Complex.exp (t * Complex.I)), Complex.norm_exp_ofReal_mul_I t,
          e₁.trans ?_, e₂.trans ?_⟩
        · exact congrArg T₁.toSurgery (Subtype.ext (hx₁.trans hq))
        · rw [← hback y]
          exact congrArg T₂.toSurgery (Subtype.ext (hy₁.trans e'))
      · obtain ⟨t, ht, -⟩ := T.toSurgery_eq_newTorus_iff.1 e.symm
        obtain ⟨q, hq, e'⟩ := exists_eq_of_infectTube T₂ hr h (t, (p.2 : ℂ))
        have h1 := (back y).2
        rw [show ((back y : Sphere₃)) = T₂ 0 q from ht.trans e'] at h1
        have := T₂.apply_mem_exterior_iff.1 h1
        linarith
    · rintro ⟨⟨φ, w⟩, hw, e₁, e₂⟩
      obtain ⟨t, rfl⟩ := CappedTube.exists_eq_exp_of_norm_eq_one hw
      obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = φ := ⟨_, Circle.exp_arg φ⟩
      obtain ⟨x₁, y₁, hx₁, hy₁, f₁, f₂⟩ := seam t θ
      rw [f₁] at e₁
      rw [f₂] at e₂
      have hle : ‖wCoord x₁.1.1‖ ≤ r * ‖zCoord x₁.1.1‖ := by
        rw [hx₁, norm_wCoord_axisChart hr, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hs : proj s = proj (Sum.inl ⟨x₁, hle⟩) := Subtype.ext e₁.symm
      rw [(key _ _).1 hs]
      refine congrArg T.toSurgery (Subtype.ext ?_)
      show infect T₂ r x₁.1 = (back y : Sphere₃)
      rw [hx₁, infect_axisChart T₂ hr.ne', ← hy₁]
      exact congrArg Subtype.val (T₂.isClosedEmbedding_toSurgery.injective
        (e₂.trans (hback y).symm))

end TopologicalFour.InfiniteRank.Infection
