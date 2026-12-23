/-
The total space of a family of model curves in which nodes open.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Piece
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.TotalSpace

/-!
# The total space of the model curves

Over the unit ball of `ℂ^d`, identified linearly with small parameters, the constant family of
cores and the models over the parameters are glued to one complex manifold.  The projection onto
the ball is proper.

## Main definitions

* `CoverDiscs.parts`, `CoverDiscs.plumbing`: the models over the ball and the gluing data.
* `CoverDiscs.plumbingProj`: the projection onto the ball.

## Main results

* `CoverDiscs.isManifold_plumbing`, `CoverDiscs.t2Space_plumbing`.
* `CoverDiscs.isCompact_plumbingProj_preimage`.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Bounds

variable {c N n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : V ≃L[ℂ] Param c N n}

/-- The models are bounded in the last coordinate. -/
theorem norm_snd_lt_three {p : Part c N} {y : V × ℂ} (hb : ‖L (partBase L p y)‖ < 1 / 8)
    (hr : partRadius L p y < 2) : ‖y.2‖ < 3 := by
  by_contra hge
  rw [not_lt] at hge
  rcases p with j | k
  · have hd : ‖critValue L j y.1‖ < 1 / 8 := Param.norm_crit_lt hb j
    simp only [partRadius] at hr
    rw [Real.sqrt_lt' two_pos] at hr
    have h := norm_sub_norm_le (y.2 ^ 2) (-critValue L j y.1)
    rw [sub_neg_eq_add, norm_neg, norm_pow] at h
    nlinarith
  · obtain ⟨hd, ht⟩ := Param.norm_node_lt hb k
    rw [← nodeValue_apply, nodeValue_partBase] at hd
    rw [← nodeSmoothing_apply, nodeSmoothing_partBase, norm_mul] at ht
    simp only [partRadius] at hr
    set u := nodeSmoothing L k y.1
    have h₁ := norm_sub_le (u + y.2 + nodeValue L k y.1) (u + nodeValue L k y.1)
    rw [show u + y.2 + nodeValue L k y.1 - (u + nodeValue L k y.1) = y.2 by ring] at h₁
    have h₂ : ‖u‖ ≤ 1 / 8 := by nlinarith [norm_nonneg u]
    linarith [norm_add_le u (nodeValue L k y.1)]

/-- Over a compact set of parameters the models up to radius `3 / 2` are compact. -/
theorem isCompact_part_le [FiniteDimensional ℂ V] {K : Set V} (hK : IsCompact K)
    (hsmall : ∀ b ∈ K, ‖L b‖ < 1 / 8) (p : Part c N) :
    IsCompact {y : V × ℂ | partBase L p y ∈ K ∧ partRadius L p y ≤ 3 / 2} := by
  have := FiniteDimensional.proper ℂ V
  refine isCompact_of_isClosed_isBounded ((hK.isClosed.preimage (continuous_partBase p)).inter
    (isClosed_le (continuous_partRadius p) continuous_const)) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h2 : ∀ y ∈ {y : V × ℂ | partBase L p y ∈ K ∧ partRadius L p y ≤ 3 / 2}, ‖y.2‖ ≤ 3 :=
    fun y hy => (norm_snd_lt_three (hsmall _ hy.1) (hy.2.trans_lt (by norm_num))).le
  rcases p with j | k
  · refine (isBounded_iff_forall_norm_le.2 ⟨max R 3, fun y hy => ?_⟩)
    exact max_le_max (hR _ hy.1) (h2 y hy)
  · refine (isBounded_iff_forall_norm_le.2
      ⟨max (R + (5 + 1 / 8) * ‖nodeDirection L k‖) 3, fun y hy => max_le_max ?_ (h2 y hy)⟩)
    obtain ⟨hd, ht⟩ := Param.norm_node_lt (hsmall _ hy.1) k
    have hv := h2 y hy
    have hr := hy.2
    rw [← nodeValue_apply, nodeValue_partBase] at hd
    simp only [partRadius] at hr
    set b := partBase L (.inr k) y with hbdef
    set u := nodeSmoothing L k y.1 with hudef
    have hu : ‖u‖ ≤ 5 := by
      have h₁ := norm_sub_le (u + y.2 + nodeValue L k y.1) (y.2 + nodeValue L k y.1)
      rw [show u + y.2 + nodeValue L k y.1 - (y.2 + nodeValue L k y.1) = u by ring] at h₁
      linarith [norm_add_le y.2 (nodeValue L k y.1)]
    have hy1 : y.1 = b + (u - nodeSmoothing L k b) • nodeDirection L k :=
      (congrArg Prod.fst (nodePoint_partBase (L := L) k y)).symm
    rw [hy1]
    refine (norm_add_le _ _).trans (add_le_add (hR _ hy.1) ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add hu ht.le)

end Bounds

namespace CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {L : (Fin d → ℂ) ≃L[ℂ] Param F.crit C.nodes n} (hL : ∀ b ∈ unitBall d, ‖L b‖ < 1 / 8)

/-- The place of a model in the plane of the last coordinate. -/
def partShift (p : Part F.crit C.nodes) : ℂ :=
  F.shift (p.map id fun k => (k, false))

/-- The places are far apart. -/
theorem partShift_unique {p q : Part F.crit C.nodes} {y : ℂ} (hp : ‖y - F.partShift p‖ < 4)
    (hq : ‖y - F.partShift q‖ < 4) : p = q :=
  Sum.map_injective.2 ⟨injective_id, fun _ _ h => congrArg Prod.fst h⟩ (F.shift_unique hp hq)

/-- A point near the place of a model, in the coordinates of the model. -/
def toPlace (p : Part F.crit C.nodes) (y : (Fin d → ℂ) × ℂ) : (Fin d → ℂ) × ℂ :=
  (y.1, y.2 - F.partShift p)

/-- A point of a model, at the place of the model. -/
def ofPlace (p : Part F.crit C.nodes) (y : (Fin d → ℂ) × ℂ) : (Fin d → ℂ) × ℂ :=
  (y.1, y.2 + F.partShift p)

/-- The coordinates of a point that was put in its place. -/
@[simp]
theorem toPlace_ofPlace (p : Part F.crit C.nodes) (y : (Fin d → ℂ) × ℂ) :
    F.toPlace p (F.ofPlace p y) = y :=
  Prod.ext rfl (add_sub_cancel_right _ _)

/-- The point with the coordinates of a given point. -/
@[simp]
theorem ofPlace_toPlace (p : Part F.crit C.nodes) (y : (Fin d → ℂ) × ℂ) :
    F.ofPlace p (F.toPlace p y) = y :=
  Prod.ext rfl (sub_add_cancel _ _)

/-- The coordinates of a model are analytic. -/
theorem contMDiff_toPlace (p : Part F.crit C.nodes) :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (F.toPlace (d := d) p) :=
  contMDiff_fst.prodMk_space ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)

/-- Putting a model in its place is analytic. -/
theorem analyticAt_ofPlace (p : Part F.crit C.nodes) (y : (Fin d → ℂ) × ℂ) :
    AnalyticAt ℂ (F.ofPlace p) y :=
  analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)

/-- The coordinates of a model are continuous. -/
theorem continuous_toPlace (p : Part F.crit C.nodes) :
    Continuous (F.toPlace (d := d) p) := by
  unfold toPlace
  fun_prop

variable (L) in
/-- The model of a critical point or node over the unit ball. -/
def partDom (p : Part F.crit C.nodes) : Set ((Fin d → ℂ) × ℂ) :=
  {y | partBase L p y ∈ unitBall d ∧ partRadius L p y < 2}

/-- The models over the ball are open. -/
theorem isOpen_partDom (p : Part F.crit C.nodes) : IsOpen (F.partDom L p) :=
  ((unitBall d).2.preimage (continuous_partBase p)).inter
    (isOpen_lt (continuous_partRadius p) continuous_const)

variable (L) in
/-- The models over the ball, side by side. -/
def parts : Opens ((Fin d → ℂ) × ℂ) :=
  ⟨⋃ p, F.toPlace p ⁻¹' F.partDom L p,
    isOpen_iUnion fun p => (F.isOpen_partDom p).preimage (F.continuous_toPlace p)⟩

/-- A point of the union is in a model. -/
theorem exists_part (y : F.parts L) :
    ∃ p, F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partDom L p :=
  mem_iUnion.1 y.2

variable {F}

/-- A point of a model is in the union. -/
theorem ofPlace_mem_parts {p : Part F.crit C.nodes} {y : (Fin d → ℂ) × ℂ}
    (hy : y ∈ F.partDom L p) : F.ofPlace p y ∈ F.parts L :=
  mem_iUnion.2 ⟨p, by rwa [mem_preimage, toPlace_ofPlace]⟩

include hL in
/-- A point of the union is in one model only. -/
theorem part_unique {p q : Part F.crit C.nodes} {y : (Fin d → ℂ) × ℂ}
    (hp : F.toPlace p y ∈ F.partDom L p) (hq : F.toPlace q y ∈ F.partDom L q) : p = q :=
  F.partShift_unique ((norm_snd_lt_three (hL _ hp.1) hp.2).trans (by norm_num))
    ((norm_snd_lt_three (hL _ hq.1) hq.2).trans (by norm_num))

variable (F L)

/-- A point of the union, used as a default value. -/
def somePart : F.parts L :=
  ⟨F.ofPlace (.inl ⟨0, F.crit_pos⟩) 0, ofPlace_mem_parts
    ⟨mem_ball_self one_pos, by simp [partRadius]⟩⟩

variable {L}

open scoped Classical in
/-- The gluing map of the collars. -/
def partMap (x : unitBall d × F.core) : F.parts L :=
  if h : ∃ s, (x.2 : C.carrier) ∈ F.collar s then
    ⟨F.ofPlace (partOf h.choose) (toPart L h.choose x.1 (F.coord (.inl h.choose) x.2)),
      ofPlace_mem_parts (by
        obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar h.choose_spec
        obtain ⟨e₁, e₂, -, -⟩ := toPart_spec (hL _ x.1.2) h.choose h₁
        exact ⟨by rw [e₁]; exact x.1.2, by rw [e₂]; exact h₂⟩)⟩
  else F.somePart L

/-- The gluing map in a given collar. -/
theorem partMap_eq {x : unitBall d × F.core} {s : Cut F.crit C.nodes}
    (hx : (x.2 : C.carrier) ∈ F.collar s) :
    (F.partMap hL x : (Fin d → ℂ) × ℂ) =
      F.ofPlace (partOf s) (toPart L s x.1 (F.coord (.inl s) x.2)) := by
  have h : ∃ s, (x.2 : C.carrier) ∈ F.collar s := ⟨s, hx⟩
  obtain rfl := F.collar_unique hx h.choose_spec
  rw [partMap, dif_pos h]

variable (L) in
/-- The part of a model that is glued. -/
def partEdge (p : Part F.crit C.nodes) : Set ((Fin d → ℂ) × ℂ) :=
  {y | y ∈ F.partDom L p ∧ 1 < partRadius L p y}

/-- The part that is glued is open. -/
theorem isOpen_partEdge (p : Part F.crit C.nodes) : IsOpen (F.partEdge L p) :=
  (F.isOpen_partDom p).inter (isOpen_lt continuous_const (continuous_partRadius p))

open scoped Classical in
/-- The inverse of the gluing map. -/
def partInv (y : F.parts L) : unitBall d × F.core :=
  if h : ∃ p, F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p then
    (⟨partBase L h.choose (F.toPlace h.choose y), h.choose_spec.1.1⟩,
      ⟨(F.coord (.inl (partSide L h.choose (F.toPlace h.choose y)))).symm
        (fromPart L h.choose (F.toPlace h.choose y)), by
      obtain ⟨-, -, h₃⟩ := fromPart_spec (hL _ h.choose_spec.1.1) h.choose_spec.2
      exact (F.symm_mem_core_iff (h₃.trans_le h.choose_spec.1.2.le)).2 fun _ =>
        h₃.symm ▸ h.choose_spec.2⟩)
  else (⟨0, mem_ball_self one_pos⟩, F.nonempty_core.some)

/-- The inverse on the glued part of a given model. -/
theorem partInv_eq {y : F.parts L} {p : Part F.crit C.nodes}
    (hy : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p) :
    ((F.partInv hL y).1 : Fin d → ℂ) = partBase L p (F.toPlace p y) ∧
    ((F.partInv hL y).2 : C.carrier) = (F.coord (.inl (partSide L p (F.toPlace p y)))).symm
        (fromPart L p (F.toPlace p y)) := by
  have h : ∃ p, F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p := ⟨p, hy⟩
  obtain rfl := part_unique hL hy.1 h.choose_spec.1
  rw [partInv, dif_pos h]
  exact ⟨rfl, rfl⟩

/-- The collars map onto the glued parts. -/
theorem partMap_mem_edge {x : unitBall d × F.core} {s : Cut F.crit C.nodes}
    (hx : (x.2 : C.carrier) ∈ F.collar s) :
    F.toPlace (partOf s) (F.partMap hL x : (Fin d → ℂ) × ℂ) ∈ F.partEdge L (partOf s) := by
  obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hx
  obtain ⟨e₁, e₂, -, -⟩ := toPart_spec (hL _ x.1.2) s h₁
  rw [F.partMap_eq hL hx, toPlace_ofPlace]
  exact ⟨⟨by rw [e₁]; exact x.1.2, by rw [e₂]; exact h₂⟩, by rwa [e₂]⟩

/-- The glued parts map onto the collars. -/
theorem partInv_mem_collar {y : F.parts L} {p : Part F.crit C.nodes}
    (hy : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p) :
    ((F.partInv hL y).2 : C.carrier) ∈ F.collar (partSide L p (F.toPlace p y)) := by
  obtain ⟨-, -, h₃⟩ := fromPart_spec (hL _ hy.1.1) hy.2
  rw [(F.partInv_eq hL hy).2]
  exact F.symm_mem_collar (h₃.symm ▸ hy.2) (h₃.symm ▸ hy.1.2)

/-- In a collar the gluing map over the ball is analytic. -/
theorem contMDiffAt_partMap {x : unitBall d × F.core} {s : Cut F.crit C.nodes}
    (hs : (x.2 : C.carrier) ∈ F.collar s) :
    ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
      (F.partMap hL) x := by
  rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  obtain ⟨h₀, h₁, -, -⟩ := F.mem_collar hs
  have hφ : AnalyticAt ℂ (fun q : (Fin d → ℂ) × ℂ => F.ofPlace (partOf s) (toPart L s q.1 q.2))
      ((x.1 : Fin d → ℂ), F.coord (.inl s) x.2) :=
    (F.analyticAt_ofPlace _ _).comp (analyticAt_toPart (hL _ x.1.2) s h₁)
  have hin : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (fun x : unitBall d × F.core => ((x.1 : Fin d → ℂ), F.coord (.inl s) x.2)) x :=
    (contMDiff_subtype_val.contMDiffAt.comp x contMDiffAt_fst).prodMk_space
      (((F.contMDiffOn_coord _).contMDiffAt ((F.coord _).open_source.mem_nhds h₀)).comp x
        (contMDiff_subtype_val.contMDiffAt.comp x contMDiffAt_snd))
  have h := ContMDiffAt.prodMk
    ((analyticAt_fst.comp hφ).contDiffAt.contMDiffAt.comp x hin)
    ((analyticAt_snd.comp hφ).contDiffAt.contMDiffAt.comp x hin)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
    ((F.isOpen_collar s).mem_nhds hs)] with x' hx'
  exact F.partMap_eq hL hx'

/-- On a glued part the inverse over the ball is analytic. -/
theorem contMDiffAt_partInv {y : F.parts L} {p : Part F.crit C.nodes}
    (hp : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p) :
    ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
      (F.partInv hL) y := by
  have hb := hL _ hp.1.1
  obtain ⟨-, -, e₃⟩ := fromPart_spec hb hp.2
  have hval : ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, (Fin d → ℂ) × ℂ) ω
      (fun y : F.parts L => F.toPlace p (y : (Fin d → ℂ) × ℂ)) y :=
    ((F.contMDiff_toPlace p).comp contMDiff_subtype_val).contMDiffAt
  have hev : ∀ᶠ y' : F.parts L in 𝓝 y, F.toPlace p (y' : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p :=
    hval.continuousAt.eventually ((F.isOpen_partEdge p).mem_nhds hp)
  refine ContMDiffAt.prodMk ?_ ?_
  · rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    refine ((analyticAt_partBase (L := L) p _).contDiffAt.contMDiffAt.comp y
      hval).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y' hy'
    exact (F.partInv_eq hL hy').1
  · rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    set s := partSide L p (F.toPlace p y)
    refine ((((F.contMDiffOn_coord_symm (.inl s)).contMDiffAt ((F.coord _).open_target.mem_nhds
      (F.closedBall_subset _ (mem_closedBall_zero_iff.2 (e₃.trans_le hp.1.2.le))))).comp _
        (analyticAt_fromPart hb hp.2).contDiffAt.contMDiffAt).comp y hval).congr_of_eventuallyEq ?_
    filter_upwards [hev, hval.continuousAt.eventually (eventually_partSide_eq hb hp.2)]
      with y' hy' hs'
    exact (F.partInv_eq hL hy').2.trans (by rw [hs']; rfl)

/-- The gluing data over the ball. -/
def plumbing : Manifold.OpenGluing (unitBall d × F.core) (F.parts L) where
  U := ⟨{x | ∃ s, (x.2 : C.carrier) ∈ F.collar s}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun s => (F.isOpen_collar s).preimage
      (continuous_subtype_val.comp continuous_snd)⟩
  V := ⟨{y | ∃ p, F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun p => (F.isOpen_partEdge p).preimage
      ((F.continuous_toPlace p).comp continuous_subtype_val)⟩
  σ := F.partMap hL
  τ := F.partInv hL
  σ_mem _ := fun ⟨_, hs⟩ => ⟨_, F.partMap_mem_edge hL hs⟩
  τ_mem _ := fun ⟨_, hp⟩ => ⟨_, F.partInv_mem_collar hL hp⟩
  τ_σ x := fun ⟨s, hs⟩ => by
    obtain ⟨-, h₁, -, h₄⟩ := F.mem_collar hs
    obtain ⟨e₁, -, e₃, e₄⟩ := toPart_spec (hL _ x.1.2) s h₁
    obtain ⟨i₁, i₂⟩ := F.partInv_eq hL (F.partMap_mem_edge hL hs)
    rw [F.partMap_eq hL hs, toPlace_ofPlace] at i₁ i₂
    exact Prod.ext (Subtype.ext (i₁.trans e₁)) (Subtype.ext (i₂.trans (by rw [e₃, e₄, h₄])))
  σ_τ y := fun ⟨p, hp⟩ => by
    obtain ⟨e₁, e₂, e₃⟩ := fromPart_spec (hL _ hp.1.1) hp.2
    refine Subtype.ext ?_
    rw [F.partMap_eq hL (F.partInv_mem_collar hL hp), (F.partInv_eq hL hp).1,
      (F.partInv_eq hL hp).2, (F.coord_symm (e₃.trans_le hp.1.2.le)).2, e₁, e₂, ofPlace_toPlace]
  continuousOn_σ := fun _ ⟨_, hs⟩ =>
    (F.contMDiffAt_partMap hL hs).continuousAt.continuousWithinAt
  continuousOn_τ := fun _ ⟨_, hp⟩ =>
    (F.contMDiffAt_partInv hL hp).continuousAt.continuousWithinAt

/-- The gluing over the ball is analytic. -/
theorem contMDiffAt_plumbing :
    (∀ x ∈ (F.plumbing hL).U, ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.plumbing hL).σ x) ∧
    ∀ y ∈ (F.plumbing hL).V, ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.plumbing hL).τ y :=
  ⟨fun _ ⟨_, hs⟩ => F.contMDiffAt_partMap hL hs, fun _ ⟨_, hp⟩ => F.contMDiffAt_partInv hL hp⟩

/-- The total space is a complex manifold. -/
theorem isManifold_plumbing :
    IsManifold (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.plumbing hL).Space :=
  isManifold_openGluing (F.contMDiffAt_plumbing hL).1 (F.contMDiffAt_plumbing hL).2

/-- The inclusions of the constant core and of the models are local biholomorphisms. -/
theorem isLocalDiffeomorph_plumbing :
    IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (F.plumbing hL).inl ∧
      IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (F.plumbing hL).inr :=
  isLocalDiffeomorph_openGluing (F.contMDiffAt_plumbing hL).1 (F.contMDiffAt_plumbing hL).2

/-- The total space is Hausdorff. -/
theorem t2Space_plumbing : T2Space (F.plumbing hL).Space := by
  refine (F.plumbing hL).t2Space fun x y hx hy => ?_
  have hA : IsOpen {x : unitBall d × F.core | ∀ s : Cut F.crit C.nodes,
      (x.2 : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 (3 / 2)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      ((F.isCompact_closedDisc _ (by norm_num)).isClosed.isOpen_compl).preimage
        (continuous_subtype_val.comp continuous_snd)
  have hB : IsOpen {y : F.parts L | ∃ p, F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partDom L p ∧
      partRadius L p (F.toPlace p y) < 3 / 2} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun p => ((F.isOpen_partDom p).inter
      (isOpen_lt (continuous_partRadius p) continuous_const)).preimage
        ((F.continuous_toPlace p).comp continuous_subtype_val)
  refine ⟨_, _, hA, hB, ?_, ?_, ?_⟩
  · rintro s ⟨z, hz, he⟩
    rw [mem_closedBall_zero_iff] at hz
    have hlt : ‖z‖ < 2 := hz.trans_lt (by norm_num)
    have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff hlt.le).1 (he ▸ x.2.2) rfl
    exact hx ⟨s, he ▸ F.symm_mem_collar h1 hlt⟩
  · obtain ⟨p, hp⟩ := F.exists_part y
    refine ⟨p, hp, ?_⟩
    by_contra h
    exact hy ⟨p, hp, by linarith [not_lt.1 h]⟩
  · rintro x' hx' ⟨s, hs⟩ ⟨p, hp, hlt⟩
    obtain ⟨h₀, h₁, h₂, h₄⟩ := F.mem_collar hs
    change F.toPlace p (F.partMap hL x' : (Fin d → ℂ) × ℂ) ∈ _ at hp
    change partRadius L p (F.toPlace p (F.partMap hL x' : (Fin d → ℂ) × ℂ)) < 3 / 2 at hlt
    obtain rfl := part_unique hL hp (F.partMap_mem_edge hL hs).1
    rw [F.partMap_eq hL hs, toPlace_ofPlace, (toPart_spec (hL _ x'.1.2) s h₁).2.1] at hlt
    exact hx' s ⟨_, mem_closedBall_zero_iff.2 hlt.le, h₄⟩

variable (L) in
/-- The parameter over which a point of the models lies. -/
def partsBase (y : F.parts L) : Fin d → ℂ :=
  partBase L (F.exists_part y).choose (F.toPlace (F.exists_part y).choose y)

include hL in
/-- The parameter in a given model. -/
theorem partsBase_eq {y : F.parts L} {p : Part F.crit C.nodes}
    (hp : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partDom L p) :
    F.partsBase L y = partBase L p (F.toPlace p y) := by
  rw [partsBase, ← part_unique hL hp (F.exists_part y).choose_spec]

/-- The parameter is in the ball. -/
theorem partsBase_mem (y : F.parts L) : F.partsBase L y ∈ unitBall d :=
  (F.exists_part y).choose_spec.1

/-- The projection of the total space. -/
def plumbingProj (x : (F.plumbing hL).Space) : Fin d → ℂ :=
  Sum.elim (fun a : unitBall d × F.core => (a.1 : Fin d → ℂ)) (fun y => F.partsBase L y.1) x.val

/-- The projection on the core. -/
@[simp]
theorem plumbingProj_inl (x : unitBall d × F.core) :
    F.plumbingProj hL ((F.plumbing hL).inl x) = x.1 :=
  rfl

/-- The projection on the models. -/
@[simp]
theorem plumbingProj_inr (y : F.parts L) :
    F.plumbingProj hL ((F.plumbing hL).inr y) = F.partsBase L y := by
  by_cases hy : y ∈ (F.plumbing hL).V
  · obtain ⟨p, hp⟩ := id hy
    rw [(F.plumbing hL).inr_of_mem hy, F.plumbingProj_inl, F.partsBase_eq hL hp.1]
    exact (F.partInv_eq hL hp).1
  · rw [(F.plumbing hL).inr_of_notMem hy]
    rfl

/-- The projection lands in the ball. -/
theorem plumbingProj_mem (x : (F.plumbing hL).Space) : F.plumbingProj hL x ∈ unitBall d := by
  obtain ⟨a | y, rfl⟩ := (F.plumbing hL).surjective_proj x
  · exact a.1.2
  · exact (congrArg (· ∈ unitBall d) (F.plumbingProj_inr hL y)).mpr (F.partsBase_mem y)

/-- The projection is proper over the ball. -/
theorem isCompact_plumbingProj_preimage {K : Set (Fin d → ℂ)} (hK : IsCompact K)
    (hKb : K ⊆ unitBall d) : IsCompact (F.plumbingProj hL ⁻¹' K) := by
  have := C.compactSpace
  set K₁ : Set C.carrier := {x | ∀ s : Cut F.crit C.nodes,
    x ∉ (F.coord (.inl s)).symm '' ball 0 (3 / 2)}
  have hK₁ : IsClosed K₁ := by
    simp only [K₁, ofPred_forall]
    exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
  have hsub₁ : K₁ ⊆ F.core := by
    intro x hx hx'
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hx'
    exact hx s ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)), rfl⟩
  have hA : IsCompact ((Subtype.val ⁻¹' K : Set (unitBall d)) ×ˢ
      (Subtype.val ⁻¹' K₁ : Set F.core)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKb)).prod
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hK₁.isCompact (by simpa using hsub₁))
  set K₂ : Set ((Fin d → ℂ) × ℂ) := ⋃ p : Part F.crit C.nodes, F.ofPlace p ''
    {y | partBase L p y ∈ K ∧ partRadius L p y ≤ 3 / 2}
  have hK₂ : IsCompact K₂ := isCompact_iUnion fun p =>
    (isCompact_part_le hK (fun b hb => hL b (hKb hb)) p).image
      (continuous_iff_continuousAt.2 fun y => (F.analyticAt_ofPlace p y).continuousAt)
  have hsub₂ : K₂ ⊆ F.parts L := by
    refine iUnion_subset fun p => ?_
    rintro _ ⟨y, ⟨hb, hr⟩, rfl⟩
    exact ofPlace_mem_parts ⟨hKb hb, hr.trans_lt (by norm_num)⟩
  have hB : IsCompact (Subtype.val ⁻¹' K₂ : Set (F.parts L)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK₂ (by simpa using hsub₂)
  convert (hA.image (F.plumbing hL).continuous_inl).union
    (hB.image (F.plumbing hL).continuous_inr) using 1
  ext q
  constructor
  · intro hq
    obtain ⟨a | y, rfl⟩ := (F.plumbing hL).surjective_proj q
    · have hq' : (a.1 : Fin d → ℂ) ∈ K := hq
      by_cases ha : (a.2 : C.carrier) ∈ K₁
      · exact Or.inl ⟨a, ⟨hq', ha⟩, rfl⟩
      · obtain ⟨s, z, hz, he⟩ : ∃ s : Cut F.crit C.nodes,
            (a.2 : C.carrier) ∈ (F.coord (.inl s)).symm '' ball 0 (3 / 2) := by
          by_contra h
          exact ha (not_exists.1 h)
        rw [mem_ball_zero_iff] at hz
        have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff (hz.le.trans (by norm_num))).1 (he ▸ a.2.2) rfl
        have hs : (a.2 : C.carrier) ∈ F.collar s :=
          he ▸ F.symm_mem_collar h1 (hz.trans (by norm_num))
        obtain ⟨e₁, e₂, -, -⟩ := toPart_spec (hL _ a.1.2) s h1
        have hy : (F.partMap hL a : (Fin d → ℂ) × ℂ) ∈ K₂ := by
          refine mem_iUnion.2 ⟨partOf s, toPart L s a.1 z, ⟨by rwa [e₁], e₂.trans_le hz.le⟩, ?_⟩
          rw [F.partMap_eq hL hs, ← he, (F.coord_symm (hz.le.trans (by norm_num))).2]
        exact Or.inr ⟨F.partMap hL a, hy, (F.plumbing hL).inr_σ ⟨s, hs⟩⟩
    · have hq' : F.partsBase L y ∈ K := by
        have := hq
        rwa [mem_preimage, show (F.plumbing hL).proj (Sum.inr y) = (F.plumbing hL).inr y from rfl,
          F.plumbingProj_inr] at this
      obtain ⟨p, hp⟩ := F.exists_part y
      rw [F.partsBase_eq hL hp] at hq'
      by_cases hle : partRadius L p (F.toPlace p y) ≤ 3 / 2
      · have hy : (y : (Fin d → ℂ) × ℂ) ∈ K₂ :=
          mem_iUnion.2 ⟨p, F.toPlace p y, ⟨hq', hle⟩, F.ofPlace_toPlace p _⟩
        exact Or.inr ⟨y, hy, rfl⟩
      · have he : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partEdge L p :=
          ⟨hp, by linarith [not_le.1 hle]⟩
        obtain ⟨-, -, e₃⟩ := fromPart_spec (hL _ hp.1) he.2
        refine Or.inl ⟨F.partInv hL y, ⟨?_, fun s => ?_⟩,
          ((F.plumbing hL).inr_of_mem ⟨p, he⟩).symm⟩
        · change ((F.partInv hL y).1 : Fin d → ℂ) ∈ K
          rwa [(F.partInv_eq hL he).1]
        · rw [(F.partInv_eq hL he).2]
          rintro ⟨z, hz, hzs⟩
          rw [mem_ball_zero_iff] at hz
          obtain ⟨-, rfl⟩ :=
            F.eq_of_symm_eq (hz.le.trans (by norm_num)) (e₃.trans_le hp.2.le) hzs
          linarith
  · rintro (⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ha.1
    · rw [mem_preimage, F.plumbingProj_inr]
      obtain ⟨p, x, hx, he⟩ := mem_iUnion.1 hy
      have hp : F.toPlace p (y : (Fin d → ℂ) × ℂ) = x := by rw [← he, toPlace_ofPlace]
      rw [F.partsBase_eq hL (p := p) (by rw [hp]; exact ⟨hKb hx.1, hx.2.trans_lt (by norm_num)⟩),
        hp]
      exact hx.1

end CoverDiscs

end StableMappingClass.Moduli
