import Canon.Lemmas.Supplements.CobordismAction.RelationModel

/-!
# Motions of the strand region of a cell

A motion of the strand region moves the points of space and gives each of them a position in a
vector space, such that the position and the moved point determine the point.  The pairs of a
position and a moved point are then a submanifold, which has products with the pictures to the cell.
So a bordism with a picture can be moved along: its new points are the pairs of an old point and of
a point of space that moves to its image.

## Main definitions

* `Supplements.RegionMotion J a`: the motions with positions in `ℝ^a`.
* `Supplements.RegionMotion.relation D τ`: the pairs of a position and a moved point.

## Main results

* `Supplements.RegionMotion.isPictureRelation`: this relation has products with pictures.
* `Supplements.RegionMotion.mem_verticalSpace_relation_iff`: its vertical vectors.
-/

open scoped ContDiff Matrix Topology
open Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The image of a vector space under a smooth map with a smooth left inverse has near each of its
points an equation, and its tangent vectors are the images of vectors. -/
theorem exists_isLocalEquation_range {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {h : V → W} {g : W → V} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (hgh : ∀ v, g (h v) = v)
    (u : V) : ∃ (c : ℕ) (F : W → Fin c → ℝ),
      c + Module.finrank ℝ V = Module.finrank ℝ W ∧ IsLocalEquation (Set.range h) (h u) F ∧
      ∀ w, fderiv ℝ F (h u) w = 0 ↔ ∃ v, fderiv ℝ h u v = w := by
  let L : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V :=
    (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  have hd : ∀ v, fderiv ℝ (h ∘ L) (L.symm u) v = fderiv ℝ h u (L v) := fun v => by
    rw [(((hh.differentiable (by simp) (L (L.symm u))).hasFDerivAt).comp (L.symm u)
      L.hasFDerivAt).fderiv, L.apply_symm_apply]
    rfl
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_leftInverse (E := Set.range h)
    (h := h ∘ L) (g := L.symm ∘ g) (t := L.symm u) (hh.comp L.contDiff) (L.symm.contDiff.comp hg)
    (Filter.Eventually.of_forall fun v =>
      (congrArg L.symm (hgh (L v))).trans (L.symm_apply_apply v))
    (Filter.Eventually.of_forall fun w => by
      rw [Function.comp_apply, Function.comp_apply, L.apply_symm_apply]
      exact ⟨fun ⟨v, hv⟩ => by rw [← hv, hgh], fun hw => ⟨_, hw⟩⟩)
  rw [Function.comp_apply, L.apply_symm_apply] at hF hker
  refine ⟨c, F, hc, hF, fun w => (hker w).trans ⟨fun ⟨v, hv⟩ => ⟨L v, (hd v).symm.trans hv⟩,
    fun ⟨v, hv⟩ => ⟨L.symm v, ?_⟩⟩⟩
  rw [hd, L.apply_symm_apply, hv]

variable {J : Cell} {a l : ℕ}

/-- A motion of the points of space with positions in `ℝ^a`, for the cell `J`: at every time in the
unit interval a map of space to itself and a position, which together determine the point.  It rests
outside of the closed core, which keeps off the intervals of the first two directions.  Outside of
the beads, which keep off the intervals of the last direction, it moves the points of a line in this
direction alike. -/
structure RegionMotion (J : Cell) (a : ℕ) where
  /-- The points that move. -/
  core : Set (Fin 3 → ℝ)
  /-- The points to which others move in the last direction. -/
  beads : Set (Fin 3 → ℝ)
  /-- The position at a time. -/
  pos : ℝ → (Fin 3 → ℝ) → Fin a → ℝ
  /-- The moved point at a time. -/
  map : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ
  /-- The point with a given position and a given moved point. -/
  inv : ℝ → (Fin a → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ
  contDiff_pos : ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => pos p.1 p.2
  contDiff_map : ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => map p.1 p.2
  contDiff_inv : ContDiff ℝ ∞ fun p : ℝ × (Fin a → ℝ) × (Fin 3 → ℝ) => inv p.1 p.2
  inv_apply : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q, inv t (pos t q, map t q) = q
  isClosed_core : IsClosed core
  isClosed_beads : IsClosed beads
  notMem_core : ∀ y : SpacePoint J.dim, J.InSlab 0 y ∨ J.InSlab 1 y → y.1 ∉ core
  notMem_beads : ∀ y : SpacePoint J.dim, J.InSlab 2 y → y.1 ∉ beads
  isBounded_pos : Bornology.IsBounded {y | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ q, pos t q = y}
  map_of_notMem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∉ core, map t q = q
  map_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ core, map t q ∈ core
  pos_of_notMem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∉ core, ∀ q' ∉ core, pos t q = pos t q'
  /-- Outside of the beads the position does not depend on the last coordinate. -/
  fderiv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q, map t q ∉ beads →
    fderiv ℝ (pos t) q (Pi.single 2 1) = 0
  /-- Outside of the beads the points of a line in the last direction move alike. -/
  fderiv_map : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q, map t q ∉ beads →
    fderiv ℝ (map t) q (Pi.single 2 1) = Pi.single 2 1
  /-- Over the intervals of the last direction the motion keeps the last coordinate. -/
  height : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q s, J.InSlab 2 (map t q, s) →
    ∀ᶠ q' in 𝓝 q, map t q' 2 = q' 2
  /-- No points move into the box. -/
  box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q s, (map t q, s) ∈ boxFamily J.I → (q, s) ∈ boxFamily J.I

namespace RegionMotion

variable (D : RegionMotion J a) {t : ℝ} {q : Fin 3 → ℝ}

/-- The position is a smooth function of the point. -/
theorem differentiableAt_pos (t : ℝ) (q : Fin 3 → ℝ) : DifferentiableAt ℝ (D.pos t) q :=
  (D.contDiff_pos.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q

/-- The moved point is a smooth function of the point. -/
theorem differentiableAt_map (t : ℝ) (q : Fin 3 → ℝ) : DifferentiableAt ℝ (D.map t) q :=
  (D.contDiff_map.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q

/-- Over the intervals of the last direction the motion keeps the last coordinate of vectors. -/
theorem fderiv_map_apply_two (ht : t ∈ Set.Icc (0 : ℝ) 1) {s : ExtSimplex J.dim}
    (h : J.InSlab 2 (D.map t q, s)) (ξ : Fin 3 → ℝ) : fderiv ℝ (D.map t) q ξ 2 = ξ 2 := by
  have h₁ : HasFDerivAt (fun q' => D.map t q' 2) _ q :=
    (hasFDerivAt_pi'.1 (D.differentiableAt_map t q).hasFDerivAt) 2
  have h₂ : HasFDerivAt (fun q' : Fin 3 → ℝ => q' 2) _ q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  exact congrArg (fun T => T ξ) (h₁.unique (h₂.congr_of_eventuallyEq (D.height t ht q s h)))

variable (τ : (Fin (l + 1) → ℝ) → ℝ)

/-- The pairs of a position and a moved point, at a time that depends on the parameter. -/
def relation : Set (Total a 3 l) :=
  {p | ∃ q, D.pos (τ p.2.2.1) q = p.1 ∧ D.map (τ p.2.2.1) q = p.2.1}

/-- The position and the moved point, over all parameters. -/
def chart (p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : Ambient a 3 l :=
  (D.pos (τ p.2) p.1, D.map (τ p.2) p.1, p.2)

/-- The points of the relation are those of its chart. -/
theorem mem_relation_iff (p : Total a 3 l) :
    p ∈ D.relation τ ↔ p.toAmbient ∈ Set.range (D.chart τ) := by
  constructor
  · rintro ⟨q, h₁, h₂⟩
    exact ⟨(q, p.2.2.1), Prod.ext h₁ (Prod.ext h₂ rfl)⟩
  · rintro ⟨⟨q, v⟩, h⟩
    obtain rfl : v = p.2.2.1 := congrArg (fun e : Ambient a 3 l => e.2.2) h
    exact ⟨q, congrArg (fun e : Ambient a 3 l => e.1) h,
      congrArg (fun e : Ambient a 3 l => e.2.1) h⟩

variable {τ} (hτ : ContDiff ℝ ∞ τ)

include hτ in
/-- The chart of the relation is smooth. -/
theorem contDiff_chart : ContDiff ℝ ∞ (D.chart τ) := by
  have h : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => (τ p.2, p.1) :=
    (hτ.comp contDiff_snd).prodMk contDiff_fst
  exact (D.contDiff_pos.comp h).prodMk ((D.contDiff_map.comp h).prodMk contDiff_snd)

include hτ in
/-- The derivative of the chart of the relation along a vector of space. -/
theorem fderiv_chart (q : Fin 3 → ℝ) (v : Fin (l + 1) → ℝ) (ξ : Fin 3 → ℝ) :
    fderiv ℝ (D.chart τ) (q, v) (ξ, 0) =
      (fderiv ℝ (D.pos (τ v)) q ξ, fderiv ℝ (D.map (τ v)) q ξ, 0) := by
  have h₁ : HasFDerivAt (fun q' => D.chart τ (q', v)) _ q :=
    HasFDerivAt.comp (g := D.chart τ) (f := fun q' => (q', v)) q
      ((D.contDiff_chart hτ).differentiable (by simp) (q, v)).hasFDerivAt
      (hasFDerivAt_prodMk_left q v)
  have h₂ : HasFDerivAt (fun q' => D.chart τ (q', v)) _ q :=
    (D.differentiableAt_pos (τ v) q).hasFDerivAt.prodMk
      ((D.differentiableAt_map (τ v) q).hasFDerivAt.prodMk (hasFDerivAt_const v q))
  exact congrArg (fun T => T ξ) (h₁.unique h₂)

include hτ in
/-- The derivative of the chart of the relation keeps the parameter. -/
theorem fderiv_chart_snd (p u : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) :
    (fderiv ℝ (D.chart τ) p u).2.2 = u.2 := by
  have h₁ : HasFDerivAt (fun p => (D.chart τ p).2.2) _ p :=
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin a → ℝ) _)).hasFDerivAt.comp p
      ((D.contDiff_chart hτ).differentiable (by simp) p).hasFDerivAt
  exact congrArg (fun T => T u) (h₁.unique hasFDerivAt_snd)

variable (hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1) (θ : Fin (l + 1) →o Fin (J.dim + 1))

include hτ hτ' in
/-- The relation has near each of its points an equation, whose derivative vanishes on the images of
the vectors of space. -/
theorem exists_isRelationAt {p : Total a 3 l} (h₁ : D.pos (τ p.2.2.1) q = p.1)
    (h₂ : D.map (τ p.2.2.1) q = p.2.1) :
    ∃ H : Ambient a 3 l → Fin a → ℝ, IsRelationAt J θ (D.relation τ) H p ∧
      ∀ u : (Fin a → ℝ) × (Fin 3 → ℝ), fderiv ℝ H p.toAmbient (u.1, u.2, 0) = 0 ↔
        ∃ ξ, (fderiv ℝ (D.pos (τ p.2.2.1)) q ξ, fderiv ℝ (D.map (τ p.2.2.1)) q ξ) = u := by
  have hu : D.chart τ (q, p.2.2.1) = p.toAmbient := Prod.ext h₁ (Prod.ext h₂ rfl)
  have hg : ContDiff ℝ ∞ fun e : Ambient a 3 l =>
      ((D.inv (τ e.2.2) (e.1, e.2.1), e.2.2) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) :=
    (D.contDiff_inv.comp ((hτ.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)
  obtain ⟨c, H, hc, ⟨hHs, hHd, U, hU, hpU, hEU⟩, hker⟩ := exists_isLocalEquation_range
    (D.contDiff_chart hτ) hg (fun u => Prod.ext (D.inv_apply _ (hτ' u.2) u.1) rfl) (q, p.2.2.1)
  obtain rfl : c = a := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at hc
    omega
  rw [hu] at hHd hpU hker
  have hker' : ∀ u : (Fin c → ℝ) × (Fin 3 → ℝ), fderiv ℝ H p.toAmbient (u.1, u.2, 0) = 0 ↔
      ∃ ξ, (fderiv ℝ (D.pos (τ p.2.2.1)) q ξ, fderiv ℝ (D.map (τ p.2.2.1)) q ξ) = u := fun u => by
    rw [hker]
    constructor
    · rintro ⟨⟨ξ, w⟩, h⟩
      obtain rfl : w = 0 := (D.fderiv_chart_snd hτ _ (ξ, w)).symm.trans
        (congrArg (fun e : Ambient c 3 l => e.2.2) h)
      rw [D.fderiv_chart hτ] at h
      exact ⟨ξ, Prod.ext (congrArg (fun e : Ambient c 3 l => e.1) h)
        (congrArg (fun e : Ambient c 3 l => e.2.1) h)⟩
    · rintro ⟨ξ, rfl⟩
      exact ⟨(ξ, 0), D.fderiv_chart hτ _ _ _⟩
  have hsurj : ∀ w, ∃ u : (Fin c → ℝ) × (Fin 3 → ℝ), fderiv ℝ H p.toAmbient (u.1, u.2, 0) = w :=
    fun w => by
      obtain ⟨e, rfl⟩ := hHd w
      have h0 := (hker _).2 ⟨((0 : Fin 3 → ℝ), e.2.2), rfl⟩
      refine ⟨((e - fderiv ℝ (D.chart τ) (q, p.2.2.1) (0, e.2.2)).1,
        (e - fderiv ℝ (D.chart τ) (q, p.2.2.1) (0, e.2.2)).2.1), ?_⟩
      rw [← sub_zero (fderiv ℝ H p.toAmbient e), ← h0, ← map_sub]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change 0 = e.2.2 - (fderiv ℝ (D.chart τ) (q, p.2.2.1) (0, e.2.2)).2.2
      rw [D.fderiv_chart_snd hτ, sub_self]
  refine ⟨H, ⟨Filter.Eventually.of_forall fun e => hHs.contDiffAt, ?_, hsurj, fun hs w => ?_⟩,
    hker'⟩
  · filter_upwards [(hU.preimage Total.continuous_toAmbient).mem_nhds hpU] with p' hp'
    rw [mem_relation_iff]
    exact ⟨fun h => (hEU.le ⟨h, hp'⟩).1, fun h => (hEU.ge ⟨h, hp'⟩).1⟩
  · obtain ⟨u, rfl⟩ := hsurj w
    let ξ : Fin 3 → ℝ := Pi.single 2 (u.2 2)
    have h0 := (hker' _).2 ⟨ξ, rfl⟩
    have hξ : fderiv ℝ (D.map (τ p.2.2.1)) q ξ 2 = u.2 2 := by
      rw [D.fderiv_map_apply_two (hτ' _) (h₂.symm ▸ hs)]
      exact Pi.single_eq_same _ _
    refine ⟨u - (fderiv ℝ (D.pos (τ p.2.2.1)) q ξ, fderiv ℝ (D.map (τ p.2.2.1)) q ξ), ?_, ?_⟩
    · exact (congrArg (u.2 2 - ·) hξ).trans (sub_self _)
    · rw [← sub_zero (fderiv ℝ H p.toAmbient (u.1, u.2, 0)), ← h0, ← map_sub]
      congr 1
      exact Prod.ext rfl (Prod.ext rfl (sub_zero _).symm)

include hτ hτ' in
/-- **The relation has products with pictures.** -/
theorem isPictureRelation : IsPictureRelation J θ D.core (D.relation τ) a where
  equation p hp :=
    let ⟨_, h₁, h₂⟩ := hp
    (D.exists_isRelationAt hτ hτ' θ h₁ h₂).imp fun _ h => h.1
  bounded := by
    refine D.isBounded_pos.subset ?_
    rintro _ ⟨p, ⟨q, hq, -⟩, rfl⟩
    exact ⟨_, hτ' _, q, hq⟩
  closed := by
    have h : D.relation τ = {p | D.chart τ (D.inv (τ p.2.2.1) (p.1, p.2.1), p.2.2.1) =
        p.toAmbient} := Set.ext fun p => by
      refine ⟨fun ⟨q, h₁, h₂⟩ => ?_, fun h => (D.mem_relation_iff τ p).2 ⟨_, h⟩⟩
      rw [Set.mem_ofPred_eq, ← h₁, ← h₂, D.inv_apply _ (hτ' _)]
      exact Prod.ext h₁ (Prod.ext h₂ rfl)
    have hs : Continuous fun p : Total a 3 l => (p.2.2.1 : Fin (l + 1) → ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    rw [h]
    exact isClosed_eq ((D.contDiff_chart hτ).continuous.comp ((D.contDiff_inv.continuous.comp
      ((hτ.continuous.comp hs).prodMk (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)))).prodMk hs)) Total.continuous_toAmbient
  isClosed_core := D.isClosed_core
  core y _ hy := D.notMem_core y hy
  constant := by
    rintro p ⟨q, h₁, h₂⟩ hp q' hq'
    have hq : q ∉ D.core := fun hq => hp (h₂ ▸ D.map_mem _ (hτ' _) q hq)
    exact ⟨q', (D.pos_of_notMem _ (hτ' _) q' hq' q hq).trans h₁, D.map_of_notMem _ (hτ' _) q' hq'⟩

include hτ hτ' in
/-- The vertical vectors of the relation are the images of the vectors of space. -/
theorem mem_verticalSpace_relation_iff {p : Total a 3 l} (h₁ : D.pos (τ p.2.2.1) q = p.1)
    (h₂ : D.map (τ p.2.2.1) q = p.2.1) (u : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (D.relation τ) p ↔
      ∃ ξ, (fderiv ℝ (D.pos (τ p.2.2.1)) q ξ, fderiv ℝ (D.map (τ p.2.2.1)) q ξ) = u := by
  obtain ⟨H, hH, hker⟩ := D.exists_isRelationAt hτ hτ' (OrderHom.const (Fin (l + 1)) 0) h₁ h₂
  exact (hH.mem_verticalSpace_iff ⟨q, h₁, h₂⟩ u).trans (hker u)

end RegionMotion

end Supplements
