/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Seifert
import Canon.Lemmas.TopManifold.SpunDisc
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.RadialChart

/-!
# A pushed Seifert surface is a locally flat surface of the four-ball

At the corner over a point of the boundary curve the two sheets make an `L` in the plane of the
radius and the inward coordinate of the surface, which `(a, b) ↦ (a - b, min a b)` straightens.

## Main results

* `TopologicalFour.InfiniteCyclic.hasFlatChartAt_closedBall`,
  `TopologicalFour.InfiniteCyclic.hasBoundaryChartAt_closedBall`: charts of the ball from charts
  of `ℝ⁴`.
* `TopologicalFour.InfiniteCyclic.isProperSubmanifold_pushedSurface`: the pushed surface is a
  proper submanifold.
-/

open Set Metric Knot TopManifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A chart of `ℝ⁴` inside the open ball that flattens a set gives a flat chart in the ball. -/
theorem hasFlatChartAt_closedBall (hG : G.source ⊆ ball 0 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ G.source)
    (hS : ∀ y ∈ G.source, (y ∈ S ↔ G y ∈ coordPlane 4 2)) :
    HasFlatChartAt 4 2 (Subtype.val ⁻¹' S) x := by
  let f : G.source → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => ⟨y, ball_subset_closedBall (hG y.2)⟩
  have hf : IsOpenEmbedding f := by
    refine IsOpenEmbedding.mk (IsEmbedding.subtypeVal.codRestrict _ _) ?_
    have : range f = Subtype.val ⁻¹' G.source :=
      ext fun y => ⟨fun ⟨z, h⟩ => h ▸ z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
    rw [this]
    exact G.open_source.preimage continuous_subtype_val
  have : Nonempty G.source := ⟨⟨x, hx⟩⟩
  let Φ := (G.open_target.isOpenEmbedding_subtypeVal.comp
    G.toHomeomorphSourceTarget.isOpenEmbedding).toOpenPartialHomeomorph _
  refine HasFlatChartAt.of_isOpenEmbedding (x := (⟨x, hx⟩ : G.source)) hf ⟨Φ, by simp [Φ],
    image_source_inter_eq_of_mem_iff _ _ _ fun y _ => hS y y.2⟩

/-- A chart of `ℝ⁴` that carries the ball to a half-space and flattens a set gives a boundary
chart in the ball. -/
theorem hasBoundaryChartAt_closedBall (hx : (x : EuclideanSpace ℝ (Fin 4)) ∈ G.source)
    (hx0 : G x 0 = 0)
    (hball : ∀ y ∈ G.source, (‖y‖ ≤ 1 ↔ 0 ≤ G y 0))
    (hS : ∀ y ∈ G.source, ‖y‖ ≤ 1 → (y ∈ S ↔ G y ∈ coordPlane 4 2)) :
    HasBoundaryChartAt 4 2 (Subtype.val ⁻¹' S) x := by
  let M := {y : G.source // ‖(y : EuclideanSpace ℝ (Fin 4))‖ ≤ 1}
  let f : M → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => ⟨y.1, mem_closedBall_zero_iff.2 y.2⟩
  have hf : IsOpenEmbedding f := by
    refine IsOpenEmbedding.mk
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _) ?_
    have : range f = Subtype.val ⁻¹' G.source :=
      ext fun y => ⟨fun ⟨z, h⟩ => h ▸ z.1.2,
        fun h => ⟨⟨⟨y, h⟩, mem_closedBall_zero_iff.1 y.2⟩, rfl⟩⟩
    rw [this]
    exact G.open_source.preimage continuous_subtype_val
  let g : M → EuclideanHalfSpace 4 := fun y => ⟨G y.1, (hball _ y.1.2).1 y.2⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.mk (IsEmbedding.of_comp ?_ continuous_subtype_val ?_) ?_
    · exact (G.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun y => y.1.2).subtype_mk _
    · have h := ((IsEmbedding.subtypeVal.comp G.toHomeomorphSourceTarget.isEmbedding).comp
        (IsEmbedding.subtypeVal (p := fun y : G.source =>
          ‖(y : EuclideanSpace ℝ (Fin 4))‖ ≤ 1)))
      exact h
    · have : range g = Subtype.val ⁻¹' G.target := by
        ext z
        refine ⟨fun ⟨y, h⟩ => h ▸ G.map_source y.1.2, fun hz => ?_⟩
        have hn : ‖G.symm z.1‖ ≤ 1 :=
          (hball _ (G.map_target hz)).2 (by rw [G.right_inv hz]; exact z.2)
        exact ⟨⟨⟨_, G.map_target hz⟩, hn⟩, Subtype.ext (G.right_inv hz)⟩
      rw [this]
      exact G.open_target.preimage continuous_subtype_val
  have : Nonempty M := ⟨⟨⟨x, hx⟩, mem_closedBall_zero_iff.1 x.2⟩⟩
  refine HasBoundaryChartAt.of_isOpenEmbedding
    (x := (⟨⟨x, hx⟩, mem_closedBall_zero_iff.1 x.2⟩ : M)) hf
    ⟨by norm_num, hg.toOpenPartialHomeomorph g, by simp, hx0,
      image_source_inter_eq_of_mem_iff _ _ _ fun y _ => hS y.1 y.1.2 y.2⟩

/-- Coordinates of `ℝ³ × ℝ`. -/
def quad : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun q := (q.1 0, q.1 1, q.1 2, q.2)
  invFun p := (!₂[p.1, p.2.1, p.2.2.1], p.2.2.2)
  left_inv q := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The straightening of an `L` at a corner. -/
def cornerMap : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.2.2.1, p.2.1 - (p.2.2.2 - 1 / 2), p.1, min p.2.1 (p.2.2.2 - 1 / 2))
  invFun p := (p.2.2.1, p.2.2.2 + max p.2.1 0, p.1, p.2.2.2 + max (-p.2.1) 0 + 1 / 2)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    all_goals (dsimp only; simp only [min_def, max_def]; split_ifs <;> linarith)
  right_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    all_goals (dsimp only; simp only [min_def, max_def]; split_ifs <;> linarith)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The order `(2, 3, 0, 1)` of the coordinates, used along the collar. -/
def collarMap : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  invFun p := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The depth below the sphere, then the coordinate along the knot. -/
def edgeMap : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (1 - p.2.2.2, p.2.2.1, p.1, p.2.1)
  invFun p := (p.2.2.1, p.2.2.2, p.2.1, 1 - p.1)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The surface coordinates, then the normal one and the radius. -/
def sheetMap : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.2.2.1, p.1, p.2.2.2 - 1 / 2)
  invFun p := (p.2.2.1, p.1, p.2.1, p.2.2.2 + 1 / 2)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A chart that carries `A` onto `T` in its target decides membership in `A` by `T`. -/
theorem mem_iff_of_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : OpenPartialHomeomorph X Y} {A : Set X} {T : Set Y}
    (h : φ '' (φ.source ∩ A) = φ.target ∩ T) {v : X} (hv : v ∈ φ.source) : v ∈ A ↔ φ v ∈ T := by
  constructor
  · exact fun hA => (h.subset ⟨v, ⟨hv, hA⟩, rfl⟩).2
  · intro hT
    obtain ⟨w, ⟨hw, hwA⟩, he⟩ := h.symm.subset ⟨φ.map_source hv, hT⟩
    exact φ.injOn hw hv he ▸ hwA

/-- The chart of `ℝ⁴` from a chart of `ℝ³` and a change of coordinates, over the radii in `I`. -/
def pushChart (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ) (I : Set ℝ) (hI : IsOpen I) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) :=
  radialChart.symm.trans (((φ.prod (OpenPartialHomeomorph.refl ℝ)).restrOpen _
    (isOpen_univ.prod hI)).trans ((quad.trans T).trans coords4.symm).toOpenPartialHomeomorph)

/-- The points over the chart with radius in `I` are in the source of a pushed chart, with these
coordinates; there are no others. -/
theorem pushChart_spec
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ} {I : Set ℝ} {hI : IsOpen I} (hI0 : ∀ r ∈ I, 0 < r) :
    (∀ v r, v ∈ φ.source → r ∈ I → radialChart (v, r) ∈ (pushChart φ T I hI).source ∧
      coords4 (pushChart φ T I hI (radialChart (v, r))) = T (φ v 0, φ v 1, φ v 2, r)) ∧
      ∀ y ∈ (pushChart φ T I hI).source,
        ∃ v r, v ∈ φ.source ∧ r ∈ I ∧ radialChart (v, r) = y := by
  refine ⟨fun v r hv hr => ?_, fun y hy => ?_⟩
  · have h1 : (v, r) ∈ radialChart.source := ⟨mem_univ _, hI0 r hr⟩
    have h2 : radialChart.symm (radialChart (v, r)) = (v, r) := radialChart.left_inv h1
    refine ⟨by simp [pushChart, radialChart.map_source h1, h2, hv, hr], ?_⟩
    simp [pushChart, h2, quad]
  · obtain ⟨hy1, hy2, hy3⟩ : y ∈ radialChart.target ∧ (radialChart.symm y).1 ∈ φ.source ∧
        (radialChart.symm y).2 ∈ I := by
      simpa [pushChart, and_assoc] using hy
    exact ⟨_, _, hy2, hy3, radialChart.right_inv hy1⟩

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- The pushed surface in radial coordinates. -/
theorem radialChart_mem_pushedSurface_iff {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) :
    radialChart (v, r) ∈ pushedSurface F C ↔
      v ∈ C ∧ r ∈ Icc (1 / 2 : ℝ) 1 ∨ v ∈ F ∧ r = 1 / 2 := by
  constructor
  · rintro ⟨⟨v', r'⟩, h, he⟩
    have hr' : 0 < r' := by
      rcases h with h | h
      · linarith [(show r' ∈ Icc (1 / 2 : ℝ) 1 from h.2).1]
      · rw [show r' = 1 / 2 from h.2]; norm_num
    obtain ⟨rfl, rfl⟩ := radialChart_injOn hr' hr he
    exact h.imp (fun h => ⟨h.1, h.2⟩) fun h => ⟨h.1, h.2⟩
  · intro h
    exact ⟨(v, r), h.imp (fun h => ⟨h.1, h.2⟩) (fun h => ⟨h.1, h.2⟩), rfl⟩

/-- **The pushed surface is a locally flat proper surface of the ball.** -/
theorem isProperSubmanifold_pushedSurface (hF : IsCompact F) (hC : IsCompact C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    IsProperSubmanifold 4 2
      (Subtype.val ⁻¹' pushedSurface F C : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨by norm_num, (isCompact_pushedSurface hF hC).isClosed.preimage continuous_subtype_val,
    fun x hx => ?_⟩
  obtain ⟨⟨p, r⟩, hmem, hpr⟩ :=
    id (show (x : EuclideanSpace ℝ (Fin 4)) ∈ pushedSurface F C from hx)
  have hr : r ∈ Icc (1 / 2 : ℝ) 1 := by
    rcases hmem with h | h
    · exact h.2
    · rw [show r = 1 / 2 from h.2]; norm_num
  have hplane : ∀ {z : EuclideanSpace ℝ (Fin 4)} {w : ℝ × ℝ × ℝ × ℝ}, coords4 z = w →
      (z ∈ coordPlane 4 2 ↔ w.2.2.1 = 0 ∧ w.2.2.2 = 0) := by
    rintro z _ rfl
    exact mem_coordPlane_four_two_iff z
  -- a chart of space gives a flat chart over the radii in an open subinterval
  have hflat : ∀ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ) (a b : ℝ), 0 ≤ a → b ≤ 1 → r ∈ Ioo a b →
      p ∈ φ.source → (∀ v ∈ φ.source, ∀ s ∈ Ioo a b, radialChart (v, s) ∈ pushedSurface F C ↔
        (T (φ v 0, φ v 1, φ v 2, s)).2.2.1 = 0 ∧ (T (φ v 0, φ v 1, φ v 2, s)).2.2.2 = 0) →
      HasFlatChartAt 4 2 (Subtype.val ⁻¹' pushedSurface F C) x := by
    intro φ T a b ha hb hrI hp h
    have hs := pushChart_spec (φ := φ) (T := T) (I := Ioo a b) (hI := isOpen_Ioo)
      fun s hs => lt_of_le_of_lt ha hs.1
    refine hasFlatChartAt_closedBall (G := pushChart φ T (Ioo a b) isOpen_Ioo) (fun y hy => ?_)
      (hpr ▸ (hs.1 p r hp hrI).1) fun y hy => ?_
    · obtain ⟨v, s, -, hsI, rfl⟩ := hs.2 y hy
      rw [mem_ball_zero_iff, norm_radialChart v (by linarith [hsI.1])]
      linarith [hsI.2]
    · obtain ⟨v, s, hv, hsI, rfl⟩ := hs.2 y hy
      rw [hplane (hs.1 v s hv hsI).2]
      exact h v hv s hsI
  by_cases hpC : p ∈ C
  · obtain ⟨φ, -, hp, hφF, hφC⟩ := hedge p hpC
    have hiff : ∀ v ∈ φ.source, ∀ s : ℝ, 0 < s → (radialChart (v, s) ∈ pushedSurface F C ↔
        (φ v 0 = 0 ∧ φ v 1 = 0) ∧ s ∈ Icc (1 / 2 : ℝ) 1 ∨
          (φ v 0 = 0 ∧ 0 ≤ φ v 1) ∧ s = 1 / 2) := fun v hv s hs => by
      rw [radialChart_mem_pushedSurface_iff hs, mem_iff_of_chart hφF hv, mem_iff_of_chart hφC hv]
      rfl
    rcases hr.2.eq_or_lt with hr1 | hr1
    · subst hr1
      have hs := pushChart_spec (φ := φ) (T := edgeMap) (I := Ioi (3 / 4)) (hI := isOpen_Ioi)
        fun s (hs : 3 / 4 < s) => by linarith
      have hI : (1 : ℝ) ∈ Ioi (3 / 4) := by norm_num
      have h0 : ∀ {z : EuclideanSpace ℝ (Fin 4)} {w : ℝ × ℝ × ℝ × ℝ}, coords4 z = w →
          z 0 = w.1 := by rintro z _ rfl; rfl
      refine Or.inr (hasBoundaryChartAt_closedBall
        (G := pushChart φ edgeMap (Ioi (3 / 4)) isOpen_Ioi) (hpr ▸ (hs.1 p 1 hp hI).1) ?_
        (fun y hy => ?_) fun y hy hy1 => ?_)
      · rw [← hpr, h0 (hs.1 p 1 hp hI).2]
        exact sub_self _
      · obtain ⟨v, s, hv, hsI : 3 / 4 < s, rfl⟩ := hs.2 y hy
        rw [h0 (hs.1 v s hv hsI).2, norm_radialChart v (by linarith)]
        exact sub_nonneg.symm
      · obtain ⟨v, s, hv, hsI : 3 / 4 < s, rfl⟩ := hs.2 y hy
        rw [norm_radialChart v (by linarith)] at hy1
        rw [hplane (hs.1 v s hv hsI).2, hiff v hv s (by linarith)]
        exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 (by linarith),
          fun h => Or.inl ⟨h, by linarith, hy1⟩⟩
    rcases hr.1.eq_or_lt with hr2 | hr2
    · refine Or.inl (hflat φ cornerMap (1 / 4) (3 / 4) (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩ hp fun v hv s hs => ?_)
      rw [hiff v hv s (by linarith [hs.1])]
      show _ ↔ φ v 0 = 0 ∧ min (φ v 1) (s - 1 / 2) = 0
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, rfl⟩)
        · exact ⟨h1, by rw [h2, min_eq_left (by linarith [h3.1])]⟩
        · exact ⟨h1, by rw [sub_self, min_eq_right h2]⟩
      · rintro ⟨h1, h2⟩
        rcases le_total (φ v 1) (s - 1 / 2) with h | h
        · rw [min_eq_left h] at h2
          exact Or.inl ⟨⟨h1, h2⟩, by linarith, by linarith [hs.2]⟩
        · rw [min_eq_right h] at h2
          exact Or.inr ⟨⟨h1, by linarith⟩, by linarith⟩
    · refine Or.inl (hflat φ collarMap (1 / 2) 1 (by norm_num) le_rfl ⟨hr2, hr1⟩ hp
        fun v hv s hs => ?_)
      rw [hiff v hv s (by linarith [hs.1])]
      exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 hs.1.ne',
        fun h => Or.inl ⟨h, hs.1.le, hs.2.le⟩⟩
  · obtain ⟨hpF, rfl⟩ : p ∈ F ∧ r = 1 / 2 := hmem.resolve_left fun h => hpC h.1
    obtain ⟨φ, -, hp, hφF⟩ := hint p ⟨hpF, hpC⟩
    refine Or.inl (hflat (φ.restrOpen Cᶜ hC.isClosed.isOpen_compl) sheetMap (1 / 4) (3 / 4)
      (by norm_num) (by norm_num) (by norm_num) ⟨hp, hpC⟩ fun v hv s hs => ?_)
    rw [radialChart_mem_pushedSurface_iff (by linarith [hs.1]), mem_iff_of_chart hφF hv.1]
    show _ ↔ φ v 0 = 0 ∧ s - 1 / 2 = 0
    exact ⟨fun h => h.elim (fun h => absurd h.1 hv.2) fun h => ⟨h.1, sub_eq_zero.2 h.2⟩,
      fun h => Or.inr ⟨h.1, sub_eq_zero.1 h.2⟩⟩

/-- The pushed surface meets the sphere in the image of the boundary curve. -/
theorem pushedSurface_inter_sphere :
    pushedSurface F C ∩ sphere 0 1 = (fun v => (stereoInv v : EuclideanSpace ℝ (Fin 4))) '' C := by
  ext y
  constructor
  · rintro ⟨⟨⟨v, r⟩, h, rfl⟩, hy⟩
    have hr : 0 < r := by
      rcases h with h | h
      · linarith [(show r ∈ Icc (1 / 2 : ℝ) 1 from h.2).1]
      · rw [show r = 1 / 2 from h.2]; norm_num
    obtain rfl : r = 1 := by rwa [mem_sphere_zero_iff_norm, norm_radialChart v hr.le] at hy
    refine ⟨v, ?_, (one_smul ℝ _).symm⟩
    rcases h with h | h
    · exact h.1
    · exact absurd (show (1 : ℝ) = 1 / 2 from h.2) (by norm_num)
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨(v, 1), Or.inl ⟨hv, by norm_num⟩, one_smul ℝ _⟩,
      mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere _)⟩

end TopologicalFour.InfiniteCyclic
