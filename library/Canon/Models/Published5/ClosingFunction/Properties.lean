/-
Properties of the functions that close up a handlebody.
-/
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Riemannian.MaximumPrinciple
import Canon.Models.Published5.OpenHandlebody.Properties
import Canon.Published5.ClosingFunction

/-!
# Properties of closing functions

* `Published5.StandardDiagram.IsClosingFunction.encard_setOf_lt`: below the level there is one
  critical point for the ball and one for each component.
* `Published5.StandardDiagram.IsClosingFunction.level_unique`: the function and the maps determine
  the level.
* `Published5.StandardDiagram.IsClosingFunction.connectedSpace`: the closed manifold is connected.
* `Published5.StandardDiagram.IsClosingFunction.tendsto_handle`: on a 2-handle the function tends to
  the level along the radii of the second factor.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W]

omit [FiniteDimensional ℝ E] in
/-- A local minimum of a smooth function is a critical point of index zero. -/
theorem isCriticalPoint_of_isLocalMin [BoundarylessManifold I W] {f : W → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : W} (hx : IsLocalMin f x) :
    Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 0 := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 BoundarylessManifold.isInteriorPoint
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  have hF : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 ((hf x).of_le (m := 2) (by norm_cast))).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have hmin : IsLocalMin (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    IsLocalMin.comp_continuous (by rwa [hinv]) (continuousAt_extChartAt_symm x)
  refine ⟨Manifold.isCriticalPoint_iff_fderivWithin.2 ⟨hf.continuous.continuousAt,
    (hF.differentiableAt (by norm_num)).differentiableWithinAt, ?_⟩,
    Manifold.morseIndex_eq_zero_of_nonneg fun u => ?_⟩
  · rw [fderivWithin_of_mem_nhds hp, hmin.fderiv_eq_zero]
  · have h1 : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) =ᶠ[𝓝 (extChartAt I x x)]
        fderiv ℝ (f ∘ (extChartAt I x).symm) := by
      filter_upwards [eventually_mem_nhds_iff.2 hp] with y hy
      exact fderivWithin_of_mem_nhds hy
    rw [Manifold.chartHessianB, fderivWithin_of_mem_nhds hp, h1.fderiv_eq]
    exact hmin.fderiv_fderiv_nonneg hF u

/-- The centre of a 2-handle. -/
def centrePoint : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- The centre of a 2-handle is a point of the interior of the handlebody. -/
theorem handle_centrePoint_mem (X : StandardDiagram) (j : Fin X.numHandles) :
    Kirby.Trace.handle X.attachingMap j centrePoint ∈ X.openHandlebody :=
  (X.handle_mem_openHandlebody_iff j _).2 (by simp [centrePoint])

/-- Different 2-handles have different centres. -/
theorem IsOpenHandlebodyEmbedding.injective_centre {W : Type*} [TopologicalSpace W]
    {X : StandardDiagram} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin X.numHandles → ℂ × ℂ → W}
    (h : X.IsOpenHandlebodyEmbedding g η) : Function.Injective fun j => η j (0, 0) := by
  obtain ⟨φ, hφ, -, hη⟩ := h
  intro i j hij
  have h1 := hφ.injective ((hη ⟨_, X.handle_centrePoint_mem i⟩ i _ rfl).symm.trans
    (Eq.trans hij (hη ⟨_, X.handle_centrePoint_mem j⟩ j _ rfl)))
  exact (Kirby.Trace.handle_injective _ X.attachingMap_injective (congrArg Subtype.val h1)).1

/-- There are as many components as dots and 2-handles. -/
theorem encard_dotted_add (X : StandardDiagram) :
    X.dotted.encard + X.numHandles = X.numComponents := by
  have h1 : (X.numHandles : ℕ∞) = X.dottedᶜ.encard := by
    rw [← X.range_component, ← image_univ, X.component.injective.encard_image, encard_univ]
    simp
  rw [h1, encard_add_encard_compl, encard_univ]
  simp

namespace IsClosingFunction

variable [IsManifold I ∞ W] [T2Space W] [CompactSpace W] [BoundarylessManifold I W]
  {X : StandardDiagram} {o : Manifold.Orientation I W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W} {f : W → ℝ} {b : ℝ}

/-- The critical points below the level are those of index at most two. -/
theorem lt_iff (h : X.IsClosingFunction o g η f b) {x : W} (hx : Manifold.IsCriticalPoint I f x) :
    f x < b ↔ Manifold.morseIndexB I f x ≤ 2 := by
  refine ⟨fun hb => ?_, fun hi => h.setOf_lt.superset ?_⟩
  · by_contra hi
    exact hb.not_gt (h.lt_of_three_le x hx (by omega))
  · rcases hi.lt_or_eq with h1 | h1
    · obtain ⟨p, -, hp, rfl⟩ := h.mem_ball x hx (by omega)
      exact Or.inl ⟨p, hp, rfl⟩
    · obtain ⟨j, rfl⟩ := h.setOf_two.subset ⟨hx, h1⟩
      exact Or.inr ⟨j, _, X.handle_centrePoint_mem j, rfl⟩

/-- The level is regular. -/
theorem apply_ne (h : X.IsClosingFunction o g η f b) {x : W}
    (hx : Manifold.IsCriticalPoint I f x) : f x ≠ b := by
  rcases le_or_gt (Manifold.morseIndexB I f x) 2 with h1 | h1
  · exact ((h.lt_iff hx).2 h1).ne
  · exact (h.lt_of_three_le x hx h1).ne'

/-- Below the level there is one critical point for the ball and one for each component. -/
theorem encard_setOf_lt (h : X.IsClosingFunction o g η f b) :
    {x | Manifold.IsCriticalPoint I f x ∧ f x < b}.encard = X.numComponents + 1 := by
  have h1 : {x | Manifold.IsCriticalPoint I f x ∧ f x < b} =
      {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 0} ∪
        ({x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 1} ∪
          {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = 2}) := by
    ext x
    refine ⟨fun ⟨hx, hb⟩ => ?_, ?_⟩
    · have := (h.lt_iff hx).1 hb
      interval_cases hi : Manifold.morseIndexB I f x
      exacts [Or.inl ⟨hx, hi⟩, Or.inr (Or.inl ⟨hx, hi⟩), Or.inr (Or.inr ⟨hx, hi⟩)]
    · rintro (⟨hx, hi⟩ | ⟨hx, hi⟩ | ⟨hx, hi⟩) <;> exact ⟨hx, (h.lt_iff hx).2 (by omega)⟩
  have hd : ∀ {i j : ℕ}, i ≠ j →
      Disjoint {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = i}
        {x | Manifold.IsCriticalPoint I f x ∧ Manifold.morseIndexB I f x = j} := fun hij =>
    disjoint_left.2 fun x hx hx' => hij (hx.2.symm.trans hx'.2)
  rw [h1, encard_union_eq (disjoint_union_right.2 ⟨hd (by norm_num), hd (by norm_num)⟩),
    encard_union_eq (hd (by norm_num)), h.encard_zero, h.encard_one, h.setOf_two, ← image_univ,
    h.isHandlebodyEmbedding.isOpenHandlebodyEmbedding.injective_centre.encard_image, encard_univ,
    ← X.encard_dotted_add, add_comm]
  simp

/-- The function and the maps determine the level. -/
theorem level_unique (h : X.IsClosingFunction o g η f b) {b' : ℝ}
    (h' : X.IsClosingFunction o g η f b') : b = b' := by
  wlog hb : b ≤ b' generalizing b b'
  · exact (this h' h (le_of_not_ge hb)).symm
  refine hb.eq_or_lt.resolve_right fun hlt => ?_
  have h1 : X.handlebodyImage g η = {x | f x ≤ b} := by
    rw [← h.setOf_lt]
    refine Subset.antisymm (fun x (hx : f x < b) => hx.le) fun x hx => ?_
    exact (h.setOf_lt.trans h'.setOf_lt.symm).superset (lt_of_le_of_lt hx hlt)
  obtain ⟨e⟩ := h.isHandlebodyEmbedding.isOpenHandlebodyEmbedding.nonempty_homeomorph
  have h2 : CompactSpace (X.handlebodyImage g η) := isCompact_iff_compactSpace.1
    (h1 ▸ (isClosed_le h.contMDiff.continuous continuous_const).isCompact)
  exact X.not_isCompact_openHandlebody (isCompact_iff_compactSpace.2 e.symm.compactSpace)

/-- On a 2-handle the function tends to the level along the radii of the second factor. -/
theorem tendsto_handle (h : X.IsClosingFunction o g η f b) (j : Fin X.numHandles) {u v : ℂ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    Filter.Tendsto (fun t : ℝ => f (η j (u, t * v))) (𝓝[<] 1) (𝓝 b) := by
  obtain ⟨φ, hφ, hg, hη⟩ := h.isHandlebodyEmbedding.isOpenHandlebodyEmbedding
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * v‖ = t := fun t ht => by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
  let γ : Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 := fun t =>
    (⟨u, mem_closedBall_zero_iff.2 hu⟩,
      ⟨((t : ℝ) : ℂ) * v, mem_closedBall_zero_iff.2 ((hn t t.2).trans_le t.2.2)⟩)
  have hγ : Continuous γ := by fun_prop
  have hmem : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < 1 →
      Kirby.Trace.handle X.attachingMap j (γ t) ∈ X.openHandlebody := fun t ht =>
    (X.handle_mem_openHandlebody_iff _ _).2 ((hn t t.2).trans_lt ht)
  have hlt : ∀ t ∈ Ico (0 : ℝ) 1, f (η j (u, t * v)) < b := fun t ht =>
    h.setOf_lt.superset (Or.inr ⟨j, γ ⟨t, ht.1, ht.2.le⟩, hmem _ ht.2, rfl⟩)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hc
    have hle : ∀ t ∈ Ico (0 : ℝ) 1, f (η j (u, t * v)) ≤ a := fun t ht => by
      by_contra hta
      refine hc (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun s hs => ?_)
      exact (not_le.1 hta).trans
        (h.strictMonoOn j u v hu hv ht ⟨ht.1.trans hs.1.le, hs.2⟩ hs.1)
    have hK : IsCompact (Subtype.val '' (φ ⁻¹' {x | f x ≤ a})) := by
      refine (hφ.isInducing.isCompact_preimage_iff fun x hx => ?_).2
        (isClosed_le h.contMDiff.continuous continuous_const).isCompact |>.image
          continuous_subtype_val
      rw [← X.handlebodyImage_eq_range hg hη, ← h.setOf_lt]
      exact lt_of_le_of_lt hx ha
    have := Kirby.Trace.t2Space X.attachingMap X.continuous_attachingMap
    have h1 := mem_of_forall_lt hK.isClosed one_pos
      ((Kirby.Trace.continuous_handle X.attachingMap j).comp hγ) fun t ht =>
        ⟨⟨_, hmem t ht⟩, (congrArg f (hη ⟨_, hmem t ht⟩ j (γ t) rfl)).symm.trans_le
          (hle t ⟨t.2.1, ht⟩), rfl⟩
    obtain ⟨x, -, hx⟩ := h1
    have h2 := (X.handle_mem_openHandlebody_iff j _).1 (hx ▸ x.2)
    exact absurd ((hn 1 ⟨zero_le_one, le_rfl⟩).symm.trans_lt h2) (lt_irrefl _)
  · exact Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ht =>
      (hlt t ⟨ht.1.le, ht.2⟩).trans ha

/-- The closed manifold is connected. -/
theorem connectedSpace (h : X.IsClosingFunction o g η f b) : ConnectedSpace W := by
  obtain ⟨m, hm⟩ := encard_eq_one.1 h.encard_zero
  have key : ∀ U : Set W, IsClopen U → U.Nonempty → m ∈ U := fun U hU hne => by
    obtain ⟨x, hx, hmin⟩ := hU.1.isCompact.exists_isMinOn hne h.contMDiff.continuous.continuousOn
    have h1 := isCriticalPoint_of_isLocalMin h.contMDiff
      (Filter.eventually_of_mem (hU.2.mem_nhds hx) hmin)
    rwa [hm.subset h1] at hx
  have : PreconnectedSpace W := preconnectedSpace_iff_clopen.2 fun U hU => by
    rcases U.eq_empty_or_nonempty with h1 | h1
    · exact Or.inl h1
    refine Or.inr (by_contra fun h2 => ?_)
    exact key Uᶜ hU.compl (nonempty_compl.2 h2) (key U hU h1)
  exact ⟨⟨m⟩⟩

end IsClosingFunction

end Published5.StandardDiagram

end
