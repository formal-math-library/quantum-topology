/-
A map of the unit ball that is flat along the sphere.
-/
import Canon.Models.Published5.OpenHandlebody.Properties

/-!
# Maps that are not smooth along the attaching regions

The map `p ↦ ((3 - ‖p‖²) / 2) • p` of the closed unit ball is a homeomorphism that fixes the sphere
and is a diffeomorphism inside, but its differential at a point of the sphere is not injective.

* `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.flatten_handle`,
  `Published5.StandardDiagram.IsOpenHandlebodyEmbedding.flatten_ball`: it may be put before the
  maps that exhibit a handlebody topologically.
* `Published5.StandardDiagram.IsHandlebodyEmbedding.not_flatten_handle`,
  `Published5.StandardDiagram.IsHandlebodyEmbedding.not_flatten_ball`: not so if they exhibit it
  smoothly.
-/

open Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5

section Flatten

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The map `p ↦ ((3 - ‖p‖²) / 2) • p`. -/
def flatten (p : F) : F :=
  ((3 - ‖p‖ ^ 2) / 2) • p

/-- The map fixes the unit sphere. -/
theorem flatten_of_norm_eq_one {p : F} (hp : ‖p‖ = 1) : flatten p = p := by
  rw [flatten, hp]
  norm_num

/-- The norm of the image of a point of the unit ball. -/
theorem norm_flatten {p : F} (hp : ‖p‖ ≤ 1) : ‖flatten p‖ = (3 - ‖p‖ ^ 2) / 2 * ‖p‖ := by
  rw [flatten, norm_smul, Real.norm_of_nonneg (by nlinarith [norm_nonneg p])]

/-- The map sends the unit ball into itself. -/
theorem norm_flatten_le {p : F} (hp : ‖p‖ ≤ 1) : ‖flatten p‖ ≤ 1 := by
  rw [norm_flatten hp]
  nlinarith [norm_nonneg p, mul_nonneg (sq_nonneg (‖p‖ - 1))
    (by linarith [norm_nonneg p] : 0 ≤ ‖p‖ + 2)]

/-- The map is a homeomorphism of the closed unit ball. -/
theorem exists_homeomorph_flatten [FiniteDimensional ℝ F] :
    ∃ e : closedBall (0 : F) 1 ≃ₜ closedBall (0 : F) 1, ∀ p, (e p : F) = flatten (p : F) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have : CompactSpace (closedBall (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let f : closedBall (0 : F) 1 → closedBall (0 : F) 1 := fun p =>
    ⟨flatten (p : F), mem_closedBall_zero_iff.2 (norm_flatten_le (mem_closedBall_zero_iff.1 p.2))⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    unfold flatten
    fun_prop
  have hinj : Function.Injective f := by
    intro p q h
    have hp := mem_closedBall_zero_iff.1 p.2
    have hq := mem_closedBall_zero_iff.1 q.2
    have h1 : flatten (p : F) = flatten (q : F) := congrArg Subtype.val h
    have h2 := congrArg norm h1
    rw [norm_flatten hp, norm_flatten hq] at h2
    have h3 : ‖(p : F)‖ = ‖(q : F)‖ := by
      by_contra hne
      have h4 : (‖(p : F)‖ - ‖(q : F)‖) *
          (3 - (‖(p : F)‖ ^ 2 + ‖(p : F)‖ * ‖(q : F)‖ + ‖(q : F)‖ ^ 2)) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne)
      rcases lt_or_gt_of_ne hne with h6 | h6
      · nlinarith [norm_nonneg (p : F), norm_nonneg (q : F)]
      · nlinarith [norm_nonneg (p : F), norm_nonneg (q : F)]
    rw [flatten, flatten, h3] at h1
    exact Subtype.ext (smul_right_injective F
      (show (3 - ‖(q : F)‖ ^ 2) / 2 ≠ 0 by nlinarith [norm_nonneg (q : F)]) h1)
  have hsurj : Function.Surjective f := by
    intro y
    have hy := mem_closedBall_zero_iff.1 y.2
    obtain ⟨r, hr, hry⟩ := intermediate_value_Icc (f := fun r : ℝ => (3 - r ^ 2) / 2 * r)
      zero_le_one (by fun_prop) (show ‖(y : F)‖ ∈ Icc _ _ by constructor <;> norm_num [hy])
    have hpos : 0 < (3 - r ^ 2) / 2 := by nlinarith [hr.1, hr.2]
    have hn : ‖((3 - r ^ 2) / 2)⁻¹ • (y : F)‖ = r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← hry, inv_mul_cancel_left₀ hpos.ne']
    refine ⟨⟨((3 - r ^ 2) / 2)⁻¹ • (y : F), mem_closedBall_zero_iff.2 (hn.trans_le hr.2)⟩,
      Subtype.ext ?_⟩
    show flatten (((3 - r ^ 2) / 2)⁻¹ • (y : F)) = y
    rw [flatten, hn, smul_inv_smul₀ hpos.ne']
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf,
    fun _ => rfl⟩

/-- The differential of the map at a point of the sphere has the radial direction in its kernel. -/
theorem exists_hasFDerivAt_flatten {p : F} (hp : ‖p‖ = 1) :
    ∃ A : F →L[ℝ] F, HasFDerivAt flatten A p ∧ A p = 0 := by
  have h1 := (((hasFDerivAt_const (3 : ℝ) p).sub
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul (1 / 2 : ℝ)).smul (hasFDerivAt_id p)
  refine ⟨_, h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), ?_⟩
  · show flatten q = (1 / 2 * (3 - ‖q‖ ^ 2)) • q
    rw [flatten]
    ring_nf
  · simp [hp]
    module

end Flatten

namespace StandardDiagram

/-- The closed unit ball of `ℝ⁴`. -/
abbrev Ball : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1

/-- The closed unit disc of `ℂ`. -/
abbrev Disc : Set ℂ := closedBall 0 1

variable {X : StandardDiagram}

/-- Homeomorphisms of the ball and of the first factor of the 2-handles that fix the boundary glue
to a homeomorphism of the trace. -/
theorem exists_homeomorph_trace
    (e : Ball ≃ₜ Ball)
    (he : ∀ p : Ball, ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 → e p = p)
    (d : Disc ≃ₜ Disc) (hd : ∀ a : Disc, ‖(a : ℂ)‖ = 1 → d a = a) :
    ∃ T : Kirby.Trace X.attachingMap ≃ₜ Kirby.Trace X.attachingMap,
      (∀ p, T (Kirby.Trace.ball _ p) = Kirby.Trace.ball _ (e p)) ∧
        ∀ j q, T (Kirby.Trace.handle _ j q) = Kirby.Trace.handle _ j (d q.1, q.2) := by
  have key : ∀ (e : Ball ≃ₜ Ball) (_ : ∀ p : Ball, ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 → e p = p)
      (d : Disc ≃ₜ Disc) (_ : ∀ a : Disc, ‖(a : ℂ)‖ = 1 → d a = a),
      ∃ T : Kirby.Trace X.attachingMap → Kirby.Trace X.attachingMap, Continuous T ∧
        (∀ p, T (Kirby.Trace.ball _ p) = Kirby.Trace.ball _ (e p)) ∧
          ∀ j q, T (Kirby.Trace.handle _ j q) = Kirby.Trace.handle _ j (d q.1, q.2) := by
    intro e he d hd
    refine ⟨Quot.map (Sum.map e fun q => (q.1, d q.2.1, q.2.2)) ?_, ?_, fun _ => rfl,
      fun _ _ => rfl⟩
    · rintro _ _ ⟨j, a, b, rfl, rfl⟩
      exact ⟨j, a, b,
        congrArg Sum.inl (he _ (mem_sphere_zero_iff_norm.1 (X.attachingMap j (a, b)).2)),
        congrArg Sum.inr (Prod.ext rfl (Prod.ext (hd _ a.norm_coe) rfl))⟩
    · refine (Kirby.Trace.isQuotientMap_mk X.attachingMap).continuous_iff.2
        ((Kirby.Trace.isQuotientMap_mk X.attachingMap).continuous.comp (e.continuous.sumMap ?_))
      fun_prop
  obtain ⟨T, hT, hTb, hTh⟩ := key e he d hd
  obtain ⟨S, hS, hSb, hSh⟩ := key e.symm (fun p hp => (e.symm_apply_eq).2 (he p hp).symm) d.symm
    fun a ha => (d.symm_apply_eq).2 (hd a ha).symm
  refine ⟨⟨⟨T, S, fun x => ?_, fun x => ?_⟩, hT, hS⟩, hTb, hTh⟩
  · rcases Kirby.Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
    · rw [hTb, hSb, e.symm_apply_apply]
    · rw [hTh, hSh, d.symm_apply_apply]
  · rcases Kirby.Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
    · rw [hSb, hTb, e.apply_symm_apply]
    · rw [hSh, hTh, d.apply_symm_apply]

variable {W : Type*} [TopologicalSpace W] {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin X.numHandles → ℂ × ℂ → W}

/-- A homeomorphism of the trace that preserves the handlebody may be put before the maps that
exhibit it. -/
theorem IsOpenHandlebodyEmbedding.comp_homeomorph (h : X.IsOpenHandlebodyEmbedding g η)
    (T : Kirby.Trace X.attachingMap ≃ₜ Kirby.Trace X.attachingMap)
    (hT : ∀ x, x ∈ X.openHandlebody ↔ T x ∈ X.openHandlebody) {g' : EuclideanSpace ℝ (Fin 4) → W}
    {η' : Fin X.numHandles → ℂ × ℂ → W}
    {e : Ball → Ball}
    (he : ∀ p, T (Kirby.Trace.ball _ p) = Kirby.Trace.ball _ (e p))
    (hg' : ∀ p : Ball, g' p = g (e p))
    {d : Disc → Disc}
    (hd : ∀ j q, T (Kirby.Trace.handle _ j q) = Kirby.Trace.handle _ j (d q.1, q.2))
    (hη' : ∀ j (q : Disc × Disc), η' j (q.1, q.2) = η j (d q.1, q.2)) :
    X.IsOpenHandlebodyEmbedding g' η' := by
  obtain ⟨φ, hφ, hg, hη⟩ := h
  refine ⟨φ ∘ T.subtype hT, hφ.comp (T.subtype hT).isOpenEmbedding, fun x p hp => ?_,
    fun x j q hq => ?_⟩
  · rw [hg']
    refine hg (T.subtype hT x) (e p) ?_
    rw [← he, hp]
    rfl
  · rw [hη']
    refine hη (T.subtype hT x) j (d q.1, q.2) ?_
    rw [← hd, hq]
    rfl

/-- The first factor of the 2-handles may be flattened along its boundary. -/
theorem IsOpenHandlebodyEmbedding.flatten_handle (h : X.IsOpenHandlebodyEmbedding g η) :
    X.IsOpenHandlebodyEmbedding g fun j q => η j (flatten q.1, q.2) := by
  obtain ⟨d, hd⟩ := exists_homeomorph_flatten (F := ℂ)
  obtain ⟨T, hTb, hTh⟩ := exists_homeomorph_trace (X := X) (Homeomorph.refl _) (fun _ _ => rfl) d
    fun a ha => Subtype.ext ((hd a).trans (flatten_of_norm_eq_one ha))
  refine h.comp_homeomorph T (fun x => ?_) hTb (fun _ => rfl) hTh
    fun j q => by rw [hd]
  rcases Kirby.Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
  · rw [hTb]
    rfl
  · rw [hTh, X.handle_mem_openHandlebody_iff, X.handle_mem_openHandlebody_iff]

/-- Without dots the ball may be flattened along the sphere. -/
theorem IsOpenHandlebodyEmbedding.flatten_ball (h : X.IsOpenHandlebodyEmbedding g η)
    (hX : X.dotted = ∅) : X.IsOpenHandlebodyEmbedding (fun p => g (flatten p)) η := by
  obtain ⟨e, he⟩ := exists_homeomorph_flatten (F := EuclideanSpace ℝ (Fin 4))
  have he1 : ∀ p : Ball, ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 → e p = p := fun p hp =>
    Subtype.ext ((he p).trans (flatten_of_norm_eq_one hp))
  obtain ⟨T, hTb, hTh⟩ := exists_homeomorph_trace (X := X) e he1 (Homeomorph.refl _) fun _ _ => rfl
  have hX' : range X.centre = ∅ := by
    have : IsEmpty X.dotted := by rw [hX]; infer_instance
    exact range_eq_empty _
  refine h.comp_homeomorph T (fun x => ?_) hTb (fun p => by rw [he]) hTh fun j q => rfl
  rcases Kirby.Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
  · rw [hTb, X.ball_mem_openHandlebody_iff, X.ball_mem_openHandlebody_iff, hX']
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
    · have : ‖(e p : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
        rw [he, norm_flatten hp.le]
        nlinarith [norm_nonneg (p : EuclideanSpace ℝ (Fin 4)),
          mul_pos (sq_pos_of_neg (sub_neg.2 hp))
            (by linarith [norm_nonneg (p : EuclideanSpace ℝ (Fin 4))] :
              0 < ‖(p : EuclideanSpace ℝ (Fin 4))‖ + 2)]
      simp [hp, this]
    · rw [he1 p hp]
  · rw [hTh]
    rfl

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map with a differential that is not injective makes a local diffeomorphism singular. -/
theorem not_isLocalDiffeomorphWithinAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → M} {u : V → V} {s : Set V} {p v : V} (hs : UniqueDiffWithinAt ℝ s p)
    (hus : MapsTo u s s) (hf : Kirby.IsLocalDiffeomorphWithinAt I f s (u p)) {A : V →L[ℝ] V}
    (hu : HasFDerivAt u A p) (hv : v ≠ 0) (hA : A v = 0) :
    ¬ Kirby.IsLocalDiffeomorphWithinAt I (f ∘ u) s p := by
  rintro ⟨-, B, hB, hB'⟩
  obtain ⟨-, C, hC, -⟩ := hf
  have h1 := HasMFDerivWithinAt.comp p hC hu.hasFDerivWithinAt.hasMFDerivWithinAt hus
  have h2 := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs).eq hB h1
  have h3 : B v = C (A v) := congrArg (fun L => L v) h2
  rw [hA] at h3
  exact hv (hB'.injective (h3.trans ((map_zero C).trans (map_zero B).symm)))

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {g : EuclideanSpace ℝ (Fin 4) → M}
  {η : Fin X.numHandles → ℂ × ℂ → M}

/-- Flattened along the boundary of their first factors, the 2-handles are not smooth. -/
theorem IsHandlebodyEmbedding.not_flatten_handle (h : X.IsHandlebodyEmbedding o g η)
    (j : Fin X.numHandles) :
    ¬ X.IsHandlebodyEmbedding o g fun j q => η j (flatten q.1, q.2) := by
  intro h'
  let a : Disc := ⟨1, by simp⟩
  let b : Disc := ⟨0, by simp⟩
  have hq : Kirby.Trace.handle X.attachingMap j (a, b) ∈ X.openHandlebody :=
    (X.handle_mem_openHandlebody_iff j _).2 (by simp [b])
  have ha : ‖(1 : ℂ)‖ = 1 := norm_one
  obtain ⟨A, hA, hA0⟩ := exists_hasFDerivAt_flatten ha
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => flatten q.1) (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
      (1, 0) := HasFDerivAt.comp (g := flatten) ((1 : ℂ), (0 : ℂ)) hA hasFDerivAt_fst
  have hu := h1.prodMk hasFDerivAt_snd
  refine not_isLocalDiffeomorphWithinAt_comp (f := η j) (v := (1, 0)) ?_ ?_ ?_ hu (by simp)
    (by simp [hA0]) (h'.handle j (a, b) hq)
  · have hD : UniqueDiffOn ℝ Disc := uniqueDiffOn_convex (convex_closedBall _ _)
      (by simp [interior_closedBall])
    exact (hD.prod hD) (1, 0) ⟨a.2, b.2⟩
  · exact fun q hq => ⟨mem_closedBall_zero_iff.2 (norm_flatten_le (mem_closedBall_zero_iff.1 hq.1)),
      hq.2⟩
  · have := h.handle j (a, b) hq
    rwa [show (flatten ((1 : ℂ), (0 : ℂ)).1, ((1 : ℂ), (0 : ℂ)).2) = ((1 : ℂ), (0 : ℂ)) from
      Prod.ext (flatten_of_norm_eq_one ha) rfl]

/-- Flattened along the sphere, the ball is not smooth. -/
theorem IsHandlebodyEmbedding.not_flatten_ball (h : X.IsHandlebodyEmbedding o g η)
    (j : Fin X.numHandles) :
    ¬ X.IsHandlebodyEmbedding o (fun p => g (flatten p)) η := by
  intro h'
  let b : Disc := ⟨0, by simp⟩
  let p : EuclideanSpace ℝ (Fin 4) := X.attachingMap j (1, b)
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (X.attachingMap j (1, b)).2
  have hq : Kirby.Trace.ball X.attachingMap ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ ∈
      X.openHandlebody := by
    rw [Kirby.Trace.ball_tube, X.handle_mem_openHandlebody_iff]
    simp [b]
  obtain ⟨A, hA, hA0⟩ := exists_hasFDerivAt_flatten hp
  refine not_isLocalDiffeomorphWithinAt_comp (f := g) (v := p) ?_ ?_ ?_ hA
    (norm_ne_zero_iff.1 (by simp [hp])) hA0 (h'.ball ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ hq)
  · exact uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p
      (mem_closedBall_zero_iff.2 hp.le)
  · exact fun q hq => mem_closedBall_zero_iff.2 (norm_flatten_le (mem_closedBall_zero_iff.1 hq))
  · rw [flatten_of_norm_eq_one hp]
    exact h.ball ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ hq

end Manifold

end StandardDiagram

end Published5

end
