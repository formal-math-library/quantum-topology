import Canon.Other.Proofs.Lemmas.Knot.Closure.ArcIntersection
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BranchExtension

/-!
# The two crossings of a bigon on a surface

The signs of the crossings of two arcs in a window of a surface add up to a number that depends only
on the ends of the arcs.  Hence two arcs that a second move makes cross twice run across each other
in opposite directions at the two crossings, and the same arc is above at both exactly when one of
the two crossings has a marked corner between the forward velocities.

## Main result

* `Published3.Links.MarkedDiagram.isMarked_iff_not_iff_isAboveIn_iff`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] {k : ℕ} {φ : ℝ × ℝ → F}

/-- The number, depending on the ends of two arcs of a diagram only, that is the sum of the signs of
their crossings in a window. -/
def endSum (D : Canon.MarkedDiagram J F) (φ : ℝ × ℝ → F) (α β : Canon.DiagramArc D.numComponents) :
    ℝ :=
  Canon.arcSide 0 (invFun φ (D.curve β.component β.start)) (invFun φ (D.curve β.component β.finish))
      (invFun φ (D.curve α.component α.start)) -
    Canon.arcSide 0 (invFun φ (D.curve β.component β.start))
      (invFun φ (D.curve β.component β.finish)) (invFun φ (D.curve α.component α.finish))

/-- The parameters of an arc of a diagram in a window name points of the disc. -/
lemma mem_image_roundDisc {D : Canon.MarkedDiagram J F}
    {α : Fin k → Canon.DiagramArc D.numComponents} (h : D.MeetsWindowIn φ α) {m : Fin k} {t : ℝ}
    (ht : t ∈ Icc (α m).start (α m).finish) :
    D.curve (α m).component t ∈ φ '' Canon.roundDisc 0 1 :=
  (h.2.1 ((α m).component, t)).2 ⟨m, rfl, 0, by simpa using ht⟩

/-- Different arcs of a diagram in a window have no common parameters. -/
lemma not_sameParam_of_ne {D : Canon.MarkedDiagram J F}
    {α : Fin k → Canon.DiagramArc D.numComponents} (h : D.MeetsWindowIn φ α) {a b : Fin k}
    (hab : a ≠ b) {s t : ℝ} (hs : s ∈ Icc (α a).start (α a).finish)
    (ht : t ∈ Icc (α b).start (α b).finish) :
    ¬ Canon.SameParam ((α a).component, s) ((α b).component, t) := by
  rintro ⟨hc, l, hl⟩
  have hl' : t = s + l := hl
  exact hab (h.2.2.1 a b ((α a).component, s) ⟨rfl, 0, by simpa using hs⟩ ⟨hc, l, hl' ▸ ht⟩)

/-- The arcs of a diagram in a window cross transversally in the coordinates of the window. -/
lemma planeCross_windowVelocity_ne_zero {D : Canon.MarkedDiagram J F}
    {α : Fin k → Canon.DiagramArc D.numComponents} (h : D.MeetsWindowIn φ α) {a b : Fin k}
    (hab : a ≠ b) {s : ℝ × ℝ} (hs : s ∈ D.mutualCrossings (α a) (α b)) :
    Canon.Link.planeCross (Canon.windowVelocity φ (D.curve (α a).component) s.1)
      (Canon.windowVelocity φ (D.curve (α b).component) s.2) ≠ 0 := by
  have hE := D.finrank_eq
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hmd : ∀ i t, MDifferentiableAt 𝓘(ℝ) J (D.curve i) t := fun i t =>
    (D.smooth i).mdifferentiable (by simp) t
  have h1 := Ioo_subset_Icc_self hs.1
  exact h.1.planeCross_windowVelocity_ne_zero hE (hmd _ _) (hmd _ _) hs.2.2
    (image_subset_range _ _ (mem_image_roundDisc h h1))
    (D.transverse ((α a).component, s.1) ((α b).component, s.2) hs.2.2
      (not_sameParam_of_ne h hab h1 (Ioo_subset_Icc_self hs.2.1)))

/-- At a crossing of two arcs in a window exactly one of them is above the other. -/
lemma isAboveIn_swap_iff {D : Canon.MarkedDiagram J F}
    {α : Fin k → Canon.DiagramArc D.numComponents} (h : D.MeetsWindowIn φ α) {a b : Fin k}
    (hab : a ≠ b) {s : ℝ × ℝ} (hs : s ∈ D.mutualCrossings (α a) (α b)) :
    D.IsAboveIn φ ((α b).component, s.2) ((α a).component, s.1) ↔
      ¬ D.IsAboveIn φ ((α a).component, s.1) ((α b).component, s.2) := by
  have h1 := planeCross_windowVelocity_ne_zero h hab hs
  have h2 : ∀ v w : ℝ × ℝ, Canon.Link.planeCross w v = -Canon.Link.planeCross v w := fun v w => by
    simp only [Canon.Link.planeCross]
    ring
  have h3 : D.IsMarked ((α b).component, s.2) ((α a).component, s.1) ↔
      D.IsMarked ((α a).component, s.1) ((α b).component, s.2) :=
    ⟨D.marked_symm _ _, D.marked_symm _ _⟩
  rw [Canon.MarkedDiagram.IsAboveIn, Canon.MarkedDiagram.IsAboveIn, h3, h2, neg_pos]
  rcases h1.lt_or_gt with h1 | h1 <;> simp [h1, h1.not_gt]

/-- The signs of the crossings of two arcs in a window add up to a number that depends only on the
ends of the arcs. -/
theorem sum_sign_windowVelocity {D : Canon.MarkedDiagram J F}
    {α : Fin k → Canon.DiagramArc D.numComponents} (h : D.MeetsWindowIn φ α) {a b : Fin k}
    (hab : a ≠ b) {S : Finset (ℝ × ℝ)} (hS : D.mutualCrossings (α a) (α b) = S) :
    ∑ s ∈ S, Real.sign (Canon.Link.planeCross
      (Canon.windowVelocity φ (D.curve (α a).component) s.1)
      (Canon.windowVelocity φ (D.curve (α b).component) s.2)) = endSum D φ (α a) (α b) := by
  have hE := D.finrank_eq
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hrange : ∀ m, ∀ t ∈ Icc (α m).start (α m).finish,
      D.curve (α m).component t ∈ range φ := fun m t ht =>
    image_subset_range _ _ (mem_image_roundDisc h ht)
  have hin : ∀ m, ∀ t ∈ Icc (α m).start (α m).finish,
      invFun φ (D.curve (α m).component t) ∈ Canon.roundDisc 0 1 := fun m t ht => by
    obtain ⟨z, hz, hzt⟩ := mem_image_roundDisc h ht
    rwa [← hzt, h.1.invFun_apply]
  have hout : ∀ m, ∀ t ∈ ({(α m).start, (α m).finish} : Set ℝ),
      invFun φ (D.curve (α m).component t) ∉ Canon.openRoundDisc 0 1 := fun m t ht h' => by
    refine ((h.2.2.2 m).2 t ht).1 ⟨_, h', Canon.IsSurfaceWindow.apply_invFun (hrange m t ?_)⟩
    rcases ht with rfl | rfl
    exacts [⟨le_rfl, (α m).start_lt.le⟩, ⟨(α m).start_lt.le, le_rfl⟩]
  have hsm : ∀ m, ∀ t ∈ Icc (α m).start (α m).finish,
      ContDiffAt ℝ ∞ (fun u => invFun φ (D.curve (α m).component u)) t := fun m t ht =>
    ((h.1.contMDiffAt_invFun hE (hrange m t ht)).comp t (D.smooth _ t)).contDiffAt
  have hmem : ∀ s, s ∈ S ↔ s ∈ D.mutualCrossings (α a) (α b) := fun s => by
    rw [← Finset.mem_coe, ← hS]
  refine Canon.sum_sign_crossings (r := 1) (α a).start_lt.le (α b).start_lt.le
    (fun t ht => (hsm a t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hsm b t ht).continuousAt.continuousWithinAt) (hin a) (hin b) (hout a) (hout b)
    (fun s hs => ?_) fun s hs t ht => ?_
  · have h1 := (hmem s).1 hs
    exact ⟨⟨h1.1, h1.2.1⟩, (hsm a _ (Ioo_subset_Icc_self h1.1)).differentiableAt (by simp),
      (hsm b _ (Ioo_subset_Icc_self h1.2.1)).differentiableAt (by simp),
      planeCross_windowVelocity_ne_zero h hab h1⟩
  · refine ⟨fun h' => (hmem _).2 ?_, fun h' => congrArg (invFun φ) ((hmem _).1 h').2.2⟩
    have h3 : D.curve (α a).component s = D.curve (α b).component t := by
      rw [← Canon.IsSurfaceWindow.apply_invFun (hrange a s hs), h',
        Canon.IsSurfaceWindow.apply_invFun (hrange b t ht)]
    have hne := not_sameParam_of_ne h hab hs ht
    have hs' : s ∉ ({(α a).start, (α a).finish} : Set ℝ) := fun h' =>
      hne (((h.2.2.2 a).2 s h').2 ((α b).component, t) h3)
    have ht' : t ∉ ({(α b).start, (α b).finish} : Set ℝ) := fun h' =>
      hne (((h.2.2.2 b).2 t h').2 ((α a).component, s) h3.symm).symm
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs' ht'
    exact ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hs'.1), lt_of_le_of_ne hs.2 hs'.2⟩,
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht'.1), lt_of_le_of_ne ht.2 ht'.2⟩, h3⟩

/-- **The two crossings of a bigon.**  Let a change inside a window take two arcs without common
crossing into arcs with the crossings `x` and `y`.  Then the marks make the same arc pass above the
other at both crossings exactly when the forward velocities span a marked corner at one of them. -/
theorem isMarked_iff_not_iff_isAboveIn_iff {D D' : Canon.MarkedDiagram J F}
    {σ : Fin D.numComponents ≃ Fin D'.numComponents}
    {α : Fin k → Canon.DiagramArc D.numComponents}
    (h : Canon.MarkedDiagram.IsLocalChange D D' φ σ α) {a b : Fin k} (hab : a ≠ b)
    (h0 : D.mutualCrossings (α a) (α b) = ∅) {x y : ℝ × ℝ} (hxy : x ≠ y)
    (h2 : D'.mutualCrossings ((α a).map σ) ((α b).map σ) = {x, y}) :
    (D'.IsMarked (σ (α a).component, x.1) (σ (α b).component, x.2) ↔
      ¬ D'.IsMarked (σ (α a).component, y.1) (σ (α b).component, y.2)) ↔
    (D'.IsAboveIn φ (σ (α a).component, x.1) (σ (α b).component, x.2) ↔
      D'.IsAboveIn φ (σ (α a).component, y.1) (σ (α b).component, y.2)) := by
  classical
  obtain ⟨hD, hD', hout, -⟩ := h
  have h3 := sum_sign_windowVelocity hD hab (S := ∅) (by simpa using h0)
  have h4 := sum_sign_windowVelocity hD' hab (S := {x, y}) (by simpa using h2)
  -- the arcs have the same ends
  have hend : ∀ m, ∀ t ∈ ({(α m).start, (α m).finish} : Set ℝ),
      D'.curve (σ (α m).component) t = D.curve (α m).component t := fun m t ht => by
    refine hout ((α m).component, t) ?_
    rintro m' ⟨hc, l, hl⟩
    refine ((hD.2.2.2 m).2 t ht).1 ?_
    have h5 := (hD.2.2.2 m').1 (t + l) hl
    have h6 : (α m).component = (α m').component := hc
    have h7 := (D.periodic (α m).component).int_mul l t
    rw [mul_one] at h7
    rwa [← h7, h6]
  have h5 : endSum D' φ ((α a).map σ) ((α b).map σ) = endSum D φ (α a) (α b) := by
    have h6 := fun m => hend m _ (Or.inl rfl)
    have h7 := fun m => hend m _ (Or.inr rfl)
    simp only [endSum, Canon.DiagramArc.map, h6, h7]
  rw [h5, ← h3, Finset.sum_empty, Finset.sum_pair hxy] at h4
  -- the crossings have opposite signs
  let c : ℝ × ℝ → ℝ := fun s => Canon.Link.planeCross
    (Canon.windowVelocity φ (D'.curve (σ (α a).component)) s.1)
    (Canon.windowVelocity φ (D'.curve (σ (α b).component)) s.2)
  have hx : c x ≠ 0 := planeCross_windowVelocity_ne_zero hD' hab (h2.ge (.inl rfl))
  have hy : c y ≠ 0 := planeCross_windowVelocity_ne_zero hD' hab (h2.ge (.inr rfl))
  replace h4 : (c x).sign + (c y).sign = 0 := h4
  have hxy : 0 < c x ↔ ¬ 0 < c y := by
    rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
      simp only [Real.sign_of_pos, Real.sign_of_neg, hx, hy, hx.not_gt, hy.not_gt, not_true,
        not_false_eq_true] at h4 ⊢ <;> norm_num at h4
  simp only [Canon.MarkedDiagram.IsAboveIn]
  change _ ↔ ((_ ↔ 0 < c x) ↔ (_ ↔ 0 < c y))
  tauto

end Published3.Links.MarkedDiagram
