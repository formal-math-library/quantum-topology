/-
Maps of joined lines whose neck is perturbed on a part only.
-/
import Canon.Lemmas.MonopoleFloer.Lines.JointFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopic

/-!
# The perturbation on the neck of a joined line

If the monopoles on joined lines have allowed limits, then the lines have continuation maps.  They
do not depend on the time when the perturbation on the neck ends.  So it may be switched off.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_isMapOf`: the maps exist.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.areHomotopic`: they are homotopic.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_areHomotopic_off`: necks without
  a perturbation.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer Function
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

namespace Joint

variable {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'} {V' : D'.Line D'' f' f''}
  (J : V.Joint V') {a s : ℝ}

theorem contDiff_weight (a s : ℝ) : ContDiff ℝ ∞ (J.weight a s) := by
  unfold weight
  have h1 (b : ℝ) : ContDiff ℝ ∞ fun t => smoothTransition (b - t) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun t => smoothTransition (t - 1) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact h2.mul ((contDiff_const.mul (h1 _)).add (contDiff_const.mul (h1 _)))

private theorem tsupport_weight (hs : s = 0 ∨ s = 1) :
    tsupport (J.weight a s) = closure (Ioo 1 (2 * J.radius + 5 - s * a)) := by
  have h1 : J.weight a s = fun t =>
      smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - s * a - t) := by
    ext t
    rcases hs with rfl | rfl <;> simp [weight]
  refine congrArg closure (ext fun t => ?_)
  rw [h1, mem_support, mul_ne_zero_iff, ne_eq, smoothTransition.zero_iff_nonpos, ne_eq,
    smoothTransition.zero_iff_nonpos, not_le, not_le, sub_pos, sub_pos]
  rfl

/-- The perturbation acts during an interval. -/
theorem ordConnected_tsupport_weight (hs : s = 0 ∨ s = 1) :
    (tsupport (J.weight a s)).OrdConnected :=
  J.tsupport_weight hs ▸ isPreconnected_Ioo.closure.ordConnected

theorem tsupport_weight_subset (hs : s = 0 ∨ s = 1) :
    tsupport (J.weight a s) ⊆ Icc 1 (2 * J.radius + 5 - s * a) :=
  (J.tsupport_weight hs).trans_subset (closure_minimal Ioo_subset_Icc_self isClosed_Icc)

/-- The perturbation of the neck ends earlier and earlier. -/
theorem exists_weightFamily {c : D'.Slice → Fin 3 → ℝ}
    (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0)) (ha : 0 ≤ a) :
    ∃ P : J.line.bundle.Family ℝ, P.HasNecks J.line.ends ∧
      (∀ m, Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (P.neckTerm m).support) ∧
      (∀ s, P.equation s = J.equation hc (J.weight a s)) ∧
      ∀ s, s = 0 ∨ s = 1 → ∃ Q : J.line.bundle.Family Unit, Q.IsOver J.line.ends ∧
        Q.equation () = J.equation hc (J.weight a s) ∧
        ∀ m, Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (Q.neckTerm m).support := by
  have h1 (s : ℝ) : (fun t => J.weight a 0 t + s * (J.weight a 1 t - J.weight a 0 t)) =
      J.weight a s := by
    ext t
    simp only [weight]
    ring
  have h2 {s : ℝ} (hs : s = 0 ∨ s = 1) : tsupport (J.weight a s) ⊆ Icc 1 (2 * J.radius + 5) :=
    (J.tsupport_weight_subset hs).trans (Icc_subset_Icc_right (by
      rcases hs with rfl | rfl <;> linarith))
  obtain ⟨P, hP, hPK, hPe, hQ⟩ := J.exists_family hc (b := fun s : ℝ => s) (J.contDiff_weight a 0)
    ((J.contDiff_weight a 1).sub (J.contDiff_weight a 0)) (h2 (.inl rfl))
    ((tsupport_sub _ _).trans (union_subset (h2 (.inr rfl)) (h2 (.inl rfl)))) contDiff_id
    (MetricFrame.isSmoothFamily_const 1) (fun _ _ => Matrix.PosDef.one) isCompact_empty
    (fun _ _ _ => rfl) (empty_disjoint _) fun _ => empty_disjoint _
  have h3 (s) : P.equation s = J.equation hc (J.weight a s) :=
    (hPe s).trans (congrArg (J.equation hc) (h1 s))
  refine ⟨P, hP, hPK, h3, fun s hs => ?_⟩
  obtain ⟨Q, h4, h5, h6⟩ := hQ s ((h1 s).symm ▸ J.ordConnected_tsupport_weight hs)
  exact ⟨Q, h4, h5.trans (h3 s), h6⟩

end Joint

namespace KeepsJoints

open SpincBundle.Continuation (IsMapOf)

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {N N' N'' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
  {V' : N'.Line N''.toSliceDatum f' f''} {E : Set (N.CriticalClass × N''.CriticalClass)}
  {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
  {B B' : Set (ℝ × Y → PairSpace)} {r b : ℝ}

section Maps

variable (h : V.KeepsJoints V' E hc B B' r b) (hB : V.bundle.IsFormRange V.core B)
  (hB' : V'.bundle.IsFormRange V'.core B') (J : V.Joint V') (hJ : r ≤ J.radius)
include h hB hB' hJ

/-- **The maps of a joined line** exist. -/
theorem exists_isMapOf {a s : ℝ} (ha : a ∈ Icc 0 b) (hs : s = 0 ∨ s = 1) :
    ∃ g, IsMapOf J.line.ends (J.equation hc (J.weight a s)) (J.forms B B') g := by
  obtain ⟨-, -, -, -, h1⟩ := J.exists_weightFamily hc ha.1
  obtain ⟨Q, h2, h3, h4⟩ := h1 s hs
  have h5 := J.isFormRange_forms hB hB'
  rw [← h3]
  refine SpincBundle.Continuation.exists_isMapOf (C := E) J.isCompact_cores
    (fun U => J.nonempty_inter_interior_cores) (fun U => J.line.exists_time_pos) h5 h2 h4
    fun η hη => ?_
  have h6 := h J hJ a ha s (by rcases hs with rfl | rfl <;> simp) ((1 / 2 : ℝ) • η)
    (h5.convex.smul_mem_of_zero_mem (by
      have h7 := (h5.eventually_smul_mem (h5.isForm hη) (h5.tsupport_subset hη)).self_of_nhds
      rwa [zero_smul] at h7) hη (by norm_num))
  rw [h3]
  simpa [smul_smul] using h6

/-- **Two maps of a joined line** are homotopic. -/
theorem areHomotopic {a s s' : ℝ} (ha : a ∈ Icc 0 b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) {g g'}
    (hg : IsMapOf J.line.ends (J.equation hc (J.weight a s)) (J.forms B B') g)
    (hg' : IsMapOf J.line.ends (J.equation hc (J.weight a s')) (J.forms B B') g') :
    CountedDatum.AreHomotopic E g g' := by
  obtain ⟨P, hP, hPK, h1, -⟩ := J.exists_weightFamily hc ha.1
  rw [← h1] at hg hg'
  refine hg.areHomotopic (by simp) J.isCompact_cores
    (fun U => J.nonempty_inter_interior_cores) (fun U => J.line.exists_time_pos)
    (J.isFormRange_forms hB hB') hP hPK (fun z hz η hη => ?_) hg'
  rw [h1]
  exact h J hJ a ha z ((convex_Icc 0 1).segment_subset hs hs' hz) η hη

end Maps

/-- **The perturbation on the neck is switched off.** -/
theorem exists_areHomotopic_off (h : V.KeepsJoints V' E hc B B' r b) (J : V.Joint V')
    (hJ : r ≤ J.radius) (hb : 2 * J.radius + 5 ≤ b) (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') {g}
    (hg : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') g) :
    ∃ (Q : J.line.bundle.Family Unit) (g₀ : _), Q.IsOver J.line.ends ∧
      (∀ m, Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (Q.neckTerm m).support) ∧
      Q.equation () = J.equation hc 0 ∧ IsMapOf J.line.ends (J.equation hc 0) (J.forms B B') g₀ ∧
      CountedDatum.AreHomotopic E g g₀ := by
  have ha : 2 * J.radius + 5 ∈ Icc 0 b := ⟨by linarith [J.neck.pos], hb⟩
  have h0 : J.weight 0 0 = J.weight (2 * J.radius + 5) 0 := by
    ext t
    simp [Joint.weight]
  have h1 : J.weight (2 * J.radius + 5) 1 = 0 := by
    ext t
    rcases le_total t 0 with ht | ht
    · simp [Joint.weight, smoothTransition.zero_of_nonpos (x := t - 1) (by linarith)]
    · simp [Joint.weight, smoothTransition.zero_of_nonpos (x := -t) (by linarith)]
  obtain ⟨-, -, -, -, h2⟩ := J.exists_weightFamily hc ha.1
  obtain ⟨Q, h3, h4, h5⟩ := h2 1 (.inr rfl)
  obtain ⟨g₀, hg₀⟩ := h.exists_isMapOf hB hB' J hJ ha (.inr rfl)
  rw [h0] at hg
  exact ⟨Q, g₀, h3, h5, h1 ▸ h4, h1 ▸ hg₀, h.areHomotopic hB hB' J hJ ha (by simp) (by simp) hg hg₀⟩

end KeepsJoints

end FurtherProofs.MonopoleKnot.SliceDatum.Line
