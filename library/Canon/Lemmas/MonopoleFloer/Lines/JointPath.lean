/-
Maps of joined lines and of other lines with the same data at the ends.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NeckOff
import Canon.Lemmas.MonopoleFloer.Lines.SameEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.IsomorphicPath

/-!
# From a joined line to another one

A joined line is isomorphic to another line with the same data at the ends.  If a path of metrics
and forms leads from the equation of the joined line to that of the other one, their continuation
maps are homotopic, up to the sign of the isomorphism.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_family`: equations for a family of metrics
  and forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_areHomotopic_of_family`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot
open SpincBundle.Continuation (Keeps IsMapOf)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- **The equations of a line** for a family of metrics and forms between the cylinders. -/
theorem exists_family {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f') {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {Q : V.bundle.Family Λ} (hQ : ∀ l x, ((Q.metric l).toFun x).PosDef)
    (hQ1 : ∀ l, ∀ x ∉ V.core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0) :
    ∃ P : V.bundle.Family Λ, P.IsOver V.ends ∧
      (∀ l, P.equation l = (V.equation (Q.metric l)).add fun _ => Q.form l) ∧
      ∀ m, Disjoint V.core (P.neckTerm m).support := by
  let P₀ := V.ends.family Q.isSmoothFamily_metric V.isCompact_core (fun l x hx => (hQ1 l x hx).1)
    V.disjoint_core_endTerm (J := Empty) (R := Empty.elim) (fun j => j.elim) (fun j => j.elim)
    (b := Empty.elim) fun j => j.elim
  have hP₀ : P₀.IsOver V.ends := V.ends.isOver_family _ _ _ _ _ _ _ hQ nofun nofun nofun
  let P₁ : V.bundle.Family Λ :=
    { P₀ with
      form := Q.form
      contMDiffOn_form := Q.contMDiffOn_form
      isForm := Q.isForm
      form_eq_zero := fun l x hx => (hQ1 l x fun h => hx (.inl h)).2 }
  refine ⟨P₁.addForm (b := fun _ => 1) contDiff_const V.isForm_base,
    ⟨hP₀.posDef, hP₀.exists_endTerm, hP₀.isInner, hP₀.disjoint⟩, fun l => ?_,
      Sum.rec (fun k => V.disjoint_core_endTerm _) nofun⟩
  refine congrArg (Equation.mk (Q.metric l)) (funext₂ fun v x => ?_)
  have h1 : P₀.term l v x = (V.ends.equation (Q.metric l)).term v x :=
    (V.ends.family_term _ _ _ _ _ _ _ l v x).trans ((congrArg (_ + ·) (Fintype.sum_empty _)).trans
      ((add_zero _).trans (Finset.sum_apply x _ _).symm))
  have h2 : P₁.term l v x = Q.form l x + P₀.term l v x := congrArg (_ + ·) (zero_add _).symm
  refine (P₁.addForm_term _ _ l v x).trans ?_
  rw [h2, h1, one_smul, add_comm (Q.form l x), add_right_comm]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] {N N' N'' : CountedDatum}
  {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {V : N.Line N'.toSliceDatum f f'} {V' : N'.Line N''.toSliceDatum f' f''}
  {C : Set (N.CriticalClass × N''.CriticalClass)} {B B' : Set (ℝ × Y → PairSpace)}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  {g : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {g' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z}
  {V₀ : N.Line N''.toSliceDatum g g'} {c : N'.Slice → Fin 3 → ℝ}

/-- **The map of a joined line** is the one of a line with the same data at the ends, if a path of
metrics and forms leads from one equation to the other. -/
theorem KeepsJoints.exists_areHomotopic_of_family
    {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)} (J : V.Joint V') (hr : 21 ≤ J.radius)
    (h : V.KeepsJoints V' C hc B B' 21 (2 * J.radius + 5)) (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') {F : J.line.bundle.Transport V₀.bundle}
    (hF : F.map '' J.line.core ⊆ V₀.core) {θ} (hF' : F.IsFlat J.line.ends V₀.ends θ) {χ : ℤˣ}
    (hχ : F.HasSign J.line.ends V₀.ends χ) {Q : V₀.bundle.Family ℝ}
    (hQ : ∀ l x, ((Q.metric l).toFun x).PosDef)
    (hQ1 : ∀ l, ∀ x ∉ V₀.core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0)
    (h0 : F.Relates (J.equation hc 0) ((V₀.equation (Q.metric 0)).add fun _ => Q.form 0))
    (h1 : Q.metric 1 = 1 ∧ Q.form 1 = 0) {B₀ : Set (ℝ × Z → PairSpace)}
    (hB₀ : V₀.bundle.IsFormRange V₀.core B₀)
    (hk : ∀ l ∈ Icc (0 : ℝ) 1, ∀ η ∈ B₀,
      Keeps V₀.ends C ((V₀.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • η)) {m}
    (hm : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') m) :
    ∃ m₁, IsMapOf V₀.ends (V₀.equation 1) B₀ m₁ ∧ CountedDatum.AreHomotopic C m (χ • m₁) := by
  obtain ⟨X, m₀, hX, hXs, hXe, hm₀, hmm⟩ := h.exists_areHomotopic_off J hr le_rfl hB hB' hm
  obtain ⟨P, hP, hPe, hPs⟩ := V₀.exists_family hQ hQ1
  have hw : J.weight (2 * J.radius + 5) 1 = 0 := by
    funext t
    rcases le_total t 0 with ht | ht
    · simp [Joint.weight, smoothTransition.zero_of_nonpos (x := t - 1) (by linarith)]
    · simp [Joint.weight, smoothTransition.zero_of_nonpos (x := -t) (by linarith)]
  have h3 : P.equation 1 = V₀.equation 1 := by
    rw [hPe, h1.1, h1.2]
    exact congrArg (Equation.mk 1) (funext fun _ => add_zero _)
  have h4 (l : ℝ) (η : ℝ × Z → PairSpace) : (P.equation l).add (fun _ => (2 : ℝ) • η) =
      (V₀.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • η := by
    rw [hPe]
    exact congrArg (Equation.mk (Q.metric l)) (funext fun _ => add_assoc _ _ _)
  obtain ⟨m₁, hm₁, hm₀₁⟩ := hF'.exists_areHomotopic hχ (by simp) (by simp) J.isCompact_cores
    (fun _ => J.nonempty_inter_interior_cores) (fun _ => J.line.exists_time_pos)
    (J.isFormRange_forms hB hB') V₀.isCompact_core
    ((image_mono J.cores_subset).trans hF) hB₀ hX hXs hP.hasNecks hPs
    (fun l _ => ⟨P.comp (f := fun _ : Unit => l) contDiff_const, hP.comp _, rfl, hPs⟩)
    (hXe ▸ hPe 0 ▸ h0) (fun η hη => hXe ▸ hw ▸ h J hr _ ⟨by linarith, le_rfl⟩ 1
      ⟨zero_le_one, le_rfl⟩ η hη) (fun l hl η hη => h4 l η ▸ hk l hl η hη) (hXe ▸ hm₀)
  exact ⟨m₁, h3 ▸ hm₁, CountedDatum.AreHomotopic.trans hmm hm₀₁⟩

/-- The map of a joined line is the one of a line with the same data at the ends, for lines without
self-dual forms. -/
theorem KeepsJoints.exists_areHomotopic_of_metric
    {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (0, 0)} (J : V.Joint V') (hr : 21 ≤ J.radius)
    (h : V.KeepsJoints V' C hc B B' 21 (2 * J.radius + 5)) (hV : V.base = 0) (hV' : V'.base = 0)
    (hV₀ : V₀.base = 0) (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') {F : J.line.bundle.Transport V₀.bundle}
    (hF : F.map '' J.line.core ⊆ V₀.core) {θ} (hF' : F.IsFlat J.line.ends V₀.ends θ)
    {G : ℝ → V₀.frame.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hG0 : ∀ l x, ((G l).toFun x).PosDef) (hG1 : ∀ l, ∀ x ∉ V₀.core, (G l).toFun x = 1)
    (h0 : G 0 = F.metric) (h1 : G 1 = 1) {B₀ : Set (ℝ × Z → PairSpace)}
    (hB₀ : V₀.bundle.IsFormRange V₀.core B₀)
    (hk : ∀ l ∈ Icc (0 : ℝ) 1, ∀ η ∈ B₀,
      Keeps V₀.ends C ((V₀.equation (G l)).add fun _ => (2 : ℝ) • η)) {m}
    (hm : IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') m) :
    ∃ (χ : ℤˣ) (m₁ : _), IsMapOf V₀.ends (V₀.ends.equation 1) B₀ m₁ ∧
      CountedDatum.AreHomotopic C m (χ • m₁) := by
  let Q := V₀.ends.family hG V₀.isCompact_core hG1 V₀.disjoint_core_endTerm (J := Empty)
    (R := Empty.elim) (fun j => j.elim) (fun j => j.elim) (b := Empty.elim) fun j => j.elim
  have h2 (l : ℝ) (η : ℝ × Z → PairSpace) : Q.form l + (2 : ℝ) • η = (2 : ℝ) • η := zero_add _
  have h3 : (V₀.equation (G 0)).add (fun _ => Q.form 0) = V₀.ends.equation F.metric := by
    rw [V₀.equation_of_base_eq_zero hV₀, h0]
    exact congrArg (Equation.mk F.metric) (funext fun _ => add_zero _)
  rw [← V₀.equation_of_base_eq_zero hV₀]
  refine hF'.exists_hasSign.imp fun χ hχ => ?_
  refine h.exists_areHomotopic_of_family J hr hB hB' hF hF' hχ (Q := Q) hG0
    (fun l x hx => ⟨hG1 l x hx, rfl⟩) ?_ ⟨h1, rfl⟩ hB₀ (fun l hl η hη => ?_) hm
  · rw [J.equation_zero hV hV']
    exact h3 ▸ hF'.relates_equation
  · rw [h2]
    exact hk l hl η hη

end FurtherProofs.MonopoleKnot.SliceDatum.Line
