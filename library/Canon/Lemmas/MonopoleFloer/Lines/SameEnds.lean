/-
Lines with the same data at their ends.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.NeckFamily

/-!
# Lines with the same data at their ends

A line which is isomorphic to another one up to the metric is joined to it by a family of metrics.
The perturbations of the data act on the ends only, and those on the neck of a joined line can be
left out.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_isSmoothFamily`: the metrics
  between that of an isomorphism and the given one.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.equation_zero`: joined lines without
  perturbations on the neck.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Metrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ}

/-- The ends with given identifications and a given time. -/
theorem SpincBundle.Ends.eq_of_map_eq {W W' : S.Ends N ε}
    (h : ∀ k, W.map k = W'.map k) (ht : W.time = W'.time) : W = W' := by
  obtain ⟨⟨_, m, _, _, t, _⟩, _, _⟩ := W
  obtain ⟨⟨_, m', _, _, t', _⟩, _, _⟩ := W'
  obtain rfl : m = m' := funext h
  obtain rfl : t = t' := ht
  rfl

/-- **Metrics between that of an isomorphism and the given one.** -/
theorem SpincBundle.Transport.IsFlat.exists_isSmoothFamily {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'} {F : S'.Transport S}
    {W' : S'.Ends N ε} {W : S.Ends N ε} {θ} (h : F.IsFlat W' W θ) :
    ∃ G : ℝ → T.Stretch, MetricFrame.IsSmoothFamily G ∧ (∀ l x, ((G l).toFun x).PosDef) ∧
      (∀ l x, 0 < W.time x → (G l).toFun x = 1) ∧ G 0 = F.metric ∧ G 1 = 1 := by
  have hI (x : M) : ((1 : T.Stretch).toFun x).PosDef := Matrix.PosDef.one
  have h01 (l : ℝ) : smoothTransition l ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine ⟨fun l => .line F.metric 1 h.posDef hI ⟨smoothTransition l, h01 l⟩,
    (MetricFrame.isSmoothFamily_const F.metric).line (MetricFrame.isSmoothFamily_const 1)
      (fun _ => h.posDef) (fun _ => hI) smoothTransition.contDiff h01, fun l x =>
        convex_posDef 4 (h.posDef x) (hI x) (sub_nonneg.2 (h01 l).2) (h01 l).1
          (sub_add_cancel 1 _), fun l x hx => ?_, MetricFrame.Stretch.ext ?_,
            MetricFrame.Stretch.ext ?_⟩
  · refine (congrArg (fun A => (1 - smoothTransition l) • A + smoothTransition l • _)
      (h.eq_one x hx).1).trans ((add_smul _ _ _).symm.trans ?_)
    rw [sub_add_cancel, one_smul]
  · funext x
    refine (congrArg (fun t : ℝ => (1 - t) • F.metric.toFun x + t • _)
      smoothTransition.zero).trans ?_
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · funext x
    refine (congrArg (fun t : ℝ => (1 - t) • F.metric.toFun x + t • _)
      smoothTransition.one).trans ?_
    rw [sub_self, one_smul, zero_smul, zero_add]

end Metrics

/-- Maps which are homotopic to multiples of a third one. -/
theorem CountedDatum.AreHomotopic.exists_smul {N N' : CountedDatum}
    {E : Set (N.CriticalClass × N'.CriticalClass)}
    {f g m : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)} {χ χ' : ℤˣ}
    (hf : CountedDatum.AreHomotopic E f (χ • m)) (hg : CountedDatum.AreHomotopic E g (χ' • m)) :
    ∃ χ : ℤˣ, CountedDatum.AreHomotopic E f (χ • g) := by
  refine ⟨χ * χ'⁻¹, hf.trans ?_⟩
  have h := hg.symm.smul (χ * χ'⁻¹)
  rwa [smul_smul, inv_mul_cancel_right] at h

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- The equation of a line without a self-dual form. -/
theorem equation_of_base_eq_zero [MeasurableSpace Y] [BorelSpace Y] (V : D.Line D' f f')
    (hV : V.base = 0) (G : V.frame.Stretch) : V.equation G = V.ends.equation G :=
  congrArg (Equation.mk G) (funext fun _ => (congrArg (_ + ·) hV).trans (add_zero _))

namespace Joint

variable {V : D.Line D' f f'} {V' : D'.Line D'' f' f''} (J : V.Joint V')

/-- The joined line has no self-dual form if both halves have none. -/
theorem base_eq_zero (hV : V.base = 0) (hV' : V'.base = 0) : J.line.base = 0 := by
  funext x
  rcases lt_or_ge (J.neck.time x) J.radius with h | h
  · have h1 : x ∈ J.neck.left.target := J.neck.isNeckHalf_left.target_eq ▸ h
    have h2 := J.base_left _ (J.neck.left.map_target h1)
    rwa [J.neck.left.right_inv h1, hV] at h2
  · have h1 : x ∈ J.neck.right.target := J.neck.isNeckHalf_right.target_eq ▸
      (by linarith [J.neck.pos] : -J.neck.time x < J.radius)
    have h2 := J.base_right _ (J.neck.right.map_target h1)
    rwa [J.neck.right.right_inv h1, hV'] at h2

/-- The equation of a joined line without perturbations on the neck. -/
theorem equation_zero [MeasurableSpace Y] [BorelSpace Y] (hV : V.base = 0) (hV' : V'.base = 0)
    (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (0, 0)) :
    J.equation hc 0 = J.line.ends.equation 1 := by
  have h0 (p : ℝ × D'.Slice) : D'.pathEquiv (0, fun _ => (0, 0)) p = 0 := by
    have h := toPath_smul D'.isLocalFrameOn D'.contMDiff_field D'.field_ne_zero 0 0 p fun _ => 0
    simp only [zero_smul] at h
    exact h
  have h1 (v : ℝ × Y → PairSpace) (x : ℝ × Y) : J.middle.term 0 v x = 0 :=
    (J.middle.term_eq_smul 0 v x).trans (zero_smul ..)
  have h2 (β : ℝ → ℝ) (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
      (J.middle.perturb hc).term β v x = 0 := by
    by_cases hx : x ∈ J.middle.map.target
    · exact (if_pos hx).trans ((congrArg (β _ • ·) (h0 _)).trans (smul_zero _))
    · exact if_neg hx
  refine congrArg (Equation.mk _) (funext₂ fun v x => ?_)
  show (J.line.ends.equation 1).term v x + J.line.base x + J.middle.term 0 v x +
    (J.middle.perturb hc).term _ v x = (J.line.ends.equation 1).term v x
  rw [h1, h2, J.base_eq_zero hV hV', Pi.zero_apply, add_zero, add_zero, add_zero]

end Joint

/-- The cylinders of a line are the complement of the part between them. -/
theorem time_pos_iff (V : D.Line D' f f') {x : ℝ × Y} :
    0 < V.cylinders.time x ↔ x ∉ V.core := by
  refine ⟨fun h hx => ?_, fun hx => ?_⟩
  · obtain ⟨k, p, hp, rfl⟩ := V.cylinders.isEndSystem.exists_map_eq h
    have hp' := (V.cylinders.mem_source_map k p).1 hp
    rcases k with k | k
    · have hp' : p.1 < 0 := by simpa using hp'
      have h1 : V.start ≤ (V.cylinders.map (.inl ()) p).1 := hx.1.1
      rw [show V.cylinders.map (.inl ()) p = _ from V.map_inl p.1 p.2 hp'] at h1
      linarith
    · have hp' : 0 < p.1 := by simpa using hp'
      have h1 : (V.cylinders.map (.inr ()) p).1 ≤ V.stop := hx.1.2
      rw [show V.cylinders.map (.inr ()) p = _ from V.map_inr p.1 p.2 hp'] at h1
      linarith
  · rcases lt_or_ge x.1 V.start with h | h
    · have h1 := V.cylinders.isEndSystem.apply_map (.inl ()) (x.1 - V.start, f.symm x.2)
        ((V.cylinders.mem_source_map (.inl ()) _).2 (by simpa using h))
      have h2 := V.map_inl (x.1 - V.start) (f.symm x.2) (by linarith)
      rw [f.apply_symm_apply, add_sub_cancel] at h2
      have h3 : V.cylinders.time x = -1 * (x.1 - V.start) := (congrArg _ h2.symm).trans h1
      linarith
    · have h0 : V.stop < x.1 := not_le.1 fun h' => hx ⟨⟨h, h'⟩, mem_univ x.2⟩
      have h1 := V.cylinders.isEndSystem.apply_map (.inr ()) (x.1 - V.stop, f'.symm x.2)
        ((V.cylinders.mem_source_map (.inr ()) _).2 (by simpa using h0))
      have h2 := V.map_inr (x.1 - V.stop) (f'.symm x.2) (by linarith)
      rw [f'.apply_symm_apply, add_sub_cancel] at h2
      have h3 : V.cylinders.time x = 1 * (x.1 - V.stop) := (congrArg _ h2.symm).trans h1
      linarith

/-- The perturbations of the slices do not act between the cylinders. -/
theorem disjoint_core_endTerm (V : D.Line D' f f') (k : Unit ⊕ Unit) :
    Disjoint V.core (SpincBundle.Ends.endTerm V.ends k).support := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have h1 : 1 ≤ V.cylinders.time x - 20 := (SpincBundle.Ends.mem_of_mem_support_endTerm hx').2
  exact V.time_pos_iff.1 (by linarith) hx

/-- The ends of a line whose data are changed twice. -/
theorem ends_change (V : D.Line D' f f') {c : D.Change} {c' : D'.Change} (e : c.datum.Change)
    (e' : c'.datum.Change) : SpincBundle.Cobordism.change (V.change c c').ends e e' =
      (V.change ⟨e.perturbation, e.isTame, e.allowed, e.gaugeField_mem⟩
        ⟨e'.perturbation, e'.isTame, e'.allowed, e'.gaugeField_mem⟩).ends :=
  SpincBundle.Ends.eq_of_map_eq (fun k => by rcases k with k | k <;> rfl) rfl

/-- The correspondence of the points of two lines with the same data at the ends. -/
theorem image_subset_core {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {g : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {g' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {V : D.Line D' f f'}
    {V₀ : D.Line D' g g'} {F : V.bundle.Transport V₀.bundle} {θ}
    (hF : F.IsFlat V.cylinders V₀.cylinders θ) : F.map '' V.core ⊆ V₀.core := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra h
  obtain ⟨k, p, hp, h1⟩ := V₀.cylinders.isEndSystem.exists_map_eq (V₀.time_pos_iff.2 h)
  have hp' := (V₀.cylinders.mem_source_map k p).1 hp
  have h2 : V.cylinders.map k p = x := F.equiv.injective ((hF.map_eq k p hp').trans h1)
  refine V.time_pos_iff.1 ?_ hx
  rw [← h2]
  exact hp'.trans_eq (V.cylinders.isEndSystem.apply_map k p
    ((V.cylinders.mem_source_map k p).2 hp')).symm

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
