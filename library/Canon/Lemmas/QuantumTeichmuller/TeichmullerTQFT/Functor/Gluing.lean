/-
The constraint measure of a gluing.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic

/-!
# Face variables of a gluing

When `Y` is glued from `X`, the face variables of `X` are those of `Y` and, for every newly
identified pair of sides, the difference of their two values.  The constraint measure of `X` is
accordingly that of `Y` times Lebesgue measure of the differences.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.constraintMeasure_eq`
-/

noncomputable section

open MeasureTheory Measure Filter Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}

namespace Shape.IsGluing

/-- An outgoing side in the boundary of what is glued which the gluing identifies with another. -/
def IsOutgoingSeam (_h : α.IsGluing β e) (s : X.Tet × Fin 4) : Prop :=
  X.partner s = s ∧ X.sideSign s = 1 ∧ Y.partner (e s.1, s.2) ≠ (e s.1, s.2)

instance (h : α.IsGluing β e) : DecidablePred h.IsOutgoingSeam := Classical.decPred _

/-- The outgoing sides of the newly identified pairs. -/
abbrev Seam (h : α.IsGluing β e) : Type :=
  {s : X.Tet × Fin 4 // h.IsOutgoingSeam s}

/-- The side that is glued to a side by the gluing, in the triangulation that is glued. -/
def mate (_h : α.IsGluing β e) (s : X.Tet × Fin 4) : X.Tet × Fin 4 :=
  (e.symm (Y.partner (e s.1, s.2)).1, (Y.partner (e s.1, s.2)).2)

variable (h : α.IsGluing β e)

theorem e_mate (s : X.Tet × Fin 4) :
    ((e (h.mate s).1, (h.mate s).2) : Y.Tet × Fin 4) = Y.partner (e s.1, s.2) := by
  simp [mate]

theorem mate_mate (s : X.Tet × Fin 4) : h.mate (h.mate s) = s := by
  simp only [mate, Equiv.apply_symm_apply, Prod.mk.eta, Y.partner_involutive (e s.1, s.2),
    Equiv.symm_apply_apply]

theorem mate_eq_of_partner_ne {s : X.Tet × Fin 4} (hs : X.partner s ≠ s) :
    h.mate s = X.partner s := by
  simp [mate, h.2 s hs]

theorem mate_ne {s : X.Tet × Fin 4} (hne : Y.partner (e s.1, s.2) ≠ (e s.1, s.2)) :
    h.mate s ≠ s := fun hh => hne (by rw [← h.e_mate s, hh])

/-- The mate of a side in the boundary lies in the boundary. -/
theorem partner_mate {s : X.Tet × Fin 4} (hs : X.partner s = s) :
    X.partner (h.mate s) = h.mate s := by
  by_contra hc
  have h1 := h.mate_eq_of_partner_ne hc
  rw [h.mate_mate] at h1
  have h2 : X.partner s = h.mate s := by
    conv_lhs => rw [h1]
    rw [X.partner_involutive]
  exact hc (by rw [← h1]; exact hs.symm.trans h2)

/-- Sides identified by the gluing have opposite signs. -/
theorem sideSign_mate {s : X.Tet × Fin 4} (hne : Y.partner (e s.1, s.2) ≠ (e s.1, s.2)) :
    X.sideSign (h.mate s) = -X.sideSign s := by
  have := Y.sign_partner (e s.1, s.2) hne
  rw [← h.e_mate, (h.1 _).1, (h.1 _).1] at this
  exact this

/-- A side is not an outgoing seam if its mate is one. -/
theorem not_isOutgoingSeam_mate {s : X.Tet × Fin 4} (hs : h.IsOutgoingSeam s) :
    ¬ h.IsOutgoingSeam (h.mate s) := fun hm => by
  have := h.sideSign_mate hs.2.2
  rw [hm.2.1, hs.2.1] at this
  exact absurd this (by decide)

/-- The face of `X` whose variable is used for a face of `Y`, on sides. -/
def repFace (t : X.Tet × Fin 4) : X.Face :=
  if h.IsOutgoingSeam t then X.face (h.mate t).1 (h.mate t).2 else X.face t.1 t.2

theorem repFace_mate {s : X.Tet × Fin 4} :
    h.repFace (h.mate s) = h.repFace s := by
  by_cases hne : Y.partner (e s.1, s.2) = (e s.1, s.2)
  · rw [show h.mate s = s by simp [mate, hne]]
  by_cases hs : X.partner s = s
  · rcases Int.units_eq_one_or (X.sideSign s) with h1 | h1
    · have hd : h.IsOutgoingSeam s := ⟨hs, h1, hne⟩
      simp only [repFace, if_pos hd, if_neg (h.not_isOutgoingSeam_mate hd)]
    · have hd : h.IsOutgoingSeam (h.mate s) := ⟨h.partner_mate hs, by
        rw [h.sideSign_mate hne, h1, neg_neg], by
        rw [h.e_mate, Y.partner_involutive]; exact Ne.symm hne⟩
      have hd' : ¬ h.IsOutgoingSeam s := fun hh => by
        have := hh.2.1
        rw [h1] at this
        exact absurd this (by decide)
      simp only [repFace, if_pos hd, if_neg hd', h.mate_mate]
  · have hm : ¬ h.IsOutgoingSeam (h.mate s) := fun hh => by
      have := hh.1
      rw [h.mate_eq_of_partner_ne hs, X.partner_involutive] at this
      exact hs this.symm
    have hd' : ¬ h.IsOutgoingSeam s := fun hh => hs hh.1
    rw [repFace, repFace, if_neg hm, if_neg hd', h.mate_eq_of_partner_ne hs]
    exact (Quot.sound (r := fun a c : X.Tet × Fin 4 => X.partner a = c) rfl).symm

/-- The faces of `X` map onto those of the gluing. -/
def faceMap : X.Face → Y.Face :=
  Quot.lift (fun s => Y.face (e s.1) s.2) fun a c (hac : X.partner a = c) => by
    by_cases ha : X.partner a = a
    · rw [← hac, ha]
    · exact Quot.sound (by rw [h.2 a ha, hac])

/-- The faces of `X` are the faces of the gluing and the outgoing seams. -/
def faceSplit : Y.Face ⊕ h.Seam ≃ X.Face where
  toFun := Sum.elim
    (Quot.lift (fun s => h.repFace (e.symm s.1, s.2)) fun a c (hac : Y.partner a = c) => by
      have := h.repFace_mate (s := (e.symm a.1, a.2))
      simp only [mate, Equiv.apply_symm_apply, Prod.mk.eta, hac] at this
      exact this.symm)
    fun d => X.face d.1.1 d.1.2
  invFun := Quot.lift
    (fun s =>
      if hs : h.IsOutgoingSeam s then .inr ⟨s, hs⟩ else .inl (Y.face (e s.1) s.2))
    fun a c (hac : X.partner a = c) => by
      by_cases ha : X.partner a = a
      · rw [← hac, ha]
      · have h1 : ¬ h.IsOutgoingSeam a := fun hh => ha hh.1
        have h2 : ¬ h.IsOutgoingSeam c := fun hh => ha (by
          have := hh.1
          rw [← hac, X.partner_involutive] at this
          exact this.symm)
        simp only [dif_neg h1, dif_neg h2]
        exact congrArg Sum.inl (Quot.sound (by rw [h.2 a ha, hac]))
  left_inv a := by
    rcases a with a | d
    · induction a using Quot.ind with
      | mk s =>
        show Quot.lift _ _ (h.repFace (e.symm s.1, s.2)) = _
        by_cases hd : h.IsOutgoingSeam (e.symm s.1, s.2)
        · rw [repFace, if_pos hd]
          refine (dif_neg (h.not_isOutgoingSeam_mate hd)).trans
            (congrArg Sum.inl (Quot.sound ?_).symm)
          rw [h.e_mate]
          simp
        · rw [repFace, if_neg hd]
          refine (dif_neg hd).trans ?_
          simp [face]
    · simp only [face, Prod.mk.eta]
      exact dif_pos d.2
  right_inv a := by
    induction a using Quot.ind with
    | mk s =>
      show Sum.elim _ _ (dite _ _ _) = _
      by_cases hd : h.IsOutgoingSeam s
      · rw [dif_pos hd]; rfl
      · rw [dif_neg hd]
        show h.repFace (e.symm (e s.1), s.2) = _
        simp only [Equiv.symm_apply_apply, Prod.mk.eta, repFace, if_neg hd]
        rfl

theorem faceMap_faceSplit_inl (a : Y.Face) : h.faceMap (h.faceSplit (.inl a)) = a := by
  induction a using Quot.ind with
  | mk s =>
    show h.faceMap (h.repFace (e.symm s.1, s.2)) = _
    by_cases hd : h.IsOutgoingSeam (e.symm s.1, s.2)
    · rw [repFace, if_pos hd]
      refine (Quot.sound ?_).symm
      rw [h.e_mate]
      simp
    · rw [repFace, if_neg hd]
      simp [faceMap, face]
      rfl

theorem faceMap_faceSplit_inr (d : h.Seam) :
    h.faceMap (h.faceSplit (.inr d)) = Y.face (e d.1.1) d.1.2 :=
  rfl

/-- Variables of the gluing and differences across the seams as variables of `X`. -/
def unglue : ((Y.Face → ℝ) × (h.Seam → ℝ)) →ₗ[ℝ] X.Face → ℝ :=
  LinearMap.pi fun a => (LinearMap.proj (h.faceMap a)) ∘ₗ LinearMap.fst ℝ _ _ +
    Sum.elim (fun _ => 0) (fun d => LinearMap.proj d ∘ₗ LinearMap.snd ℝ _ _) (h.faceSplit.symm a)

theorem unglue_apply (y : Y.Face → ℝ) (w : h.Seam → ℝ) (a : X.Face) :
    h.unglue (y, w) a = y (h.faceMap a) + Sum.elim (fun _ => 0) w (h.faceSplit.symm a) := by
  rcases hc : h.faceSplit.symm a with c | c <;> simp [unglue, hc]

theorem unglue_face_of_not_seam (y : Y.Face → ℝ) (w : h.Seam → ℝ) {s : X.Tet × Fin 4}
    (hs : ¬ h.IsOutgoingSeam s) : h.unglue (y, w) (X.face s.1 s.2) = y (Y.face (e s.1) s.2) := by
  rw [h.unglue_apply]
  have : h.faceSplit.symm (X.face s.1 s.2) = .inl (Y.face (e s.1) s.2) := dif_neg hs
  rw [this]
  exact add_zero _

theorem unglue_seam (y : Y.Face → ℝ) (w : h.Seam → ℝ) (d : h.Seam) :
    h.unglue (y, w) (X.face d.1.1 d.1.2) = y (Y.face (e d.1.1) d.1.2) + w d := by
  rw [h.unglue_apply]
  have : h.faceSplit.symm (X.face d.1.1 d.1.2) = .inr d := dif_pos d.2
  rw [this]
  rfl

theorem unglue_zero_face (y : Y.Face → ℝ) (t : X.Tet) (i : Fin 4) :
    h.unglue (y, 0) (X.face t i) = y (Y.face (e t) i) := by
  rw [h.unglue_apply]
  have : Sum.elim (fun _ => (0 : ℝ)) (0 : h.Seam → ℝ) (h.faceSplit.symm (X.face t i)) = 0 := by
    rcases h.faceSplit.symm (X.face t i) with c | c <;> rfl
  rw [this, add_zero]
  rfl

theorem measurePreserving_unglue :
    MeasurePreserving h.unglue (volume.prod volume) volume := by
  have h0 : MeasurePreserving (fun p : (Y.Face → ℝ) × (h.Seam → ℝ) =>
      (p.1, p.2 + fun d => p.1 (Y.face (e d.1.1) d.1.2)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (y : Y.Face → ℝ) (w : h.Seam → ℝ) => w + fun d => y (Y.face (e d.1.1) d.1.2))
      (measurable_snd.add (measurable_pi_lambda
        (fun (p : (Y.Face → ℝ) × (h.Seam → ℝ)) (d : h.Seam) => p.1 (Y.face (e d.1.1) d.1.2))
        fun d => (measurable_pi_apply _).comp measurable_fst))
      (Eventually.of_forall fun y => (measurePreserving_add_right volume _).map_eq)
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Y.Face ⊕ h.Seam => ℝ)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) h.faceSplit
  have he : (⇑h.unglue : (Y.Face → ℝ) × (h.Seam → ℝ) → X.Face → ℝ) =
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) h.faceSplit) ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Y.Face ⊕ h.Seam => ℝ).symm ∘
        fun p : (Y.Face → ℝ) × (h.Seam → ℝ) =>
          (p.1, p.2 + fun d => p.1 (Y.face (e d.1.1) d.1.2)) := by
    funext p a
    obtain ⟨a, rfl⟩ := h.faceSplit.surjective a
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply,
      show h.unglue p = h.unglue (p.1, p.2) from rfl, h.unglue_apply, Equiv.symm_apply_apply]
    rcases a with a | d
    · rw [h.faceMap_faceSplit_inl]
      simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    · rw [h.faceMap_faceSplit_inr]
      simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, add_comm]
  rw [he]
  exact h2.comp (h1.comp h0)

theorem faceForms_unglue_zero (y : Y.Face → ℝ) (t : X.Tet) :
    X.faceForms (h.unglue (y, 0)) t = Y.faceForms y (e t) := by
  show h.unglue (y, 0) _ - h.unglue (y, 0) _ + h.unglue (y, 0) _ = _
  simp only [h.unglue_zero_face]
  rfl

/-- The values that the differences across the seams give to the forms, as values on `Y`. -/
def seamForms : (h.Seam → ℝ) →ₗ[ℝ] Y.Tet → ℝ :=
  LinearMap.funLeft ℝ ℝ e.symm ∘ₗ X.faceForms ∘ₗ h.unglue ∘ₗ LinearMap.inr ℝ _ _

theorem faceForms_unglue (y : Y.Face → ℝ) (w : h.Seam → ℝ) :
    X.faceForms (h.unglue (y, w)) = fun t => (Y.faceForms y + h.seamForms w) (e t) := by
  funext t
  rw [show ((y, w) : (Y.Face → ℝ) × (h.Seam → ℝ)) = (y, 0) + (0, w) by simp, map_add, map_add,
    Pi.add_apply, h.faceForms_unglue_zero]
  simp [seamForms, LinearMap.funLeft_apply]

/-- The parametrisation of the constrained variables of `X` by those of `Y` and the differences
across the seams. -/
def seamChart : ((Y.Face → ℝ) × (h.Seam → ℝ)) →ₗ[ℝ] X.Face → ℝ :=
  h.unglue ∘ₗ LinearMap.prod
    (LinearMap.fst ℝ _ _ - Y.faceSection ∘ₗ h.seamForms ∘ₗ LinearMap.snd ℝ _ _)
    (LinearMap.snd ℝ _ _)

theorem seamChart_apply (y : Y.Face → ℝ) (w : h.Seam → ℝ) :
    h.seamChart (y, w) = h.unglue (y - Y.faceSection (h.seamForms w), w) :=
  rfl

/-- The constraint measure of `X` is that of the gluing times Lebesgue measure of the differences
across the seams. -/
theorem constraintMeasure_eq (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) :
    X.constraintMeasure =
      (Y.constraintMeasure.prod (volume : Measure (h.Seam → ℝ))).map h.seamChart := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hY
  have := hμ.sfinite
  rw [hμ.eq_constraintMeasure hY]
  set sY := Y.faceSection with hsY
  have hfs : Y.faceForms ∘ₗ sY = LinearMap.id := by
    rw [hsY, faceSection, dif_pos hY]
    exact (Y.faceForms.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hY)).choose_spec
  have hfsa : ∀ u, Y.faceForms (sY u) = u := LinearMap.congr_fun hfs
  have hC : Measurable h.seamChart :=
    h.seamChart.continuous_of_finiteDimensional.measurable
  let σ : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ :=
    h.unglue ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ sY ∘ₗ LinearMap.funLeft ℝ ℝ e.symm
  refine IsSliceMeasure.eq_constraintMeasure hX (IsSliceMeasure.of_section
    ((ae_map_iff hC.aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_) (s := σ)
    (LinearMap.ext fun u => ?_) ?_)
  · filter_upwards [quasiMeasurePreserving_fst.ae hμ.ae_eq_zero] with p hp
    rw [show h.seamChart p = h.seamChart (p.1, p.2) from rfl, h.seamChart_apply,
      h.faceForms_unglue, map_sub, hp, hfsa]
    funext t
    simp
  · show X.faceForms (h.unglue (sY (u ∘ e.symm), 0)) = u
    rw [h.faceForms_unglue, hfsa]
    funext t
    rw [map_zero h.seamForms]
    simp
  · have hr : MeasurePreserving (fun u : X.Tet → ℝ => u ∘ e.symm) volume volume := by
      have e1 : (fun u : X.Tet → ℝ => u ∘ e.symm) =
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Y.Tet => ℝ) e) := by
        funext u a
        obtain ⟨a, rfl⟩ := e.surjective a
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
        simp
      rw [e1]
      exact volume_measurePreserving_piCongrLeft (fun _ : Y.Tet => ℝ) e
    have k1 : MeasurePreserving
        (fun q : ((Y.Face → ℝ) × (h.Seam → ℝ)) × (Y.Tet → ℝ) => ((q.1.1, q.2), q.1.2))
        ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) := by
      have e1 := measurePreserving_prodAssoc μ (volume : Measure (h.Seam → ℝ))
        (volume : Measure (Y.Tet → ℝ))
      have e2 := (measurePreserving_prodAssoc μ (volume : Measure (Y.Tet → ℝ))
        (volume : Measure (h.Seam → ℝ))).symm MeasurableEquiv.prodAssoc
      exact (e2.comp ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)).comp e1
    have hLc : Continuous fun w : h.Seam → ℝ => sY (h.seamForms w) :=
      sY.continuous_of_finiteDimensional.comp h.seamForms.continuous_of_finiteDimensional
    have k2 : MeasurePreserving
        (fun q : (h.Seam → ℝ) × (Y.Face → ℝ) => (q.1, q.2 + -sY (h.seamForms q.1)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (g := fun w y => y + -sY (h.seamForms w))
        (measurable_snd.add (hLc.measurable.neg.comp measurable_fst))
        (Eventually.of_forall fun w => (measurePreserving_add_right volume _).map_eq)
    have k3 := (Measure.measurePreserving_swap.comp k2).comp Measure.measurePreserving_swap
    have k4 := (((h.measurePreserving_unglue.comp k3).comp
      ((hμ.measurePreserving sY hfs).prod (MeasurePreserving.id volume))).comp k1).comp
      ((MeasurePreserving.id (μ.prod volume)).prod hr)
    have hp : MeasurePreserving (Prod.map h.seamChart id) ((μ.prod volume).prod volume)
        (((μ.prod volume).map h.seamChart).prod (volume : Measure (X.Tet → ℝ))) :=
      MeasurePreserving.prod ⟨hC, rfl⟩ (MeasurePreserving.id volume)
    have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + σ p.2 :=
      measurable_fst.add (σ.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← hp.map_eq, Measure.map_map hm hp.measurable, ← k4.map_eq]
    congr 1
    funext q
    obtain ⟨⟨y, w⟩, u⟩ := q
    show h.seamChart (y, w) + h.unglue (sY (u ∘ e.symm), 0) =
      h.unglue (y + sY (u ∘ e.symm) + -sY (h.seamForms w), w)
    rw [h.seamChart_apply, ← map_add, Prod.mk_add_mk, add_zero]
    congr 2
    abel

/-- The integrand of `X` on the diagonal is that of the gluing. -/
theorem integrand_unglue_zero (b : ℂ) (y : Y.Face → ℝ) :
    α.integrand b (h.unglue (y, 0)) = β.integrand b y := by
  rw [Shape.integrand, Shape.integrand, ← e.prod_comp]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [(h.1 t).1, (h.1 t).2]
  simp only [h.unglue_zero_face]

/-- The sides of `Y` in the boundary come from sides that are no seams. -/
theorem boundaryValues_unglue (y : Y.Face → ℝ) (w : h.Seam → ℝ) (s : Y.BoundaryFace) :
    X.boundaryValues (h.unglue (y, w)) (h.boundaryFace s) = Y.boundaryValues y s := by
  show h.unglue (y, w) (X.face (e.symm s.1.1) s.1.2) = _
  rw [h.unglue_face_of_not_seam y w (s := (e.symm s.1.1, s.1.2)) fun hh =>
    hh.2.2 (by simp [s.2])]
  simp [boundaryValues]

/-- The boundary face of an outgoing seam. -/
def seamSource (d : h.Seam) : X.BoundaryFace :=
  ⟨d.1, d.2.1⟩

/-- The boundary face glued to an outgoing seam. -/
def seamTarget (d : h.Seam) : X.BoundaryFace :=
  ⟨h.mate d.1, h.partner_mate d.2.1⟩

theorem boundaryValues_seamSource (y : Y.Face → ℝ) (w : h.Seam → ℝ) (d : h.Seam) :
    X.boundaryValues (h.unglue (y, w)) (h.seamSource d) = y (Y.face (e d.1.1) d.1.2) + w d :=
  h.unglue_seam y w d

theorem boundaryValues_seamTarget (y : Y.Face → ℝ) (w : h.Seam → ℝ) (d : h.Seam) :
    X.boundaryValues (h.unglue (y, w)) (h.seamTarget d) = y (Y.face (e d.1.1) d.1.2) := by
  show h.unglue (y, w) (X.face (h.mate d.1).1 (h.mate d.1).2) = _
  rw [h.unglue_face_of_not_seam y w (h.not_isOutgoingSeam_mate d.2)]
  refine congrArg y (Quot.sound ?_).symm
  rw [h.e_mate]

/-- The product over all ordered pairs of identified sides is the product over the seams. -/
theorem prod_pairs_eq {M : Type*} [CommMonoid M] (F : X.BoundaryFace → X.BoundaryFace → M) :
    (open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧ Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then F s s' else 1) = ∏ d : h.Seam, F (h.seamSource d) (h.seamTarget d) := by
  classical
  refine (Fintype.prod_of_injective h.seamSource (fun a c hac => Subtype.ext
    (congrArg Subtype.val hac :)) _ _ (fun s hs => ?_) fun d => ?_).symm
  · refine Finset.prod_eq_one fun s' _ => if_neg ?_
    rintro ⟨hne, h1, h2⟩
    refine hs ⟨⟨s.1, s.2, h1, fun hc => hne (Subtype.ext ?_)⟩, rfl⟩
    rw [hc] at h2
    exact Prod.ext (e.injective (congrArg Prod.fst h2)) (congrArg Prod.snd h2 :)
  · rw [Finset.prod_eq_single (h.seamTarget d) (fun s' _ hs' => if_neg ?_)
      (fun hn => absurd (Finset.mem_univ _) hn)]
    · exact (if_pos ⟨fun hc => h.mate_ne d.2.2.2 (congrArg Subtype.val hc).symm, d.2.2.1,
        (h.e_mate d.1).symm⟩).symm
    · rintro ⟨-, -, h2⟩
      refine hs' (Subtype.ext ?_)
      have h3 := (h.e_mate d.1).trans h2
      exact (Prod.ext (e.injective (congrArg Prod.fst h3)) (congrArg Prod.snd h3 :)).symm

end Shape.IsGluing

/-- The product of Gaussians decays exponentially, times any exponential and power. -/
theorem exists_exp_prod_gaussian_le {ι : Type*} [Fintype ι] (a : ℝ) :
    ∃ K : ℝ, ∀ v : ι → ℝ,
      Real.exp (a * ‖v‖) * ∏ i, Real.exp (-π * v i ^ 2) ≤ K * Real.exp (-1 * ‖v‖) := by
  refine ⟨Real.exp ((a + 1) ^ 2 / (4 * π)), fun v => ?_⟩
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
    rcases isEmpty_or_nonempty ι with hE | hN
    · simp [Subsingleton.elim v 0]
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i => |v i|
      have : ‖v‖ ≤ |v i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j
      calc ‖v‖ ^ 2 ≤ |v i| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = v i ^ 2 := sq_abs _
        _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h2 : (a + 1) * ‖v‖ - π * ‖v‖ ^ 2 ≤ (a + 1) ^ 2 / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * π * ‖v‖ - (a + 1))]
  have h3 : ∑ i, -π * v i ^ 2 = -π * ∑ i, v i ^ 2 := (Finset.mul_sum _ _ _).symm
  nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

end OrderedTriangulation

end QuantumTeichmuller

end
