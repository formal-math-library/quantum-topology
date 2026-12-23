/-
The signed counts of monopole Floer theory for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.Supplements.Monopole.FramedSigns
import Canon.Lemmas.MonopoleFloer.Conjugate.Extended
import Canon.Lemmas.MonopoleFloer.Conjugate.Tame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Congruence

/-!
# Signed counts for conjugate data

Right multiplication of the spinors carries orientations of the critical classes and sections of the
line bundle of the basepoint to those for a conjugate field.  Then the counts of trajectories with
signs are the same.

## Main definition

* `MonopoleFloer.AreConjugate.orientation`: the orientations of the critical classes.

## Main results

* `MonopoleFloer.AreConjugate.isGenericSection`: sections.
* `MonopoleFloer.AreConjugate.integralRigid`, `MonopoleFloer.AreConjugate.integralCut`: **the signed
  counts**.
-/

open FurtherTheory Function Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot
  SeibergWitten Set
open AdditionalLemmas (hasFewestUnknowns_of_m_eq_zero)
open SingularInstanton (Border)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

/-- The signed count over an image. -/
theorem signedCount_image {α β : Type*} {f : α → β} (hf : Injective f) (S : Set α)
    (R : β → ℤ → Prop) : signedCount (f '' S) R = signedCount S fun P => R (f P) := by
  classical
  exact if_congr (finite_image_iff hf.injOn) (finsum_mem_image hf.injOn) rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {c : BlownUp Y}
  {γ : ℝ → BlownUp Y} {b : Border (ExtendedPath Y) (ExtendedPath Y)}

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- The gauge action on paths of triples. -/
theorem gaugePath (θ : Y → ℂ) (v : ExtendedPath Y) :
    MonopoleFloer.gaugePath (e := e) he u' θ (h.pathEquiv v) =
      h.pathEquiv (MonopoleFloer.gaugePath (e := e) he u θ v) := by
  refine funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  change spinorSMul (direction he u' y) (θ y) ((v t).2.2 y * g y) =
    spinorSMul (direction he u y) (θ y) ((v t).2.2 y) * g y
  rw [direction_eq_conjVec h.imQ_direction, spinorSMul_conjVec_mul (h.normSq_eq_one y)]

/-- The velocity of the conjugate path. -/
theorem velocity (γ : ℝ → BlownUp Y) : MonopoleFloer.velocity (conjugatePoint he g u ∘ γ) =
    h.pathEquiv (MonopoleFloer.velocity γ) := by
  funext t
  have h1 := tangentTimeDeriv_conjugatePoint (he := he) (u := u) h.normSq_eq_one γ t
  simp only [MonopoleFloer.velocity, h1]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  exact (congrArg (_ + ·) (smul_mul_assoc _ _ _).symm).trans (add_mul _ _ _).symm

/-- Every border is carried along. -/
theorem surjective_transport : Surjective fun b : Border (ExtendedPath Y) (ExtendedPath Y) =>
    b.transport h.pathEquiv h.pathEquiv.symm :=
  fun b => ⟨b.transport h.pathEquiv.symm h.pathEquiv, transport_symm h.pathEquiv.symm b⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Borders that orient a rigid trajectory. -/
theorem isRigidBorder_iff (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) :
    IsRigidBorder he u' q' (conjugatePoint he g u ∘ γ) (b.transport h.pathEquiv h.pathEquiv.symm) ↔
      IsRigidBorder he u q γ b := by
  refine and_congr (h.carriesPath hγ).isFraming_iff (and_congr Iff.rfl (forall_congr' fun i => ?_))
  change 0 < b.Q (h.pathEquiv.symm (MonopoleFloer.velocity (conjugatePoint he g u ∘ γ))) i ↔ _
  rw [h.velocity, LinearEquiv.symm_apply_apply]

omit h [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivative of a section along a variation of the conjugate path. -/
theorem sectionDeriv {σ σ' : BlownUp Y → ℂ} (hσ : ∀ c, σ' (conjugatePoint he g u c) = σ c)
    (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) :
    MonopoleFloer.sectionDeriv σ' (conjugatePoint he g u ∘ γ) (conjugateTangent g ∘ v) =
      MonopoleFloer.sectionDeriv σ γ v := by
  simp only [MonopoleFloer.sectionDeriv, Function.comp_apply, conjugatePoint_move, hσ]

/-- Borders that orient a trajectory which a section cuts out. -/
theorem isPlaneBorder_iff (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    {σ σ' : BlownUp Y → ℂ} (hσ : ∀ c, σ' (conjugatePoint he g u c) = σ c) :
    IsPlaneBorder he u' q' σ' (conjugatePoint he g u ∘ γ)
        (b.transport h.pathEquiv h.pathEquiv.symm) ↔ IsPlaneBorder he u q σ γ b := by
  refine and_congr (h.carriesPath hγ).isFraming_iff (exists_congr fun hn => ?_)
  have h1 : Surjective fun (w : Fin 2 → ExtendedPath Y) j => h.pathEquiv (w j) :=
    h.pathEquiv.surjective.comp_left
  have h2 (w : ExtendedPath Y) : MonopoleFloer.sectionDeriv σ' (conjugatePoint he g u ∘ γ)
      (fun t => MonopoleFloer.toTangent e ((conjugatePoint he g u ∘ γ) t) (h.pathEquiv w t).2) =
        MonopoleFloer.sectionDeriv σ γ fun t => MonopoleFloer.toTangent e (γ t) (w t).2 :=
    (congrArg _ (funext fun t => h.toTangent (γ t) (w t).2)).trans (sectionDeriv hσ γ _)
  refine (h1.exists).trans (exists_congr fun w => and_congr (forall_congr' fun j => ?_)
    (and_congr ?_ ?_))
  · refine ((and_congr_left' ((h.carriesPath hγ).mem_weightedPaths (w j))).trans
      (and_congr_right fun hw => ?_))
    have h3 := (h.carriesPath hγ).map_pathOperator 0 (fun _ => 0) hw
    simp only [add_zero] at h3
    exact (Eq.congr_left h3.symm).trans h.pathEquiv.map_eq_zero_iff
  · change 0 < (Matrix.of fun i j : Fin 2 => b.Q (h.pathEquiv.symm (h.pathEquiv (w j)))
      (Fin.cast hn.symm i)).det ↔ _
    simp only [LinearEquiv.symm_apply_apply]
  · simp only [h2]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Limits of conjugate points. -/
theorem tendsToPoint_iff [CompactSpace Y] {l : Filter ℝ}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hc : IsSmoothField (c.form, c.spinor)) :
    TendsToPoint e l (conjugatePoint he g u ∘ γ) (conjugatePoint he g u c) ↔
      TendsToPoint e l γ c := by
  refine ⟨fun hl => ?_, h.tendsToPoint hγ hc⟩
  have h1 (c : BlownUp Y) (hc : IsSmoothField (c.form, c.spinor)) :=
    isSmoothField_conjugatePoint (he := he) h.contMDiff_direction h.contMDiff hc
  have h2 := h.symm.tendsToPoint (γ := conjugatePoint he g u ∘ γ) (fun t => h1 _ (hγ t))
    (h1 c hc) hl
  rwa [h.conjugatePoint_conjugatePoint, h.conjugatePoint_comp_conjugatePoint] at h2

variable [T2Space Y] [CompactSpace Y]

/-- **The orientations of the conjugate classes.** -/
def orientation (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (d : OrientationData he u q) :
    OrientationData he u' q' where
  contMDiff_field := hu'
  field_ne_zero := h.symm.field_ne_zero
  representative a := conjugatePoint he g u (d.representative (h.symm.classMap a))
  isRepresentedBy a := by
    have h1 := h.isRepresentedBy (d.isRepresentedBy (h.symm.classMap a))
    rwa [h.classMap_symm_classMap] at h1
  orientation a := .ofFraming ((h.carriesPath fun _ => (d.isRepresentedBy _).1.1.1).isFraming_iff.2
    (d.isOrientation (h.symm.classMap a)).2)

variable {hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))} (d : OrientationData he u q)
  {a a' : CriticalClass he u q}

/-- The orientation of a conjugate class is given by the framing of the class, carried along. -/
private theorem exists_orientation_eq (a : CriticalClass he u q) :
    ∃ hf, (h.orientation hu' d).orientation (h.classMap a) =
      .ofFraming (f := (d.framing a).transport h.pathEquiv h.pathEquiv.symm) hf := by
  have h1 : (d.framing (h.symm.classMap (h.classMap a))).transport h.pathEquiv h.pathEquiv.symm =
      (d.framing a).transport h.pathEquiv h.pathEquiv.symm :=
    congrArg (fun a => (d.framing a).transport h.pathEquiv h.pathEquiv.symm) (h.classMap_classMap a)
  rw [← h1]
  exact ⟨_, rfl⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Classes that are not boundary stable. -/
theorem notMem_stableClasses (ha : a ∉ stableClasses he u q) :
    h.classMap a ∉ stableClasses he u' q' := fun h1 =>
  ha (h.classMap_classMap a ▸ h.symm.mem_stableClasses h1)

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- Sets of paths, carried back and forth. -/
private theorem image_image_eq (P : Set (ℝ → BlownUp Y)) : (conjugatePoint he g u ∘ ·) ''
    ((conjugatePoint he (fun y => star (g y)) u' ∘ ·) '' P) = P := by
  have h1 := fun γ : ℝ → BlownUp Y => h.symm.conjugatePoint_comp_conjugatePoint γ
  simp only [star_star] at h1
  simp only [image_image, h1, image_id']

omit [T2Space Y] in
/-- Transverse sections. -/
private theorem isTransverseAt {σ σ' : BlownUp Y → ℂ} (hσ : ∀ c, σ' (conjugatePoint he g u c) = σ c)
    {T : Set (ℝ → Tangent Y)} (hT : ∀ k : Y → ℍ[ℝ], ∀ v ∈ T, conjugateTangent k ∘ v ∈ T)
    (hγ : IsTrajectory he u q a a' γ) (hs : IsTransverseAt he u q σ T γ) :
    IsTransverseAt he u' q' σ' T (conjugatePoint he g u ∘ γ) := fun z => by
  obtain ⟨v, hv, h1, h2, h3⟩ := hs z
  refine ⟨_, hT g v hv, h.isDecaying hγ h1, ?_, (sectionDeriv hσ γ v).trans h3⟩
  rw [h.linearisedFlow (fun t => (hγ.2.1 t).1) fun t => (h1.1.2 t).1, h2]
  exact funext fun t => conjugateTangent_zero

omit [T2Space Y] in
/-- **Generic sections.** -/
theorem isGenericSection {p : Y} {σ : BlownUp Y → ℂ} (hσ : IsGenericSection he u q p σ) :
    IsGenericSection he u' q' p fun c => σ (conjugatePoint he (fun y => star (g y)) u' c) := by
  refine ⟨⟨fun c θ hθ hc => ?_, fun k F hF => hσ.1.2 k _ ⟨IsSmoothFamily.conjugateField
    h.symm.contMDiff_direction h.symm.contMDiff (x := fun x => ((F x).1, (F x).2.2)) hF.1,
      hF.2⟩⟩, fun a a' γ hγ => ?_⟩
  · exact (congrArg σ (h.symm.gauge θ c).symm).trans (hσ.1.1 _ θ hθ
      (isSmoothField_conjugatePoint h.symm.contMDiff_direction h.symm.contMDiff hc))
  · have h1 := h.symm.conjugatePoint_comp_conjugatePoint γ
    simp only [star_star] at h1
    rw [← h1]
    have h2 := h.symm.isTrajectory hγ
    have h3 (c : BlownUp Y) : σ (conjugatePoint he (fun y => star (g y)) u'
        (conjugatePoint he g u c)) = σ c := congrArg σ (h.conjugatePoint_conjugatePoint c)
    intro h0
    obtain ⟨h4, h5⟩ := hσ.2 _ _ _ h2 ((h3 _).symm.trans h0)
    exact ⟨h.isTransverseAt h3 (fun _ _ _ => mem_univ _) h2 h4,
      fun hr => h.isTransverseAt h3 (fun _ v hv t => hv t) h2 (h5 hr)⟩

section Counts

variable [ConnectedSpace Y] (hq : IsTame he u q) (hN : IsAdmissiblePerturbation he u q)
include hq hN

/-- **Signs of conjugate trajectories.** -/
theorem isSignOf_iff {B B' : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    (hB : ∀ γ b, (∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) →
      (B' (conjugatePoint he g u ∘ γ) (b.transport h.pathEquiv h.pathEquiv.symm) ↔ B γ b))
    {P : Set (ℝ → BlownUp Y)} (hP : ∀ γ ∈ P, (∃ x y : CriticalClass he u q,
      IsTrajectory he u q x y γ) ∧ ∀ b, B γ b → b.IsFraming (pathOperator he u q γ fun _ => 0)
        (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧ b.m = 0) {s : ℤ} :
    (h.orientation hu' d).IsSignOf B' (h.classMap a) (h.classMap a')
      ((conjugatePoint he g u ∘ ·) '' P) s ↔ d.IsSignOf B a a' P s := by
  have h1 (a : CriticalClass he u q) : (h.orientation hu' d).representative (h.classMap a) =
      conjugatePoint he g u (d.representative a) :=
    congrArg (fun a => conjugatePoint he g u (d.representative a)) (h.classMap_classMap a)
  have h2 (θ : Y → ℂ) (b : Border (ExtendedPath Y) (ExtendedPath Y)) :
      (b.transport h.pathEquiv h.pathEquiv.symm).transport
          (MonopoleFloer.gaugePath (e := e) he u' θ)
          (MonopoleFloer.gaugePath (e := e) he u' fun y => (θ y)⁻¹) =
        (b.transport (MonopoleFloer.gaugePath (e := e) he u θ)
          (MonopoleFloer.gaugePath (e := e) he u fun y => (θ y)⁻¹)).transport h.pathEquiv
            h.pathEquiv.symm := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    have h4 (v : ExtendedPath Y) : h.pathEquiv.symm
        (MonopoleFloer.gaugePath (e := e) he u' (fun y => (θ y)⁻¹) v) =
          MonopoleFloer.gaugePath (e := e) he u (fun y => (θ y)⁻¹) (h.pathEquiv.symm v) := by
      rw [LinearEquiv.symm_apply_eq, ← h.gaugePath, LinearEquiv.apply_symm_apply]
    simp only [Border.transport, h.gaugePath, h4]
    rfl
  have h3 {γ : ℝ → BlownUp Y} (hγ : γ ∈ P) (t : ℝ) : IsSmoothField ((γ t).form, (γ t).spinor) := by
    obtain ⟨⟨x, y, h3⟩, -⟩ := hP γ hγ
    exact (h3.2.1 t).1
  have h4 (a : CriticalClass he u q) : IsSmoothField
      ((d.representative a).form, (d.representative a).spinor) := (d.isRepresentedBy a).1.1.1
  refine (Supplements.isSignOf_iff_of_ofFraming (h.isTame hq) _ (h.exists_orientation_eq d a)
    (h.isAdmissiblePerturbation hN).1 (h.exists_orientation_eq d a') ?_).trans
      (Iff.trans ?_ (Supplements.isSignOf_iff hq d fun γ hγ => (hP γ hγ).imp_right fun h b hb =>
        hasFewestUnknowns_of_m_eq_zero (h b hb).1 (h b hb).2).symm)
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨⟨x, y, h5⟩, h6⟩ := hP γ hγ
    refine ⟨⟨_, _, h.isTrajectory h5⟩, fun b hb => ?_⟩
    obtain ⟨b, rfl⟩ := h.surjective_transport b
    have h7 := h6 b ((hB γ b (h3 hγ)).1 hb)
    exact hasFewestUnknowns_of_m_eq_zero ((h.carriesPath (h3 hγ)).isFraming_iff.2 h7.1) h7.2
  refine exists_mem_image.trans (exists_congr fun γ => and_congr_right fun hγ =>
    exists_congr fun θ => and_congr_right fun hθ => ?_)
  rw [h1, h1, h.gauge, h2]
  refine and_congr (h.tendsToPoint_iff (h3 hγ) (h4 a)) (and_congr (h.tendsToPoint_iff (h3 hγ)
    (isSmoothField_gaugeField h.contMDiff_direction hθ (h4 a'))) ?_)
  exact h.surjective_transport.exists.trans (exists_congr fun b => and_congr (hB γ b (h3 hγ))
    (h.carriesPath (h3 hγ)).isGluingSign_iff)

/-- **The signed counts of rigid trajectories.** -/
theorem integralRigid (ha : a ∉ stableClasses he u q) :
    MonopoleFloer.integralRigid (h.orientation hu' d) (h.classMap a) (h.classMap a') =
      MonopoleFloer.integralRigid d a a' := by
  have h1 : rigidTrajectories he u' q' (h.classMap a) (h.classMap a') =
      ((conjugatePoint he g u ∘ ·) '' ·) '' rigidTrajectories he u q a a' := by
    refine Subset.antisymm (fun P hP => ⟨_, ?_, h.image_image_eq P⟩)
      (image_subset_iff.2 fun P hP => h.image_mem_rigidTrajectories hP)
    have h2 := h.symm.image_mem_rigidTrajectories hP
    rwa [h.classMap_classMap, h.classMap_classMap] at h2
  rw [MonopoleFloer.integralRigid, MonopoleFloer.integralRigid,
    if_neg fun h2 => h.notMem_stableClasses ha h2.1, if_neg fun h2 => ha h2.1, h1,
    signedCount_image (image_injective.2 h.injective_conjugatePoint_comp)]
  refine signedCount_congr fun P hP s => h.isSignOf_iff d hq hN
    (fun γ b hγ => and_congr (h.isRigidBorder_iff hγ) Iff.rfl) fun γ' hγ' => ?_
  obtain ⟨γ, h2, -, -, rfl⟩ := hP
  exact ⟨⟨_, _, Supplements.isTrajectory_of_mem_unparametrisedOrbit d.contMDiff_field
    d.field_ne_zero hq h2 _ hγ'⟩, fun b hb => ⟨hb.1.1, hb.2⟩⟩

/-- **The signed counts of the trajectories which a section cuts out.** -/
theorem integralCut (ha : a ∉ stableClasses he u q) {p : Y}
    (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
    MonopoleFloer.integralCut (h.orientation hu' d) ⟨_, h.isGenericSection σ.2⟩ (h.classMap a)
      (h.classMap a') = MonopoleFloer.integralCut d σ a a' := by
  have h3 (c : BlownUp Y) : σ.1 (conjugatePoint he (fun y => star (g y)) u'
      (conjugatePoint he g u c)) = σ.1 c := congrArg σ.1 (h.conjugatePoint_conjugatePoint c)
  have h1 : cutTrajectories he u' q' (fun c => σ.1 (conjugatePoint he (fun y => star (g y)) u' c))
      (h.classMap a) (h.classMap a') =
        ((conjugatePoint he g u ∘ ·) '' ·) '' cutTrajectories he u q σ.1 a a' := by
    refine Subset.antisymm (fun P hP => ⟨_, ?_, h.image_image_eq P⟩)
      (image_subset_iff.2 fun P hP => h.image_mem_cutTrajectories (σ' := fun c =>
        σ.1 (conjugatePoint he (fun y => star (g y)) u' c)) h3 hP)
    have h2 := h.symm.image_mem_cutTrajectories (σ' := σ.1) (fun c => rfl) hP
    rwa [h.classMap_classMap, h.classMap_classMap] at h2
  rw [MonopoleFloer.integralCut, MonopoleFloer.integralCut,
    if_neg fun h2 => h.notMem_stableClasses ha h2.1, if_neg fun h2 => ha h2.1, h1,
    signedCount_image (image_injective.2 h.injective_conjugatePoint_comp)]
  refine signedCount_congr fun P hP s => h.isSignOf_iff d hq hN
    (fun γ b hγ => and_congr (h.isPlaneBorder_iff hγ h3) Iff.rfl) fun γ' hγ' => ?_
  obtain ⟨γ, h2, -, -, rfl⟩ := hP
  exact ⟨⟨_, _, Supplements.isTrajectory_of_mem_gaugeOrbit d.contMDiff_field d.field_ne_zero hq h2
    _ hγ'⟩, fun b hb => ⟨hb.1.1, hb.2⟩⟩

end Counts

end AreConjugate

end MonopoleFloer
