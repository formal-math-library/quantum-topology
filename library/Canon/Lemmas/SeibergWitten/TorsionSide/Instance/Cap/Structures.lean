/-
The structures of a cut manifold which meet tuples and those without monopoles on long necks.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.NeckFlux
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedPush
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.CircleMaps
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedPerturbation

/-!
# The structures of a cut manifold

Every structure of a closed cut manifold with a neck has a field which either has the direction
of the field of the neck on the collars of the seams, or has non-zero degree against the map dual
to some seam.  In the second case no field with that direction on the collars is homologous to it,
and the stretched form has no monopoles once the necks are long.  So the monopoles of long necks
of such a structure are listed by the empty list.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.degree_seamTurn_eq_zero`: fields horizontal on the
  collars have degree zero against the seams.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_isEndField_representative`: **the
  representatives**.
* `SeibergWitten.TorsionSide.TorusCut.Neck.eventually_exists_list_of_degree_ne_zero`: **the
  empty lists**.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) [CompactSpace M.carrier]

/-- **A field horizontal on the collars has degree zero against the seams.** -/
theorem degree_seamTurn_eq_zero (h : C.IsMatched d r) (k : Fin C.numSeams) {v : M.Field}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ x, v x ≠ 0) (hv2 : ∀ x ∈ C.seamRegion d 1, direction N.isFrame v x 2 = 0) :
    IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) v = 0 := by
  rw [N.degree_seamTurn_eq h k hv hv0, integral_eq_zero_of_ae, mul_zero]
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ C.seamCollar d k '' slab 1
  · refine mul_eq_zero_of_left (areaComponent_eq_zero_of_horizontal
      ((SeibergWitten.contMDiff_direction N.isFrame v hv hv0 x).mdifferentiableAt (by simp))
      ?_ _ _) _
    exact eventually_of_mem
      ((IsMatched.isOpen_seamRegion 1).mem_nhds (seamCollar_image_subset k hx)) hv2
  · simp [indicator_of_notMem hx]

/-- The degree against a seam depends only on the structure. -/
theorem degree_seamTurn_eq_of_homologous (k : Fin C.numSeams) {u v : M.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ x, v x ≠ 0) (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u =
      IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) v := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  exact integral_wedgeOne_halfChernForm_eq_of_homologous M.orientation N.isFrame
    N.orientation_eq (C.contMDiff_seamTurn d k) (C.norm_seamTurn d k) hu hu0 hv hv0 h

/-- **A field of non-zero degree against a seam meets no field horizontal on the collars.** -/
theorem not_homologous_of_degree_ne_zero (h : C.IsMatched d r) {k : Fin C.numSeams}
    {u v : M.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hu0 : ∀ x, u x ≠ 0)
    (hk : IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ x, v x ≠ 0) (hv2 : ∀ x ∈ C.seamRegion d 1, direction N.isFrame v x 2 = 0) :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) v u := fun huv =>
  hk ((N.degree_seamTurn_eq_of_homologous k hv hv0 hu hu0 huv).symm.trans
    (N.degree_seamTurn_eq_zero h k hv hv0 hv2))

/-- **Every structure has a field which is adapted to the seams or has degree across one.** -/
theorem exists_representative (h : C.IsMatched d r) {u : M.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ u' : M.Field, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ (∀ x, u' x ≠ 0) ∧
      SmoothEulerStructure.Homologous (𝓡 3) u u' ∧
      ((∀ x ∈ C.seamRegion d 1, direction N.isFrame u' x = direction N.isFrame N.field x) ∨
        ∃ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u' ≠ 0) := by
  by_cases hk : ∃ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0
  · exact ⟨u, hu, hu0, .of_isRelativeVectorField (isRelativeVectorField_of_contMDiff hu hu0),
      Or.inr hk⟩
  · push Not at hk
    obtain ⟨w, g, hw, hw0, -, -, -, hwu, hwd⟩ := N.exists_homologous_direction_eq h hu hu0 hk
    exact ⟨w, hw, hw0, hwu.symm, Or.inl hwd⟩

/-- **The representatives for a datum of the closed manifold.** -/
theorem exists_isEndField_representative (h : C.IsMatched d r) {nM : ℕ}
    {bM : Basis (Fin nM) ℤ M.H} (dM : M.Data bM) {u : M.Field}
    (hu : IsEndField dM.isFrame dM.endField u) :
    ∃ u' ∈ {v : M.Field |
        (∀ x ∈ C.seamRegion d 1, direction N.isFrame v x = direction N.isFrame N.field x) ∨
          ∃ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) v ≠ 0},
      IsEndField dM.isFrame dM.endField u' ∧ SmoothEulerStructure.Homologous (𝓡 3) u u' := by
  obtain ⟨u', hu', hu'0, huu', hA⟩ := N.exists_representative h hu.contMDiff hu.ne_zero
  exact ⟨u', hA,
    ⟨hu', hu'0, univ, isCompact_univ, fun x hx => absurd (mem_univ x) hx⟩, huu'⟩

/-- **No monopoles of the stretched form on long necks** in a structure of non-zero degree
against a seam. -/
theorem eventually_not_isMonopole_stretchedForm (h : C.IsMatched d r) {nM : ℕ}
    (bM : Basis (Fin nM) ℤ M.H) (x : Fin nM → ℝ)
    (hx : ∀ a l, (d a).periods l = bM.constr ℤ x (TorusManifold.mapH (C.incl a) (b a l)))
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z) {u : M.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun z => (⟨z, u z⟩ : TangentBundle (𝓡 3) M.carrier))
    (hu0 : ∀ z, u z ≠ 0) {k : Fin C.numSeams}
    (hk : IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0) :
    ∀ᶠ a : ℝ in atTop, ∀ c : Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame
        (isNeckProfile_cappedProfile a)),
      ¬ IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
          (frameTwoForm N.isFrame κ) κ (cappedProfile a)) c := by
  obtain ⟨F, hF, hFw, -, hFsum⟩ := h.exists_circleMaps bM x hx
  let θ : M.carrier → Fin 3 → ℝ := fun z i =>
    ∑ j, x j * angularForm (𝓡 3) (F j) z (fun _ => N.frame i z)
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ :=
    contMDiff_pi_space.2 fun i => ContMDiff.sum fun j _ =>
      (contDiff_const.mul contDiff_id).comp_contMDiff
        (contMDiff_angularForm_frame N.isFrame (hF j) i)
  have hθU : ∀ z ∈ C.seamRegion d 1, θ z = direction N.isFrame N.field z := fun z hz =>
    funext fun i => N.sum_angularForm_eq_direction hFsum hz i
  have hκ2 : ∀ z ∈ C.seamRegion d 1, κ z 2 = 0 := fun z hz => by
    simp [hκU z hz, N.isRotatedFlatRegion.direction_two z hz]
  filter_upwards [N.eventually_not_isMonopole_of_degree_ne_zero h hθ
    (fun i z => frameCurl_sum_angularForm N.isFrame hF (fun j => (hFw j).2.1) x i z) hθU hu hu0 hk
    (∫ z in (C.seamRegion d 1)ᶜ, ∑ i, κ z i ^ 2 ∂frameVolume N.frame)] with a ha c
  have hρ := isNeckProfile_cappedProfile a
  have hcomp : ∀ z i, stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
      (frameTwoForm N.isFrame κ) κ (cappedProfile a) z
        ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame (i + 1) z,
          stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame (i + 2) z] =
      κ z i := fun z i =>
    ((N.isCollar h).stretchedForm_apply_stretchFrame hρ hκ2
      (fun y _ l => frameTwoForm_apply_succ N.isFrame κ y l) z i).trans
      (frameTwoForm_apply_succ N.isFrame κ z i)
  refine ha _ c (fun z hz i => ?_) (fun i => ?_) (le_of_eq ?_)
  · rw [hcomp, hκU z hz, Pi.smul_apply, smul_eq_mul]
  · simp only [hcomp]
    have := SeibergWitten.isFiniteMeasure_frameVolume
      ((N.isCollar h).isLocalFrameOn_stretchFrame hρ)
    exact (((continuous_apply i).comp hκ.1.continuous)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · refine setIntegral_congr_fun (IsMatched.isOpen_seamRegion 1).measurableSet.compl
      fun z hz => ?_
    simp only [stretchedForm_apply, frameTwoForm_apply_succ, indicator_of_notMem hz, add_zero]

/-- **The empty lists.**  For a structure of non-zero degree against a seam, a family of fields
horizontal on the collars lists, for long necks, the monopoles of the stretched form. -/
theorem eventually_exists_list_of_degree_ne_zero (h : C.IsMatched d r) {nM : ℕ}
    (bM : Basis (Fin nM) ℤ M.H) (x : Fin nM → ℝ)
    (hx : ∀ a l, (d a).periods l = bM.constr ℤ x (TorusManifold.mapH (C.incl a) (b a l)))
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z) {Z : Type*}
    {v : Z → M.Field}
    (hv : ∀ z, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, v z y⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ z y, v z y ≠ 0)
    (hv2 : ∀ z, ∀ y ∈ C.seamRegion d 1, direction N.isFrame (v z) y 2 = 0)
    (σ : ℤ) (w : Z → ℤ) {u : M.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun z => (⟨z, u z⟩ : TangentBundle (𝓡 3) M.carrier))
    (hu0 : ∀ z, u z ≠ 0) {k : Fin C.numSeams}
    (hk : IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0) :
    ∀ᶠ a : ℝ in atTop, ∃ R : {z // SmoothEulerStructure.Homologous (𝓡 3) (v z) u} →
        Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)),
      (∀ z, IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          u (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile a)) (R z) ∧
        Function.Injective (linearization
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
          (fun y => ((R z).1 y).1.1) (fun y => ((R z).1 y).1.2)) ∧
        monopoleSign ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          u (R z) = σ * w z.1) ∧
      ∀ c, IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          u (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile a)) c →
        ∃! z, GaugeEquivalent
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          u c (R z) := by
  have hno : IsEmpty {z // SmoothEulerStructure.Homologous (𝓡 3) (v z) u} :=
    ⟨fun z => N.not_homologous_of_degree_ne_zero h hu hu0 hk (hv z.1) (hv0 z.1) (hv2 z.1) z.2⟩
  filter_upwards [N.eventually_not_isMonopole_stretchedForm h bM x hx hκ hκU hu hu0 hk]
    with a ha
  exact ⟨isEmptyElim, isEmptyElim, fun c hc => absurd hc (ha c)⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end
