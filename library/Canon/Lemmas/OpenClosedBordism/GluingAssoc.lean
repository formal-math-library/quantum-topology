/-
Associativity of gluing of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.OpenClosedBordism.GluingUnique

/-!
# Associativity of gluing of open-closed cobordisms

The gluing of `glue W₁ W₂` with `W₃` is also a gluing of `W₁` with `glue W₂ W₃`. The collar which
`W₂` gives to the outgoing end of `glue W₁ W₂` need not be the chosen one, so the inclusions are
corrected by a diffeomorphism `Φ` of `glue W₁ W₂` which carries the one collar to the other and
fixes the ends.

## Main results

* `OpenClosedBordism.exists_isGluing_glue_glue`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace OpenClosedBordism

variable {X Y Z T : CompactOrientedCurve} (W₁ : OpenClosedBordism X Y)
  (W₂ : OpenClosedBordism Y Z) (W₃ : OpenClosedBordism Z T)

/-- A point is on the part `t = 0` of a collar exactly when it is a value of the end. -/
theorem IsEndCollar.mem_seam_iff {N : CompactOrientedCurve} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    {e : N.carrier → W} {c : EuclideanHalfSpace 1 × N.carrier → W} (hc : IsEndCollar e c)
    (w : W) : w ∈ c '' {p | p.1.1 0 = 0} ↔ ∃ y, e y = w := by
  rw [image_zero_eq_range]
  simp only [mem_range, hc.2.2]

/-- The inclusions of two glued cobordisms meet exactly at the images of the common end. -/
theorem glueInl_eq_glueInr_iff_end (a : W₁.carrier) (b : W₂.carrier) :
    glueInl W₁ W₂ a = glueInr W₁ W₂ b ↔ ∃ y, a = W₁.outEnd y ∧ b = W₂.inEnd y := by
  rw [glueInl_eq_glueInr_iff]
  simp only [outCollar_zero, inCollar_zero]

variable (Φ : (glue W₁ W₂).carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ (glue W₁ W₂).carrier)
  (hout : ∀ z, Φ ((glue W₁ W₂).outEnd z) = (glue W₁ W₂).outEnd z)

/-- The comparison map of the second and third pieces into the triple gluing. -/
def assocMap : GlueCarrier W₂ W₃ → GlueCarrier (glue W₁ W₂) W₃ :=
  GluedSpace.desc (fun w => glueInl (glue W₁ W₂) W₃ (Φ (glueInr W₁ W₂ w)))
    (glueInr (glue W₁ W₂) W₃)
    fun z => (glueInl_eq_glueInr_iff_end (glue W₁ W₂) W₃ _ _).2 ⟨z, hout z, rfl⟩

include hout in
/-- The first piece stays off the outgoing end of the first gluing. -/
theorem glueInl_notMem_outSeam (a : W₁.carrier) :
    Φ (glueInl W₁ W₂ a) ∉ (glue W₁ W₂).outCollar '' {p | p.1.1 0 = 0} := by
  intro h
  obtain ⟨z, hz⟩ := ((glue W₁ W₂).isEndCollar_outCollar.mem_seam_iff _).1 h
  rw [← hout z] at hz
  obtain ⟨y, -, hy⟩ := (glueInl_eq_glueInr_iff_end W₁ W₂ _ _).1 (Φ.injective hz).symm
  exact Set.disjoint_left.1 W₂.disjoint_range ⟨_, W₂.inCollar_zero y⟩
    ⟨_, (W₂.outCollar_zero z).trans hy⟩

include hout in
/-- A point of the middle piece is on the outgoing end of the first gluing only if it is on its
own outgoing end. -/
theorem glueInr_notMem_outSeam {w : W₂.carrier} (hw : w ∉ W₂.outCollar '' {p | p.1.1 0 = 0}) :
    Φ (glueInr W₁ W₂ w) ∉ (glue W₁ W₂).outCollar '' {p | p.1.1 0 = 0} := by
  intro h
  obtain ⟨z, hz⟩ := ((glue W₁ W₂).isEndCollar_outCollar.mem_seam_iff _).1 h
  rw [← hout z] at hz
  exact hw ((W₂.isEndCollar_outCollar.mem_seam_iff _).2
    ⟨z, injective_glueInr W₁ W₂ (Φ.injective hz)⟩)

/-- The comparison map is injective. -/
theorem injective_assocMap : Injective (assocMap W₁ W₂ W₃ Φ hout) := by
  have key : ∀ (w : W₂.carrier) (w' : W₃.carrier),
      glueInl (glue W₁ W₂) W₃ (Φ (glueInr W₁ W₂ w)) = glueInr (glue W₁ W₂) W₃ w' →
        glueInl W₂ W₃ w = glueInr W₂ W₃ w' := by
    intro w w' h
    obtain ⟨z, hz, hz'⟩ := (glueInl_eq_glueInr_iff_end _ _ _ _).1 h
    rw [← hout z] at hz
    exact (glueInl_eq_glueInr_iff_end _ _ _ _).2
      ⟨z, injective_glueInr W₁ W₂ (Φ.injective hz), hz'⟩
  intro x x' h
  rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    rcases GluedSpace.exists_inl_or_inr x' with ⟨w', rfl⟩ | ⟨w', rfl⟩
  · exact congrArg (glueInl W₂ W₃)
      (injective_glueInr W₁ W₂ (Φ.injective (injective_glueInl (glue W₁ W₂) W₃ h)))
  · exact key w w' h
  · exact (key w' w h.symm).symm
  · exact congrArg (glueInr W₂ W₃) (injective_glueInr (glue W₁ W₂) W₃ h)

variable (hΦ : (glue W₁ W₂).orientation.Preserves (glue W₁ W₂).orientation Φ)

include hΦ in
/-- On the middle piece, off both of its ends, the comparison map is an orientation-preserving
local diffeomorphism. -/
theorem assocMap_middle (w : W₂.carrier) (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    (hw' : w ∉ W₂.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
        (glueInl W₂ W₃ w) ∧
      (glue W₂ W₃).orientation.PreservesAt (glue (glue W₁ W₂) W₃).orientation
        (assocMap W₁ W₂ W₃ Φ hout) (glueInl W₂ W₃ w) := by
  have hl := isLocalDiffeomorphAt_glueInl W₂ W₃ w hw'
  have hlo := (Classical.choose_spec (existsUnique_glueOrientation W₂ W₃)).1.1 w hw'
  have hi := isLocalDiffeomorphAt_glueInr W₁ W₂ w hw
  have hio := (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1.2 w hw
  have hk := isLocalDiffeomorphAt_glueInl (glue W₁ W₂) W₃ _
    (glueInr_notMem_outSeam W₁ W₂ Φ hout hw')
  have hko := (Classical.choose_spec (existsUnique_glueOrientation (glue W₁ W₂) W₃)).1.1 _
    (glueInr_notMem_outSeam W₁ W₂ Φ hout hw')
  have hiΦ : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (Φ ∘ glueInr W₁ W₂) w :=
    IsLocalDiffeomorphAt.comp quarterPlane (glue W₁ W₂).carrier hi (Φ.isLocalDiffeomorph _)
  have hki := IsLocalDiffeomorphAt.comp _ _ hiΦ hk
  have hμ : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
      (glueInl W₂ W₃ w) :=
    isLocalDiffeomorphAt_of_comp_right hl hki
  have hioΦ : W₂.orientation.PreservesAt (glue W₁ W₂).orientation (Φ ∘ glueInr W₁ W₂) w :=
    (hΦ _).comp hio ((Φ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
  refine ⟨hμ, hlo.of_comp_right ?_ (hμ.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))⟩
  exact Manifold.Orientation.PreservesAt.comp (f := Φ ∘ glueInr W₁ W₂)
    (g := show (glue W₁ W₂).carrier → (glue (glue W₁ W₂) W₃).carrier from
          glueInl (glue W₁ W₂) W₃) (x := w) hko hioΦ (hk.mdifferentiableAt (by simp)) (hiΦ.mdifferentiableAt (by simp))

/-- On the last piece, off its incoming end, the comparison map is an orientation-preserving
local diffeomorphism. -/
theorem assocMap_last (w : W₃.carrier) (hw : w ∉ W₃.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
        (glueInr W₂ W₃ w) ∧
      (glue W₂ W₃).orientation.PreservesAt (glue (glue W₁ W₂) W₃).orientation
        (assocMap W₁ W₂ W₃ Φ hout) (glueInr W₂ W₃ w) := by
  have hl := isLocalDiffeomorphAt_glueInr W₂ W₃ w hw
  have hk := isLocalDiffeomorphAt_glueInr (glue W₁ W₂) W₃ w hw
  have hμ : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
      (glueInr W₂ W₃ w) :=
    isLocalDiffeomorphAt_of_comp_right hl hk
  exact ⟨hμ, ((Classical.choose_spec (existsUnique_glueOrientation W₂ W₃)).1.2 w hw).of_comp_right
    ((Classical.choose_spec (existsUnique_glueOrientation (glue W₁ W₂) W₃)).1.2 w hw)
    (hμ.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩

variable {ε : ℝ} (hε : 0 < ε) (hnear : ∀ p : EuclideanHalfSpace 1 × Z.carrier,
  halfLineCoord p.1 < ε → Φ (glueInr W₁ W₂ (W₂.outCollar p)) = (glue W₁ W₂).outCollar p)

include hΦ hε hnear in
/-- At the seam of the middle and the last piece the comparison map is an orientation-preserving
local diffeomorphism. -/
theorem assocMap_seam (z : Z.carrier) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
        (glueInl W₂ W₃ (W₂.outEnd z)) ∧
      (glue W₂ W₃).orientation.PreservesAt (glue (glue W₁ W₂) W₃).orientation
        (assocMap W₁ W₂ W₃ Φ hout) (glueInl W₂ W₃ (W₂.outEnd z)) := by
  have hμ : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (assocMap W₁ W₂ W₃ Φ hout)
      (glueInl W₂ W₃ (W₂.outEnd z)) := by
    have key := isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorphAt_seamBicollar W₂ W₃ (0, z))
      (isLocalDiffeomorphAt_seamBicollar (glue W₁ W₂) W₃ (0, z))
      (ψ := assocMap W₁ W₂ W₃ Φ hout) (by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
          (show |((0 : ℝ), z).1| < ε by simpa using hε)] with u hu
        have hu' : |u.1| < ε := hu
        simp only [BordismB.seamBicollar]
        split_ifs with hs
        · show glueInl (glue W₁ W₂) W₃ (Φ (glueInr W₁ W₂ _)) = _
          rw [hnear _ (by
            rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)]
            exact (neg_le_abs u.1).trans_lt hu')]
        · rfl)
    simpa [BordismB.seamBicollar, outCollar_zero] using key
  refine ⟨hμ, Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    hμ ?_⟩
  have hγ : Continuous fun t : ℝ => glueInl W₂ W₃ (W₂.outCollar (halfLineMk t, z)) :=
    GluedSpace.continuous_inl.comp (W₂.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
  have hlim := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [outCollar_zero] at hlim
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (assocMap_middle W₁ W₂ W₃ Φ hout hΦ _ (W₂.outCollar_notMem_inSeam _) ?_).2
  rintro ⟨p, hp0, hp⟩
  obtain rfl := W₂.injective_outCollar hp
  have h1 : halfLineCoord (halfLineMk t) = 0 := hp0
  rw [halfLineCoord_mk_of_nonneg ht.le] at h1
  exact ht.ne' h1

omit Φ hout hΦ hε hnear in
/-- The gluing of `glue W₁ W₂` with `W₃` is a gluing of `W₁` with `glue W₂ W₃`. -/
theorem exists_isGluing_glue_glue :
    ∃ j₁ j₂, IsGluing W₁ (glue W₂ W₃) (glue (glue W₁ W₂) W₃) j₁ j₂ := by
  have hc : IsEndCollar (glue W₁ W₂).outEnd fun q => glueInr W₁ W₂ (W₂.outCollar q) :=
    ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (W₂.isLocalDiffeomorph_outCollar q)
        (isLocalDiffeomorphAt_glueInr W₁ W₂ _ (W₂.outCollar_notMem_inSeam q)),
      (injective_glueInr W₁ W₂).comp W₂.injective_outCollar,
      fun z => congrArg (glueInr W₁ W₂) (W₂.outCollar_zero z)⟩
  obtain ⟨Φ, ε, hε, hΦ, hin, hout, hnear⟩ := (glue W₁ W₂).exists_diffeomorph_outCollar hc
  let c : EuclideanHalfSpace 1 × Y.carrier → (glue W₂ W₃).carrier :=
    fun p => glueInl W₂ W₃ (W₂.inCollar p)
  have hc₂ : IsEndCollar (glue W₂ W₃).inEnd c :=
    ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (W₂.isLocalDiffeomorph_inCollar p)
        (isLocalDiffeomorphAt_glueInl W₂ W₃ _ (W₂.inCollar_notMem_outSeam p)),
      (injective_glueInl W₂ W₃).comp W₂.injective_inCollar,
      fun y => congrArg (glueInl W₂ W₃) (W₂.inCollar_zero y)⟩
  refine ⟨fun a => glueInl (glue W₁ W₂) W₃ (Φ (glueInl W₁ W₂ a)), assocMap W₁ W₂ W₃ Φ hout,
    ⟨W₁.outCollar, c, W₁.isEndCollar_outCollar, hc₂,
      ⟨GluedSpace.continuous_inl.comp (Φ.continuous.comp GluedSpace.continuous_inl),
      GluedSpace.continuous_desc _
        (GluedSpace.continuous_inl.comp (Φ.continuous.comp GluedSpace.continuous_inr))
        GluedSpace.continuous_inr⟩,
      ⟨(injective_glueInl _ _).comp (Φ.injective.comp (injective_glueInl _ _)),
        injective_assocMap W₁ W₂ W₃ Φ hout⟩,
      ⟨?_, ?_⟩, fun a ha => ?_, fun b hb => ?_, fun y => ?_,
      BordismB.isFaceCollar_of_compactSpace W₁.isLocalDiffeomorph_outCollar
        W₁.injective_outCollar,
      BordismB.isFaceCollar_of_compactSpace hc₂.1 hc₂.2.1⟩,
    fun x => congrArg (glueInl (glue W₁ W₂) W₃) (hin x), fun _ => rfl⟩
  · refine eq_univ_of_forall fun v => ?_
    rcases GluedSpace.exists_inl_or_inr v with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases GluedSpace.exists_inl_or_inr (Φ.symm u) with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨w, congrArg (glueInl (glue W₁ W₂) W₃)
          ((congrArg Φ hw.symm).trans (Φ.apply_symm_apply u))⟩
      · exact Or.inr ⟨glueInl W₂ W₃ w, congrArg (glueInl (glue W₁ W₂) W₃)
          ((congrArg Φ hw.symm).trans (Φ.apply_symm_apply u))⟩
    · exact Or.inr ⟨glueInr W₂ W₃ w, rfl⟩
  · intro a b
    constructor
    · intro h
      rcases GluedSpace.exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨y, hy, hy'⟩ := (glueInl_eq_glueInr_iff W₁ W₂ _ _).1
          (Φ.injective (injective_glueInl (glue W₁ W₂) W₃ h))
        exact ⟨y, hy, congrArg (glueInl W₂ W₃) hy'⟩
      · obtain ⟨z, hz, -⟩ := (glueInl_eq_glueInr_iff (glue W₁ W₂) W₃ _ _).1 h
        exact absurd ⟨(halfLineMk 0, z), by simp [halfLineMk], hz.symm⟩
          (glueInl_notMem_outSeam W₁ W₂ Φ hout a)
    · rintro ⟨y, rfl, rfl⟩
      exact congrArg (fun u => glueInl (glue W₁ W₂) W₃ (Φ u))
        ((glueInl_eq_glueInr_iff W₁ W₂ _ _).2 ⟨y, rfl, rfl⟩)
  · have hl := isLocalDiffeomorphAt_glueInl W₁ W₂ a ha
    have hlo := (Classical.choose_spec (existsUnique_glueOrientation W₁ W₂)).1.1 a ha
    have hk := isLocalDiffeomorphAt_glueInl (glue W₁ W₂) W₃ _
      (glueInl_notMem_outSeam W₁ W₂ Φ hout a)
    have hko := (Classical.choose_spec (existsUnique_glueOrientation (glue W₁ W₂) W₃)).1.1 _
      (glueInl_notMem_outSeam W₁ W₂ Φ hout a)
    have hlΦ : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (Φ ∘ glueInl W₁ W₂) a :=
      IsLocalDiffeomorphAt.comp quarterPlane (glue W₁ W₂).carrier hl (Φ.isLocalDiffeomorph _)
    have hloΦ : W₁.orientation.PreservesAt (glue W₁ W₂).orientation (Φ ∘ glueInl W₁ W₂) a :=
      (hΦ _).comp hlo ((Φ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
    exact ⟨IsLocalDiffeomorphAt.comp _ _ hlΦ hk,
      Manifold.Orientation.PreservesAt.comp (f := Φ ∘ glueInl W₁ W₂)
        (g := show (glue W₁ W₂).carrier → (glue (glue W₁ W₂) W₃).carrier from
          glueInl (glue W₁ W₂) W₃) (x := a) hko hloΦ (hk.mdifferentiableAt (by simp)) (hlΦ.mdifferentiableAt (by simp))⟩
  · rcases GluedSpace.exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₂.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (W₂.isEndCollar_outCollar.mem_seam_iff _).1 hw
        exact assocMap_seam W₁ W₂ W₃ Φ hout hΦ hε hnear z
      · refine assocMap_middle W₁ W₂ W₃ Φ hout hΦ w (fun h => hb ?_) hw
        obtain ⟨p, hp, rfl⟩ := h
        exact ⟨p, hp, rfl⟩
    · by_cases hw : w ∈ W₃.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (W₃.isEndCollar_inCollar.mem_seam_iff _).1 hw
        rw [show GluedSpace.inr W₂.outEnd W₃.inEnd (W₃.inEnd z) =
          glueInl W₂ W₃ (W₂.outEnd z) from ((glueInl_eq_glueInr_iff_end W₂ W₃ _ _).2
            ⟨z, rfl, rfl⟩).symm]
        exact assocMap_seam W₁ W₂ W₃ Φ hout hΦ hε hnear z
      · exact assocMap_last W₁ W₂ W₃ Φ hout w hw
  · have h0 : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞
        (fun u => glueInl (glue W₁ W₂) W₃ (Φ u))
        (BordismB.seamBicollar W₁.outCollar W₂.inCollar (glueInl W₁ W₂) (glueInr W₁ W₂)
          ((0 : ℝ), y)) := by
      simp only [BordismB.seamBicollar, le_refl]
      exact IsLocalDiffeomorphAt.comp quarterPlane (GlueCarrier (glue W₁ W₂) W₃)
        (Φ.isLocalDiffeomorph (glueInl W₁ W₂ (W₁.outCollar (halfLineMk (-0), y))))
        (isLocalDiffeomorphAt_glueInl (glue W₁ W₂) W₃ (Φ (glueInl W₁ W₂ _))
          (glueInl_notMem_outSeam W₁ W₂ Φ hout (W₁.outCollar (halfLineMk (-0), y))))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_seamBicollar W₁ W₂ (0, y)) h0)
      (Eventually.of_forall fun u => ?_)
    show glueInl (glue W₁ W₂) W₃ (Φ _) = _
    by_cases hu : u.1 ≤ 0
    · exact (congrArg (fun v => glueInl (glue W₁ W₂) W₃ (Φ v)) (if_pos hu)).trans (if_pos hu).symm
    · exact (congrArg (fun v => glueInl (glue W₁ W₂) W₃ (Φ v)) (if_neg hu)).trans (if_neg hu).symm

end OpenClosedBordism
