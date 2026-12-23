import Canon.Other.Proofs.Lemmas.Manifold.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The closed disc as a collared manifold

`CollaredDisc` is the closed unit disc of the complex plane, as a manifold on the model
`ℝ × [0, ∞)` of collared surfaces. Its atlas comes from two pieces: the open disc, and the collar
`Circle × [0, ∞)` given by `(u, s) ↦ (1 - collarProfile s) • u`.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology Metric

noncomputable section

namespace Canon.Manifold

/-- The closed unit disc of the complex plane, with boundary collared by the circle. -/
def CollaredDisc : Type :=
  {z : ℂ // ‖z‖ ≤ 1}

namespace CollaredDisc

instance : TopologicalSpace CollaredDisc :=
  inferInstanceAs (TopologicalSpace {z : ℂ // ‖z‖ ≤ 1})

instance : T2Space CollaredDisc :=
  inferInstanceAs (T2Space {z : ℂ // ‖z‖ ≤ 1})

instance : CompactSpace CollaredDisc :=
  isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_le continuous_norm continuous_const) fun _ hz ↦ mem_closedBall_zero_iff.2 hz)

/-- The inclusion of the disc into the plane. -/
def val (z : CollaredDisc) : ℂ :=
  Subtype.val z

theorem norm_val_le (z : CollaredDisc) : ‖val z‖ ≤ 1 :=
  Subtype.property z

theorem val_injective : Injective val :=
  Subtype.val_injective

theorem continuous_val : Continuous val :=
  continuous_subtype_val

theorem isEmbedding_val : IsEmbedding val :=
  IsEmbedding.subtypeVal

/-- A map into the plane which is an open embedding and sends exactly a given open set into the
disc restricts to an open embedding into the disc. -/
theorem isOpenEmbedding_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {g : B → ℂ}
    {i : A → B} {f : A → CollaredDisc} (hg : IsOpenEmbedding g) (hi : IsEmbedding i)
    (hgi : val ∘ f = g ∘ i) (hrange : ∀ b, ‖g b‖ ≤ 1 → b ∈ range i) : IsOpenEmbedding f := by
  have hf : IsEmbedding f := by
    refine (IsEmbedding.of_comp_iff isEmbedding_val).1 ?_
    rw [hgi]
    exact hg.isEmbedding.comp hi
  refine ⟨hf, ?_⟩
  have : range f = val ⁻¹' range g := by
    ext z
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact ⟨i a, (congrFun hgi a).symm⟩
    · obtain ⟨a, rfl⟩ := hrange b (hb ▸ z.norm_val_le)
      exact ⟨a, val_injective ((congrFun hgi a).trans hb)⟩
  rw [this]
  exact hg.isOpen_range.preimage continuous_val

/-! ### The collar -/

theorem one_sub_collarProfile_pos (t : ℝ) : 0 < 1 - collarProfile t := by
  linarith [collarProfile_lt_half t]

/-- The extension of the collar to a map of `Circle × ℝ` onto the outside of the disc of radius
one half. -/
def planeCollar (p : Circle × ℝ) : ℂ :=
  (1 - collarProfile p.2) • (p.1 : ℂ)

theorem norm_planeCollar (p : Circle × ℝ) : ‖planeCollar p‖ = 1 - collarProfile p.2 := by
  rw [planeCollar, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (one_sub_collarProfile_pos _)]

theorem contMDiff_planeCollar : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ planeCollar := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact ((contMDiff_const.sub (contDiff_collarProfile.contMDiff.comp contMDiff_snd)).smul
    (contMDiff_coe_sphere.comp contMDiff_fst))

/-- The direction of a non-zero complex number. -/
def direction (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨‖z‖⁻¹ • z, by simp [Submonoid.unitSphere, h]⟩

theorem coe_direction {z : ℂ} (h : z ≠ 0) : (direction z : ℂ) = ‖z‖⁻¹ • z := by
  simp [direction, h]

theorem contMDiffOn_direction : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ direction {0}ᶜ := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let U : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : U ↦ ‖(z : ℂ)‖⁻¹ • (z : ℂ) := fun z ↦
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun z : U ↦ direction z :=
    (hU.codRestrict_sphere fun z ↦ by
      simp [show (z : ℂ) ≠ 0 from z.2]).congr fun z ↦ Circle.ext (coe_direction z.2)
  exact fun z hz ↦ (contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)).contMDiffWithinAt

/-- The extended collar is a diffeomorphism onto the outside of the disc of radius one half. -/
theorem isLocalDiffeomorph_planeCollar :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ planeCollar := fun p ↦ by
  have hne {z : ℂ} (hz : 1 / 2 < ‖z‖) : z ≠ 0 := fun h ↦ by norm_num [h] at hz
  exact ⟨{ toFun := planeCollar
           invFun := fun z ↦ (direction z, collarProfileInv (1 - ‖z‖))
           source := univ
           target := {z | 1 / 2 < ‖z‖}
           map_source' := fun q _ ↦ by
             rw [mem_ofPred_eq, norm_planeCollar]
             linarith [collarProfile_lt_half q.2]
           map_target' := fun _ _ ↦ mem_univ _
           left_inv' := fun q _ ↦ by
             have h := one_sub_collarProfile_pos q.2
             refine Prod.ext (Circle.ext ?_) ?_
             · have h' : planeCollar q ≠ 0 := by
                 rw [← norm_pos_iff, norm_planeCollar]
                 exact h
               rw [coe_direction h', norm_planeCollar, planeCollar, inv_smul_smul₀ h.ne']
             · rw [norm_planeCollar, sub_sub_cancel, collarProfileInv_profile]
           right_inv' := fun z hz ↦ by
             rw [planeCollar, coe_direction (hne hz),
               collarProfile_profileInv (by have : 1 / 2 < ‖z‖ := hz; linarith), sub_sub_cancel,
               smul_inv_smul₀ (norm_ne_zero_iff.2 (hne hz))]
           open_source := isOpen_univ
           open_target := isOpen_lt continuous_const continuous_norm
           contMDiffOn_toFun := contMDiff_planeCollar.contMDiffOn
           contMDiffOn_invFun := by
             refine (contMDiffOn_direction.mono fun z hz ↦ hne hz).prodMk ?_
             exact (contDiffOn_collarProfileInv.comp
               ((contDiff_const (c := (1 : ℝ))).contDiffOn.sub fun z hz ↦
                 (contDiffAt_norm ℝ (hne hz)).contDiffWithinAt)
               fun z (hz : 1 / 2 < ‖z‖) ↦ show 1 - ‖z‖ < 1 / 2 by linarith).contMDiffOn },
    mem_univ p, fun _ _ ↦ rfl⟩

theorem injective_planeCollar : Injective planeCollar := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_planeCollar, norm_planeCollar, sub_right_inj] at hn
  have h₂ : p.2 = q.2 := strictMono_collarProfile.injective hn
  refine Prod.ext (Circle.ext ?_) h₂
  rw [planeCollar, planeCollar, h₂] at h
  exact smul_right_injective ℂ (one_sub_collarProfile_pos q.2).ne' h

theorem norm_planeCollar_le_iff {p : Circle × ℝ} : ‖planeCollar p‖ ≤ 1 ↔ 0 ≤ p.2 := by
  rw [norm_planeCollar, sub_le_self_iff]
  conv_lhs => rw [← collarProfile_zero]
  exact strictMono_collarProfile.le_iff_le

/-- The collar of the boundary circle: the point at distance `collarProfile s` from the boundary
in the direction `u`. -/
def collar (p : Circle × EuclideanHalfSpace 1) : CollaredDisc :=
  ⟨planeCollar (p.1, halfLineCoord p.2),
    norm_planeCollar_le_iff.2 (halfLineCoord_nonneg p.2)⟩

theorem val_collar (p : Circle × EuclideanHalfSpace 1) :
    val (collar p) = planeCollar (p.1, halfLineCoord p.2) :=
  rfl

theorem isOpenEmbedding_collar : IsOpenEmbedding collar := by
  refine isOpenEmbedding_mk (i := Prod.map id halfLineCoord)
    (isLocalDiffeomorph_planeCollar.isOpenEmbedding injective_planeCollar) ?_ rfl fun q hq ↦ ?_
  · refine IsEmbedding.id.prodMap (.of_comp continuous_halfLineCoord continuous_halfLineMk ?_)
    convert IsEmbedding.id
    exact funext halfLineMk_coord
  · exact ⟨(q.1, halfLineMk q.2),
      Prod.ext rfl ((halfLineCoord_mk _).trans (max_eq_left (norm_planeCollar_le_iff.1 hq)))⟩

/-! ### The open disc -/

/-- The linear identification of `ℝ¹ × ℝ` with the plane. -/
def planeEquiv : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] ℂ :=
  (((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans Complex.equivRealProdCLM.symm

/-- The open upper half-plane, carried onto the open disc. -/
def inner (p : CollarGluing.strip (EuclideanSpace ℝ (Fin 1))) : CollaredDisc :=
  ⟨OpenPartialHomeomorph.univUnitBall (planeEquiv (CollarGluing.stripLog p)), by
    have := OpenPartialHomeomorph.univUnitBall.map_source
      (mem_univ (planeEquiv (CollarGluing.stripLog p)))
    exact (mem_ball_zero_iff.1 this).le⟩

/-- The map of the open upper half-plane onto the open disc, read in the plane. -/
theorem isLocalDiffeomorph_val_inner :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (val ∘ inner) := fun p ↦ by
  have hball : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (planeEquiv (CollarGluing.stripLog p)) :=
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  refine ((CollarGluing.isLocalDiffeomorph_stripLog (J := 𝓡 1) p).comp _ _ ?_).comp _ _ hball
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact planeEquiv.toDiffeomorph.isLocalDiffeomorph _

theorem injective_val_inner : Injective (val ∘ inner) := fun _ _ h ↦
  CollarGluing.stripLog_injective <| planeEquiv.injective <|
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h

theorem isOpenEmbedding_inner : IsOpenEmbedding inner :=
  isOpenEmbedding_mk (i := id)
    (isLocalDiffeomorph_val_inner.isOpenEmbedding injective_val_inner) IsEmbedding.id rfl
    fun b _ ↦ ⟨b, rfl⟩

theorem exists_inner_eq {z : CollaredDisc} (hz : ‖val z‖ < 1) : ∃ p, inner p = z := by
  obtain ⟨p, hp⟩ := CollarGluing.stripLog_surjective
    (planeEquiv.symm (OpenPartialHomeomorph.univUnitBall.symm (val z)))
  refine ⟨p, val_injective ?_⟩
  show OpenPartialHomeomorph.univUnitBall (planeEquiv (CollarGluing.stripLog p)) = val z
  rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  exact OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hz)

theorem norm_val_inner_lt (p : CollarGluing.strip (EuclideanSpace ℝ (Fin 1))) :
    ‖val (inner p)‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))

theorem exists_collar_eq {z : CollaredDisc} (hz : 1 / 2 < ‖val z‖) : ∃ p, collar p = z := by
  have hne : val z ≠ 0 := fun h ↦ by norm_num [h] at hz
  have hlt : 1 - ‖val z‖ < 1 / 2 := by linarith
  refine ⟨(direction (val z), halfLineMk (collarProfileInv (1 - ‖val z‖))), val_injective ?_⟩
  rw [val_collar, halfLineCoord_mk,
    max_eq_left (collarProfileInv_nonneg (by linarith [z.norm_val_le]) hlt), planeCollar,
    coe_direction hne, collarProfile_profileInv hlt, sub_sub_cancel,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]

/-! ### The smooth structure -/

/-- The two pieces of the disc. -/
def cover : CollarGluing.strip (EuclideanSpace ℝ (Fin 1)) ⊕ Circle × EuclideanHalfSpace 1 →
    CollaredDisc :=
  Sum.elim inner collar

theorem isLocalHomeomorph_cover : IsLocalHomeomorph cover := by
  intro x
  rcases x with p | p
  · have h : IsLocalHomeomorphOn (cover ∘ Sum.inl) univ :=
      isOpenEmbedding_inner.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩
  · have h : IsLocalHomeomorphOn (cover ∘ Sum.inr) univ :=
      isOpenEmbedding_collar.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩

theorem surjective_cover : Surjective cover := fun z ↦ by
  rcases lt_or_ge ‖val z‖ 1 with hz | hz
  · obtain ⟨p, hp⟩ := exists_inner_eq hz
    exact ⟨.inl p, hp⟩
  · obtain ⟨p, hp⟩ := exists_collar_eq (z := z) (by linarith)
    exact ⟨.inr p, hp⟩

theorem isLocalDiffeomorphAt_val_collar {p : Circle × EuclideanHalfSpace 1}
    (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (val ∘ collar) p :=
  (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorphAt_halfLineCoord hp)).comp _ _ (isLocalDiffeomorph_planeCollar _)

theorem hasSmoothLifts_cover : HasSmoothLifts ((𝓡 1).prod (𝓡∂ 1)) ∞ cover := by
  refine HasSmoothLifts.sumElim isOpenEmbedding_inner.injective.hasSmoothLifts
    isOpenEmbedding_collar.injective.hasSmoothLifts fun q p h ↦ ?_
  have hq : 0 < halfLineCoord q.2 := by
    by_contra hq
    have h₁ := norm_val_inner_lt p
    rw [← h, val_collar, norm_planeCollar, le_antisymm (not_lt.1 hq) (halfLineCoord_nonneg _),
      collarProfile_zero] at h₁
    norm_num at h₁
  have hv := congrArg val h
  have h₁ := isLocalDiffeomorph_val_inner p
  have h₂ := h₁.localInverse_isLocalDiffeomorphAt
  rw [show (val ∘ inner) p = (val ∘ collar) q from hv.symm] at h₂
  have hsrc : (val ∘ collar) q ∈ h₁.localInverse.source := by
    rw [show (val ∘ collar) q = (val ∘ inner) p from hv]
    exact h₁.localInverse_mem_source
  refine ⟨h₁.localInverse ∘ val ∘ collar,
    (isLocalDiffeomorphAt_val_collar hq).comp _ _ h₂, ?_, ?_⟩
  · refine injective_val_inner ?_
    exact (h₁.localInverse_right_inv hsrc).trans hv
  · filter_upwards [(continuous_val.comp isOpenEmbedding_collar.continuous).continuousAt
      |>.preimage_mem_nhds (h₁.localInverse.open_source.mem_nhds hsrc)] with z hz
    exact val_injective (h₁.localInverse_right_inv hz)

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
    CollaredDisc :=
  isLocalHomeomorph_cover.chartedSpace surjective_cover

instance : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ CollaredDisc :=
  hasSmoothLifts_cover.isManifold isLocalHomeomorph_cover surjective_cover

theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ cover :=
  hasSmoothLifts_cover.isLocalDiffeomorph isLocalHomeomorph_cover surjective_cover

theorem isLocalDiffeomorph_inner :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ inner := fun p ↦
  (isLocalDiffeomorph_inl (M' := Circle × EuclideanHalfSpace 1) p).comp _ _
    (isLocalDiffeomorph_cover _)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ collar := fun p ↦
  (isLocalDiffeomorph_inr (M' := CollarGluing.strip (EuclideanSpace ℝ (Fin 1))) p).comp _ _
    (isLocalDiffeomorph_cover _)

theorem contMDiff_val : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ val := fun z ↦ by
  obtain ⟨p | p, rfl⟩ := surjective_cover z
  · exact (isLocalDiffeomorph_inner p).contMDiffAt_comp_iff_o.1
      (isLocalDiffeomorph_val_inner p).contMDiffAt
  · exact (isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1
      ((contMDiff_planeCollar.comp
        (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd))) p)

/-- In the open disc the inclusion into the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {z : CollaredDisc} (hz : ‖val z‖ < 1) :
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ val z := by
  obtain ⟨p, rfl⟩ := exists_inner_eq hz
  exact (isLocalDiffeomorph_inner p).of_comp_right (isLocalDiffeomorph_val_inner p)

theorem isInteriorPoint_of_norm_lt {z : CollaredDisc} (hz : ‖val z‖ < 1) :
    ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint z :=
  ((isLocalDiffeomorphAt_val hz).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint

theorem norm_val_collar_eq_one_iff {p : Circle × EuclideanHalfSpace 1} :
    ‖val (collar p)‖ = 1 ↔ p.2 = 0 := by
  rw [val_collar, norm_planeCollar, sub_eq_self]
  dsimp only
  rw [← collarProfile_zero, strictMono_collarProfile.injective.eq_iff, halfLineCoord_eq_zero]

/-- The boundary of the disc is the zero section of the collar. -/
theorem boundary_eq :
    ((𝓡 1).prod (𝓡∂ 1)).boundary CollaredDisc = collar '' {p | p.2 = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h : ¬‖val z‖ < 1 := fun h ↦ ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
      _).1 (isInteriorPoint_of_norm_lt h)) hz
    obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by linarith)
    exact ⟨p, norm_val_collar_eq_one_iff.1 (le_antisymm (norm_val_le _) (not_lt.1 h)), rfl⟩
  · rintro ⟨⟨u, s⟩, hs, rfl⟩
    refine ((isLocalDiffeomorph_collar (u, s)).isBoundaryPoint_iff (by simp)).1 ?_
    have : (u, s) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × EuclideanHalfSpace 1) := by
      rw [boundary_prod_halfLine]
      exact halfLineCoord_eq_zero.2 hs
    exact this

theorem setOf_norm_val_eq_one :
    {z | ‖val z‖ = 1} = collar '' {p | p.2 = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by rw [show ‖val z‖ = 1 from hz]; norm_num)
    exact ⟨p, norm_val_collar_eq_one_iff.1 hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact norm_val_collar_eq_one_iff.2 hp

end CollaredDisc

end Canon.Manifold
