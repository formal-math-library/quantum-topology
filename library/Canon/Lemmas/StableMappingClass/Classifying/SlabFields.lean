/-
The vertical planes of a family of embedded surfaces.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Carrier
import Canon.Lemmas.StableMappingClass.Classifying.PlaneFields
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The vertical planes of a family of embedded surfaces

The images of the differentials of a family of embeddings of a surface form a field of planes over
the interior and the parameters, whose total space is the vertical bundle of the family swept out.
Two families of embeddings of one surface have continuously isomorphic fields.

## Main definitions

* `StableMappingClass.Classifying.IsSlabEmbedding.field`: the field of planes.
* `StableMappingClass.Classifying.IsSlabEmbedding.transport`: the isomorphism of two fields.
* `StableMappingClass.Classifying.IsSlabEmbedding.bundleHomeomorph`: the total space as the
  vertical bundle.

## Main results

* `StableMappingClass.Classifying.IsSlabEmbedding.isContinuousHom_comp_transport`
-/

open Set Filter Topology Function HigherBord CobordismProgram
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m l : ℕ}
  {a b : ℝ}

/-- The base of the fields: interior points and parameters. -/
abbrev SlabBase (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] (l : ℕ) :
    Type :=
  {p : S // p ∉ (𝓡∂ 2).boundary S} × ExtSimplex l

/-- The differential of a member at a point, in the coordinates of the total space. -/
def slabDifferential (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ) (z : SlabBase S l) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℝ) × (Fin 1 → ℝ) :=
  (oneTime n).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1)

variable [IsManifold (𝓡∂ 2) ∞ S] {g : S → ExtSimplex l → (Fin n → ℝ) × ℝ}
  {g' : S → ExtSimplex l → (Fin m → ℝ) × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differentials are injective. -/
theorem IsSlabEmbedding.injective_slabDifferential (hg : IsSlabEmbedding a b g)
    (z : SlabBase S l) : Injective (slabDifferential g z) :=
  (oneTime n).injective.comp (hg.immersion z.2 z.1.1)

/-- The points near a point at which a chart of it gives frames. -/
def chartDomain (z₀ : SlabBase S l) : Set (SlabBase S l) :=
  {z | z.1.1 ∈ (extChartAt (𝓡∂ 2) z₀.1.1).source ∧
    extChartAt (𝓡∂ 2) z₀.1.1 z.1.1 ∈ interior (extChartAt (𝓡∂ 2) z₀.1.1).target}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The chart domains are open. -/
theorem isOpen_chartDomain (z₀ : SlabBase S l) : IsOpen (chartDomain z₀) := by
  have h := (continuousOn_extChartAt (I := 𝓡∂ 2) z₀.1.1).isOpen_inter_preimage
    (isOpen_extChartAt_source z₀.1.1) (isOpen_interior (s := (extChartAt (𝓡∂ 2) z₀.1.1).target))
  exact h.preimage (continuous_subtype_val.comp continuous_fst)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point lies in its chart domain. -/
theorem mem_chartDomain (z₀ : SlabBase S l) : z₀ ∈ chartDomain z₀ :=
  ⟨mem_extChartAt_source z₀.1.1, ModelWithCorners.isInteriorPoint_iff.1
    (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right z₀.1.2)⟩

/-- The differential of the inverse chart of `z₀` at a point of its domain. -/
def chartFrame (z₀ z : SlabBase S l) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (extChartAt (𝓡∂ 2) z₀.1.1).symm
    (extChartAt (𝓡∂ 2) z₀.1.1 z.1.1)

/-- The frames of a chart are bijective. -/
theorem bijective_chartFrame {z₀ z : SlabBase S l} (hz : z ∈ chartDomain z₀) :
    Bijective (chartFrame z₀ z) := by
  have hr : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) z₀.1.1 z.1.1) :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hz.2) (extChartAt_target_subset_range _)
  obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ 2)
    (interior_subset hz.2)
  rw [mfderivWithin_of_mem_nhds hr] at he
  exact (congrArg Bijective (congrArg DFunLike.coe he)).mp e.bijective

/-- The differentials on the frames of a chart vary continuously. -/
theorem IsSlabEmbedding.continuousOn_slabDifferential_frame (hg : IsSlabEmbedding a b g)
    (z₀ : SlabBase S l) (u : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun z => slabDifferential g z (chartFrame z₀ z u)) (chartDomain z₀) := by
  obtain ⟨G, hG, hGg⟩ := hg.smooth
  set c := extChartAt (𝓡∂ 2) z₀.1.1 with hc
  set h : EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin 1 → ℝ) :=
    fun w => oneTime n (G (c.symm w.1, w.2)) with hh
  have hd : ContDiffOn ℝ ∞ h (interior c.target ×ˢ univ) := fun w hw =>
    ((oneTime n).contDiff.contDiffAt.comp w
      (contDiffAt_comp_extChartAt_symm hG z₀.1.1 hw.1 w.2)).contDiffWithinAt
  have hmaps : Continuous fun z : chartDomain z₀ => ((c z.1.1.1, z.1.2.1) :
      EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ)) :=
    ((continuousOn_extChartAt z₀.1.1).comp_continuous
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        fun z => z.2.1).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hf : Continuous fun z : chartDomain z₀ => fderiv ℝ h (c z.1.1.1, z.1.2.1) (u, 0) :=
    (ContinuousLinearMap.apply ℝ _ ((u, 0) : EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ))
      ).continuous.comp ((hd.continuousOn_fderiv_of_isOpen (isOpen_interior.prod isOpen_univ)
        (by simp)).comp_continuous hmaps fun z => ⟨z.2.2, trivial⟩)
  refine continuousOn_iff_continuous_domRestrict.2 (hf.congr fun ⟨z, hz⟩ => ?_)
  have hu : c z.1.1 ∈ interior c.target := hz.2
  have hinner : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => h (v, z.2.1))
      ((fderiv ℝ h (c z.1.1, z.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)) (c z.1.1) :=
    HasFDerivAt.comp (f := fun v => ((v, z.2.1) : EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ)))
      (g := h) (c z.1.1) (((hd.contDiffAt ((isOpen_interior.prod isOpen_univ).mem_nhds
        (mk_mem_prod hu (mem_univ z.2.1)))).differentiableAt (by simp)).hasFDerivAt)
      (hasFDerivAt_prodMk_left (c z.1.1) z.2.1)
  have hgd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 := by
    have : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ fun q => G (q, z.2.1) :=
      hG.comp (contMDiff_id.prodMk contMDiff_const)
    simpa [hGg] using (this.mdifferentiable (by simp)) z.1.1
  have hcs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) c.symm (c z.1.1) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z₀.1.1).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hu)).mdifferentiableAt (by simp)
  have hleft : c.symm (c z.1.1) = z.1.1 := c.left_inv hz.1
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, (Fin n → ℝ) × ℝ)
      (fun v => g (c.symm v) z.2) (c z.1.1)
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1).comp (chartFrame z₀ z)) :=
    HasMFDerivAt.comp (g := fun q => g q z.2) (c z.1.1) (by rw [hleft]; exact hgd.hasMFDerivAt)
      hcs.hasMFDerivAt
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => h (v, z.2.1))
      ((oneTime n).toContinuousLinearMap.comp ((mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ)
        (fun q => g q z.2) z.1.1).comp (chartFrame z₀ z))) (c z.1.1) := by
    refine ((oneTime n).toContinuousLinearMap.hasFDerivAt.comp (c z.1.1)
      (hasMFDerivAt_iff_hasFDerivAt.1 h1)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    simp [hh, hGg]
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => T u) (hinner.unique h2)

/-- **The field of vertical planes of a family of embeddings.** -/
def IsSlabEmbedding.field (hg : IsSlabEmbedding a b g) :
    PlaneField (SlabBase S l) ((Fin n → ℝ) × (Fin 1 → ℝ)) where
  plane z := LinearMap.range (slabDifferential g z).toLinearMap
  exists_frame z₀ := by
    refine ⟨chartDomain z₀,
      fun z => slabDifferential g z (chartFrame z₀ z (EuclideanSpace.single 0 1)),
      fun z => slabDifferential g z (chartFrame z₀ z (EuclideanSpace.single 1 1)),
      isOpen_chartDomain z₀, mem_chartDomain z₀, hg.continuousOn_slabDifferential_frame z₀ _,
      hg.continuousOn_slabDifferential_frame z₀ _, fun z hz => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun x y h => ?_,
      fun v hv => ?_⟩⟩
    · simp only [← map_smul, ← map_add] at h
      have h' := (injective_iff_map_eq_zero _).1 (bijective_chartFrame hz).1 _
        ((injective_iff_map_eq_zero _).1 (hg.injective_slabDifferential z) _ h)
      exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h',
        by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h'⟩
    · obtain ⟨w, rfl⟩ := hv
      obtain ⟨u, rfl⟩ := (bijective_chartFrame hz).2 w
      refine ⟨u 0, u 1, ?_⟩
      simp only [← map_smul, ← map_add]
      refine congrArg (fun w => slabDifferential g z (chartFrame z₀ z w)) ?_
      ext i
      fin_cases i <;> simp

/-- **The isomorphism of the fields of two families of embeddings of the surface.** -/
def IsSlabEmbedding.transport (hg : IsSlabEmbedding a b g) (hg' : IsSlabEmbedding a b g')
    (z : SlabBase S l) : hg.field.plane z ≃ₗ[ℝ] hg'.field.plane z :=
  (LinearEquiv.ofInjective (slabDifferential g z).toLinearMap
    (hg.injective_slabDifferential z)).symm.trans
    (LinearEquiv.ofInjective (slabDifferential g' z).toLinearMap
      (hg'.injective_slabDifferential z))

/-- The isomorphism matches the differentials. -/
theorem IsSlabEmbedding.transport_apply (hg : IsSlabEmbedding a b g)
    (hg' : IsSlabEmbedding a b g') (z : SlabBase S l) (u : EuclideanSpace ℝ (Fin 2)) :
    (hg.transport hg' z ⟨slabDifferential g z u, ⟨u, rfl⟩⟩ : (Fin m → ℝ) × (Fin 1 → ℝ)) =
      slabDifferential g' z u := by
  have e : (LinearEquiv.ofInjective (slabDifferential g z).toLinearMap
      (hg.injective_slabDifferential z)).symm ⟨slabDifferential g z u, ⟨u, rfl⟩⟩ = u := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  show ((LinearEquiv.ofInjective (slabDifferential g' z).toLinearMap
    (hg'.injective_slabDifferential z)) ((LinearEquiv.ofInjective (slabDifferential g z).toLinearMap
      (hg.injective_slabDifferential z)).symm ⟨slabDifferential g z u, ⟨u, rfl⟩⟩) :
        (Fin m → ℝ) × (Fin 1 → ℝ)) = _
  rw [e]
  rfl

/-- The isomorphism of fields is continuous. -/
theorem IsSlabEmbedding.continuous_transport (hg : IsSlabEmbedding a b g)
    (hg' : IsSlabEmbedding a b g') : Continuous fun z : hg.field.Point =>
      hg'.field.point z.1.1 (hg.transport hg' z.1.1 (hg.field.vector z)) := by
  refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set z₀ := x₀.1.1 with hz₀
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hO : IsOpen ((fun x : hg.field.Point => x.1.1) ⁻¹' chartDomain z₀) :=
    (isOpen_chartDomain z₀).preimage (continuous_fst.comp continuous_subtype_val)
  have hbase : ContinuousAt (fun x : hg.field.Point => x.1.1) x₀ :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hw : ∀ {k : ℕ} {f : S → ExtSimplex l → (Fin k → ℝ) × ℝ} (hf : IsSlabEmbedding a b f)
      (e : EuclideanSpace ℝ (Fin 2)), ContinuousAt
      (fun x : hg.field.Point => slabDifferential f x.1.1 (chartFrame z₀ x.1.1 e)) x₀ :=
    fun {k f} hf e => ContinuousAt.comp
      (g := fun z => slabDifferential f z (chartFrame z₀ z e))
      ((hf.continuousOn_slabDifferential_frame z₀ e).continuousAt
        ((isOpen_chartDomain z₀).mem_nhds (mem_chartDomain z₀))) hbase
  have hcoef : ∀ x : hg.field.Point, x.1.1 ∈ chartDomain z₀ →
      ∃ u : EuclideanSpace ℝ (Fin 2), x.1.2 = slabDifferential g x.1.1 (chartFrame z₀ x.1.1 u) :=
    fun x hx => by
      obtain ⟨w, hw⟩ := x.2
      obtain ⟨u, rfl⟩ := (bijective_chartFrame hx).2 w
      exact ⟨u, hw.symm⟩
  classical
  let u : hg.field.Point → EuclideanSpace ℝ (Fin 2) := fun x =>
    if hx : x.1.1 ∈ chartDomain z₀ then (hcoef x hx).choose else 0
  have hu : ∀ᶠ x in 𝓝 x₀, x.1.2 = slabDifferential g x.1.1 (chartFrame z₀ x.1.1 (u x)) :=
    eventually_of_mem (hO.mem_nhds (mem_chartDomain z₀)) fun x hx => by
      simp only [u, dif_pos (show x.1.1 ∈ chartDomain z₀ from hx)]
      exact (hcoef x hx).choose_spec
  have hsplit : ∀ (w : EuclideanSpace ℝ (Fin 2)), w = w 0 • e₀ + w 1 • e₁ := fun w => by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  obtain ⟨π, hπ⟩ := exists_pairDet_ne_zero
    (u := slabDifferential g z₀ (chartFrame z₀ z₀ e₀))
    (w := slabDifferential g z₀ (chartFrame z₀ z₀ e₁)) fun s t h => by
      simp only [← map_smul, ← map_add] at h
      have h' := (injective_iff_map_eq_zero _).1 (bijective_chartFrame (mem_chartDomain z₀)).1 _
        ((injective_iff_map_eq_zero _).1 (hg.injective_slabDifferential z₀) _ h)
      exact ⟨by simpa [e₀, e₁] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h',
        by simpa [e₀, e₁] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h'⟩
  obtain ⟨ha, hb⟩ := continuousAt_coefficients (v := fun x : hg.field.Point => x.1.2)
    (a := fun x => u x 0) (b := fun x => u x 1) (z := x₀) (hw hg e₀) (hw hg e₁)
    (continuous_snd.comp continuous_subtype_val).continuousAt hπ (hu.mono fun x hx => by
      simp only [← map_smul, ← map_add, ← hsplit]
      exact hx)
  refine ((ha.smul (hw hg' e₀)).add (hb.smul (hw hg' e₁))).congr_of_eventuallyEq
    (hu.mono fun x hx => ?_)
  have hv : hg.field.vector x =
      ⟨slabDifferential g x.1.1 (chartFrame z₀ x.1.1 (u x)), ⟨_, rfl⟩⟩ := Subtype.ext hx
  show (hg.transport hg' x.1.1 (hg.field.vector x) : (Fin m → ℝ) × (Fin 1 → ℝ)) = _
  rw [hv, hg.transport_apply hg']
  conv_lhs => rw [hsplit (u x)]
  simp only [map_add, map_smul]
  rfl

/-- Transporting a continuous field of linear maps. -/
theorem IsSlabEmbedding.isContinuousHom_comp_transport (hg : IsSlabEmbedding a b g)
    (hg' : IsSlabEmbedding a b g') {L : ∀ z, hg'.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : hg'.field.IsContinuousHom L) :
    hg.field.IsContinuousHom fun z => L z ∘ₗ (hg.transport hg' z).toLinearMap :=
  IsFinitary.comp (h := fun x : hg'.field.Point => L x.1.1 (hg'.field.vector x)) hL
    (hg.continuous_transport hg')

/-- Transporting a structure. -/
theorem IsSlabEmbedding.isStructure_comp_transport (hg : IsSlabEmbedding a b g)
    (hg' : IsSlabEmbedding a b g') {L : ∀ z, hg'.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : hg'.field.IsStructure L) :
    hg.field.IsStructure fun z => L z ∘ₗ (hg.transport hg' z).toLinearMap :=
  ⟨hg.isContinuousHom_comp_transport hg' hL.continuous,
    fun z => (hL.injective z).comp (hg.transport hg' z).injective, fun z v => by
      obtain ⟨w, hw⟩ := hL.complexJ_mem z (hg.transport hg' z v)
      exact ⟨(hg.transport hg' z).symm w, by simpa using hw⟩⟩

variable [CompactSpace S]

/-- The vertical space at a point is the plane of the field. -/
theorem IsSlabEmbedding.verticalSpace_slabPoint (hg : IsSlabEmbedding a b g) (z : SlabBase S l) :
    verticalSpace (slabCarrier g) (slabPoint g (z.1.1, z.2)) = hg.field.plane z :=
  Submodule.ext fun _ => verticalSpace_slabCarrier hg z.1.2 z.2

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The base parametrises the surfaces swept out. -/
theorem IsSlabEmbedding.isEmbedding_slabPoint (hg : IsSlabEmbedding a b g) :
    IsEmbedding fun z : SlabBase S l => slabPoint g (z.1.1, z.2) :=
  hg.isClosedEmbedding_slabPoint.isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)

omit [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] in
/-- The base is the space of the surfaces swept out. -/
theorem range_slabPoint_base (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ) :
    range (fun z : SlabBase S l => slabPoint g (z.1.1, z.2)) = slabCarrier g := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z.1.1, z.2), z.1.2, rfl⟩
  · rintro ⟨⟨p, s⟩, hp, rfl⟩
    exact ⟨(⟨p, hp⟩, s), rfl⟩

/-- The base as the space of the surfaces swept out. -/
def IsSlabEmbedding.baseHomeomorph (hg : IsSlabEmbedding a b g) : SlabBase S l ≃ₜ slabCarrier g :=
  hg.isEmbedding_slabPoint.toHomeomorph.trans (Homeomorph.setCongr (range_slabPoint_base g))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point over a point of the base. -/
theorem IsSlabEmbedding.baseHomeomorph_val (hg : IsSlabEmbedding a b g) (z : SlabBase S l) :
    (hg.baseHomeomorph z : Total n 1 l) = slabPoint g (z.1.1, z.2) :=
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point of the base over a point. -/
theorem IsSlabEmbedding.slabPoint_baseHomeomorph_symm (hg : IsSlabEmbedding a b g)
    (x : slabCarrier g) :
    slabPoint g ((hg.baseHomeomorph.symm x).1.1, (hg.baseHomeomorph.symm x).2) = x := by
  rw [← hg.baseHomeomorph_val, hg.baseHomeomorph.apply_symm_apply]

/-- A vertical vector lies in the plane over its point. -/
theorem IsSlabEmbedding.mem_plane_baseHomeomorph_symm (hg : IsSlabEmbedding a b g)
    (y : verticalBundle (slabCarrier g)) :
    y.1.2 ∈ hg.field.plane (hg.baseHomeomorph.symm ⟨y.1.1, y.2.1⟩) := by
  rw [← hg.verticalSpace_slabPoint, hg.slabPoint_baseHomeomorph_symm]
  exact y.2.2

/-- **The total space of the field is the vertical bundle.** -/
def IsSlabEmbedding.bundleHomeomorph (hg : IsSlabEmbedding a b g) :
    hg.field.Point ≃ₜ verticalBundle (slabCarrier g) where
  toFun x := ⟨(slabPoint g (x.1.1.1.1, x.1.1.2), x.1.2), ⟨(x.1.1.1.1, x.1.1.2), x.1.1.1.2, rfl⟩,
    (SetLike.ext_iff.1 (hg.verticalSpace_slabPoint x.1.1) x.1.2).2 x.2⟩
  invFun y := ⟨(hg.baseHomeomorph.symm ⟨y.1.1, y.2.1⟩, y.1.2),
    hg.mem_plane_baseHomeomorph_symm y⟩
  left_inv _ := Subtype.ext (Prod.ext (hg.baseHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)) rfl)
  right_inv y := Subtype.ext (Prod.ext
    (hg.slabPoint_baseHomeomorph_symm ⟨y.1.1, y.2.1⟩) rfl)
  continuous_toFun := ((hg.isEmbedding_slabPoint.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((hg.baseHomeomorph.symm.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

end StableMappingClass.Classifying
