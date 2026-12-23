import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Existence of surgery on framed links

In a closed oriented three-manifold the complement of a framed link, glued to the union of its
tubes by the exchange of the two circles, is a closed oriented manifold got by surgery on the link.

## Main results

* `Canon.IsFramedLinkTubes.exists_gluing`: the same with any model, boundary allowed;
* `Canon.IsFramedLinkTubes.exists_isFramedSurgery`
-/

noncomputable section

open Topology Set Function Filter Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

namespace TubeGluing

open Canon.UnknotTube (V)

/-- The coordinates of the solid torus are a local diffeomorphism. -/
theorem isLocalDiffeomorph_solidTorusCoord :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ solidTorusCoord := fun v =>
  (UnknotTube.splitEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _
    (SolidTorus.isLocalDiffeomorph_cover (UnknotTube.splitEquiv v))

/-- The exchange, lifted to the coordinates near the point `(0, 1, 0)`. -/
def lift (v : V) : V :=
  UnknotTube.splitEquiv.symm ((Complex.log (⟨v 1, v 2⟩ : ℂ)).im,
    Complex.exp (((Complex.log (⟨v 1, v 2⟩ : ℂ)).re : ℂ) + (v 0 : ℝ) * Complex.I))

/-- The point about which the lift is taken. -/
def basePoint : V := !₂[0, 1, 0]

theorem lift_basePoint : lift basePoint = basePoint := by
  have e : (⟨basePoint 1, basePoint 2⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp [basePoint]
  rw [lift, e]
  ext i
  fin_cases i <;> simp [basePoint, UnknotTube.splitEquiv]

/-- Off the core the exchange is the lift in coordinates. -/
theorem exchangeCircles_solidTorusCoord (v : V) (hv : (⟨v 1, v 2⟩ : ℂ) ≠ 0) :
    exchangeCircles (solidTorusCoord v) = solidTorusCoord (lift v) := by
  have e : (Complex.log (⟨v 1, v 2⟩ : ℂ)).re = Real.log ‖(⟨v 1, v 2⟩ : ℂ)‖ := Complex.log_re _
  refine Prod.ext ?_ ?_
  · simp [exchangeCircles, solidTorusCoord, lift, UnknotTube.splitEquiv, Complex.log_im]
  · simp only [exchangeCircles, solidTorusCoord, lift, UnknotTube.splitEquiv]
    rw [Complex.exp_add, e, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hv),
      ← Circle.coe_exp]
    apply Complex.ext <;> simp

/-- At the base point the lift has Jacobian `-1`. -/
theorem exists_hasFDerivAt_lift :
    ∃ D : V →L[ℝ] V, HasFDerivAt lift D basePoint ∧ LinearMap.det D.toLinearMap < 0 := by
  let C : V →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ)
  let P : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨(UnknotTube.splitEquiv.symm : ℝ × ℂ →L[ℝ] V).comp
    ((Complex.imCLM.comp C).prod
      (Complex.ofRealCLM.comp (Complex.reCLM.comp C) +
        (Complex.ofRealCLM.comp P).smulRight Complex.I)), ?_, ?_⟩
  · have h1 : C basePoint = 1 := by
      apply Complex.ext <;> simp [C, basePoint, UnknotTube.splitEquiv]
    have hlog : HasFDerivAt (fun v : V => Complex.log (C v)) C basePoint := by
      have h : HasFDerivAt Complex.log _ (C basePoint) :=
        (Complex.hasStrictDerivAt_log (x := C basePoint) (by rw [h1]; simp)).hasDerivAt.hasFDerivAt
          |>.restrictScalars ℝ
      refine (h.comp basePoint C.hasFDerivAt).congr_fderiv ?_
      ext v
      simp [h1]
    have hB : HasFDerivAt (fun v : V => Complex.exp (((Complex.log (C v)).re : ℂ) +
        ((v 0 : ℝ) : ℂ) * Complex.I))
        (Complex.ofRealCLM.comp (Complex.reCLM.comp C) +
          (Complex.ofRealCLM.comp P).smulRight Complex.I) basePoint := by
      have hre : HasFDerivAt (fun v : V => ((Complex.log (C v)).re : ℂ))
          (Complex.ofRealCLM.comp (Complex.reCLM.comp C)) basePoint :=
        Complex.ofRealCLM.hasFDerivAt.comp _ (Complex.reCLM.hasFDerivAt.comp _ hlog)
      have him : HasFDerivAt (fun v : V => ((v 0 : ℝ) : ℂ) * Complex.I)
          ((Complex.ofRealCLM.comp P).smulRight Complex.I) basePoint :=
        ((Complex.ofRealCLM.comp P).smulRight Complex.I).hasFDerivAt.congr_of_eventuallyEq
          (.of_forall fun v => by simp [P])
      exact (hre.add him).cexp.congr_fderiv (by
        simp only [Pi.add_apply, h1]; simp [basePoint])
    exact UnknotTube.splitEquiv.symm.hasFDerivAt.comp basePoint
      ((Complex.imCLM.hasFDerivAt.comp _ hlog).prodMk hB)
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, C, P, UnknotTube.splitEquiv]

/-- Read in coordinates, the exchange reverses the orientation at the base point. -/
theorem preservesOrientationAt_lift :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) lift basePoint := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_lift
  have hd : differential (𝓡 3) (𝓡 3) lift basePoint = D := hD.hasMFDerivAt.mfderiv
  have hb : Bijective (differential (𝓡 3) (𝓡 3) lift basePoint) := by
    rw [hd]; exact (LinearMap.equivOfDetNeZero D.toLinearMap hdet.ne).bijective
  refine (preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
  unfold PreservesOrientationAt at h
  rw [hd, lift_basePoint] at h
  exact hdet.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {ι : Type*} {τ : ι → Circle × ℂ → M}

/-- All tubes as one map. -/
def allTubes (τ : ι → Circle × ℂ → M) (p : ι × (Circle × ℂ)) : M := τ p.1 p.2

/-- The exchange of circles inside every tube. -/
def exchange (τ : ι → Circle × ℂ → M) : M → M :=
  Function.extend (allTubes τ) (fun p => τ p.1 (exchangeCircles p.2)) id

/-- The tubes without their cores. -/
def punctured (τ : ι → Circle × ℂ → M) : Set M := ⋃ i, τ i '' {p | p.2 ≠ 0}

variable (h : IsFramedLinkTubes o τ)
include h

theorem injective_allTubes : Injective (allTubes τ) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ e
  by_cases hij : i = j
  · subst hij
    exact congrArg (Prod.mk i) ((h.tube i).isOpenEmbedding.injective e)
  · exact absurd e fun e => Set.disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, e.symm⟩

theorem exchange_apply (i : ι) (p : Circle × ℂ) : exchange τ (τ i p) = τ i (exchangeCircles p) :=
  (injective_allTubes h).extend_apply _ _ (i, p)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] h in
theorem tube_mem_punctured {i : ι} {p : Circle × ℂ} (hp : p.2 ≠ 0) : τ i p ∈ punctured τ :=
  mem_iUnion.2 ⟨i, p, hp, rfl⟩

theorem isOpen_punctured : IsOpen (punctured τ) :=
  isOpen_iUnion fun i => (h.tube i).isOpenEmbedding.isOpenMap _
    (isOpen_ne.preimage continuous_snd)

theorem punctured_subset : punctured τ ⊆ (⋃ i, coreCircle (τ i))ᶜ := by
  intro q hq hc
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
  have e := injective_allTubes h (a₁ := (j, (z, 0))) (a₂ := (i, p)) hz
  exact hp (congrArg (fun x : ι × (Circle × ℂ) => x.2.2) e).symm

theorem exchange_mem {q : M} (hq : q ∈ punctured τ) : exchange τ q ∈ punctured τ := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  rw [exchange_apply h]
  exact tube_mem_punctured (exchangeCircles_snd_ne_zero hp)

theorem exchange_exchange {q : M} (hq : q ∈ punctured τ) : exchange τ (exchange τ q) = q := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  rw [exchange_apply h, exchange_apply h, exchangeCircles_exchangeCircles hp]

theorem isLocalDiffeomorphAt_exchange {q : M} (hq : q ∈ punctured τ) :
    IsLocalDiffeomorphAt J J ∞ (exchange τ) q := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  refine ((h.tube i).isLocalDiffeomorph p).of_comp_right ?_
  rw [show exchange τ ∘ τ i = τ i ∘ exchangeCircles from funext (exchange_apply h i)]
  exact (isLocalDiffeomorphAt_exchangeCircles hp).comp _ _ ((h.tube i).isLocalDiffeomorph _)

/-- The exchange reverses the orientation on the punctured tubes. -/
theorem preservesOrientationAt_exchange {q : M} (hq : q ∈ punctured τ) :
    PreservesOrientationAt (-o) o (exchange τ) q := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  have hsub : τ i '' {p | p.2 ≠ 0} ⊆ punctured τ := fun q hq => mem_iUnion.2 ⟨i, hq⟩
  have hs : IsPreconnected (τ i '' {p : Circle × ℂ | p.2 ≠ 0}) := by
    refine IsPreconnected.image ?_ _ (h.tube i).isOpenEmbedding.continuous.continuousOn
    rw [show {p : Circle × ℂ | p.2 ≠ 0} = (univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ) by ext; simp]
    exact isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).2
  have hS : (solidTorusCoord basePoint).2 = 1 := by
    apply Complex.ext <;> simp [solidTorusCoord, basePoint]
  refine PreservesOrientationAt.of_isPreconnected (x := τ i (solidTorusCoord basePoint)) hs
    (fun y hy => (isLocalDiffeomorphAt_exchange h (hsub hy)).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (isLocalDiffeomorphAt_exchange h (hsub hy)) (by simp))
    ⟨_, by simp [hS], rfl⟩ ?_ ⟨p, hp, rfl⟩
  have hT := (h.tube i).preservesOrientationAt_coord
  have hTd : ∀ v, MDifferentiableAt (𝓡 3) J (τ i ∘ solidTorusCoord) v := fun v =>
    (((isLocalDiffeomorph_solidTorusCoord v).comp _ _
      ((h.tube i).isLocalDiffeomorph _))).mdifferentiableAt (by simp)
  obtain ⟨D, hD, -⟩ := exists_hasFDerivAt_lift
  have hLd : MDifferentiableAt (𝓡 3) (𝓡 3) lift basePoint :=
    hD.differentiableAt.mdifferentiableAt
  have hc : PreservesOrientationAt (standardOrientation 3) (-o)
      ((τ i ∘ solidTorusCoord) ∘ lift) basePoint :=
    PreservesOrientationAt.comp (preservesOrientationAt_neg_neg_iff.2 (hT _))
      preservesOrientationAt_lift (hTd _) hLd
  have he : exchange τ ∘ (τ i ∘ solidTorusCoord) =ᶠ[𝓝 basePoint]
      (τ i ∘ solidTorusCoord) ∘ lift := by
    have hopen : IsOpen {v : V | (⟨v 1, v 2⟩ : ℂ) ≠ 0} :=
      isOpen_ne.preimage (UnknotTube.contDiff_mk (UnknotTube.contDiff_coord 1)
        (UnknotTube.contDiff_coord 2)).continuous
    filter_upwards [hopen.mem_nhds (x := basePoint) (by simp [basePoint, Complex.ext_iff])]
      with v hv
    simp only [comp_apply, exchange_apply h, exchangeCircles_solidTorusCoord v hv]
  have hmem : τ i (solidTorusCoord basePoint) ∈ punctured τ :=
    tube_mem_punctured (by simp [hS])
  refine preservesOrientationAt_neg_left_iff.2 ?_
  exact (hT basePoint).of_comp_right (hc.congr he)
    ((isLocalDiffeomorphAt_exchange h hmem).mdifferentiableAt (by simp)) (hTd basePoint)

omit h in
/-- The union of the open tubes. -/
def tubePart (h : IsFramedLinkTubes o τ) : TopologicalSpace.Opens M :=
  ⟨⋃ i, range (τ i), isOpen_iUnion fun i => (h.tube i).isOpenEmbedding.isOpen_range⟩

omit h in
/-- The complement of the cores. -/
def exteriorPart [T2Space M] (h : IsFramedLinkTubes o τ) : TopologicalSpace.Opens M :=
  ⟨(⋃ i, coreCircle (τ i))ᶜ, by
    have := h.finite
    exact (isCompact_iUnion fun i => isCompact_range
      ((h.tube i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed.isOpen_compl⟩

variable [T2Space M]

omit [T2Space M] in
theorem punctured_subset_tubePart : punctured τ ⊆ tubePart h :=
  iUnion_mono fun _ => image_subset_range _ _

open Classical in
omit h in
/-- The gluing map from the tubes to the complement of the cores. -/
def gluingMap (h : IsFramedLinkTubes o τ) (a₀ : exteriorPart h) (b₀ : tubePart h) :
    PartialDiffeomorph J J (tubePart h) (exteriorPart h) ∞ where
  toFun b := if hb : exchange τ b ∈ exteriorPart h then ⟨_, hb⟩ else a₀
  invFun a := if ha : exchange τ a ∈ tubePart h then ⟨_, ha⟩ else b₀
  source := {b | (b : M) ∈ punctured τ}
  target := {a | (a : M) ∈ punctured τ}
  map_source' b hb := by
    show _ ∈ punctured τ
    simp only [dif_pos (show exchange τ b ∈ exteriorPart h from
      punctured_subset h (exchange_mem h hb))]
    exact exchange_mem h hb
  map_target' a ha := by
    show _ ∈ punctured τ
    simp only [dif_pos (show exchange τ a ∈ tubePart h from
      punctured_subset_tubePart h (exchange_mem h ha))]
    exact exchange_mem h ha
  left_inv' b hb := by
    simp only [dif_pos (show exchange τ b ∈ exteriorPart h from
      punctured_subset h (exchange_mem h hb)), exchange_exchange h hb, dif_pos b.2,
      Subtype.coe_eta]
  right_inv' a ha := by
    simp only [dif_pos (show exchange τ a ∈ tubePart h from
      punctured_subset_tubePart h (exchange_mem h ha)), exchange_exchange h ha, dif_pos a.2,
      Subtype.coe_eta]
  open_source := (isOpen_punctured h).preimage continuous_subtype_val
  open_target := (isOpen_punctured h).preimage continuous_subtype_val
  contMDiffOn_toFun b hb := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc := (isLocalDiffeomorphAt_exchange h hb).contMDiffAt.comp b
      (contMDiff_subtype_val (n := ∞)).contMDiffAt
    have he : (Subtype.val ∘ fun b : tubePart h => if hb : exchange τ b ∈ exteriorPart h then
        (⟨_, hb⟩ : exteriorPart h) else a₀) =ᶠ[𝓝 b] exchange τ ∘ Subtype.val := by
      filter_upwards [((isOpen_punctured h).preimage continuous_subtype_val).mem_nhds hb]
        with y hy
      simp only [comp_apply, dif_pos (show exchange τ y ∈ exteriorPart h from
        punctured_subset h (exchange_mem h hy))]
    exact ((exteriorPart h).isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr he.symm))
      (hc.congr_of_eventuallyEq he)
  contMDiffOn_invFun a ha := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc := (isLocalDiffeomorphAt_exchange h ha).contMDiffAt.comp a
      (contMDiff_subtype_val (n := ∞)).contMDiffAt
    have he : (Subtype.val ∘ fun a : exteriorPart h => if ha : exchange τ a ∈ tubePart h then
        (⟨_, ha⟩ : tubePart h) else b₀) =ᶠ[𝓝 a] exchange τ ∘ Subtype.val := by
      filter_upwards [((isOpen_punctured h).preimage continuous_subtype_val).mem_nhds ha]
        with y hy
      simp only [comp_apply, dif_pos (show exchange τ y ∈ tubePart h from
        punctured_subset_tubePart h (exchange_mem h hy))]
    exact ((tubePart h).isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr he.symm))
      (hc.congr_of_eventuallyEq he)

theorem coe_gluingMap (a₀ : exteriorPart h) (b₀ : tubePart h) {b : tubePart h}
    (hb : (b : M) ∈ punctured τ) : (gluingMap h a₀ b₀ b : M) = exchange τ b :=
  congrArg Subtype.val (dif_pos (c := exchange τ b ∈ exteriorPart h)
    (punctured_subset h (exchange_mem h hb)))

/-- The gluing map respects the orientation on the complement and the opposite one on the
tubes. -/
theorem preservesOrientationAt_gluingMap (a₀ : exteriorPart h) (b₀ : tubePart h)
    (b : tubePart h) (hb : b ∈ (gluingMap h a₀ b₀).source) :
    PreservesOrientationAt ((-o).restrict (tubePart h)) (o.restrict (exteriorPart h))
      (gluingMap h a₀ b₀) b := by
  have he : (Subtype.val ∘ gluingMap h a₀ b₀) =ᶠ[𝓝 b] exchange τ ∘ Subtype.val := by
    filter_upwards [(gluingMap h a₀ b₀).open_source.mem_nhds hb] with y hy
      using coe_gluingMap h a₀ b₀ hy
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o)
    (o.isOrientationPreserving_restrict (exteriorPart h) _) ?_
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    ((gluingMap h a₀ b₀).mdifferentiableAt (by simp) hb)
  exact ((preservesOrientationAt_exchange h hb).comp
    ((-o).isOrientationPreserving_restrict (tubePart h) b)
    ((isLocalDiffeomorphAt_exchange h hb).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))).congr he

end TubeGluing

open TubeGluing in
/-- Every framed link in a compact oriented three-manifold, with boundary or not, has a result of
surgery, a compact oriented manifold on the same model. -/
theorem IsFramedLinkTubes.exists_gluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [CompactSpace M] {o : ManifoldOrientation J M} {ι : Type*}
    {τ : ι → Circle × ℂ → M} (h : IsFramedLinkTubes o τ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace H N) (_ : IsManifold J ∞ N) (o' : ManifoldOrientation J N)
      (σ : ι → Circle × ℂ → N) (ψ : M → N), IsFramedSurgeryGluing o o' τ σ ψ ∧
      ∀ p, (∀ i, p ∉ coreCircle (τ i)) → IsLocalDiffeomorphAt J J ∞ ψ p := by
  classical
  have := h.finite
  by_cases hι : IsEmpty ι
  · have hd : IsLocalDiffeomorph J J ∞ (id : M → M) :=
      (Diffeomorph.refl J M ∞).isLocalDiffeomorph
    have hor : ∀ p, PreservesOrientationAt o o id p := fun p => preservesOrientationAt_id p
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o,
      fun i => isEmptyElim i, id,
      { link := h
        newTube_isOpenEmbedding := fun i => isEmptyElim i
        newTube_isLocalDiffeomorph := fun i => isEmptyElim i
        newTube_disjoint := fun i => isEmptyElim i
        contMDiffOn := contMDiffOn_id
        injOn := injOn_id _
        image_compl := by simp
        orientation := fun p _ => hor p
        gluing := fun i => isEmptyElim i
        nhds_le_map := fun p _ _ => Filter.map_id.ge }, fun p _ => hd p⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  let b₀ : tubePart h := ⟨τ i₀ (1, 1), mem_iUnion.2 ⟨i₀, _, rfl⟩⟩
  let a₀ : exteriorPart h :=
    ⟨τ i₀ (1, 1), punctured_subset h (tube_mem_punctured one_ne_zero)⟩
  let Φ := gluingMap h a₀ b₀
  let o' := OpenGluing.orientation (Φ := Φ) (preservesOrientationAt_gluingMap h a₀ b₀)
  let σ : ι → Circle × ℂ → OpenGluing Φ := fun i p =>
    OpenGluing.right Φ ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩
  let ψ : M → OpenGluing Φ := fun q =>
    if hq : q ∈ exteriorPart h then OpenGluing.left Φ ⟨q, hq⟩ else OpenGluing.left Φ a₀
  have hψv : ψ ∘ Subtype.val = OpenGluing.left Φ := funext fun a => dif_pos a.2
  have hψd : ∀ q ∈ exteriorPart h, IsLocalDiffeomorphAt J J ∞ ψ q := fun q hq =>
    ((exteriorPart h).isLocalDiffeomorph_val ⟨q, hq⟩).of_comp_right
      (hψv ▸ OpenGluing.isLocalDiffeomorph_left _)
  have hval : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → σ i p = ψ (exchange τ (τ i p)) := fun i p hp => by
    have hm : τ i p ∈ punctured τ := tube_mem_punctured hp
    show OpenGluing.right Φ _ = _
    rw [OpenGluing.right_of_mem (show (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h) ∈
      Φ.source from hm)]
    rw [show ψ (exchange τ (τ i p)) = OpenGluing.left Φ ⟨_, punctured_subset h (exchange_mem h hm)⟩
      from dif_pos (c := exchange τ (τ i p) ∈ exteriorPart h)
        (punctured_subset h (exchange_mem h hm))]
    exact congrArg _ (Subtype.ext (coe_gluingMap h a₀ b₀ hm))
  have hσinj : ∀ i, Injective (σ i) := fun i p q e =>
    (h.tube i).isOpenEmbedding.injective (congrArg Subtype.val (OpenGluing.right_injective e) :)
  have hσemb : ∀ i, IsOpenEmbedding (σ i) := fun i =>
    OpenGluing.isOpenEmbedding_right.comp
      ((tubePart h).isOpen.isOpenEmbedding_subtypeVal.of_comp
        (f := fun p => (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h))
        (by exact (h.tube i).isOpenEmbedding))
  have hσd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (σ i) := fun i p =>
    (((tubePart h).isLocalDiffeomorph_val ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩).of_comp
      (g := fun p => (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h))
      (((h.tube i).isOpenEmbedding.continuous).subtype_mk _).continuousAt
      ((h.tube i).isLocalDiffeomorph p)).comp (K := J) (P := OpenGluing Φ)
        (OpenGluing.isLocalDiffeomorph_right _)
  have hcores : ∀ x, x ∈ (⋃ i, coreCircle (σ i)) ↔
      ∀ a, OpenGluing.left Φ a ≠ x := fun x => by
    constructor
    · rintro hx a rfl
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hx
      obtain ⟨hm, -⟩ := OpenGluing.left_eq_right_iff.1 hz.symm
      exact punctured_subset h hm (mem_iUnion.2 ⟨i, z, rfl⟩)
    · intro hx
      obtain ⟨a, rfl⟩ | ⟨⟨b, hb⟩, hbs, rfl⟩ := OpenGluing.exists_left_or_right x
      · exact absurd rfl (hx a)
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hb
        have hp : p.2 = 0 := not_not.1 fun hp => hbs (tube_mem_punctured hp)
        refine mem_iUnion.2 ⟨i, p.1, ?_⟩
        show OpenGluing.right Φ _ = OpenGluing.right Φ _
        simp [← hp]
  have : T2Space (OpenGluing Φ) := by
    refine OpenGluing.t2Space fun a ha b hb => ?_
    obtain ⟨i, p, hip⟩ := mem_iUnion.1 b.2
    let K : Set M := τ i '' (univ ×ˢ Metric.closedBall 0 1)
    have hK : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (h.tube i).isOpenEmbedding.continuous).isClosed
    have hp : p.2 = 0 := not_not.1 fun hp => hb <| show (b : M) ∈ punctured τ from
      hip ▸ tube_mem_punctured hp
    have haK : (a : M) ∉ K := by
      rintro ⟨x, -, hx⟩
      refine ha (show (a : M) ∈ punctured τ from hx ▸ tube_mem_punctured fun hx0 => ?_)
      exact a.2 (mem_iUnion.2 ⟨i, x.1, by
        show τ i (x.1, 0) = _
        rw [← hx0]; exact hx⟩)
    refine ⟨Subtype.val ⁻¹' Kᶜ, (hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds haK,
      Subtype.val ⁻¹' (τ i '' (univ ×ˢ Metric.ball 0 1)),
      (((h.tube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).preimage
        continuous_subtype_val).mem_nhds ⟨p, ⟨mem_univ _, by simp [hp]⟩, hip⟩, ?_⟩
    rintro x ⟨y, ⟨-, hy⟩, hyx⟩ hx hU
    refine hU ?_
    rw [coe_gluingMap h a₀ b₀ hx, ← hyx, exchange_apply h]
    exact ⟨_, ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_exchangeCircles_snd]
      exact (mem_ball_zero_iff.1 hy).le⟩, rfl⟩
  have hc : CompactSpace (OpenGluing Φ) := by
    let O : Set M := ⋃ i, τ i '' (univ ×ˢ Metric.ball 0 1)
    have hO : IsOpen O := isOpen_iUnion fun i =>
      (h.tube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
    have hsubK : Oᶜ ⊆ (exteriorPart h : Set M) := fun q hq hc => by
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hc
      exact hq (mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, by simp⟩, rfl⟩)
    refine OpenGluing.compactSpace (K := Subtype.val ⁻¹' Oᶜ)
      (K' := Subtype.val ⁻¹' ⋃ i, τ i '' (univ ×ˢ Metric.closedBall 0 1)) ?_ ?_ fun x => ?_
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      erw [image_preimage_eq_of_subset fun q hq => ⟨⟨q, hsubK hq⟩, rfl⟩]
      exact hO.isClosed_compl.isCompact
    · have hsub : (⋃ i, τ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) ⊆ (tubePart h : Set M) :=
        iUnion_mono fun i => image_subset_range _ _
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      erw [image_preimage_eq_of_subset fun q hq => ⟨⟨q, hsub hq⟩, rfl⟩]
      exact isCompact_iUnion fun i => (isCompact_univ.prod (isCompact_closedBall _ _)).image
        (h.tube i).isOpenEmbedding.continuous
    · obtain ⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, hbs, rfl⟩ := OpenGluing.exists_left_or_right x
      · by_cases haO : a ∈ O
        · right
          obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 haO
          have hp0 : p.2 ≠ 0 := fun h0 => ha (mem_iUnion.2 ⟨i, p.1, by
            show τ i (p.1, 0) = _
            rw [← h0]⟩)
          refine ⟨⟨τ i (exchangeCircles p), mem_iUnion.2 ⟨i, _, rfl⟩⟩, mem_iUnion.2 ⟨i, _,
            ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, norm_exchangeCircles_snd]
            exact (mem_ball_zero_iff.1 hp).le
          · have hm : τ i (exchangeCircles p) ∈ punctured τ :=
              tube_mem_punctured (exchangeCircles_snd_ne_zero hp0)
            rw [OpenGluing.right_of_mem (by exact hm)]
            refine congrArg _ (Subtype.ext ((coe_gluingMap h a₀ b₀ hm).trans ?_))
            rw [exchange_apply h, exchangeCircles_exchangeCircles hp0]
        · exact .inl ⟨_, haO, rfl⟩
      · right
        obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hb
        have hp : p.2 = 0 := not_not.1 fun hp => hbs (tube_mem_punctured hp)
        exact ⟨_, mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by simp [hp]⟩, rfl⟩, rfl⟩
  have hloc : ∀ p, (∀ i, p ∉ coreCircle (τ i)) → IsLocalDiffeomorphAt J J ∞ ψ p := fun p hp =>
    hψd p fun hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact hp i hi
  refine ⟨OpenGluing Φ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    o', σ, ψ,
    { link := h
      newTube_isOpenEmbedding := hσemb
      newTube_isLocalDiffeomorph := hσd
      newTube_disjoint := fun i j hij => Set.disjoint_left.2 ?_
      contMDiffOn := fun q hq => (hψd q hq).contMDiffAt.contMDiffWithinAt
      injOn := fun p hp q hq e => congrArg Subtype.val (OpenGluing.left_injective
        (a₁ := (⟨p, hp⟩ : exteriorPart h)) (a₂ := (⟨q, hq⟩ : exteriorPart h))
        ((dif_pos (c := p ∈ exteriorPart h) hp).symm.trans
          (e.trans (dif_pos (c := q ∈ exteriorPart h) hq))))
      image_compl := ?_
      orientation := fun p hp => ?_
      gluing := fun i z x hx => ?_
      nhds_le_map := fun p hp _ => by
        obtain ⟨e, he, heq⟩ := hloc p hp
        rw [(eventuallyEq_of_mem (e.open_source.mem_nhds he) heq).eq_of_nhds, Filter.map_congr
          (eventuallyEq_of_mem (e.open_source.mem_nhds he) heq)]
        exact (e.toOpenPartialHomeomorph.map_nhds_eq he).ge }, hloc⟩
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have e : τ j (w, 0) = τ i (z, 0) := congrArg Subtype.val (OpenGluing.right_injective hw)
    exact Set.disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, e⟩
  · ext x
    simp only [mem_compl_iff, hcores, not_forall, not_not, mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, (congrFun hψv ⟨q, hq⟩).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, congrFun hψv a⟩
  · have hp' : p ∈ exteriorPart h := fun hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact hp i hi
    have h1 := OpenGluing.isOrientationPreserving_left
      (preservesOrientationAt_gluingMap h a₀ b₀) ⟨p, hp'⟩
    exact PreservesOrientationAt.of_comp_right (g := ψ) (o'' := o')
      (f := (Subtype.val : exteriorPart h → M))
      (o.isOrientationPreserving_restrict (exteriorPart h) ⟨p, hp'⟩)
      (PreservesOrientationAt.congr (f := OpenGluing.left Φ)
        (f' := ψ ∘ Subtype.val) h1 (.of_forall fun a => congrFun hψv a))
      ((hψd _ hp').mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  · rw [hval i _ (exchangeCircles_snd_ne_zero hx), exchange_apply h,
      exchangeCircles_exchangeCircles hx]

/-- Every framed link in a closed oriented three-manifold has a result of surgery, again a closed
oriented three-manifold. -/
theorem IsFramedLinkTubes.exists_isFramedSurgery {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] {o : ManifoldOrientation (𝓡 3) M} {ι : Type*}
    {τ : ι → Circle × ℂ → M} (h : IsFramedLinkTubes o τ) :
    ∃ N : ClosedOrientedManifold 3, IsFramedSurgery o N.orientation τ := by
  obtain ⟨N, _, _, _, _, _, o', σ, ψ, hg, -⟩ := h.exists_gluing
  exact ⟨{ carrier := N, orientation := o' }, σ, ψ, hg⟩

end Canon
