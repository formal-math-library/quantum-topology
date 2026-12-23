/-
The model curves near a stable curve form a Lefschetz family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Fibre
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.LefschetzFamily

/-!
# The Lefschetz family of model curves

Charted on `ℂ^{d+1}`, the total space over the ball is a holomorphic Lefschetz fibration in the
sense of `StableNodalCurve.IsLefschetzFamily`: near a node the smoothing parameter is the product
of two coordinates.

## Main results

* `CoverDiscs.isLefschetzFamily_curve`.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Charts

variable {E E' H H' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H'] {I : ModelWithCorners ℂ E H}
  {J : ModelWithCorners ℂ E' H'} {X Y : Type} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ω Y]

/-- Coordinates on a manifold can be read off through a local biholomorphism. -/
theorem exists_chart_of_isLocalDiffeomorphAt {f : X → Y} {h : X → H'} {x : X}
    (hf : IsLocalDiffeomorphAt I J ω f x) (hh : IsLocalDiffeomorphAt I J ω h x) {W : Set X}
    (hW : W ∈ 𝓝 x) :
    ∃ e ∈ IsManifold.maximalAtlas J ω Y, f x ∈ e.source ∧
      ∀ q ∈ e.source, ∃ y ∈ W, f y = q ∧ e q = h y := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf
  obtain ⟨Ψ, hΨ, hhΨ⟩ := hh
  set e := Φ.toOpenPartialHomeomorph.symm.trans (Ψ.toOpenPartialHomeomorph.restr W)
  have he : ∀ q ∈ e.source, q ∈ Φ.target ∧ Φ.invFun q ∈ Ψ.source ∧ Φ.invFun q ∈ interior W :=
    fun q hq => hq
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn e ?_ ?_, ?_, fun q hq => ?_⟩
  · exact Ψ.contMDiffOn_toFun.comp (Φ.contMDiffOn_invFun.mono fun q hq => (he q hq).1)
      fun q hq => (he q hq).2.1
  · exact Φ.contMDiffOn_toFun.comp (Ψ.contMDiffOn_invFun.mono fun q hq => hq.1.1) fun q hq => hq.2
  · rw [hfΦ hΦ]
    have h := Φ.left_inv hΦ
    exact ⟨Φ.map_source hΦ, by
      change Φ.invFun (Φ x) ∈ Ψ.source ∩ interior W
      rw [show Φ.invFun (Φ x) = x from h]
      exact ⟨hΨ, mem_interior_iff_mem_nhds.2 hW⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := he q hq
    exact ⟨Φ.invFun q, interior_subset h₃,
      (hfΦ (Φ.map_target h₁)).trans (Φ.right_inv h₁), (hhΨ h₂).symm⟩

omit [IsManifold J ω Y] in
/-- A map is a submersion where it is one after a differentiable map. -/
theorem surjective_mfderiv_of_comp {E'' H'' Z : Type} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''} [TopologicalSpace Z]
    [ChartedSpace H'' Z] {p : X → Y} {s : Z → X} {r : Z → Y} {z : Z}
    (hp : MDifferentiableAt I J p (s z)) (hs : MDifferentiableAt K I s z) (h : p ∘ s =ᶠ[𝓝 z] r)
    (hr : Surjective (mfderiv K J r z)) : Surjective (mfderiv I J p (s z)) := by
  rw [← h.mfderiv_eq, mfderiv_comp z hp hs] at hr
  exact Surjective.of_comp (g := mfderiv K I s z) hr

omit [IsManifold J ω Y] in
/-- A map is a holomorphic immersion where it becomes one, with a left inverse `ρ` up to a local
biholomorphism `ψ`, in local coordinates. -/
theorem immersion_of_comp {E₁ H₁ Z E₂ H₂ W E₃ H₃ T : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℂ E₁ H₁} [TopologicalSpace Z]
    [ChartedSpace H₁ Z] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℂ E₂ H₂} [TopologicalSpace W] [ChartedSpace H₂ W]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℂ E₃ H₃} [TopologicalSpace T] [ChartedSpace H₃ T]
    {φ : Z → X} {i : X → Y} {h : Z → W} {j : W → Y} {ρ : W → T} {ψ : Z → T} {z : Z}
    (hφ : IsLocalDiffeomorphAt I₁ I ω φ z) (hj : IsLocalDiffeomorphAt I₂ J ω j (h z))
    (hψ : IsLocalDiffeomorphAt I₁ I₃ ω ψ z) (hh : ContMDiffAt I₁ I₂ ω h z)
    (hρ : MDifferentiableAt I₂ I₃ ρ (h z)) (h₁ : i ∘ φ = j ∘ h) (h₂ : ρ ∘ h =ᶠ[𝓝 z] ψ) :
    MDifferentiableAt I J i (φ z) ∧ Injective (mfderiv I J i (φ z)) := by
  have hi : MDifferentiableAt I J i (φ z) := by
    refine ContMDiffAt.mdifferentiableAt (n := ω) (hφ.contMDiffAt_comp_iff.1 ?_) (by simp)
    rw [h₁]
    exact hj.contMDiffAt.comp z hh
  have hh' := hh.mdifferentiableAt (by simp)
  have e₁ := mfderiv_comp z hi (hφ.mdifferentiableAt (by simp))
  rw [h₁, mfderiv_comp z (hj.mdifferentiableAt (by simp)) hh'] at e₁
  have e₂ := mfderiv_comp z hρ hh'
  rw [h₂.mfderiv_eq] at e₂
  have hinj : Injective (mfderiv I₁ I₂ h z) := by
    refine Injective.of_comp (f := mfderiv I₂ I₃ ρ (h z)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← e₂]
    exact (hψ.mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨hi, Injective.of_comp_right (g := mfderiv I₁ I φ z) ?_
    (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective⟩
  rw [← ContinuousLinearMap.coe_comp, ← e₁]
  exact (hj.mfderivToContinuousLinearEquiv (by simp)).injective.comp hinj

/-- A functional and a vector on which it is `1` can be completed to linear coordinates. -/
theorem exists_linearCoordinates {d : ℕ} (t : (Fin d → ℂ) →L[ℂ] ℂ) {δ : Fin d → ℂ} (h : t δ = 1) :
    ∃ (c : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (k : Fin d), (∀ b, c b k = t b) ∧
      ∀ j ≠ k, c δ j = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, t (Pi.single k 1) ≠ 0 := by
    by_contra! h0
    have : (t : (Fin d → ℂ) →ₗ[ℂ] ℂ) = 0 := LinearMap.pi_ext' fun k => by
      ext
      simpa using h0 k
    exact one_ne_zero (h.symm.trans (LinearMap.congr_fun this δ))
  set c₀ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun j =>
    if j = k then (t : (Fin d → ℂ) →ₗ[ℂ] ℂ) else LinearMap.proj j - δ j • (t : (Fin d → ℂ) →ₗ[ℂ] ℂ)
  have hck : ∀ b, c₀ b k = t b := fun b => by simp [c₀]
  have hcj : ∀ b, ∀ j ≠ k, c₀ b j = b j - δ j * t b := fun b j hj => by simp [c₀, hj]
  have hinj : Injective c₀ := (injective_iff_map_eq_zero _).2 fun b hb => by
    have ht : t b = 0 := by rw [← hck, hb]; rfl
    have hb' : b = b k • Pi.single k 1 := by
      ext j
      rcases eq_or_ne j k with rfl | hj
      · simp
      · have := hcj b j hj
        rw [hb, ht, mul_zero, sub_zero] at this
        simp [← this, hj]
    rw [hb', map_smul, smul_eq_mul] at ht
    rw [hb', (mul_eq_zero.1 ht).resolve_right hk, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo c₀ hinj).toContinuousLinearEquiv, k, hck, fun j hj => ?_⟩
  exact (hcj δ j hj).trans (by rw [h, mul_one, sub_self])

/-- A vector and a number, as a vector with one more coordinate. -/
def snocEquiv (d : ℕ) : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => Fin.snoc y.1 y.2
      invFun := fun z => (fun j => z j.castSucc, z (Fin.last d))
      map_add' := fun y z => by ext j; induction j using Fin.lastCases <;> simp
      map_smul' := fun a y => by ext j; induction j using Fin.lastCases <;> simp
      left_inv := fun y => by ext <;> simp
      right_inv := fun z => by ext j; induction j using Fin.lastCases <;> simp }

end Charts

namespace CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {L : (Fin d → ℂ) ≃L[ℂ] Param F.crit C.nodes n} (hL : ∀ b ∈ unitBall d, ‖L b‖ < 1 / 8)

/-- The total space, charted on `ℂ^{d+1}`. -/
abbrev PlumbingSpace : Type :=
  Manifold.ModelChange (modelChangeMap d) (F.plumbing hL).Space fun _ =>
    mem_modelChangeMap_source _

/-- The total space is a complex manifold. -/
theorem isManifold_plumbingSpace : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.PlumbingSpace hL) :=
  haveI := F.isManifold_plumbing hL
  Manifold.ModelChange.isManifold (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
    (contMDiffOn_modelChangeMap d).1 (contMDiffOn_modelChangeMap d).2 _ _

/-- The glued space as the total space. -/
def toPlumbingSpace : (F.plumbing hL).Space ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ),
    𝓘(ℂ, Fin (d + 1) → ℂ)⟯ F.PlumbingSpace hL :=
  haveI := F.isManifold_plumbing hL
  Manifold.ModelChange.diffeomorph _ _ (contMDiffOn_modelChangeMap d).1
    (contMDiffOn_modelChangeMap d).2 _ _

/-- The core over the ball in the total space. -/
def ofCores (x : unitBall d × F.core) : F.PlumbingSpace hL :=
  F.toPlumbingSpace hL ((F.plumbing hL).inl x)

/-- The models over the ball in the total space. -/
def ofParts (y : F.parts L) : F.PlumbingSpace hL :=
  F.toPlumbingSpace hL ((F.plumbing hL).inr y)

/-- Core and models are open in the total space, holomorphically. -/
theorem isLocalDiffeomorph_ofCores_ofParts :
    IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.ofCores hL) ∧
      IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.ofParts hL) :=
  ⟨fun x => ((F.isLocalDiffeomorph_plumbing hL).1 x).comp _ _
      ((F.toPlumbingSpace hL).isLocalDiffeomorph _),
    fun y => ((F.isLocalDiffeomorph_plumbing hL).2 y).comp _ _
      ((F.toPlumbingSpace hL).isLocalDiffeomorph _)⟩

/-- The projection of the total space. -/
def lefschetzProj (x : F.PlumbingSpace hL) : Fin d → ℂ :=
  F.plumbingProj hL ((F.toPlumbingSpace hL).symm x)

/-- The projection on the models. -/
@[simp]
theorem lefschetzProj_ofParts (y : F.parts L) :
    F.lefschetzProj hL (F.ofParts hL y) = F.partsBase L y :=
  F.plumbingProj_inr hL y

/-- Every point of the total space is in the core or in a model. -/
theorem exists_ofCores_or_ofParts (x : F.PlumbingSpace hL) :
    (∃ a, F.ofCores hL a = x) ∨ ∃ y, F.ofParts hL y = x := by
  obtain ⟨x, rfl⟩ := (F.toPlumbingSpace hL).surjective x
  obtain ⟨a | y, rfl⟩ := (F.plumbing hL).surjective_proj x
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨y, rfl⟩]

/-- Near a point of a model all points are in this model. -/
theorem eventually_toPlace_mem {p : Part F.crit C.nodes} {y : F.parts L}
    (hp : F.toPlace p (y : (Fin d → ℂ) × ℂ) ∈ F.partDom L p) :
    ∀ᶠ y' : F.parts L in 𝓝 y, F.toPlace p (y' : (Fin d → ℂ) × ℂ) ∈ F.partDom L p :=
  ((F.continuous_toPlace p).comp continuous_subtype_val).continuousAt.eventually
    ((F.isOpen_partDom p).mem_nhds hp)

/-- Linear coordinates of the place of a model are coordinates on the models. -/
theorem isLocalDiffeomorph_toPlace (Λ : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d + 1) → ℂ))
    (p : Part F.crit C.nodes) :
    IsLocalDiffeomorph (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
      fun y : F.parts L => Λ (F.toPlace p (y : (Fin d → ℂ) × ℂ)) := by
  let D : ((Fin d → ℂ) × ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ), 𝓘(ℂ, Fin (d + 1) → ℂ)⟯
      (Fin (d + 1) → ℂ) :=
    { toFun := fun y => Λ (F.toPlace p y)
      invFun := fun z => F.ofPlace p (Λ.symm z)
      left_inv := fun y => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := Λ.contDiff.contMDiff.comp (F.contMDiff_toPlace p)
      contMDiff_invFun := ContMDiff.prodMk (contDiff_fst.comp Λ.symm.contDiff).contMDiff
        ((contDiff_snd.comp Λ.symm.contDiff).add contDiff_const).contMDiff }
  exact fun y => (Manifold.isLocalDiffeomorph_subtype_val (F.parts L) y).comp _ _
    (D.isLocalDiffeomorph _)

/-- The projection is holomorphic. -/
theorem contMDiff_lefschetzProj :
    ContMDiff 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (F.lefschetzProj hL) := by
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCores_ofParts hL
  intro x
  rcases F.exists_ofCores_or_ofParts hL x with ⟨a, rfl⟩ | ⟨y, rfl⟩
  · exact (hl a).contMDiffAt_comp_iff.1
      (contMDiff_subtype_val.contMDiffAt.comp a contMDiffAt_fst)
  · refine (hr y).contMDiffAt_comp_iff.1 ?_
    obtain ⟨p, hp⟩ := F.exists_part y
    refine ((analyticAt_partBase (L := L) p _).contDiffAt.contMDiffAt.comp y
      ((F.contMDiff_toPlace p).comp contMDiff_subtype_val).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [F.eventually_toPlace_mem hp] with y' hy'
    exact (F.lefschetzProj_ofParts hL y').trans (F.partsBase_eq hL hy')

/-- **Near a node the smoothing parameter is the product of two coordinates.** -/
theorem isNodeProjection_ofParts {k : Fin C.nodes} {y : F.parts L}
    (hp : F.toPlace (.inr k) (y : (Fin d → ℂ) × ℂ) ∈ F.partDom L (.inr k)) :
    StableNodalCurve.IsNodeProjection (F.lefschetzProj hL) (F.ofParts hL y) := by
  have := F.isManifold_plumbingSpace hL
  obtain ⟨c, j, hc, hδ⟩ := exists_linearCoordinates (nodeSmoothing L k)
    (nodeSmoothing_nodeDirection L k)
  obtain ⟨e, he, hx, hq⟩ := exists_chart_of_isLocalDiffeomorphAt
    ((F.isLocalDiffeomorph_ofCores_ofParts hL).2 y)
    (F.isLocalDiffeomorph_toPlace ((c.prodCongr (.refl ℂ ℂ)).trans (snocEquiv d)) (.inr k) y)
    (F.eventually_toPlace_mem hp)
  refine ⟨e, he, c.toHomeomorph.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ c.contDiff.contMDiff.contMDiffOn
      c.symm.contDiff.contMDiff.contMDiffOn, j, hx, fun _ _ => mem_univ _, fun q hqe i => ?_⟩
  obtain ⟨y', hy', rfl, he'⟩ := hq q hqe
  rw [lefschetzProj_ofParts, F.partsBase_eq hL hy', he']
  set z := F.toPlace (.inr k) (y' : (Fin d → ℂ) × ℂ)
  have hz : ∀ i, c (partBase L (.inr k) z) i =
      c z.1 i + nodeSmoothing L k z.1 * (z.2 - 1) * c (nodeDirection L k) i := fun i => by
    simp [partBase]
  have h₁ : ∀ i, (c.prodCongr (.refl ℂ ℂ)).trans (snocEquiv d) z i.castSucc = c z.1 i :=
    fun i => Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _
  have h₂ : (c.prodCongr (.refl ℂ ℂ)).trans (snocEquiv d) z (Fin.last d) = z.2 :=
    Fin.snoc_last (α := fun _ => ℂ) _ _
  change c (partBase L (.inr k) z) i = _
  rw [hz, h₁, h₁, h₂]
  split_ifs with hi
  · rw [hi, hc, hc, nodeSmoothing_nodeDirection]
    ring
  · rw [hδ i hi, mul_zero, add_zero]

/-- **The projection is a submersion except at the nodes, where it is the standard one.** -/
theorem surjective_or_isNodeProjection (x : F.PlumbingSpace hL) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (F.lefschetzProj hL) x) ∨
      StableNodalCurve.IsNodeProjection (F.lefschetzProj hL) x := by
  have hπ := (F.contMDiff_lefschetzProj hL).mdifferentiable (by simp)
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCores_ofParts hL
  rcases F.exists_ofCores_or_ofParts hL x with ⟨a, rfl⟩ | ⟨y, rfl⟩
  · refine Or.inl (surjective_mfderiv_of_comp (hπ _) ((hl a).mdifferentiableAt (by simp))
      (r := Subtype.val ∘ Prod.fst) (Eventually.of_forall fun _ => rfl) ?_)
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
      (unitBall d) a.1
    rw [mfderiv_comp a (hv.mdifferentiableAt (by simp)) mdifferentiableAt_fst, mfderiv_fst]
    exact (hv.mfderivToContinuousLinearEquiv (by simp)).surjective.comp Prod.fst_surjective
  · obtain ⟨j | k, hp⟩ := F.exists_part y
    · refine Or.inl (surjective_mfderiv_of_comp (hπ _) ((hr y).mdifferentiableAt (by simp))
        (r := Prod.fst ∘ Subtype.val) ?_ ?_)
      · filter_upwards [F.eventually_toPlace_mem hp] with y' hy'
        exact (F.lefschetzProj_ofParts hL y').trans (F.partsBase_eq hL hy')
      have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) (n := ω)
        (F.parts L) y
      rw [mfderiv_comp y mdifferentiableAt_fst (hv.mdifferentiableAt (by simp)), mfderiv_fst]
      exact Prod.fst_surjective.comp (hv.mfderivToContinuousLinearEquiv (by simp)).surjective
    · exact Or.inr (F.isNodeProjection_ofParts hL hp)

/-- Near a point of a model over a parameter all points are in this model. -/
theorem eventually_mem_piece {w : Param F.crit C.nodes n} {q : Cut F.crit C.nodes} {y : F.pieces w}
    (hq : (y : ℂ) - F.shift q ∈ pieceDom w q) :
    ∀ᶠ y' : F.pieces w in 𝓝 y, (y' : ℂ) - F.shift q ∈ pieceDom w q :=
  ((isOpen_pieceDom w q).preimage (by fun_prop)).mem_nhds hq

include hL in
/-- The models over a parameter are holomorphic in the models over the ball. -/
theorem contMDiff_fibrePart (b : unitBall d) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω (F.fibrePart (L := L) b) := by
  intro y
  obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
  have h : AnalyticAt ℂ (fun u : ℂ => F.ofPlace (partOf q) (fibrePoint L q b (u - F.shift q))) y :=
    (F.analyticAt_ofPlace _ _).comp
      ((analyticAt_fibrePoint hq.1).comp (f := fun u => u - F.shift q)
        (analyticAt_id.sub analyticAt_const))
  rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
  refine ((ContMDiffAt.prodMk (analyticAt_fst.comp h).contDiffAt.contMDiffAt
    (analyticAt_snd.comp h).contDiffAt.contMDiffAt).comp y
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [F.eventually_mem_piece hq] with y' hy'
  exact F.fibrePart_eq hL hy'

/-- The model curve in the total space. -/
def lefschetzIncl (b : unitBall d) (x : F.Carrier (L b) (hL _ b.2)) : F.PlumbingSpace hL :=
  F.toPlumbingSpace hL (F.plumbingIncl hL b x)

/-- The image of the model curve is the fibre. -/
theorem range_lefschetzIncl (b : unitBall d) :
    range (F.lefschetzIncl hL b) = F.lefschetzProj hL ⁻¹' {(b : Fin d → ℂ)} := by
  refine (range_comp (F.toPlumbingSpace hL).toEquiv (F.plumbingIncl hL b)).trans ?_
  rw [F.range_plumbingIncl, Equiv.image_eq_preimage_symm]
  rfl

/-- **The model curves are holomorphically immersed.** -/
theorem immersion_lefschetzIncl (b : unitBall d) (x : F.Carrier (L b) (hL _ b.2)) :
    let _ := F.riemannSurface_carrier (L b) (hL _ b.2)
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (F.lefschetzIncl hL b) x ∧
      Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (F.lefschetzIncl hL b) x) := by
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCore_ofPiece (L b) (hL _ b.2)
  obtain ⟨hl', hr'⟩ := F.isLocalDiffeomorph_ofCores_ofParts hL
  obtain ⟨a | y, rfl⟩ := (F.model (L b) (hL _ b.2)).surjective_proj x
  · exact immersion_of_comp (φ := F.ofCore (L b) (hL _ b.2)) (h := fun a => (b, a))
      (j := F.ofCores hL) (ρ := Prod.snd) (ψ := id) (hl a) (hl' (b, a))
      ((Diffeomorph.refl 𝓘(ℂ) F.core ω).isLocalDiffeomorph a)
      (contMDiffAt_const.prodMk contMDiffAt_id) mdifferentiableAt_snd rfl (.refl _ _)
  · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
    refine immersion_of_comp (h := F.fibrePart b)
      (ρ := fun z => fibreCoord L q (F.toPlace (partOf q) z) + F.shift q) (ψ := Subtype.val) (hr y)
      (hr' _) (Manifold.isLocalDiffeomorph_subtype_val (F.pieces (L b)) y)
      (F.contMDiff_fibrePart hL b y) ?_
      (funext fun y => congrArg (F.toPlumbingSpace hL) (F.plumbingIncl_ofPiece hL b y)) ?_
    · exact (((fibreCoord L q).contDiff.add contDiff_const).contMDiff.comp
        ((F.contMDiff_toPlace _).comp contMDiff_subtype_val)).mdifferentiable (n := ω) (by simp) _
    · filter_upwards [F.eventually_mem_piece hq] with y' hy'
      simp only [comp_apply]
      rw [F.fibrePart_eq hL hy', toPlace_ofPlace, fibreCoord_fibrePoint, sub_add_cancel]

open scoped Classical in
/-- The section through a mark, extended by its value at `0`. -/
def lefschetzMark (i : Fin n) (b : Fin d → ℂ) : F.PlumbingSpace hL :=
  if h : b ∈ unitBall d then F.lefschetzIncl hL ⟨b, h⟩ (F.markPoint (L b) (hL _ h) i)
  else F.lefschetzIncl hL ⟨0, mem_ball_self one_pos⟩
    (F.markPoint (L 0) (hL _ (mem_ball_self one_pos)) i)

/-- The section is the mark of the model curve. -/
theorem lefschetzMark_eq (i : Fin n) (b : unitBall d) :
    F.lefschetzMark hL i b = F.lefschetzIncl hL b (F.markPoint (L b) (hL _ b.2) i) :=
  dif_pos b.2

/-- The marks are holomorphic sections. -/
theorem contMDiffOn_lefschetzMark (i : Fin n) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (F.lefschetzMark hL i) (ball 0 1) := by
  intro b hb
  refine (contMDiffAt_subtype_iff (U := unitBall d) (x := ⟨b, hb⟩).1 ?_).contMDiffWithinAt
  have hmem : ∀ b : unitBall d, (F.coord (.inr i)).symm ((L b).2.2 i) ∈ F.core := fun b =>
    (F.symm_mem_core_iff ((Param.norm_mark_lt (hL _ b.2) i).le.trans (by norm_num))).2
      fun h => by simp at h
  have hm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun b => (⟨_, hmem b⟩ : F.core)) ⟨b, hb⟩ := by
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    have hξ : ContDiff ℂ ω fun b => (L b).2.2 i :=
      (contDiff_apply ℂ ℂ i).comp (contDiff_snd.comp (contDiff_snd.comp L.contDiff))
    exact ContMDiffAt.comp (f := fun b : unitBall d => (L b).2.2 i) _
      ((F.contMDiffOn_coord_symm (.inr i)).contMDiffAt ((F.coord _).open_target.mem_nhds
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2
          ((Param.norm_mark_lt (hL _ hb) i).le.trans (by norm_num))))))
      (hξ.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  exact (((F.isLocalDiffeomorph_ofCores_ofParts hL).1 _).contMDiffAt.comp _
    (contMDiffAt_id.prodMk hm)).congr_of_eventuallyEq
      (Eventually.of_forall fun b => F.lefschetzMark_eq hL i b)

/-- **The model curves over the ball form a Lefschetz family.** -/
theorem isLefschetzFamily_curve (hF : ∃ f P r, F.Normalises f P r) :
    StableNodalCurve.IsLefschetzFamily d fun b => F.curve (L b) hF (hL _ b.2) := by
  have := F.t2Space_plumbing hL
  refine ⟨F.PlumbingSpace hL, inferInstance, inferInstance, inferInstance,
    F.isManifold_plumbingSpace hL, F.lefschetzProj hL, F.lefschetzMark hL,
    fun b => F.lefschetzIncl hL b, ?_, (F.contMDiff_lefschetzProj hL).mdifferentiable (by simp),
    F.surjective_or_isNodeProjection hL, fun K hK hKb => ?_, fun j => ⟨?_, fun b hb => ?_⟩,
    fun b => ⟨fun x => (F.immersion_lefschetzIncl hL b x).1, fun x =>
      (F.immersion_lefschetzIncl hL b x).2, fun x y => ?_, ?_, fun j =>
        (F.lefschetzMark_eq hL j b).symm⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact F.plumbingProj_mem hL _
  · have h := (F.isCompact_plumbingProj_preimage hL hK hKb).image
      (F.toPlumbingSpace hL).contMDiff.continuous
    rwa [show ⇑(F.toPlumbingSpace hL) = (F.toPlumbingSpace hL).toEquiv from rfl,
      Equiv.image_eq_preimage_symm] at h
  · exact (F.contMDiffOn_lefschetzMark hL j).mdifferentiableOn (by simp)
  · exact congrArg (F.lefschetzProj hL) (F.lefschetzMark_eq hL j ⟨b, hb⟩)
  · exact (F.toPlumbingSpace hL).injective.eq_iff.trans (F.plumbingIncl_eq_iff hL hF b x y)
  · exact F.range_lefschetzIncl hL b

end CoverDiscs

end StableMappingClass.Moduli
