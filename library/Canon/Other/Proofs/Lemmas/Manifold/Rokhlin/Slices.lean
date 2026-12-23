import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FramePath
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Slices of a flow in four dimensions

A slice of a field on an oriented four-manifold is a map of a closed oriented three-manifold whose
positive frames, followed by the reversed field, are positive frames. A spin structure of the
four-manifold restricts to every slice. Sliding a slice along the flow by a smooth time gives a
slice with the same restriction, and so does any slice that is the slid one on an open set, for
the curves of frames there.

## Main definitions

* `Canon.IsFlowSlice oX v κ`;
* `Canon.IsFlowSlice.restrictSpin`: the restricted spin structure.

## Main results

* `Canon.IsFlowSlice.retime`, `Canon.IsFlowSlice.monodromy_eq_of_retime`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X]

/-- The frame of the four-manifold completed from three tangent vectors of a slice and the
reversed field. -/
def sliceTuple (v : X → EuclideanSpace ℝ (Fin 4)) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (κ : Y → X)
    (e : Fin 3 → TangentBundle (𝓡 3) Y) : Fin 4 → TangentBundle (𝓡 4) X :=
  Fin.snoc (fun i => tangentMap (𝓡 3) (𝓡 4) κ (e i)) ⟨κ (e 0).proj, -v (κ (e 0).proj)⟩

/-- The map `κ` is a slice of the field `v`: it is smooth and positive frames followed by the
reversed field are positive. -/
structure IsFlowSlice (oX : ManifoldOrientation (𝓡 4) X) (v : X → EuclideanSpace ℝ (Fin 4))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : ManifoldOrientation (𝓡 3) Y) (κ : Y → X) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 4) ∞ κ
  /-- Positive frames complete to positive frames. -/
  oriented : ∀ e : Fin 3 → TangentBundle (𝓡 3) Y, IsPositiveTangentFrame o e →
    IsPositiveTangentFrame oX (sliceTuple v κ e)

variable {oX : ManifoldOrientation (𝓡 4) X} {v : X → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → X → X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : ManifoldOrientation (𝓡 3) Y} {κ : Y → X}

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
@[simp]
theorem sliceTuple_castSucc (e : Fin 3 → TangentBundle (𝓡 3) Y) (i : Fin 3) :
    sliceTuple v κ e i.castSucc = tangentMap (𝓡 3) (𝓡 4) κ (e i) := Fin.snoc_castSucc ..

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
@[simp]
theorem sliceTuple_last (e : Fin 3 → TangentBundle (𝓡 3) Y) :
    sliceTuple v κ e (Fin.last 3) = ⟨κ (e 0).proj, -v (κ (e 0).proj)⟩ := Fin.snoc_last ..

omit [IsManifold (𝓡 4) ∞ X] in
/-- A smooth field gives continuous reversed vectors along a continuous map. -/
theorem continuous_neg_field [IsManifold (𝓡 4) 1 X]
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    {Z : Type*} [TopologicalSpace Z] {g : Z → X} (hg : Continuous g) :
    Continuous fun z => (⟨g z, -v (g z)⟩ : TangentBundle (𝓡 4) X) := by
  have h := continuous_tangentVector_combination (X := Z) (b := g) (v := fun z => v (g z))
    (w := fun z => v (g z)) (a := fun _ => (-1 : ℝ)) (c := fun _ => 0)
    (hv.continuous.comp hg) (hv.continuous.comp hg) continuous_const continuous_const
  simpa using h

namespace IsFlowSlice

variable (h : IsFlowSlice oX v o κ)
  (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))

/-- The completion of the frames of a slice. -/
def frames : C(PositiveFrames o 3, PositiveFrames oX 4) :=
  ⟨fun e => ⟨sliceTuple v κ e.1, h.oriented e.1 e.2⟩, Continuous.subtype_mk
    (continuous_pi fun i => Fin.lastCases
      (by
        simp only [sliceTuple_last]
        exact continuous_neg_field hv (h.contMDiff.continuous.comp
          (PositiveFrames.foot o 3).continuous))
      (fun j => by
        simp only [sliceTuple_castSucc]
        exact (h.contMDiff.continuous_tangentMap (by simp)).comp
          ((continuous_apply j).comp continuous_subtype_val)) i) _⟩

/-- The completion of a full turn is a full turn. -/
theorem isPlaneTurn_frames {γ : C(Circle, PositiveFrames o 3)} (hγ : IsPlaneTurn γ) :
    IsPlaneTurn ((h.frames hv).comp γ) := by
  obtain ⟨e, he⟩ := hγ
  refine ⟨h.frames hv e, fun t i => ?_⟩
  have hp : ∀ j k, (e.1 j).proj = (e.1 k).proj := fun j k => by
    obtain ⟨x, -, hx, -⟩ := e.2
    rw [hx j, hx k]
  have hfoot : ((γ (Circle.exp t)).1 0).proj = (e.1 0).proj := (he t 0).1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine ⟨?_, ?_⟩
    · show (sliceTuple v κ (γ (Circle.exp t)).1 _).proj = (sliceTuple v κ e.1 _).proj
      rw [sliceTuple_last, sliceTuple_last, hfoot]
    · intro w
      simp only [show Fin.last 3 ≠ (0 : Fin 4) by decide, show Fin.last 3 ≠ (1 : Fin 4) by decide,
        if_false]
      show (sliceTuple v κ (γ (Circle.exp t)).1 _).2 = (sliceTuple v κ e.1 _).2
      rw [sliceTuple_last, sliceTuple_last, hfoot]
  · obtain ⟨hpj, hvj⟩ := he t j
    refine ⟨?_, ?_⟩
    · show (sliceTuple v κ (γ (Circle.exp t)).1 _).proj = (sliceTuple v κ e.1 _).proj
      rw [sliceTuple_castSucc, sliceTuple_castSucc]
      exact congrArg κ hpj
    · intro w
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        differential (𝓡 3) (𝓡 4) κ (e.1 0).proj
      let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => (e.1 k).2
      have hw : ∀ k : Fin 3, w k.castSucc = L (u k) := fun k => by
        show (sliceTuple v κ e.1 k.castSucc).2 = _
        rw [sliceTuple_castSucc]
        show differential (𝓡 3) (𝓡 4) κ (e.1 k).proj (e.1 k).2 = _
        rw [hp k 0]
      have hl : (sliceTuple v κ (γ (Circle.exp t)).1 j.castSucc).2 =
          L (if j = 0 then Real.cos t • u 0 + Real.sin t • u 1
            else if j = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u j) := by
        rw [sliceTuple_castSucc]
        show differential (𝓡 3) (𝓡 4) κ ((γ (Circle.exp t)).1 j).proj _ = _
        rw [hpj, hp j 0, hvj]
      refine hl.trans ?_
      rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
        show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl, hw, hw, hw]
      simp only [Fin.castSucc_inj]
      split_ifs
      · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
      · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
      · rfl

/-- The restriction of a spin structure to a slice. -/
def restrictSpin (τ : ManifoldSpinStructure oX 4) : ManifoldSpinStructure o 3 where
  finrank_eq := finrank_euclideanSpace_fin
  monodromy := τ.monodromy.comp (singularHomologyMap 1 (h.frames hv))
  monodromy_planeTurn γ hγ := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact τ.monodromy_planeTurn _ (h.isPlaneTurn_frames hv hγ)

/-- The monodromy of the restriction. -/
theorem restrictSpin_monodromy (τ : ManifoldSpinStructure oX 4)
    (γ : C(Circle, PositiveFrames o 3)) :
    (h.restrictSpin hv τ).monodromy (closedCurveClass γ) =
      τ.monodromy (closedCurveClass ((h.frames hv).comp γ)) := by
  show τ.monodromy.comp (singularHomologyMap 1 (h.frames hv)) _ = _
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

include h in
/-- The differential of a slice and the field make a basis of the tangent space. -/
theorem exists_basis_linearIndependent (y : Y) :
    ∃ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
        (fun i => differential (𝓡 3) (𝓡 4) κ y (b i)) (-v (κ y)) :
          Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)), IsPositiveFrame (o.orient y) b := by
    induction o.orient y using Module.Ray.ind with | h f hf =>
    set b₀ := finBasis ℝ (EuclideanSpace ℝ (Fin 3))
    have hne : f b₀ ≠ 0 := f.map_basis_ne_zero_iff b₀ |>.2 hf
    let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := Fin.cast h3.symm 0
    rcases hne.lt_or_gt with hlt | hgt
    · let u : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝˣ := update (fun _ => 1) k (-1)
      refine ⟨b₀.unitsSMul u, (isPositiveFrame_rayOfNeZero hf).2 ?_⟩
      have : (b₀.unitsSMul u : _ → EuclideanSpace ℝ (Fin 3)) = update b₀ k (-b₀ k) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [u, Basis.unitsSMul_apply]
        · simp [u, Basis.unitsSMul_apply, hi]
      rw [this, f.map_update_neg, update_eq_self]
      linarith
    · exact ⟨b₀, (isPositiveFrame_rayOfNeZero hf).2 hgt⟩
  refine ⟨b.reindex (finCongr h3), ?_⟩
  obtain ⟨x, h4, -, hpos⟩ := h.oriented (fun i => ⟨y, b.reindex (finCongr h3) i⟩)
    ⟨y, h3, fun _ => rfl, by simpa using hb⟩
  refine (linearIndependent_equiv (finCongr h4)).1 ?_
  obtain ⟨g, -, -, hg⟩ := hpos
  by_contra hdep
  refine hg.ne' (g.map_linearDependent _ fun hli => hdep ?_)
  have hE : ∀ k, ((sliceTuple v κ (fun i => ⟨y, b.reindex (finCongr h3) i⟩) k).2 :
      EuclideanSpace ℝ (Fin 4)) = Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
        (fun i => differential (𝓡 3) (𝓡 4) κ y (b.reindex (finCongr h3) i)) (-v (κ y)) k :=
          fun k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [sliceTuple_last, Fin.snoc_last]
    · rw [sliceTuple_castSucc, Fin.snoc_castSucc]; rfl
  rw [show (fun i => ((sliceTuple v κ (fun i => ⟨y, b.reindex (finCongr h3) i⟩) (Fin.cast h4 i)).2 :
      EuclideanSpace ℝ (Fin 4))) = _ from funext fun i => hE (Fin.cast h4 i)] at hli
  exact hli

include h in
/-- The differential of a slice meets the field in zero only. -/
theorem eq_zero_of_differential_eq {y : Y} {w : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (e : differential (𝓡 3) (𝓡 4) κ y w = r • v (κ y)) : w = 0 := by
  obtain ⟨b, hb⟩ := h.exists_basis_linearIndependent y
  have hz := Fintype.linearIndependent_iff.1 hb (Fin.snoc (b.repr w) r) (by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_neg, ← e, ← map_smul, ← map_sum, b.sum_repr,
      add_neg_cancel])
  exact b.repr.injective (Finsupp.ext fun j => by simpa using hz j.castSucc)

include h in
/-- The field does not vanish on a slice. -/
theorem field_ne_zero (y : Y) : v (κ y) ≠ 0 := fun e => by
  obtain ⟨b, hb⟩ := h.exists_basis_linearIndependent y
  exact hb.ne_zero (Fin.last 3) (by rw [Fin.snoc_last, e, neg_zero])

/-- The time maps of a flow carry the field to itself. -/
theorem _root_.Canon.IsFlowOf.differential_time_field
    (hφ : IsFlowOf φ v) (t : ℝ) (x : X) :
    differential (𝓡 4) (𝓡 4) (φ t) x (v x) = v (φ t x) := by
  have h0 := hφ.isIntegralCurve x 0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => φ t (φ s x)) 0
      ((differential (𝓡 4) (𝓡 4) (φ t) x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (v (φ 0 x)))) :=
    HasMFDerivAt.comp (g := φ t) 0 (by
      rw [hφ.map_zero]
      exact ((hφ.contMDiff_time t).mdifferentiableAt (by simp)).hasMFDerivAt) h0
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => φ t (φ s x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (φ t x))) := by
    have := (hφ.isIntegralCurve (φ t x) 0)
    simp only [hφ.map_zero] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show φ t (φ s x) = φ s (φ t x)
    rw [← hφ.map_add, ← hφ.map_add, add_comm]
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  show mfderiv (𝓡 4) (𝓡 4) (φ t) x (v x) = v (φ t x)
  simp only [hφ.map_zero] at h3
  exact (congrArg (mfderiv (𝓡 4) (𝓡 4) (φ t) x) (one_smul ℝ (v x)).symm).trans
    (h3.trans (one_smul ℝ _))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of a slid map: the pushed vector and a multiple of the field. -/
theorem differential_slide (hφ : IsFlowOf φ v) {T : Y → ℝ} {y : Y}
    (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) T y) (hκ : MDifferentiableAt (𝓡 3) (𝓡 4) κ y)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, differential (𝓡 3) (𝓡 4) (fun y => φ (T y) (κ y)) y w =
      a • v (φ (T y) (κ y)) +
        differential (𝓡 4) (𝓡 4) (φ (T y)) (κ y) (differential (𝓡 3) (𝓡 4) κ y w) := by
  have hg : MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 4)) (fun y => (T y, κ y)) y := hT.prodMk hκ
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) (fun p : ℝ × X => φ p.1 p.2) (T y, κ y) :=
    hφ.contMDiff.mdifferentiable (by simp) _
  refine ⟨differential (𝓡 3) 𝓘(ℝ, ℝ) T y w, ?_⟩
  show mfderiv (𝓡 3) (𝓡 4) ((fun p : ℝ × X => φ p.1 p.2) ∘ fun y => (T y, κ y)) y w = _
  rw [mfderiv_comp y hF hg, mfderiv_prodMk hT hκ]
  show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) (fun p : ℝ × X => φ p.1 p.2) (T y, κ y)
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) T y w, mfderiv (𝓡 3) (𝓡 4) κ y w) = _
  refine (mfderiv_prod_eq_add_apply hF).trans (congrArg₂ (· + ·) ?_ rfl)
  exact DFunLike.congr_fun (hφ.isIntegralCurve (κ y) (T y)).mfderiv _

include h in
/-- A slid slice has independent completed frames. -/
theorem linearIndependent_slide (hφ : IsFlowOf φ v) {T : Y → ℝ} {y : Y}
    (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) T y) {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hw : LinearIndependent ℝ w) :
    LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun i => differential (𝓡 3) (𝓡 4) (fun y => φ (T y) (κ y)) y (w i))
      (-v (φ (T y) (κ y))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have hκ : MDifferentiableAt (𝓡 3) (𝓡 4) κ y := h.contMDiff.mdifferentiable (by simp) y
  choose a ha using fun i => differential_slide hφ hT hκ (w i)
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ha, smul_add, Finset.sum_add_distrib] at hc
  set D := differential (𝓡 4) (𝓡 4) (φ (T y)) (κ y)
  set L := differential (𝓡 3) (𝓡 4) κ y
  have hinj : Injective D :=
    (bijective_differential (hφ.isLocalDiffeomorph_time (T y) (κ y)) (by simp)).1
  set r := (∑ i, c i.castSucc * a i) - c (Fin.last 3)
  have e : L (∑ i, c i.castSucc • w i) = (-r) • v (κ y) := by
    refine hinj ?_
    rw [map_smul D, hφ.differential_time_field, map_sum, map_sum]
    simp only [map_smul]
    rw [eq_neg_of_add_eq_zero_right (a := (∑ x : Fin 3, c x.castSucc • a x • v (φ (T y) (κ y))) +
      c (Fin.last 3) • -v (φ (T y) (κ y))) (b := ∑ x : Fin 3, c x.castSucc • D (L (w x))) ?_]
    · simp only [r, smul_smul, ← Finset.sum_smul]
      module
    · rw [← hc]; abel
  have hz := h.eq_zero_of_differential_eq e
  have hc3 : ∀ i : Fin 3, c i.castSucc = 0 := Fintype.linearIndependent_iff.1 hw _ hz
  intro i
  refine Fin.lastCases ?_ (fun j => hc3 j) i
  by_contra hne
  have hv0 : v (φ (T y) (κ y)) = 0 := by
    have hc' : c (Fin.last 3) • v (φ (T y) (κ y)) = 0 := by simpa [hc3] using hc
    exact (smul_eq_zero.1 hc').resolve_left hne
  exact h.field_ne_zero y (hinj (by rw [hφ.differential_time_field, hv0, map_zero]))

/-- The slice slid by the multiple `s` of the time `T`. -/
def slide (φ : ℝ → X → X) (κ : Y → X) (T : Y → ℝ) (s : ℝ) (y : Y) : X := φ (s * T y) (κ y)

include h in
/-- Sliding is smooth in the factor and the point together. -/
theorem contMDiffOn_slide (hφ : IsFlowOf φ v) {T : Y → ℝ} {U : Set Y}
    (hT : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ T U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (fun q : ℝ × Y => slide φ κ T q.1 q.2)
      (univ ×ˢ U) :=
  hφ.contMDiff.comp_contMDiffOn
    ((contMDiffOn_fst.mul (hT.comp contMDiffOn_snd fun _ hq => hq.2)).prodMk
    ((h.contMDiff.comp contMDiff_snd).contMDiffOn))

include h hv in
/-- The completed frames of the slid slices form a continuous family of positive frames. -/
theorem exists_slideFrames (hφ : IsFlowOf φ v) {T : Y → ℝ} {U : Set Y} (hU : IsOpen U)
    (hT : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ T U) :
    ∃ Φ : C(ℝ × {e : PositiveFrames o 3 // (e.1 0).proj ∈ U}, PositiveFrames oX 4),
      ∀ s e, (Φ (s, e)).1 = sliceTuple v (slide φ κ T s) e.1.1 := by
  set Z := ℝ × {e : PositiveFrames o 3 // (e.1 0).proj ∈ U}
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hG := h.contMDiffOn_slide hφ hT
  have hfoot : ∀ (q : Z) (i : Fin 3), (q.2.1.1 i).proj = (q.2.1.1 0).proj := fun q i => by
    obtain ⟨x, -, hx, -⟩ := q.2.1.2
    rw [hx i, hx 0]
  have hvec : ∀ i : Fin 3, Continuous fun q : Z =>
      tangentMap (𝓡 3) (𝓡 4) (slide φ κ T q.1) (q.2.1.1 i) := fun i => by
    have hpair : Continuous fun q : Z =>
        (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) Y).symm
          ((⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), q.2.1.1 i) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        ((((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).comp
          continuous_fst).prodMk ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    have hmem : ∀ q : Z, (q.1, (q.2.1.1 i).proj) ∈ (univ : Set ℝ) ×ˢ U := fun q =>
      ⟨trivial, (hfoot q i).symm ▸ q.2.2⟩
    refine ((hG.continuousOn_tangentMapWithin (by simp) hopen.uniqueMDiffOn).comp_continuous hpair
      hmem).congr fun q => ?_
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
        (fun q : ℝ × Y => slide φ κ T q.1 q.2) (q.1, (q.2.1.1 i).proj) :=
      (hG.contMDiffAt (hopen.mem_nhds (hmem q))).mdifferentiableAt (by simp)
    refine (tangentMapWithin_eq_tangentMap (hopen.uniqueMDiffWithinAt (hmem q)) hd).trans ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun q : ℝ × Y => slide φ κ T q.1 q.2)
      (q.1, (q.2.1.1 i).proj) ((0 : ℝ), (q.2.1.1 i).2) = _
    refine (mfderiv_prod_eq_add_apply hd).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hlast : Continuous fun q : Z =>
      (⟨slide φ κ T q.1 (q.2.1.1 0).proj, -v (slide φ κ T q.1 (q.2.1.1 0).proj)⟩ :
        TangentBundle (𝓡 4) X) := by
    refine continuous_neg_field hv
      ((hG.continuousOn.comp_continuous (f := fun q : Z => (q.1, (q.2.1.1 0).proj)) ?_
      fun q => ⟨trivial, q.2.2⟩))
    exact continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  have hall : ∀ i, Continuous fun q : Z => sliceTuple v (slide φ κ T q.1) q.2.1.1 i :=
    fun i => Fin.lastCases (by simp only [sliceTuple_last]; exact hlast)
      (fun j => by simp only [sliceTuple_castSucc]; exact hvec j) i
  have hpos : ∀ q : Z, IsPositiveTangentFrame oX (sliceTuple v (slide φ κ T q.1) q.2.1.1) := by
    rintro ⟨s, e, he⟩
    set y := (e.1 0).proj with hy
    have hp : ∀ (r : ℝ) (k : Fin 4), (sliceTuple v (slide φ κ T r) e.1 k).proj = slide φ κ T r y :=
      fun r k => by
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [sliceTuple_last]
        · rw [sliceTuple_castSucc]
          exact congrArg (slide φ κ T r) (hfoot (r, ⟨e, he⟩) j)
    let w : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun r k =>
      (sliceTuple v (slide φ κ T r) e.1 k).2
    have heq : ∀ r, (fun k => (⟨slide φ κ T r y, w r k⟩ : TangentBundle (𝓡 4) X)) =
        sliceTuple v (slide φ κ T r) e.1 := fun r =>
      funext fun k => TotalSpace.ext (hp r k).symm (heq_of_eq rfl)
    have key := IsPositiveTangentFrame.of_path (o := oX) (b := fun r => slide φ κ T r y) (w := w)
      finrank_euclideanSpace_fin (fun k => ?_) (fun r => ?_) (s₀ := 0) ?_ s
    · exact heq s ▸ key
    · exact (((hall k).comp (Continuous.prodMk_left (⟨e, he⟩ :
        {e : PositiveFrames o 3 // (e.1 0).proj ∈ U}))).congr fun r => (congrFun (heq r) k).symm)
    · have hw3 : LinearIndependent ℝ fun i => ((e.1 i).2 : EuclideanSpace ℝ (Fin 3)) := by
        obtain ⟨x, h3, -, hpf⟩ := e.2
        obtain ⟨g, -, -, hg⟩ := hpf
        refine (linearIndependent_equiv (finCongr h3)).1 ?_
        by_contra hdep
        exact hg.ne' (g.map_linearDependent _ hdep)
      have hTr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => r * T y) y :=
        ((contMDiffAt_const (c := r)).mul
          (hT.contMDiffAt (hU.mem_nhds he))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hE : w r = Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
          (fun i => differential (𝓡 3) (𝓡 4) (fun y => φ (r * T y) (κ y)) y (e.1 i).2)
          (-v (φ (r * T y) (κ y))) := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · show (sliceTuple v (slide φ κ T r) e.1 (Fin.last 3)).2 = _
          rw [sliceTuple_last, Fin.snoc_last]
          rfl
        · show (sliceTuple v (slide φ κ T r) e.1 j.castSucc).2 = _
          rw [sliceTuple_castSucc, Fin.snoc_castSucc]
          show differential (𝓡 3) (𝓡 4) (slide φ κ T r) (e.1 j).proj (e.1 j).2 = _
          rw [hfoot (r, ⟨e, he⟩) j]
          rfl
      rw [hE]
      exact h.linearIndependent_slide hφ hTr hw3
    · rw [heq 0]
      have h0 : slide φ κ T 0 = κ := funext fun y => by simp [slide, hφ.map_zero]
      rw [h0]
      exact h.oriented e.1 e.2
  exact ⟨⟨fun q => ⟨_, hpos q⟩, Continuous.subtype_mk (continuous_pi hall) _⟩, fun _ _ => rfl⟩

include h hv in
/-- A slice slid by a smooth time is a slice. -/
theorem retime (hφ : IsFlowOf φ v) {T : Y → ℝ} (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T) :
    IsFlowSlice oX v o fun y => φ (T y) (κ y) where
  contMDiff := hφ.contMDiff.comp (hT.prodMk h.contMDiff)
  oriented e he := by
    obtain ⟨Φ, hΦ⟩ := h.exists_slideFrames hv hφ isOpen_univ hT.contMDiffOn
    have := (Φ (1, ⟨⟨e, he⟩, trivial⟩)).2
    rwa [hΦ, show slide φ κ T 1 = fun y => φ (T y) (κ y) from
      funext fun y => by simp [slide]] at this

variable {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o' : ManifoldOrientation (𝓡 3) Y'} {κ' : Y' → X}

/-- A spin structure restricts alike to two slices where one is the other slid along the flow,
on curves of frames there. -/
theorem monodromy_eq_of_retime (h' : IsFlowSlice oX v o' κ') (hφ : IsFlowOf φ v) {T : Y → ℝ}
    {j : Y → Y'} {U : Set Y} (hU : IsOpen U) (hT : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ T U)
    (hj : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j U) (he : ∀ y ∈ U, κ' (j y) = φ (T y) (κ y))
    (τ : ManifoldSpinStructure oX 4) (γ : C(Circle, PositiveFrames o 3))
    (δ : C(Circle, PositiveFrames o' 3)) (hγ : ∀ z, ((γ z).1 0).proj ∈ U)
    (hδ : ∀ z i, (δ z).1 i = tangentMap (𝓡 3) (𝓡 3) j ((γ z).1 i)) :
    (h'.restrictSpin hv τ).monodromy (closedCurveClass δ) =
      (h.restrictSpin hv τ).monodromy (closedCurveClass γ) := by
  rw [restrictSpin_monodromy, restrictSpin_monodromy]
  refine congrArg _ (closedCurveClass_eq_of_homotopic (ContinuousMap.Homotopic.symm ?_))
  obtain ⟨Φ, hΦ⟩ := h.exists_slideFrames hv hφ hU hT
  let H : C(unitInterval × Circle, PositiveFrames oX 4) :=
    Φ.comp ⟨fun q => ((q.1 : ℝ), ⟨γ q.2, hγ q.2⟩), by fun_prop⟩
  refine ⟨⟨H, fun z => Subtype.ext ((hΦ _ _).trans ?_), fun z => Subtype.ext ((hΦ _ _).trans ?_)⟩⟩
  · show sliceTuple v (slide φ κ T ((0 : unitInterval) : ℝ)) (γ z).1 = sliceTuple v κ (γ z).1
    rw [show slide φ κ T ((0 : unitInterval) : ℝ) = κ from
      funext fun y => by simp [slide, hφ.map_zero]]
  · show sliceTuple v (slide φ κ T ((1 : unitInterval) : ℝ)) (γ z).1 = sliceTuple v κ' (δ z).1
    have hp : ∀ i, ((γ z).1 i).proj = ((γ z).1 0).proj := fun i => by
      obtain ⟨x, -, hx, -⟩ := (γ z).2
      rw [hx i, hx 0]
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [sliceTuple_last, sliceTuple_last, hδ z 0]
      show (⟨_, _⟩ : TangentBundle (𝓡 4) X) = ⟨κ' (j _), -v (κ' (j _))⟩
      rw [he _ (hγ z)]
      refine TotalSpace.ext (by simp [slide]) (heq_of_eq ?_)
      show -v (slide φ κ T ((1 : unitInterval) : ℝ) _) = -v _
      simp [slide]
    · rw [sliceTuple_castSucc, sliceTuple_castSucc, hδ z i]
      have hmem : ((γ z).1 i).proj ∈ U := hp i ▸ hγ z
      rw [← tangentMap_comp_at ((γ z).1 i) (h'.contMDiff.mdifferentiable (by simp) _)
        ((hj.contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))]
      refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · show slide φ κ T _ _ = κ' (j _)
        rw [he _ hmem]
        simp [slide]
      · show mfderiv (𝓡 3) (𝓡 4) (slide φ κ T ((1 : unitInterval) : ℝ)) _ _ =
          mfderiv (𝓡 3) (𝓡 4) (κ' ∘ j) _ _
        rw [Filter.EventuallyEq.mfderiv_eq (f := κ' ∘ j) (Filter.eventually_of_mem
          (hU.mem_nhds hmem) fun y hy => ?_)]
        · rfl
        · show slide φ κ T _ y = κ' (j y)
          rw [he y hy]
          simp [slide]

end IsFlowSlice

end Canon

end
