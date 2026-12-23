/-
The lines of a curve at rest are determined by the field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlainWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.SameZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticMotions

/-!
# Places of lines at rest

A curve of lines at rest follows the field, and its lines end on the axes of the handles. So two
such curves for one field have the same lines. If functions on the wide strip are complex linear,
then the frames of the normal planes have the same scales, too.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.lines_eq`
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace VectorField
open scoped ContDiff Manifold Quaternion
open private fderiv_eq_pathDeriv IsCurveSetting.exists_eq_smul from
  Canon.Lemmas.SeibergWitten.VortexSurface.StaticMotions
open private exists_derivMap_eq_mul from Canon.Lemmas.SeibergWitten.VortexSurface.SameZeros

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In the coordinates `Φ` the curve `γ` runs along the vector field `V` at the time `t`. -/
private def IsAlong (Φ : ℂ × ℝ → M) (V : (x : M) → TangentSpace (𝓡 3) x) (γ : ℝ → ℂ) (t : ℝ) :
    Prop :=
  ∃ (γ' : ℂ) (c : ℝ), HasDerivAt γ γ' t ∧
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (γ t, t) (γ', (1 : ℝ)) = c • V (Φ (γ t, t))

variable [IsManifold (𝓡 3) ∞ M] {Φ : ℂ × ℝ → M} {V : (x : M) → TangentSpace (𝓡 3) x}
  (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M))
  {D : Set (ℂ × ℝ)} (hΦ : ∀ p ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Φ p) {γ γ₁ : ℝ → ℂ}
include hV hΦ

/-- Curves along a vector field are determined by one point, locally. -/
private theorem eventuallyEq_of_isAlong {t₀ : ℝ} (h0 : γ t₀ = γ₁ t₀)
    (h : ∀ᶠ t in 𝓝 t₀, (γ t, t) ∈ D ∧ IsAlong Φ V γ t)
    (h₁ : ∀ᶠ t in 𝓝 t₀, (γ₁ t, t) ∈ D ∧ IsAlong Φ V γ₁ t) : γ =ᶠ[𝓝 t₀] γ₁ := by
  let η : ℂ × ℝ → ℂ × ℝ := mpullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ V
  have hinv (p : ℂ × ℝ) (hp : p ∈ D) : (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p).IsInvertible :=
    ⟨(hΦ p hp).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hη (p : ℂ × ℝ) (hp : p ∈ D) : ContDiffAt ℝ ∞ η p :=
    contMDiffAt_vectorSpace_iff_contDiffAt.1 (ContMDiffAt.mpullback_vectorField_preimage (n := ∞)
      (hV (Φ p)) (hΦ p hp).contMDiffAt (hinv p hp) (by simp))
  have hkey {γ : ℝ → ℂ} {t : ℝ} (hp : (γ t, t) ∈ D) (h : IsAlong Φ V γ t) :
      (η (γ t, t)).2 ≠ 0 ∧ HasDerivAt γ ((η (γ t, t)).2⁻¹ • (η (γ t, t)).1) t := by
    obtain ⟨γ', c, h1, h2⟩ := h
    have h3 : (γ', (1 : ℝ)) = c • η (γ t, t) := by
      refine (hinv _ hp).injective (h2.trans (Eq.symm ((map_smul _ c _).trans ?_)))
      exact congrArg (c • ·) ((hinv _ hp).self_apply_inverse _)
    have h4 : 1 = c * (η (γ t, t)).2 := congrArg Prod.snd h3
    have h5 : γ' = c • (η (γ t, t)).1 := congrArg Prod.fst h3
    refine ⟨fun h => by simp [h] at h4, h1.congr_deriv ?_⟩
    rw [h5, eq_inv_of_mul_eq_one_left h4.symm]
  have hp₀ := h.self_of_nhds
  obtain ⟨K, s, hs, hK⟩ := ((((hη _ hp₀.1).snd.inv (hkey hp₀.1 hp₀.2).1).smul
    (hη _ hp₀.1).fst).of_le (by simp : 1 ≤ ∞)).exists_lipschitzOnWith
  have hmem {γ : ℝ → ℂ} (hγ : s ∈ 𝓝 (γ t₀, t₀))
      (h : ∀ᶠ t in 𝓝 t₀, (γ t, t) ∈ D ∧ IsAlong Φ V γ t) : ∀ᶠ t in 𝓝 t₀,
        HasDerivAt γ ((η (γ t, t)).2⁻¹ • (η (γ t, t)).1) t ∧ γ t ∈ {z | (z, t) ∈ s} := by
    have h1 : ContinuousAt (fun t => (γ t, t)) t₀ :=
      (hkey h.self_of_nhds.1 h.self_of_nhds.2).2.continuousAt.prodMk continuousAt_id
    filter_upwards [h, h1 hγ] with t ht hts using ⟨(hkey ht.1 ht.2).2, hts⟩
  exact ODE_solution_unique_of_eventually (K := K) (s := fun t => {z | (z, t) ∈ s})
    (v := fun t z => (η (z, t)).2⁻¹ • (η (z, t)).1)
    (.of_forall fun t z hz w hw => (hK hz hw).trans_eq (by simp [Prod.edist_eq])) (hmem hs h)
      (hmem (h0 ▸ hs) h₁) h0

/-- **Curves along a vector field** are determined by one point. -/
private theorem eqOn_of_isAlong {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (h0 : γ t₀ = γ₁ t₀)
    (h : ∀ t ∈ Ioo a b, (γ t, t) ∈ D ∧ IsAlong Φ V γ t)
    (h₁ : ∀ t ∈ Ioo a b, (γ₁ t, t) ∈ D ∧ IsAlong Φ V γ₁ t) : EqOn γ γ₁ (Ioo a b) := by
  have h2 {t : ℝ} (ht : t ∈ Ioo a b) (h0 : γ t = γ₁ t) : γ =ᶠ[𝓝 t] γ₁ :=
    eventuallyEq_of_isAlong hV hΦ h0 (eventually_of_mem (isOpen_Ioo.mem_nhds ht) h)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) h₁)
  have h3 {γ : ℝ → ℂ} {t : ℝ} (h : IsAlong Φ V γ t) : ContinuousAt γ t := by
    obtain ⟨_, _, h, -⟩ := h
    exact h.continuousAt
  refine fun t ht => (isPreconnected_Ioo.subset_of_closure_inter_subset (u := {t | γ =ᶠ[𝓝 t] γ₁})
    isOpen_setOfPred_eventually_nhds ⟨t₀, ht₀, h2 ht₀ h0⟩ ?_ ht).eq_of_nhds
  rintro t ⟨ht, ht'⟩
  exact h2 ht' (tendsto_nhds_unique_of_frequently_eq (h3 (h t ht').2) (h3 (h₁ t ht').2)
    ((mem_closure_iff_frequently.1 ht).mono fun _ h => EventuallyEq.eq_of_nhds h))

end Field

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W W₁ : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h ξ₁ h₁ : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g} {Z : StripSize g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {A' : ℝ} (hε : ε < 1 / 2) (hμ : 0 < μ) (hd : 0 ≤ d)
  (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hZ : N.IsStripSize s Z)
include hε hZ

namespace AlignedField

/-- The points of the lines behind the pages. -/
private theorem IsStillCurve.exists_place (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {j : Fin g ⊕ Fin g}
    {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
    let i : Fin g := j.elim id id
    let f (y : ℂ) : M := N.line j (y, t)
    X.σ 0 (f (ξ j t)) = 0 ∧
      (X.π (0, f (ξ j t))).re ∈ Ioo (Z.q' i false - Z.r) (Z.q' i true + Z.r) ∧
      ∀ b : ℂ, X.L (0, f (ξ j t)) (EuclideanSpace.single i b) =
        fderiv ℝ (fun y => X.σ 0 (f y)) (ξ j t)
          (turnFrame (N.turn j (ξ j t, t)) (b.re / h j t + b.im * I)) := by
  intro i f
  have hc : 0 < 1 - 2 * ε := by linarith
  let y : ℝ := -(t / (1 - 2 * ε))
  let z : ℝ := (edgeCoord (zeroSign j) y).re
  have hy : y ∈ Ioo (N.axisPlace 0 j) 0 := by
    rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub, neg_div]
    exact ⟨neg_lt_neg (by gcongr; exact ht.2), neg_neg_of_pos (div_pos ht.1 hc)⟩
  have h1 : (edgeCoord (zeroSign j) z).re = y := by
    obtain h1 | h1 := zeroSign_eq j <;> simp [z, edgeCoord, h1]
  have h2 : -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re = t := by
    simp only [h1, y]
    field_simp
  obtain ⟨e1, e2, -, e4⟩ := hX.line j z (by rwa [h1])
  simp only [h2] at e1 e2 e4
  refine ⟨e1, ?_, fun b => (e4 _).trans (by simp [i, f])⟩
  rw [e2, ofReal_re]
  obtain ⟨-, h3, h4, h5⟩ := hXw.hasBarriers.left i
  obtain ⟨h6, h7, h8, -⟩ := hXw.hasBarriers.right i
  have hr := Z.r_pos
  simp only [hZ.p_eq, edgePlaces, if_true, Bool.false_eq_true, if_false] at h4 h5 h6 h7
  obtain j | j := j
  · have h9 : z = 1 - y := by simp [z, edgeCoord, zeroSign]; ring
    exact ⟨by linarith [hy.2], by linarith [show N.axisPlace 0 (.inl i) < y from hy.1]⟩
  · have h9 : z = y := by simp [z, edgeCoord, zeroSign]
    exact ⟨by linarith [show N.axisPlace 0 (.inr i) < y from hy.1], by linarith [hy.2]⟩

/-- The scales of the frames, if functions on the wide strip are complex linear. -/
private theorem IsStillCurve.norm_eq (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (h0 : X.Z = ∅)
    (hR : N.HasPlainWalls s Z he u X) {j : Fin g ⊕ Fin g} {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
    let D (b : ℂ) : ℍ[ℝ] := fderiv ℝ (fun y => X.σ 0 (N.line j (y, t))) (ξ j t)
      (turnFrame (N.turn j (ξ j t, t)) b)
    ‖D 1‖ = h j t * ‖D I‖ := by
  intro D
  obtain ⟨e1, e2, e3⟩ := hX.exists_place hε hZ hXw ht
  have h1 := (hR.lift_smul e1 ⟨by simp [h0], e2⟩ (EuclideanSpace.single (j.elim id id) 1)).1
  have h2 : I • EuclideanSpace.single (j.elim id id) (1 : ℂ) =
      EuclideanSpace.single (j.elim id id) I := by
    ext k
    simp
  have h3 := hX.pos j t
  have h4 : ((1 : ℂ).re / h j t + (1 : ℂ).im * I : ℂ) = (h j t)⁻¹ • (1 : ℂ) := by simp
  rw [h2, e3, e3, h4, map_smul, map_smul] at h1
  replace h1 := congrArg norm h1
  rw [norm_neg, norm_mul, norm_imQ (dotProduct_direction_self he u
    (hXw.isCurveSetting.field_ne_zero _)), mul_one, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos h3] at h1
  have h5 : ‖D I‖ = (h j t)⁻¹ * ‖D 1‖ := by simpa using h1
  rw [h5, mul_inv_cancel_left₀ h3.ne']

variable (hδ : 0 < δ)
include hμ hν hδ

/-- **The lines follow the field.** -/
private theorem IsStillCurve.isAlong (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXs : X.IsStatic Z.c)
    (h0 : X.Z = ∅) {j : Fin g ⊕ Fin g} {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
    let y : M := N.line j (ξ j t, t)
    X.L (0, y) (EuclideanSpace.single (j.elim id id) I) ≠ 0 ∧
      (∃ k : ℝ, 0 < k ∧ G.field y = k • X.v 0 y) ∧
      IsAlong (N.line j) (fun y => ∑ k, G.field y k • e k y) (fun t => ξ j t) t := by
  intro y
  obtain ⟨e1, e2, e3⟩ := hX.exists_place hε hZ hXw ht
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) :=
    hXw.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hy : (0, y) ∈ X.Ω := hXw.mem_of_weight_pos 0 y
    (by linarith [hXw.le_weight 0 y e1 _ ⟨by simp [h0], e2⟩])
  have hker (h : ℍ[ℝ]) (hre : h.re = 0) (hh : pathDeriv e (fun _ => X.σ 0) 0 y h = 0) :
      ∃ a : ℝ, h = a • imQ (X.v 0 y) := by
    have h1 : X.σ = fun _ => X.σ 0 := funext hXs.section_eq
    refine IsCurveSetting.exists_eq_smul hXw.isCurveSetting hy e1 ?_ hre (by rwa [h1])
    rw [h1]
    simp [pathDeriv]
  have hτ : -zeroSign j ≠ 0 := by
    obtain h1 | h1 := zeroSign_eq j <;> simp [h1]
  have hp : ((ξ j t : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using by positivity⟩
  have hΦ := (N.isLineStrip j).isLocalDiffeomorphAt hτ hp
  have hΦ' := hΦ.mdifferentiableAt (by simp)
  have hΦi : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) ((ξ j t : ℂ), t)) :=
    (hΦ.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨ξ', hξ'⟩ : ∃ ξ', HasDerivAt (ξ j) ξ' t :=
    ⟨_, (((hX.contDiffOn j).contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt
      (by simp)).hasDerivAt⟩
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 (N.delay j)) : X.σ 0 (N.line j (ξ j t, t)) = 0 :=
    (hX.exists_place hε hZ hXw ht).1
  have hL : X.L (0, y) (EuclideanSpace.single (j.elim id id) I) ≠ 0 := by
    intro h1
    have h2 := eq_zero_of_fderiv_eq_zero he hΦ' hΦi hσ hker (isOpen_Ioo.uniqueDiffWithinAt ht) ht
      hξ'.ofReal_comp.hasDerivWithinAt rfl hzero ((e3 I).symm.trans h1)
    have h3 := turnCoord_turnFrame ((N.contDiffOn_turn hμ (hν j)).2 ((ξ j t : ℂ), t)
      (by simpa using hδ)) I
    rw [show turnFrame (N.turn j ((ξ j t : ℂ), t)) I = 0 by simpa using h2, map_zero] at h3
    exact I_ne_zero h3.symm
  obtain ⟨k, hk, hk'⟩ := hX.field_eq e1 (.inl fun h => hL (by rw [h]; rfl))
  have h1 : HasFDerivAt (fun q => X.σ 0 (N.line j q))
      (fderiv ℝ (fun q => X.σ 0 (N.line j q)) ((ξ j t : ℂ), t)) ((ξ j t : ℂ), t) :=
    (mdifferentiableAt_iff_differentiableAt.1
      ((hσ.mdifferentiableAt (by simp)).comp _ hΦ')).hasFDerivAt
  have h2 : fderiv ℝ (fun q => X.σ 0 (N.line j q)) ((ξ j t : ℂ), t) ((ξ' : ℂ), (1 : ℝ)) = 0 :=
    (h1.comp_hasDerivAt t (f := fun t => ((ξ j t : ℂ), t))
      (hξ'.ofReal_comp.prodMk (hasDerivAt_id t))).unique
        ((hasDerivAt_const t 0).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hzero))
  obtain ⟨q, hq⟩ := surjective_tangentVector (he := he) (p := (0, y))
    ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) ((ξ j t : ℂ), t) ((ξ' : ℂ), (1 : ℝ))) :
      ℝ × EuclideanSpace ℝ (Fin 3))
  obtain ⟨r, rfl⟩ := hker q (congrArg Prod.fst hq) ((fderiv_eq_pathDeriv hΦ' hσ hq).symm.trans h2)
  refine ⟨hL, ⟨k, hk, hk'⟩, ξ', r / k, hξ'.ofReal_comp, (congrArg Prod.snd hq).symm.trans ?_⟩
  change _ = (r / k) • ∑ i, G.field y i • e i y
  have h3 (i : Fin 3) : (r / k) • (k • X.v 0 y) i • e i y = (r * X.v 0 y i) • e i y := by
    rw [smul_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp
  rw [hk', Finset.smul_sum, Fin.sum_univ_three, h3, h3, h3]
  simp [tangentVector, imQ_imI, imQ_imJ, imQ_imK]

include hd

/-- **Two curves of lines at rest for one field have the same lines**, and the frames of the normal
planes have the same scales, if functions on the wide strip are complex linear. -/
theorem IsStillCurve.lines_eq [CompactSpace M] (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W₁ ξ₁ h₁ X₁)
    (hXw : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXw₁ : X₁.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXs : X.IsStatic Z.c)
    (hXs₁ : X₁.IsStatic Z.c) (h0 : X.Z = ∅) (h0₁ : X₁.Z = ∅) (hR : N.HasPlainWalls s Z he u X)
    (hR₁ : N.HasPlainWalls s Z he u X₁) (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
    ξ j t = ξ₁ j t ∧ h j t = h₁ j t := by
  have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, ∑ k, G.field y k • e k y⟩ : TangentBundle (𝓡 3) M) :=
    .sum_section fun k _ => (contMDiff_pi_space.1 G.contMDiff k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he k)
  have hτ : -zeroSign j ≠ 0 := by
    obtain h1 | h1 := zeroSign_eq j <;> simp [h1]
  have hp (y : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
      ((y : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using by positivity⟩
  have hξ : ξ j t = ξ₁ j t := by
    obtain ⟨t₀, ⟨h1, h2⟩, ht₀⟩ := (((hX.eventually_eq_zero j).and
      (hX₁.eventually_eq_zero j)).and (Ioo_mem_nhdsLT (N.delay_pos hμ hd j))).exists
    refine ofReal_injective (eqOn_of_isAlong hV (D := lineDomain δ μ (-δ) (N.delay j))
      (fun p hp => (N.isLineStrip j).isLocalDiffeomorphAt hτ hp) ht₀ (γ := fun t => (ξ j t : ℂ))
        (γ₁ := fun t => (ξ₁ j t : ℂ)) (by simp [h1, h2]) (fun t ht => ?_) (fun t ht => ?_) ht)
    · exact ⟨hp _ ht, (hX.isAlong hε hμ hν hZ hδ hXw hXs h0 ht).2.2⟩
    · exact ⟨hp _ ht, (hX₁.isAlong hε hμ hν hZ hδ hXw₁ hXs₁ h0₁ ht).2.2⟩
  refine ⟨hξ, ?_⟩
  let y : M := N.line j (ξ j t, t)
  obtain ⟨e1, e2, e3⟩ := hX.exists_place hε hZ hXw ht
  obtain ⟨e1', e2', -⟩ := hX₁.exists_place hε hZ hXw₁ ht
  obtain ⟨hL, ⟨k, hk, hk'⟩, -⟩ := hX.isAlong hε hμ hν hZ hδ hXw hXs h0 ht
  obtain ⟨hL', ⟨k₁, hk₁, hk₁'⟩, -⟩ := hX₁.isAlong hε hμ hν hZ hδ hXw₁ hXs₁ h0₁ ht
  have h3 := hX.norm_eq hε hZ hXw h0 hR ht
  have h4 := hX₁.norm_eq hε hZ hXw₁ h0₁ hR₁ ht
  rw [← hξ] at e1' e2' hL' hk₁' h4
  have hv : X.v 0 y = X₁.v 0 y := by
    have h5 := hk'.symm.trans hk₁'
    have h6 := congrArg (fun z => z ⬝ᵥ z) h5
    simp only [smul_dotProduct, dotProduct_smul, hXw.isCurveSetting.dotProduct_self,
      hXw₁.isCurveSetting.dotProduct_self, smul_eq_mul, mul_one] at h6
    obtain rfl : k = k₁ := by nlinarith
    exact smul_right_injective _ hk.ne' h5
  obtain ⟨q, hq, hD⟩ := exists_derivMap_eq_mul hXs hXs₁ hXw hXw₁ h0 h0₁ (y := y) (by
    rintro X' (rfl | rfl)
    exacts [⟨e1, _, _, e2, hL⟩, ⟨e1', _, _, e2', hL'⟩]) hv
  have hσ {X : WideCurve M g} {A : ℝ}
      (hX : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) :=
    hX.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h5 (b : ℂ) : ‖fderiv ℝ (fun y => X₁.σ 0 (N.line j (y, t))) (ξ j t) b‖ =
      ‖fderiv ℝ (fun y => X.σ 0 (N.line j (y, t))) (ξ j t) b‖ := by
    have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun y : ℂ => N.line j (y, t)) (ξ j t) :=
      (((N.isLineStrip j).contMDiffAt _ (hp (ξ j t) ht)).mdifferentiableAt (by simp)).comp
        (ξ j t : ℂ) (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
    obtain ⟨h, h7⟩ := exists_fderiv_eq he h6 b
    rw [h7 (hσ hXw), h7 (hσ hXw₁), hD, norm_mul, hq, mul_one]
  dsimp only at h3 h4
  rw [h5, h5, h3] at h4
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 fun h => hL ((e3 I).trans (by simpa using h))) h4

end AlignedField

end SeibergWitten.HeegaardPlug
