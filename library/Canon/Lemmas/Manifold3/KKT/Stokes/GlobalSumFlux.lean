/-
The variation of the integrals of the slices of a family: the weights cancel, the faces remain.
-/
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSum

/-!
# The variation of the integral of a graph along a family

The flux of the differential of a weight is the reading in a piece of a form of top degree on
configurations, linear in that differential.  As the weights of the pieces add up to one these
fluxes cancel, and Stokes' formula in the pieces gives the variation of the integral of a graph
along a family as minus the sum of the face integrals of all pieces.

## Main definitions

* `Manifold3.KKT.tupleDeriv`: the differential of a function of configurations in the preferred
  charts at a configuration.
* `Manifold3.KKT.graphFlux`: the flux of a function of configurations as a form of top degree.

## Main results

* `Manifold3.KKT.sum_pieceSign_mul_integral_flux`
* `Manifold3.KKT.variation_eq_sum_faces`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology Interval ENNReal

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartDomain weightedIntegrand)

section FluxMap

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The flux form follows a linear map of the space. -/
theorem fluxForm_map {B : H → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ}
    {B' : H → (ℝ × E') →ₗ[ℝ] (ℝ × E') →ₗ[ℝ] ℝ} (g : E' →ₗ[ℝ] E) {ℓ : E →ₗ[ℝ] ℝ}
    {ℓ' : E' →ₗ[ℝ] ℝ} (w : H → E')
    (hB : ∀ h ∈ T, ∀ a b, B' h a b = B h (a.1, g a.2) (b.1, g b.2))
    (hℓ : ∀ a, ℓ' a = ℓ (g a)) :
    fluxForm hp hT B' ℓ' w = fluxForm hp hT B ℓ (g ∘ w) := by
  show edgeForm hp hT B' (fun c => (ℓ' (w c), w c)) - edgeForm hp hT B' (fun c => ((0 : ℝ), w c)) =
    edgeForm hp hT B (fun c => (ℓ (g (w c)), g (w c))) -
      edgeForm hp hT B (fun c => ((0 : ℝ), g (w c)))
  congr 1 <;> refine edgeForm_congr hp hT fun h hh a b => ?_
  · rw [hB h hh, hℓ, hℓ]
  · exact hB h hh _ _

end FluxMap

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {φ : (Fin m → M) → ℝ}

/-- The coordinates of a configuration in its preferred charts. -/
def tupleCentre (x : Fin m → M) : Fin m → E3 :=
  fun v => extChartAt (𝓡 3) (x v) (x v)

/-- The configuration with given coordinates in the preferred charts at `x`. -/
def tuplePoint (x : Fin m → M) (y : Fin m → E3) : Fin m → M :=
  fun v => (extChartAt (𝓡 3) (x v)).symm (y v)

/-- The differential at `x` of a function of configurations in the preferred charts. -/
def tupleDeriv (φ : (Fin m → M) → ℝ) (x : Fin m → M) : (Fin m → E3) →L[ℝ] ℝ :=
  fderiv ℝ (fun y => φ (tuplePoint x y)) (tupleCentre x)

omit [IsManifold (𝓡 3) ∞ M] in
theorem tuplePoint_centre (x : Fin m → M) : tuplePoint x (tupleCentre x) = x :=
  funext fun v => (extChartAt (𝓡 3) (x v)).left_inv (mem_extChartAt_source (x v))

theorem contMDiffAt_tuplePoint (x : Fin m → M) (v : Fin m) :
    ContMDiffAt 𝓘(ℝ, Fin m → E3) (𝓡 3) ∞ (fun y => tuplePoint x y v) (tupleCentre x) :=
  ((contMDiffOn_extChartAt_symm (x v)).contMDiffAt
    ((isOpen_extChartAt_target (x v)).mem_nhds (mem_extChartAt_target (x v)))).comp
      (tupleCentre x) (contDiff_apply ℝ E3 v).contMDiff.contMDiffAt

theorem differentiableAt_tuplePoint (hφ : IsSmoothOnTuples φ) (x : Fin m → M) :
    DifferentiableAt ℝ (fun y => φ (tuplePoint x y)) (tupleCentre x) :=
  (hφ (tuplePoint x) (tupleCentre x) (contMDiffAt_tuplePoint x)).differentiableAt (by simp)

/-- The differentials of weights that add up to one add up to zero. -/
theorem sum_tupleDeriv {ι : Type*} [Fintype ι] {ρ : ι → (Fin m → M) → ℝ}
    (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k)) (x : Fin m → M) :
    ∑ k, tupleDeriv (ρ k) x = 0 := by
  simp only [tupleDeriv]
  rw [← fderiv_fun_sum fun k _ => differentiableAt_tuplePoint (hρs k) x]
  simp only [hρ1]
  exact fderiv_const_apply (1 : ℝ)

/-- The form of the edge at the slot `h` on the tangent vectors of configurations. -/
def tupleForms (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (D : Diagram (Fin m) Empty) (t : ℝ) (x : Fin m → M) (h : Fin m × Fin 3) :
    (ℝ × (Fin m → E3)) →ₗ[ℝ] (ℝ × (Fin m → E3)) →ₗ[ℝ] ℝ :=
  (twoFormBilin ((show (ℝ × (E3 × E3)) [⋀^Fin 2]→L[ℝ] ℝ from
      Ω (t, x h.1, x (D.slotPair h).1)).compContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ ℝ (Fin m → E3)).prod
      (((ContinuousLinearMap.proj h.1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))).prod
        ((ContinuousLinearMap.proj (D.slotPair h).1).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))))))).toLinearMap₁₂

/-- The flux of the differential of `φ` through the edge forms, as a form of top degree. -/
def graphFlux (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (D : Diagram (Fin m) Empty) (φ : (Fin m → M) → ℝ) (t : ℝ) (x : Fin m → M)
    (u : Fin m × Fin 3 → E3) : ℝ :=
  fluxForm (slotPair_involutive D) (mem_tailSlots_iff D) (tupleForms Ω D t x)
    (tupleDeriv φ x : (Fin m → E3) →ₗ[ℝ] ℝ) fun c => Pi.single c.1 (u c)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The flux is a form of top degree. -/
theorem isLinearTopForm_graphFlux (D : Diagram (Fin m) Empty) (φ : (Fin m → M) → ℝ) (t : ℝ) :
    Diagram.IsLinearTopForm (graphFlux Ω D φ t) := by
  intro x u G
  set A := fluxForm (slotPair_involutive D) (mem_tailSlots_iff D) (tupleForms Ω D t x)
    (tupleDeriv φ x : (Fin m → E3) →ₗ[ℝ] ℝ) with hA
  let g : (Fin m → E3) →ₗ[ℝ] Fin m → E3 := LinearMap.pi fun v => G v ∘ₗ LinearMap.proj v
  have hg : (fun c : Fin m × Fin 3 => Pi.single c.1 (G c.1 (u c))) =
      g ∘ fun c : Fin m × Fin 3 => Pi.single c.1 (u c) := by
    funext c v
    by_cases h : v = c.1
    · subst h; simp [g]
    · simp [g, Pi.single_eq_of_ne h]
  show A _ = _ * A _
  rw [hg, A.eq_smul_basis_det (slotBasis m)]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul]
  rw [show LinearMap.det g = ∏ v, LinearMap.det (G v) from LinearMap.det_pi G]
  ring

section Piece

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
include he hr hε

/-- The chain rule for a function of configurations on a piece. -/
theorem fderiv_comp_pieceMap (hφ : IsSmoothOnTuples φ) {w : Fin m → E3}
    (hw : w ∈ pieceBox e z ε) (a : Fin m → E3) :
    fderiv ℝ (fun w => φ (pieceMap e z w)) w a = tupleDeriv φ (pieceMap e z w)
      fun v => mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) (a v) := by
  set x := pieceMap e z w with hx
  let Φ : (Fin m → E3) → Fin m → E3 := fun w' v => extChartAt (𝓡 3) (x v) (pieceMap e z w' v)
  let L : (Fin m → E3) →L[ℝ] Fin m → E3 := ContinuousLinearMap.pi fun v =>
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) : E3 →L[ℝ] E3).comp
      (ContinuousLinearMap.proj v)
  have hΦ : HasFDerivAt Φ L w := by
    refine hasFDerivAt_pi.2 fun v => ?_
    have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) :=
      (contMDiffAt_placeMap_ball he hr hε v
        (mem_closedBall_of_mem_pieceBox hw v)).mdifferentiableAt (by simp)
    have h := Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) hd (c := x v)
      (mem_extChartAt_source (x v))
    have hself : (tangentCoordChange (𝓡 3) (placeMap e (z v) (w v)) (x v)
        (placeMap e (z v) (w v))).comp
          (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) : E3 →L[ℝ] E3) =
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v) : E3 →L[ℝ] E3) :=
      ContinuousLinearMap.ext fun u => tangentCoordChange_self (mem_extChartAt_source (x v))
    replace h := h.congr_fderiv hself
    exact h.comp (f := fun w : Fin m → E3 => w v) w (hasFDerivAt_apply v w)
  have heq : (fun w => φ (pieceMap e z w)) =ᶠ[𝓝 w] (fun y => φ (tuplePoint x y)) ∘ Φ := by
    have h : ∀ᶠ w' in 𝓝 w, ∀ v, pieceMap e z w' v ∈ (extChartAt (𝓡 3) (x v)).source :=
      eventually_all.2 fun v => (continuousAt_pieceMap he hr hε hw v).preimage_mem_nhds
        ((isOpen_extChartAt_source (x v)).mem_nhds (mem_extChartAt_source (x v)))
    refine h.mono fun w' hw' => congrArg φ (funext fun v => ?_)
    exact ((extChartAt (𝓡 3) (x v)).left_inv (hw' v)).symm
  have hd : HasFDerivAt (fun y => φ (tuplePoint x y)) (tupleDeriv φ x) (Φ w) :=
    (differentiableAt_tuplePoint hφ x).hasFDerivAt
  rw [heq.fderiv_eq, (hd.comp w hΦ).fderiv]
  rfl

/-- The flux on a piece is the flux density of the forms of the piece. -/
theorem graphFlux_pieceMap (hφ : IsSmoothOnTuples φ) {D : Diagram (Fin m) Empty} {w : Fin m → E3}
    (hw : w ∈ pieceBox e z ε) (t : ℝ) :
    graphFlux Ω D φ t (pieceMap e z w) (pieceFrame e z w) =
      fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D) (pieceForms Ω e z D) (t, w)
        (fderiv ℝ (pieceWeight e z ε φ) w) := by
  let g : (Fin m → E3) →ₗ[ℝ] Fin m → E3 := LinearMap.pi fun v =>
    (show E3 →L[ℝ] E3 from mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v)).toLinearMap ∘ₗ
      LinearMap.proj v
  have hframe : (fun c : Fin m × Fin 3 => Pi.single c.1 (pieceFrame e z w c)) =
      g ∘ screenVector := by
    funext c v
    by_cases h : v = c.1
    · subst h
      rw [Pi.single_eq_same]
      show pieceFrame e z w c =
        mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z c.1)) (w c.1) (screenVector c c.1)
      rw [screenVector, Pi.single_eq_same]
      rfl
    · simp [g, screenVector, Pi.single_eq_of_ne h]
  have hball := mem_closedBall_of_mem_pieceBox hw
  have hd : ∀ a : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap e z x a) w := fun a =>
    ((contMDiffAt_placeMap_ball he hr hε a (hball a)).comp w
      (contDiff_apply ℝ E3 a).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  rw [graphFlux, fluxDensity, hframe]
  refine (fluxForm_map (slotPair_involutive D) (mem_tailSlots_iff D) g screenVector
    (fun h _ a b => ?_) fun a => ?_).symm
  · simp only [tupleForms, pieceForms, formsAt_apply, ContinuousLinearMap.toLinearMap₁₂_apply,
      twoFormBilin_apply]
    unfold familyPull Manifold.pullback
    erw [mfderiv_parameterPair (w := ((t, w) : ℝ × (Fin m → E3))) (hd h.1)
      (hd (D.slotPair h).1)]
    refine congrArg (Ω (t, pieceMap e z w h.1, pieceMap e z w (D.slotPair h).1))
      (funext fun i => ?_)
    fin_cases i <;>
      exact Prod.ext rfl (Prod.ext (mfderiv_pieceMap_apply he hr hε hball _ _)
        (mfderiv_pieceMap_apply he hr hε hball _ _))
  · have heq : pieceWeight e z ε φ =ᶠ[𝓝 w] fun w => φ (pieceMap e z w) := by
      filter_upwards [(isOpen_pieceBox e z ε).mem_nhds hw] with x hx
      exact pieceWeight_of_mem hx
    rw [ContinuousLinearMap.coe_coe, heq.fderiv_eq, fderiv_comp_pieceMap he hr hε hφ hw]
    rfl

/-- The flux vanishes at configurations outside the piece. -/
theorem graphFlux_eq_zero [T2Space M] (hK : IsPieceSupported e z ε φ) {D : Diagram (Fin m) Empty}
    (t : ℝ) {x : Fin m → M} (hx : x ∉ pieceMap e z '' pieceBox e z ε) (u : Fin m × Fin 3 → E3) :
    graphFlux Ω D φ t x u = 0 := by
  obtain ⟨K, hKc, hKB, h0⟩ := hK
  have hc : IsClosed (pieceMap e z '' K) :=
    (hKc.image_of_continuousOn (continuousOn_pi.2 fun v w hw =>
      (continuousAt_pieceMap he hr hε (hKB hw) v).continuousWithinAt)).isClosed
  have hev : ∀ᶠ y in 𝓝 (tupleCentre x), φ (tuplePoint x y) = 0 := by
    have hcont : ContinuousAt (tuplePoint x) (tupleCentre x) :=
      continuousAt_pi.2 fun v => (contMDiffAt_tuplePoint x v).continuousAt
    have hmem : tuplePoint x (tupleCentre x) ∈ (pieceMap e z '' K)ᶜ := by
      rw [tuplePoint_centre]
      exact fun h => hx (image_mono hKB h)
    exact Eventually.mono (hcont.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hmem))
      fun y hy => h0 _ hy
  have hd : tupleDeriv φ x = 0 := by
    rw [tupleDeriv, (show (fun y => φ (tuplePoint x y)) =ᶠ[𝓝 (tupleCentre x)] fun _ => (0 : ℝ) from
      hev).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [graphFlux, hd, fluxForm_apply]

end Piece

section Sum

variable [T2Space M] [CompactSpace M]

/-- Sums of forms have as integrals the sums of the integrals. -/
theorem isIntegralOverConfigurations_finsetSum {ι : Type*} [Fintype ι]
    {F : ι → (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ} {s : ι → ℝ}
    (h : ∀ k, IsIntegralOverConfigurations o (F k) (s k)) :
    IsIntegralOverConfigurations o (fun x u => ∑ k, F k x u) (∑ k, s k) := by
  intro σ hσ
  have heq : ∀ c : Fin m → M, weightedIntegrand o (fun x u => ∑ k, F k x u) (fun a b => σ a b) c =
      fun y => ∑ k, weightedIntegrand o (F k) (fun a b => σ a b) c y := fun c => funext fun y => by
    simp only [weightedIntegrand, Finset.mul_sum]
  refine ⟨fun c => heq c ▸ integrable_finsetSum _ fun k _ => (h k σ hσ).1 c, ?_⟩
  simp only [heq]
  rw [finsum_congr fun c => integral_finsetSum (μ := volume.restrict (configurationChartDomain c))
    Finset.univ fun k _ => (h k σ hσ).1 c, finsum_sum_comm]
  · exact Finset.sum_congr rfl fun k _ => (h k σ hσ).2
  · intro k _
    have hfin : {a : M | (Function.support (σ a)).Nonempty}.Finite :=
      σ.locallyFinite.finite_nonempty_of_compact
    refine (Set.Finite.pi fun _ : Fin m => hfin).subset fun c hc v _ => ?_
    by_contra hv
    refine hc (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    have h0 : ∀ x, σ (c v) x = 0 := fun x => by_contra fun h => hv ⟨x, h⟩
    show weightedIntegrand o _ (fun a b => σ a b) c y = 0
    rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v) (h0 _), zero_mul, zero_mul]

variable {ι : Type*} [Fintype ι] {z : ι → Fin m → M} {ε : ι → ℝ} {ρ : ι → (Fin m → M) → ℝ}
  (hΩ : IsFamily o e r τ B Ω) (hε : ∀ k, IsRadius e r (z k) (ε k))
  (hε2 : ∀ k, ε k ≤ 1 / 2) (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k))
  (hρK : ∀ k, IsPieceSupported e (z k) (ε k) (ρ k)) {D : Diagram (Fin m) Empty}
  (hD : D.HasNoLoop)
include hΩ hε hε2 hρ1 hρs hρK hD

/-- **The fluxes of the weights cancel.** -/
theorem sum_pieceSign_mul_integral_flux (t : ℝ) :
    ∑ k, pieceSign o e (z k) * ∫ x, fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (pieceForms Ω e (z k) D) (t, x) (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x) = 0 := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hG : ∀ k, EqOn (fun w => graphFlux Ω D (ρ k) t (pieceMap e (z k) w) (pieceFrame e (z k) w))
      (fun w => fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
        (pieceForms Ω e (z k) D) (t, w) (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) w))
      (pieceBox e (z k) (ε k)) := fun k w hw => graphFlux_pieceMap he hr (hε k) (hρs k) hw t
  have hint : ∀ k, IsIntegralOverConfigurations o (graphFlux Ω D (ρ k) t)
      (pieceSign o e (z k) * ∫ x, fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
        (pieceForms Ω e (z k) D) (t, x) (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x)) := by
    intro k
    have hbox := (isOpen_pieceBox e (z k) (ε k)).measurableSet
    have h0 : ∀ x ∉ pieceBox e (z k) (ε k), fluxDensity (slotPair_involutive D)
        (mem_tailSlots_iff D) (pieceForms Ω e (z k) D) (t, x)
          (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x) = 0 := fun x hx => by
      have hd : fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 fun h => hx
          ((tsupport_pieceWeight he hr (hε k) (hρK k)).2 h)).fderiv_eq (f := fun _ => (0 : ℝ))]
        exact fderiv_const_apply (0 : ℝ)
      simp [hd, fluxDensity, fluxForm_apply]
    have h := isIntegralOverConfigurations_pieceIntegral he hr (hε k)
      (isLinearTopForm_graphFlux D (ρ k) t) (o := o)
      (((integrable_pieceWeight_sliceDensity hΩ (hε k) (hε2 k) (hρs k) (hρK k) hD t).2.integrableOn
        (s := pieceBox e (z k) (ε k))).congr_fun (hG k).symm hbox)
      fun x _ hx u => graphFlux_eq_zero he hr (hε k) (hρK k) t hx u
    rwa [pieceIntegral, setIntegral_congr_fun hbox (hG k),
      setIntegral_eq_integral_of_forall_compl_eq_zero h0] at h
  refine Diagram.IsIntegralOverConfigurations.unique
    (isIntegralOverConfigurations_finsetSum hint)
    (Diagram.isIntegralOverConfigurations_zero fun x u => ?_)
  simp only [graphFlux, fluxForm_apply, ContinuousLinearMap.coe_coe]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.sum_mul, ← sum_apply, sum_tupleDeriv hρ1 hρs x]
  simp

omit [CompactSpace M] [Fintype ι] hρ1 in
/-- The integrals of the fluxes are integrable in the parameter. -/
theorem intervalIntegrable_integral_flux (k : ι) (a b : ℝ) :
    IntervalIntegrable (fun t => ∫ x, fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (pieceForms Ω e (z k) D) (t, x) (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x))
      volume a b := by
  classical
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  set W := pieceWeight e (z k) (ε k) (ρ k)
  set β := pieceForms Ω e (z k) D
  set cl := place e (z k)
  have hW : ContDiff ℝ 1 W := (contDiff_pieceWeight he hr (hε k) (hρs k) (hρK k)).of_le (by simp)
  have hWc := hasCompactSupport_pieceWeight he hr (hε k) (hρK k)
  have hWU := (tsupport_pieceWeight he hr (hε k) (hρK k)).2
  obtain ⟨C, hC, hle⟩ := exists_bound_sliceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
    hW hWc (diam_pieceWeight hΩ (hε k) (hε2 k) (hρK k))
    (isTreeBounded_pieceWeight hΩ (hε k) hD (hρK k) (isCompact_uIcc (a := a) (b := b)))
  let f : ℝ × (Fin m → E3) → ℝ := fun q =>
    fluxDensity (slotPair_involutive D) (mem_tailSlots_iff D) β q (fderiv ℝ W q.2)
  set S : Set (ℝ × (Fin m → E3)) := {q | ∀ c ∈ clusterPairs cl, pairVector c q.2 ≠ 0} with hS
  have hSo : IsOpen S := by
    simp only [hS, ofPred_forall]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_ne.preimage ((pairVector c).continuous.comp continuous_snd)
  have hfc : ContinuousOn f S := by
    rintro ⟨t, x⟩ hq
    refine ContinuousAt.continuousWithinAt ?_
    have hs : x ∈ separatedSet cl := fun u v huv hcl heq =>
      hq (u, v) ((mem_clusterPairs cl).2 ⟨huv, hcl⟩) (by rw [pairVector_apply, heq, sub_self])
    by_cases hx : x ∈ tsupport W
    · exact continuousAt_fluxDensity _ _ (γ := fun q : ℝ × (Fin m → E3) => (q.1, q.2))
        (fun h hh => (contDiffAt_one_pieceForms hΩ (hε k) hD h hh t x (hWU hx) hs).continuousAt)
        ((hW.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        ((notMem_tsupport_iff_eventuallyEq.1 hx).fderiv (𝕜 := ℝ))] with q hq'
      simp [f, hq', fluxDensity, fluxForm_apply]
  have hmeas : StronglyMeasurable (S.piecewise f fun _ => 0) :=
    (hfc.measurable_piecewise continuousOn_const hSo.measurableSet).stronglyMeasurable
  have haesm : AEStronglyMeasurable (fun t => ∫ x, f (t, x)) (volume : Measure ℝ) := by
    refine hmeas.integral_prod_right'.aestronglyMeasurable.congr
      (Eventually.of_forall fun t => integral_congr_ae ?_)
    filter_upwards [ae_separatedSet (cl := cl)] with x hx
    have hmem : (t, x) ∈ S := fun c hc h0 => by
      obtain ⟨huv, hcl⟩ := (mem_clusterPairs cl).1 hc
      exact hx c.1 c.2 huv hcl (sub_eq_zero.1 (by rwa [← pairVector_apply]))
    simp [piecewise, hmem]
  refine intervalIntegrable_iff.2 (IntegrableOn.of_bound measure_Ioc_lt_top haesm.restrict C.toReal
    ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC ?_)
  simp only [ofReal_norm]
  exact (hle t (uIoc_subset_uIcc ht)).2

open scoped Classical in
/-- **The variation of the integral of a graph along a family is minus the sum of the faces of
the pieces.** -/
theorem variation_eq_sum_faces [DecidableEq M] [∀ k, Fintype (BlockMap (place e (z k)))]
    {γ : ∀ k, BlockMap (place e (z k)) → Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    {a b : ℝ} (hlim : ∀ k, ∀ f : BlockMap (place e (z k)), f.Nontrivial →
      f.HasScaledLimit D.tailSlots (pieceForms Ω e (z k) D) (γ k f) [[a, b]]
        (pieceBox e (z k) (ε k)))
    {sa sb : ℝ} (ha : IsIntegralOverConfigurations o (D.configurationDensity (slice Ω a)) sa)
    (hb : IsIntegralOverConfigurations o (D.configurationDensity (slice Ω b)) sb) :
    sb - sa = -(((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∑ k, pieceSign o e (z k) *
      ∫ t in a..b, ∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := place e (z k))),
        ∫ q, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
          (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) t q) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hsum := isIntegralOverConfigurations_slice_iff hΩ hε hε2 hρ1 hρs hρK hD
  rw [(hsum a sa).1 ha, (hsum b sb).1 hb, ← Finset.sum_sub_distrib]
  have hloc := fun k => local_stokes (slotPair_involutive D) (mem_tailSlots_iff D)
    (W := pieceWeight e (z k) (ε k) (ρ k))
    ((contDiff_pieceWeight he hr (hε k) (hρs k) (hρK k)).of_le (by simp))
    (hasCompactSupport_pieceWeight he hr (hε k) (hρK k))
    (tsupport_pieceWeight he hr (hε k) (hρK k)).2
    (diam_pieceWeight hΩ (hε k) (hε2 k) (hρK k)) (contDiffAt_one_pieceForms hΩ (hε k) hD)
    (isTreeBounded_pieceWeight hΩ (hε k) hD (hρK k) isCompact_uIcc) (isOpen_pieceBox _ _ _)
    (fun h _ t x hx hs => pieceForms_closed hΩ (hε k) (fun _ _ => Iff.rfl) hD
      (mem_closedBall_of_mem_pieceBox hx) hs t h) (hlim k) (Subset.refl [[a, b]])
  set c := ((2 : ℝ) ^ D.tailSlots.card)⁻¹ with hc
  have hflux : ∑ k, pieceSign o e (z k) * ∫ t in a..b, ∫ x, fluxDensity (slotPair_involutive D)
      (mem_tailSlots_iff D) (pieceForms Ω e (z k) D) (t, x)
        (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x) = 0 := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun k _ =>
      (intervalIntegrable_integral_flux hΩ hε hε2 hρs hρK hD k a b).const_mul _]
    simp only [sum_pieceSign_mul_integral_flux hΩ hε hε2 hρ1 hρs hρK hD]
    exact intervalIntegral.integral_zero
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (show ∑ k, (-(c * (pieceSign o e (z k) * ∫ t in a..b,
        ∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := place e (z k))),
          ∫ q, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
            (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) t q)) -
        c * (pieceSign o e (z k) * ∫ t in a..b, ∫ x, fluxDensity (slotPair_involutive D)
          (mem_tailSlots_iff D) (pieceForms Ω e (z k) D) (t, x)
            (fderiv ℝ (pieceWeight e (z k) (ε k) (ρ k)) x))) = _ by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ c, hflux, mul_zero, sub_zero,
        Finset.sum_neg_distrib, ← Finset.mul_sum])
  linear_combination (pieceSign o e (z k) * c) * hloc k

end Sum

end Manifold3.KKT

end
