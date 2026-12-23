import Canon.Other.Proofs.Lemmas.Analysis.TransverseFamily
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.GeneralPosition
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Jets
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Perturbation
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GeneralPosition

/-!
# Few perturbations solve excess equations on jets

Where at every parameter one of the discs moves the shadow in all directions, the jets of the
perturbed shadows at up to six parameters take all values to first order in the coefficients.
So equations on them that outnumber the time, the parameters and the further unknowns hold for
few perturbations only.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p}

open CurveFamily (Equations Jets)

/-- At no interior time do the jets of the shadow at distinct parameters, in coordinates at points
of `S`, solve the equations. -/
def Avoids (G : SurfaceFamily A) (S : Set F) {k r m : ℕ} (Eq : Equations k r m) : Prop :=
  ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ pts : Fin k → Fin G.numComponents × ℝ,
    (∀ l l', l < l' → ¬SameParam (pts l) (pts l')) → ∀ μ : Fin r → ℝ, ∀ c : Fin k → F,
    (∀ l, c l ∈ S ∧ G.shadow (pts l).1 (τ, (pts l).2) ∈ A.base (c l)) →
    ¬∀ e, Eq μ e (fun l => planeJet (G.plane (c l) (pts l).1) (τ, (pts l).2)) = 0

variable (G : SurfaceFamily A) {n : ℕ} (W : Fin n → A.Disc)

/-- The coordinates near `c` of a component pushed by given parameters. -/
def pushedCoord (c : F) (i : Fin G.numComponents) (y : (Fin n → ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ :=
  surfaceCoord I A.model c (p (FibreAtlas.pushes W y.1 (G.curve i y.2)))

/-- The parameters and points pushed into the open set round `c`. -/
def pushedDomain (c : F) (i : Fin G.numComponents) : Set ((Fin n → ℝ × ℝ) × ℝ × ℝ) :=
  {y | p (FibreAtlas.pushes W y.1 (G.curve i y.2)) ∈ A.base c}

/-- The coordinates near `c` of a perturbed component. -/
def perturbedCoord (c : F) (i : Fin G.numComponents) (x : G.Coefficients n × ℝ × ℝ) : ℝ × ℝ :=
  G.pushedCoord W c i (G.pushParam x.1 i x.2, x.2)

/-- The coefficients and points at which a perturbed component is in the open set round `c`. -/
def perturbedDomain (c : F) (i : Fin G.numComponents) : Set (G.Coefficients n × ℝ × ℝ) :=
  {x | p (G.perturbCurve W x.1 i x.2) ∈ A.base c}

/-- The derivative of the coordinates near `c` in the parameter of the push in the disc `a`. -/
def pushDeriv (c : F) (i : Fin G.numComponents) (a : Fin n)
    (y : (Fin n → ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (fderiv ℝ (G.pushedCoord W c i) y).comp
    ((ContinuousLinearMap.inl ℝ (Fin n → ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ × ℝ) a))

/-- Pushed coordinates are smooth on their open domain. -/
lemma contDiffOn_pushedCoord (c : F) (i : Fin G.numComponents) :
    IsOpen (G.pushedDomain W c i) ∧
      ContDiffOn ℝ ∞ (G.pushedCoord W c i) (G.pushedDomain W c i) := by
  have h : ContMDiff 𝓘(ℝ, (Fin n → ℝ × ℝ) × ℝ × ℝ) I ∞
      fun y : (Fin n → ℝ × ℝ) × ℝ × ℝ => p (FibreAtlas.pushes W y.1 (G.curve i y.2)) :=
    A.contMDiff_proj.comp ((FibreAtlas.contMDiff_pushes W).comp
      (contDiff_fst.contMDiff.prodMk ((G.contMDiff i).comp contDiff_snd.contMDiff)))
  exact ⟨(A.isOpen_base c).preimage h.continuous, contMDiffOn_iff_contDiffOn.1
    ((A.contMDiffOn_surfaceCoord c).comp h.contMDiffOn fun y hy => hy)⟩

/-- Perturbed coordinates are smooth on their open domain. -/
lemma contDiffOn_perturbedCoord (c : F) (i : Fin G.numComponents) :
    IsOpen (G.perturbedDomain W c i) ∧
      ContDiffOn ℝ ∞ (G.perturbedCoord W c i) (G.perturbedDomain W c i) := by
  have h : ContDiff ℝ ∞ fun x : G.Coefficients n × ℝ × ℝ => (G.pushParam x.1 i x.2, x.2) :=
    (G.contDiff_pushParam i).prodMk contDiff_snd
  exact ⟨(G.contDiffOn_pushedCoord W c i).1.preimage h.continuous,
    (G.contDiffOn_pushedCoord W c i).2.comp h.contDiffOn fun x hx => hx⟩

/-- A push moves the shadow in all directions at a parameter. -/
def IsMovable (i : Fin G.numComponents) (a : Fin n) (y : (Fin n → ℝ × ℝ) × ℝ × ℝ) : Prop :=
  y ∈ G.pushedDomain W (W a).base i ∧
    I.IsInteriorPoint (p (FibreAtlas.pushes W y.1 (G.curve i y.2))) ∧
    IsUnit (G.pushDeriv W (W a).base i a y)

/-- Without displacement the push of a disc moves the shadows in the disc in all directions. -/
lemma isMovable_zero (i : Fin G.numComponents) (a : Fin n) {z : ℝ × ℝ}
    (hz : G.shadow i z ∈ (W a).inner) (hint : I.IsInteriorPoint (G.shadow i z)) :
    G.IsMovable W i a (0, z) := by
  have h0 : p (FibreAtlas.pushes W 0 (G.curve i z)) = G.shadow i z :=
    congrArg p (FibreAtlas.pushes_zero W _)
  refine ⟨(h0.symm ▸ hz.1 :), (h0.symm ▸ hint :), ?_⟩
  obtain ⟨hV, hVs⟩ := G.contDiffOn_pushedCoord W (W a).base i
  have hmem : ((0 : Fin n → ℝ × ℝ), z) ∈ G.pushedDomain W (W a).base i := (h0.symm ▸ hz.1 :)
  have h₁ : HasFDerivAt (fun w => G.pushedCoord W (W a).base i (Pi.single a w, z))
      (G.pushDeriv W (W a).base i a (0, z)) 0 := by
    have hd : HasFDerivAt (G.pushedCoord W (W a).base i)
        (fderiv ℝ (G.pushedCoord W (W a).base i) (0, z))
        ((ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ × ℝ) a) 0, z) := by
      rw [map_zero]
      exact ((hVs.contDiffAt (hV.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have h := hd.comp (0 : ℝ × ℝ) (((ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ × ℝ)
      a).hasFDerivAt (x := (0 : ℝ × ℝ))).prodMk (hasFDerivAt_const z (0 : ℝ × ℝ)))
    exact h.congr_fderiv rfl
  have h₂ : HasFDerivAt (fun w => G.pushedCoord W (W a).base i (Pi.single a w, z))
      (((W a).radius / 2) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    refine ((W a).hasFDerivAt_displacement.2.const_add
      (surfaceCoord I A.model (W a).base (G.shadow i z))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
    simp only [pushedCoord, FibreAtlas.pushes_single]
    exact ((W a).proj_push w hz).2
  rw [h₁.unique h₂, ContinuousLinearMap.isUnit_iff_bijective]
  have hr : (W a).radius / 2 ≠ 0 := by linarith [(W a).radius_pos]
  exact ⟨fun v w h => smul_right_injective (ℝ × ℝ) hr h,
    fun v => ⟨((W a).radius / 2)⁻¹ • v, smul_inv_smul₀ hr v⟩⟩

/-- The shadows keep moving in all directions near a parameter and small coefficients. -/
lemma eventually_isMovable (i : Fin G.numComponents) (a : Fin n) {z : ℝ × ℝ}
    (h : G.IsMovable W i a (0, z)) :
    ∀ᶠ x : G.Coefficients n × ℝ × ℝ in 𝓝 (0, z),
      G.IsMovable W i a (G.pushParam x.1 i x.2, x.2) := by
  obtain ⟨hV, hVs⟩ := G.contDiffOn_pushedCoord W (W a).base i
  have hc : ContinuousAt (G.pushDeriv W (W a).base i a) (0, z) :=
    (((hVs.continuousOn_fderiv_of_isOpen hV (by simp)).clm_comp continuousOn_const).continuousAt
      (hV.mem_nhds h.1))
  have hP : Continuous fun y : (Fin n → ℝ × ℝ) × ℝ × ℝ =>
      p (FibreAtlas.pushes W y.1 (G.curve i y.2)) :=
    A.contMDiff_proj.continuous.comp ((FibreAtlas.contMDiff_pushes W).continuous.comp
      (continuous_fst.prodMk ((G.contMDiff i).continuous.comp continuous_snd)))
  have h₁ : ∀ᶠ y in 𝓝 ((0 : Fin n → ℝ × ℝ), z), G.IsMovable W i a y := by
    filter_upwards [hV.mem_nhds h.1,
      hP.continuousAt.eventually ((ModelWithCorners.isOpen_interior (n := ∞) (I := I) (M := F)
        (by simp)).mem_nhds h.2.1), hc.eventually (Units.isOpen.mem_nhds h.2.2)]
      with y h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  have hmap : Tendsto (fun x : G.Coefficients n × ℝ × ℝ => (G.pushParam x.1 i x.2, x.2))
      (𝓝 (0, z)) (𝓝 (0, z)) := by
    have hc := ((G.contDiff_pushParam (n := n) i).continuous.prodMk continuous_snd).tendsto
      ((0 : G.Coefficients n), z)
    rwa [show G.pushParam (0 : G.Coefficients n) i z = 0 from funext fun a => by
      simp [pushParam, perturbDeriv, trigDeriv]] at hc
  exact hmap.eventually h₁

/-- Around small coefficients some disc moves each shadow of a compact range in all directions,
if the discs cover the shadows there. -/
lemma eventually_exists_isMovable
    (hint : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (G.shadow i (τ, t)))
    (hcover : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∃ a, G.shadow i (τ, t) ∈ (W a).inner) :
    ∀ᶠ q in 𝓝 (0 : G.Coefficients n), ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      ∃ a, G.IsMovable W i a (G.pushParam q i (τ, t), (τ, t)) := by
  have h : ∀ᶠ q in 𝓝 (0 : G.Coefficients n), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ a, G.IsMovable W i a (G.pushParam q i z, z) := by
    refine eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun ⟨τ, t⟩ ⟨hτ, ht⟩ => ?_
    obtain ⟨a, ha⟩ := hcover i τ hτ t
    filter_upwards [G.eventually_isMovable W i a (G.isMovable_zero W i a ha (hint i τ hτ t))]
      with x hx using ⟨a, hx⟩
  filter_upwards [h] with q hq i τ hτ t
  obtain ⟨a, hdom, hin, hu⟩ := hq i (τ, Int.fract t)
    ⟨hτ, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hcurve : ∀ u, G.curve i (τ, u + (⌊t⌋ : ℝ)) = G.curve i (τ, u) := fun u => by
    simpa using (Function.Periodic.int_mul (f := fun v => G.curve i (τ, v)) (G.periodic i τ)
      ⌊t⌋) u
  have ht : ((τ, t) : ℝ × ℝ) = (τ, Int.fract t + ⌊t⌋) := by rw [Int.fract_add_floor]
  have hpar : G.pushParam q i (τ, t) = G.pushParam q i (τ, Int.fract t) := funext fun a => by
    have h₁ := fun c => (periodic_trigDeriv (E := ℝ × ℝ) 0 c i).sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one, Int.self_sub_floor] at h₁
    simp only [pushParam, perturbDeriv, h₁]
  have hd : G.pushDeriv W (W a).base i a (G.pushParam q i (τ, t), (τ, t)) =
      G.pushDeriv W (W a).base i a (G.pushParam q i (τ, Int.fract t), (τ, Int.fract t)) := by
    have hper : ∀ y : (Fin n → ℝ × ℝ) × ℝ × ℝ,
        G.pushedCoord W (W a).base i (y + (0, 0, (⌊t⌋ : ℝ))) =
          G.pushedCoord W (W a).base i y := fun ⟨v, s, u⟩ => by
      simp only [pushedCoord, Prod.mk_add_mk, add_zero]
      rw [show G.curve i (s, u + (⌊t⌋ : ℝ)) = G.curve i (s, u) by
        simpa using (Function.Periodic.int_mul (f := fun v => G.curve i (s, v)) (G.periodic i s)
          ⌊t⌋) u]
    unfold pushDeriv
    rw [hpar, ht, show (G.pushParam q i (τ, Int.fract t), τ, Int.fract t + (⌊t⌋ : ℝ)) =
      (G.pushParam q i (τ, Int.fract t), τ, Int.fract t) + (0, 0, (⌊t⌋ : ℝ)) by simp,
      ← fderiv_comp_add_right, funext hper]
  refine ⟨a, ?_, ?_, hd ▸ hu⟩
  · show p (FibreAtlas.pushes W (G.pushParam q i (τ, t)) (G.curve i (τ, t))) ∈ A.base (W a).base
    rw [hpar, ht, hcurve]; exact hdom
  · show I.IsInteriorPoint (p (FibreAtlas.pushes W (G.pushParam q i (τ, t)) (G.curve i (τ, t))))
    rw [hpar, ht, hcurve]; exact hin

/-- The derivative of perturbed coordinates along the coefficients of one disc. -/
lemma fderiv_perturbedCoord_single (c : F) (i : Fin G.numComponents) (a : Fin n)
    (η : PerturbCoefficients G.numComponents) {x : G.Coefficients n × ℝ × ℝ}
    (hx : x ∈ G.perturbedDomain W c i) :
    fderiv ℝ (G.perturbedCoord W c i) x (Pi.single a η, 0) =
      G.pushDeriv W c i a (G.pushParam x.1 i x.2, x.2) (perturbDeriv 0 η i x.2) := by
  obtain ⟨hO, hOs⟩ := G.contDiffOn_perturbedCoord W c i
  obtain ⟨hV, hVs⟩ := G.contDiffOn_pushedCoord W c i
  obtain ⟨q, z⟩ := x
  -- along a line of coefficients the parameter of the push moves linearly
  set ξ : G.Coefficients n := Pi.single a η with hξ
  set θ : Fin n → ℝ × ℝ := Pi.single a (perturbDeriv 0 η i z) with hθ
  have hlin : ∀ s : ℝ, G.pushParam (q + s • ξ) i z = G.pushParam q i z + s • θ :=
    fun s => funext fun b => by
      rcases eq_or_ne b a with rfl | hb
      · simp only [pushParam, perturbDeriv, hξ, hθ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, trigDeriv_add, trigDeriv_smul]
        module
      · simp [pushParam, hξ, hθ, hb]
  have hq : HasDerivAt (fun s : ℝ => q + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add q
  have hw : HasDerivAt (fun s : ℝ => G.pushParam q i z + s • θ) θ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add (G.pushParam q i z)
  have h₁ : HasDerivAt (fun s : ℝ => G.perturbedCoord W c i (q + s • ξ, z))
      (fderiv ℝ (G.perturbedCoord W c i) (q, z) (ξ, 0)) 0 :=
    ((hOs.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (f := fun s : ℝ => (q + s • ξ, z)) (0 : ℝ)
      (hq.prodMk (hasDerivAt_const (0 : ℝ) z)) (by simp)
  have h₂ : HasDerivAt (fun s : ℝ => G.perturbedCoord W c i (q + s • ξ, z))
      (fderiv ℝ (G.pushedCoord W c i) (G.pushParam q i z, z) (θ, 0)) 0 := by
    simp only [perturbedCoord, hlin]
    exact ((hVs.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (f := fun s : ℝ => (G.pushParam q i z + s • θ, z)) (0 : ℝ)
      (hw.prodMk (hasDerivAt_const (0 : ℝ) z)) (by simp)
  exact h₁.unique h₂

/-- Where a disc moves the shadow in all directions, it does so in every coordinates there. -/
lemma surjective_pushDeriv {c : F} {i : Fin G.numComponents} {a : Fin n}
    {y : (Fin n → ℝ × ℝ) × ℝ × ℝ} (h : G.IsMovable W i a y) (hc : y ∈ G.pushedDomain W c i) :
    Function.Surjective (G.pushDeriv W c i a y) := by
  obtain ⟨hd, hint, hu⟩ := h
  obtain ⟨hV, hVs⟩ := G.contDiffOn_pushedCoord W c i
  obtain ⟨hV', -⟩ := G.contDiffOn_pushedCoord W (W a).base i
  set T := A.transition c (W a).base
  have hy : G.pushedCoord W c i y ∈ A.overlap c (W a).base := by
    refine ⟨(A.mem_coordImage hc).2 hint, ?_⟩
    show A.coordPoint c (G.pushedCoord W c i y) ∈ A.base (W a).base
    rw [pushedCoord, A.coordPoint_surfaceCoord hc]
    exact hd
  have heq : G.pushedCoord W (W a).base i =ᶠ[𝓝 y] T ∘ G.pushedCoord W c i :=
    Filter.eventually_of_mem (hV.mem_nhds hc) fun w hw => by
      show _ = surfaceCoord I A.model _ (A.coordPoint c (G.pushedCoord W c i w))
      rw [pushedCoord, pushedCoord, A.coordPoint_surfaceCoord hw]
  have hfd : fderiv ℝ (G.pushedCoord W (W a).base i) y =
      (fderiv ℝ T (G.pushedCoord W c i y)).comp (fderiv ℝ (G.pushedCoord W c i) y) :=
    heq.fderiv_eq.trans (fderiv_comp y
      (((A.contDiffOn_transition c _).contDiffAt ((A.isOpen_overlap c _).mem_nhds hy)
        ).differentiableAt (by simp))
      ((hVs.contDiffAt (hV.mem_nhds hc)).differentiableAt (by simp)))
  have hinj : Function.Injective (G.pushDeriv W c i a y) := fun u v huv => by
    refine (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1 ?_
    simp only [pushDeriv, hfd, ContinuousLinearMap.comp_apply] at huv ⊢
    rw [huv]
  exact LinearMap.injective_iff_surjective.1 hinj

variable {k r m : ℕ}

/-- The jets of the shadows of the perturbations at given parameters. -/
def perturbedJets (c : Fin k → F) (i : Fin k → Fin G.numComponents)
    (y : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n) : Jets k :=
  fun l => sliceJet (G.perturbedCoord W (c l) (i l)) (y.2, y.1.1, y.1.2.1 l)

/-- For fixed components and coordinates few movable perturbations solve excess equations. -/
theorem dimH_setOf_exists_jet_le {Eq : Equations k r m} (hk : k ≤ 6)
    (hE : ∀ e J, ContDiff ℝ 1 fun μ => Eq μ e J)
    (hsurj : ∀ μ (y : Fin m → ℝ × ℝ), ∃ J, ∀ e, Eq μ e J = y e) (hdim : 1 + k + r < 2 * m)
    {Q : Set (G.Coefficients n)} (hQo : IsOpen Q)
    (hQ : ∀ q ∈ Q, ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      ∃ a, G.IsMovable W i a (G.pushParam q i (τ, t), (τ, t)))
    (i : Fin k → Fin G.numComponents) (c : Fin k → F) :
    dimH {q | q ∈ Q ∧ ∃ x : ℝ × (Fin k → ℝ) × (Fin r → ℝ), x.1 ∈ Ioo (0 : ℝ) 1 ∧
      (∀ l l', l < l' → ¬SameParam (i l, x.2.1 l) (i l', x.2.1 l')) ∧
      (∀ l, (q, x.1, x.2.1 l) ∈ G.perturbedDomain W (c l) (i l)) ∧
      ∀ e, Eq x.2.2 e (G.perturbedJets W c i (x, q)) = 0} ≤
      ((finrank ℝ (G.Coefficients n) - 1 : ℕ) : ENNReal) := by
  classical
  let O : Set ((ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n) :=
    ({y | y.1.1 ∈ Ioo (0 : ℝ) 1} ∩ {y | y.2 ∈ Q}) ∩
      ((⋂ l, ⋂ l', {y | l < l' → ¬SameParam (i l, y.1.2.1 l) (i l', y.1.2.1 l')}) ∩
        ⋂ l, {y | (y.2, y.1.1, y.1.2.1 l) ∈ G.perturbedDomain W (c l) (i l)})
  have hmap : ∀ l, ContDiff ℝ ∞ fun y : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n =>
      (y.2, y.1.1, y.1.2.1 l) :=
    fun l => contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_apply ℝ ℝ l).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))
  have hO : IsOpen O := by
    refine ((isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
      (hQo.preimage continuous_snd)).inter ((isOpen_iInter_of_finite fun l =>
        isOpen_iInter_of_finite fun l' => ?_).inter (isOpen_iInter_of_finite fun l =>
          (G.contDiffOn_perturbedCoord W (c l) (i l)).1.preimage (hmap l).continuous))
    by_cases hl : l < l'
    · simp only [hl, true_implies]
      exact (CurveFamily.isClosed_setOf_sameParam (i l) (i l')
        (f := fun y : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n => y.1.2.1 l)
        (g := fun y : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n => y.1.2.1 l')
        (by fun_prop) (by fun_prop)).isOpen_compl
    · simp [hl]
  have hJ : ContDiffOn ℝ ∞ (G.perturbedJets W c i) O := contDiffOn_pi.2 fun l =>
    (contDiffOn_sliceJet (G.contDiffOn_perturbedCoord W (c l) (i l)).1
      (G.contDiffOn_perturbedCoord W (c l) (i l)).2).comp (hmap l).contDiffOn
      fun y hy => mem_iInter.1 hy.2.2 l
  let L : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) → Jets k →L[ℝ] Fin m → ℝ × ℝ :=
    fun x => ContinuousLinearMap.pi (Eq x.2.2)
  have hL : ContDiff ℝ 1 L := contDiff_clm_apply_iff.2 fun J => contDiff_pi.2 fun e =>
    (hE e J).comp (contDiff_snd.comp contDiff_snd)
  let Φ : (ℝ × (Fin k → ℝ) × (Fin r → ℝ)) × G.Coefficients n → Fin m → ℝ × ℝ :=
    fun y => L y.1 (G.perturbedJets W c i y)
  have hΦ : ContDiffOn ℝ 1 Φ O :=
    (hL.comp contDiff_fst).contDiffOn.clm_apply (hJ.of_le (by simp))
  have hsub : ∀ y ∈ O, Φ y = 0 → Function.Surjective (fderiv ℝ Φ y) := by
    rintro ⟨x, q⟩ hy -
    obtain ⟨⟨hτ, hq⟩, hsep, hdom⟩ := hy
    have hmem : (x, q) ∈ O := ⟨⟨hτ, hq⟩, hsep, hdom⟩
    simp only [mem_iInter, Set.mem_ofPred_eq] at hsep hdom hτ hq
    intro v
    obtain ⟨J₀, hJ₀⟩ := hsurj x.2.2 v
    choose a ha using fun l => hQ q hq (i l) x.1 (Ioo_subset_Icc_self hτ) (x.2.1 l)
    let O' := fun l => G.perturbedDomain W (c l) (i l)
    let S := fun l => Prod.mk q ⁻¹' O' l
    have hS : ∀ l, IsOpen (S l) := fun l =>
      (G.contDiffOn_perturbedCoord W (c l) (i l)).1.preimage (by fun_prop)
    let D := fun l b (z : ℝ × ℝ) => G.pushDeriv W (c l) (i l) b (G.pushParam q (i l) z, z)
    have hD : ∀ l b, ContDiffOn ℝ ∞ (D l b) (S l) := fun l b => by
      obtain ⟨hV, hVs⟩ := G.contDiffOn_pushedCoord W (c l) (i l)
      exact ((hVs.fderiv_of_isOpen hV (m := ∞) (by simp)).comp
        ((((G.contDiff_pushParam (i l)).comp (contDiff_const.prodMk contDiff_id)).prodMk
          contDiff_id).contDiffOn) fun z hz => hz).clm_comp contDiffOn_const
    choose d hd using fun l => exists_jet_clm_apply (hS l) (hD l (a l)) (hdom l)
      (G.surjective_pushDeriv W (ha l) (hdom l)) (J₀ l)
    have hne : ∀ l l', l ≠ l' → ¬SameParam (i l, x.2.1 l) (i l', x.2.1 l') := fun l l' h hs =>
      h.lt_or_gt.elim (fun h => hsep l l' h hs) fun h => hsep l' l h hs.symm
    choose η hη using fun b => jetShiftMap_surjective hk i hτ x.2.1 hne
      (fun l => if a l = b then d l else 0)
    have hjet : ∀ b l, planeJet (perturbDeriv 0 (η b) (i l)) (x.1, x.2.1 l) =
        if a l = b then d l else 0 := fun b l => by
      rw [← congrFun (hη b) l]
      have h := planeJet_perturbPlane (f := fun _ _ => (0 : ℝ × ℝ)) (fun _ => contDiff_const) i x.1
        x.2.1 (η b) l
      simp only [perturbPlane_eq, zero_add] at h
      have h0 : partialParam (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) = fun _ => 0 := by
        funext w; simp [partialParam]
      rw [h, show planeJet (fun _ => (0 : ℝ × ℝ)) (x.1, x.2.1 l) = 0 from funext fun j => by
        fin_cases j <;> simp [planeJet, partialTime, h0], zero_add]
      rfl
    let δ : G.Coefficients n := ∑ b, Pi.single b (η b)
    refine ⟨(0, δ), ?_⟩
    have hdj : ∀ l, DifferentiableAt ℝ (sliceJet (G.perturbedCoord W (c l) (i l)))
        (q, x.1, x.2.1 l) := fun l => ((contDiffOn_sliceJet
      (G.contDiffOn_perturbedCoord W (c l) (i l)).1
      (G.contDiffOn_perturbedCoord W (c l) (i l)).2).contDiffAt
        ((G.contDiffOn_perturbedCoord W (c l) (i l)).1.mem_nhds (hdom l))).differentiableAt
          (by simp)
    have hone : ∀ l b, fderiv ℝ (sliceJet (G.perturbedCoord W (c l) (i l)))
        (q, x.1, x.2.1 l) (Pi.single b (η b), 0) = if a l = b then J₀ l else 0 := fun l b => by
      rw [fderiv_sliceJet (G.contDiffOn_perturbedCoord W (c l) (i l)).1
        (G.contDiffOn_perturbedCoord W (c l) (i l)).2 (hdom l)]
      have he : EqOn (fun z => fderiv ℝ (G.perturbedCoord W (c l) (i l)) (q, z)
          (Pi.single b (η b), 0)) (fun z => D l b z (perturbDeriv 0 (η b) (i l) z)) (S l) :=
        fun z hz => G.fderiv_perturbedCoord_single W _ _ b (η b) hz
      rw [sliceJet, planeJet_congr (he.eventuallyEq_of_mem ((hS l).mem_nhds (hdom l)))]
      split_ifs with hb
      · subst hb
        exact hd l _ (contDiff_perturbDeriv 0 _ _) (by rw [hjet, if_pos rfl])
      · exact planeJet_clm_apply_eq_zero (hS l) (hD l b) (hdom l)
          (contDiff_perturbDeriv 0 _ _) (by rw [hjet, if_neg hb])
    have hΦd : HasFDerivAt (fun q' => Φ (x, q'))
        ((fderiv ℝ Φ (x, q)).comp (ContinuousLinearMap.inr ℝ (ℝ × (Fin k → ℝ) × (Fin r → ℝ))
          (G.Coefficients n))) q :=
      ((hΦ.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt.comp q
        (hasFDerivAt_prodMk_right x q)
    have hΦd' : HasFDerivAt (fun q' => Φ (x, q')) ((L x).comp (ContinuousLinearMap.pi fun l =>
        (fderiv ℝ (sliceJet (G.perturbedCoord W (c l) (i l))) (q, x.1, x.2.1 l)).comp
          (ContinuousLinearMap.inl ℝ (G.Coefficients n) (ℝ × ℝ)))) q :=
      (L x).hasFDerivAt.comp q (hasFDerivAt_pi.2 fun l =>
        (hdj l).hasFDerivAt.comp (f := fun q' => (q', x.1, x.2.1 l)) q
          (hasFDerivAt_prodMk_left q (x.1, x.2.1 l)))
    have h := congrArg (fun T => T δ) (hΦd.unique hΦd')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
    rw [h, show (ContinuousLinearMap.pi fun l =>
        (fderiv ℝ (sliceJet (G.perturbedCoord W (c l) (i l))) (q, x.1, x.2.1 l)).comp
          (ContinuousLinearMap.inl ℝ (G.Coefficients n) (ℝ × ℝ))) δ = J₀ from funext fun l => by
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, δ, map_sum,
        ContinuousLinearMap.inl_apply]
      rw [Finset.sum_congr rfl fun b _ => hone l b, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]]
    exact funext hJ₀
  refine (dimH_mono ?_).trans ((dimH_setOf_exists_eq_zero_le hO hΦ hsub).trans
    (Nat.cast_le.2 ?_))
  · rintro q ⟨hq, x, hτ, hsep, hdom, hx⟩
    exact ⟨x, ⟨⟨hτ, hq⟩, mem_iInter.2 fun l => mem_iInter.2 fun l' => hsep l l', mem_iInter.2 hdom⟩,
      funext hx⟩
  · simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul]
    omega

/-- For coordinates at countably many points few movable perturbations fail to avoid excess
equations. -/
theorem dimH_setOf_not_avoids_le {S : Set F} (hS : S.Countable) {Eq : Equations k r m}
    (hk : k ≤ 6) (hE : ∀ e J, ContDiff ℝ 1 fun μ => Eq μ e J)
    (hsurj : ∀ μ (y : Fin m → ℝ × ℝ), ∃ J, ∀ e, Eq μ e J = y e) (hdim : 1 + k + r < 2 * m)
    {Q : Set (G.Coefficients n)} (hQo : IsOpen Q)
    (hQ : ∀ q ∈ Q, ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      ∃ a, G.IsMovable W i a (G.pushParam q i (τ, t), (τ, t))) :
    dimH {q | q ∈ Q ∧ ∃ h : G.IsAdmissible W q, ¬(G.perturb q h).Avoids S Eq} ≤
      ((finrank ℝ (G.Coefficients n) - 1 : ℕ) : ENNReal) := by
  have : Countable S := hS.to_subtype
  refine le_trans (dimH_mono fun q ⟨hq, h, hnot⟩ => ?_) ((dimH_iUnion _).trans_le
    (iSup_le fun ic : (Fin k → Fin G.numComponents) × (Fin k → S) =>
      G.dimH_setOf_exists_jet_le W hk hE hsurj hdim hQo hQ ic.1 fun l => (ic.2 l : F)))
  simp only [Avoids] at hnot
  push Not at hnot
  obtain ⟨τ, hτ, pts, hsep, μ, c, hc, hzero⟩ := hnot
  exact mem_iUnion.2 ⟨(fun l => (pts l).1, fun l => ⟨c l, (hc l).1⟩), hq,
    (τ, fun l => (pts l).2, μ), hτ, hsep, fun l => (hc l).2, hzero⟩

end SurfaceFamily

end Canon
