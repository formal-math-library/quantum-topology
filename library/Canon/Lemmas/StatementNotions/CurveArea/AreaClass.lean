/-
The area of a curve is determined by its relative class.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.StatementNotions.CurveArea.NullChain
import Canon.Lemmas.StatementNotions.CurveArea.TimeClass
import Canon.Lemmas.StatementNotions.CurveBound.SurfaceChain
import Canon.Manifold.Integral
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Areas of relative classes

Two curves with boundary on a Lagrangian have the same area when they have the same class, and the
area is additive in the class.  The area is the integral of the symplectic form over a smooth chain
of the class, and it vanishes on the smooth chains that are null-homologous relative to the
Lagrangian.

## Main results

* `StatementNotions.CurveArea.exists_area_hom_of_retraction`: the homomorphism.
* `StatementNotions.CurveArea.exists_torusRetraction`, `exists_conifoldRetraction`: the solid torus
  and the resolved conifold are smooth retracts of open sets.
* `StatementNotions.CurveArea.exists_area_hom`: the homomorphism for a Lagrangian solid torus in the
  resolved conifold.
-/

open Set AlgebraicTopology SingularSubdivision
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.CurveArea

/-- A real homomorphism that vanishes on the kernel of a homomorphism of abelian groups factors
through it. -/
theorem exists_comp_eq {Z G : Type*} [AddCommGroup Z] [AddCommGroup G] (Φ : Z →+ G) (A : Z →+ ℝ)
    (h : ∀ z, Φ z = 0 → A z = 0) : ∃ a : G →+ ℝ, a.comp Φ = A := by
  obtain ⟨a, ha⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift Φ) (QuotientAddGroup.kerLift_injective Φ)
    (QuotientAddGroup.lift Φ.ker A fun z hz => h z hz)
  exact ⟨a, AddMonoidHom.ext fun z => DFunLike.congr_fun ha (z : Z ⧸ Φ.ker)⟩

/-- The solid torus is a smooth retract of an open subset of the plane of two complex
coordinates. -/
theorem exists_torusRetraction : ∃ (O : Set (ℂ × ℂ)) (ρ : ℂ × ℂ → Circle × ℂ), IsOpen O ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ρ O ∧
    (∀ x : Circle × ℂ, ((x.1 : ℂ), x.2) ∈ O) ∧ ∀ x : Circle × ℂ, ρ (x.1, x.2) = x := by
  refine ⟨{z | z.1 ≠ 0}, fun z => (Circle.exp z.1.arg, z.2), isOpen_ne_fun continuous_fst
    continuous_const, fun z hz => (ContMDiffAt.prodMk ?_ contDiff_snd.contMDiff.contMDiffAt)
      |>.contMDiffWithinAt, fun x => x.1.coe_ne_zero, fun x => Prod.ext (Circle.exp_arg x.1) rfl⟩
  refine Manifold.contMDiffAt_of_immersion_comp Manifold.contMDiff_circle_coe
    Topology.IsInducing.subtypeVal (HigherBord.injective_mfderiv_circle_coe _)
    (ContDiffAt.contMDiffAt ?_)
  have h : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => (‖z.1‖ : ℂ)⁻¹ * z.1) z :=
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_fst.norm ℝ hz)).inv
      (by simpa using hz)).mul contDiffAt_fst)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hz] with w hw
  rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hw)]
  exact Complex.norm_mul_exp_arg_mul_I w.1

/-- A copy of the resolved conifold is a smooth retract of an open subset of the ambient space. -/
theorem exists_conifoldRetraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [Nonempty X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (he : Topology.IsEmbedding e)
    (he' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (he_imm : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x))
    (he_range : range e = ConifoldTransition.resolvedConifold) :
    ∃ (U : Set ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)))
      (r : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → X), IsOpen U ∧
      ContMDiffOn 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) 𝓘(ℝ, E) ∞ r U ∧ (∀ x, e x ∈ U) ∧
      ∀ x, r (e x) = x := by
  let q : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ℝ := fun x => x.1 ⬝ᵥ x.1
  let n : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → Fin 3 → ℝ := fun x => (√(q x))⁻¹ • x.1
  let R : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) := fun x =>
    (n x, fun i j => (ConifoldTransition.lineProjection (n x) * Matrix.of x.2) i j)
  have hq : ContDiff ℝ ∞ q := by
    simp only [q, dotProduct]
    fun_prop
  have hn : ∀ x, 0 < q x → ContDiffAt ℝ ∞ n x := fun x hx =>
    ((hq.contDiffAt.sqrt hx.ne').inv (Real.sqrt_ne_zero'.2 hx)).smul contDiffAt_fst
  have hn1 : ∀ x, 0 < q x → n x ⬝ᵥ n x = 1 := fun x hx => by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hx.le]
    exact inv_mul_cancel₀ hx.ne'
  have hR : ∀ x, 0 < q x → ContDiffAt ℝ ∞ R x := fun x hx => by
    have hc : ∀ k, ContDiffAt ℝ ∞ (fun y => (n y k : ℂ)) x := fun k =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.1 (hn x hx) k)
    have hP : ∀ i k, ContDiffAt ℝ ∞ (fun y => ConifoldTransition.lineProjection (n y) i k) x := by
      intro i k
      fin_cases i <;> fin_cases k <;> simp [ConifoldTransition.lineProjection] <;>
      exact contDiffAt_const.mul (by fun_prop)
    refine (hn x hx).prodMk (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    exact ((hP i 0).mul (by fun_prop)).add ((hP i 1).mul (by fun_prop))
  have hfix : ∀ x ∈ ConifoldTransition.resolvedConifold, 0 < q x ∧ R x = x := fun x hx => by
    have h1 : q x = 1 := hx.1
    have h2 : n x = x.1 := by simp [n, h1]
    refine ⟨h1 ▸ one_pos, Prod.ext h2 (funext fun i => funext fun j => ?_)⟩
    simp only [R, h2, hx.2, Matrix.of_apply]
  have hmem : ∀ x, 0 < q x → e (Function.invFun e (R x)) = R x := fun x hx => by
    refine Function.invFun_eq (he_range.symm ▸ ⟨hn1 x hx, ?_⟩ : R x ∈ range e)
    show ConifoldTransition.lineProjection (n x) * (ConifoldTransition.lineProjection (n x) *
      Matrix.of x.2) = ConifoldTransition.lineProjection (n x) * Matrix.of x.2
    rw [← Matrix.mul_assoc, ConifoldTransition.lineProjection_mul_self (hn1 x hx)]
  have hU : IsOpen {x | 0 < q x} := isOpen_lt continuous_const hq.continuous
  have hmemx := fun x => hfix (e x) (he_range ▸ mem_range_self x)
  refine ⟨{x | 0 < q x}, Function.invFun e ∘ R, hU, fun x hx =>
    (Manifold.contMDiffAt_of_immersion_comp he' he.isInducing (he_imm _) <|
      (hR x hx).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt,
    fun x => (hmemx x).1, fun x => he.injective ((hmem _ (hmemx x).1).trans (hmemx x).2)⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hmem y hy

/-- A symplectic form is smooth and closed. -/
theorem isSmoothForm_and_extDeriv_eq_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (σ : SymplecticForm I X) :
    Manifold.IsSmoothForm I σ.toFun ∧ Manifold.extDeriv I σ.toFun = 0 := by
  have h : ∀ x : X, Manifold.formInChartB I x σ.toFun =ᶠ[𝓝[range I] (extChartAt I x x)]
      Manifold.localTwoForm I X σ.toFun x := fun x => by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have hz' := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hz'
    have hd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hz'
    rw [(extChartAt I x).right_inv hz] at hd
    show (σ.toFun _).compContinuousLinearMap _ = (σ.toFun _).compContinuousLinearMap _
    rw [hd]
  exact ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x =>
      (σ.contDiffWithinAt x).congr_of_eventuallyEq (h x)
        ((h x).self_of_nhdsWithin (mem_range_self _)),
    funext fun x => ((h x).extDerivWithin_eq_of_mem (mem_range_self _)).trans (σ.closed x)⟩

/-- **The area of a curve is determined by its class.**  Let `X` and the Lagrangian `M` be smooth
retracts of open sets of normed spaces.  The areas of the curves at time `s` are the values of a
homomorphism on the relative classes. -/
theorem exists_area_hom_of_retraction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : X → V} {U : Set V} {r : V → X}
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : M → W} {O : Set W} {ρ : W → M}
    (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) (hO : IsOpen O) (hρ : ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O)
    (hmem' : ∀ x, κ x ∈ O) (hρκ : ∀ x, ρ (κ x) = x) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    (B : SkeinsOnBranes.BraneFamily σ I M) (s : ℝ) :
    ∃ a : B.RelativeClass →+ ℝ, ∀ (u : SkeinsOnBranes.NodalMap E X) (A : B.RelativeClass),
      u.HasClass B s A → u.area (σ s) = a A := by
  obtain ⟨hσ, hdσ⟩ := isSmoothForm_and_extDeriv_eq_zero (σ s)
  have h0 : Manifold.pullback I 𝓘(ℝ, E) (B.map s) (σ s).toFun = 0 :=
    funext fun y => ContinuousAlternatingMap.ext fun v => Eq.trans
      (congrArg ((σ s).toFun (B.map s y)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
      ((B.isLagrangian s).2.2 y (v 0) (v 1))
  -- the chains with boundary on the Lagrangian
  let Z : Submodule ℤ (Manifold.SmoothSimplex 𝓘(ℝ, E) X 2 →₀ ℤ) :=
    (Finsupp.supported ℤ ℤ {υ : C(Splx 1, X) | range υ ⊆ range (B.map s)}).comap
      (sbdry X 1 ∘ₗ Manifold.toSChain 2)
  have hZ : ∀ c : Z, ∀ υ ∈ (sbdry X 1 (Manifold.toSChain 2 c.1)).support,
      range υ ⊆ range (B.map s) := fun c υ h => c.2 h
  let Φ : Z →+ B.RelativeClass := AddMonoidHom.mk' (fun c => relativeClass
    (SkeinsOnBranes.track B.map) (push (atTime X s) 2 (Manifold.toSChain 2 c.1))) fun c d => by
      rw [Submodule.coe_add, map_add, map_add]
      exact relativeClass_add _ _ (range_subset_track (hZ c)) (range_subset_track (hZ d))
  obtain ⟨a, ha⟩ := exists_comp_eq Φ
    ((Manifold.chainIntegral 𝓘(ℝ, E) (σ s).toFun).comp Z.subtype).toAddMonoidHom fun c hc =>
      chainIntegral_eq_zero_of_relativeClass_eq_zero (B.isLagrangian s).1 hι hU hr hmem hrι hκ hO hρ
        hmem' hρκ hσ hdσ h0 (hZ c) (relativeClass_eq_zero_of_track B s (hZ c) hc)
  refine ⟨a, fun u A hA => ?_⟩
  obtain ⟨z, h, hz, rfl⟩ := hA
  obtain ⟨c, hc, rfl, hint⟩ :=
    exists_smoothChain_of_isLocallyDisc u.orientation u.orientation_eq z hz
  have hu := u.contMDiff_toFun
  let d : Z := ⟨Manifold.pushChain hu 2 c, fun υ (hυ : υ ∈ (sbdry X 1 _).support) => by
    rw [toSChain_pushChain, ← push_sbdry] at hυ
    obtain ⟨τ, hτ, rfl⟩ := exists_eq_comp_of_mem_support_push hυ
    rintro _ ⟨t, rfl⟩
    exact h (hc τ hτ (mem_range_self t))⟩
  have h1 : Φ d = (relativeHomology.map ℤ
      (⟨fun p => (u.toFun p, s), u.contMDiff_toFun.continuous.prodMk continuous_const⟩ :
        C(u.carrier, X × ℝ)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h 2).hom
          (relativeClass ((𝓡∂ 2).boundary u.carrier) (Manifold.toSChain 2 c)) := by
    show relativeClass _ (push (atTime X s) 2 (Manifold.toSChain 2 (Manifold.pushChain hu 2 c))) = _
    rw [toSChain_pushChain, push_push]
    exact (map_relativeClass _ h _ hc).symm
  refine (hint _ (hσ.pullback hu)).trans ((Manifold.chainIntegral_pushChain hu _ c).symm.trans ?_)
  exact (DFunLike.congr_fun ha d).symm.trans (congrArg a h1)

/-- **The area of a curve in the resolved conifold is determined by its class**, for a Lagrangian
solid torus. -/
theorem exists_area_hom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X] [IsManifold (𝓡 6) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (he : Topology.IsEmbedding e)
    (he' : ContMDiff (𝓡 6) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (he_imm : ∀ x, Function.Injective
      (mfderiv (𝓡 6) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x))
    (he_range : range e = ConifoldTransition.resolvedConifold)
    {σ : ℝ → SymplecticForm (𝓡 6) X}
    (B : SkeinsOnBranes.BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (s : ℝ) :
    ∃ a : B.RelativeClass →+ ℝ,
      ∀ (u : SkeinsOnBranes.NodalMap (EuclideanSpace ℝ (Fin 6)) X) (A : B.RelativeClass),
        u.HasClass B s A → u.area (σ s) = a A := by
  have : Nonempty X := ⟨B.map 0 (1, 0)⟩
  obtain ⟨U, r, hU, hr, hmem, hre⟩ := exists_conifoldRetraction he he' he_imm he_range
  obtain ⟨O, ρ, hO, hρ, hmem', hρκ⟩ := exists_torusRetraction
  exact exists_area_hom_of_retraction he' hU hr hmem hre
    ((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space contMDiff_snd) hO hρ hmem' hρκ
    B s

end StatementNotions.CurveArea
