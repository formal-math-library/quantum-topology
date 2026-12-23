/-
The Fredholm property along a link from the estimates of the models of its labels.
-/
import Canon.Lemmas.Analysis.NahmPole.FredholmDual
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Annihilator
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Conjugation
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Forward
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Operator
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Interior
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Knot

/-!
# The Fredholm property along a link

Windows round every point give a finite atlas on which the conjugated linearisation and a compact
operator bound an element, and a compact operator bounds the functionals that vanish on its range.
So it is a Fredholm operator on every atlas, and with it the linearisation on the iterated-edge
spaces.  Round the link the windows come from the estimates of the models of the labels, round
other points of the boundary from the pole, in the interior from ellipticity.

## Main results

* `KapustinWitten.exists_isFredholm_of_windows`: the conjugated linearisation is Fredholm.
* `KapustinWitten.exists_isFredholm_of_knotEstimates`: the Fredholm property along a link.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix Matrix.Norms.Frobenius RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

-- so that the instances in the type are found as in the statement
attribute [local instance 1100] Module.Free.of_divisionRing FiniteDimensional.rclike_to_real

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W}

section Windows

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {f : W → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {lam : ℝ}

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- Finitely many windows make an atlas whose regions are their parts above `y = 0`. -/
theorem exists_windowAtlas
    (hwin : ∀ x : W, ∃ φ i O, IsWindow g o F f inc proj lam φ i O ∧ x ∈ φ.source ∧
      coords φ x ∈ O) :
    ∃ (𝒱 : Atlas P o) (O : Fin 𝒱.size → Set Coord), ∀ c,
      IsWindow g o F f inc proj lam (𝒱.chart c) (𝒱.triv c) (O c) ∧
        𝒱.core c = (𝒱.chart c).source ∩ coords (𝒱.chart c) ⁻¹' O c ∧
        𝒱.region c = O c ∩ {z | 0 < z 3} := by
  choose φ i O hW hxφ hxO using hwin
  let core := fun x => (φ x).source ∩ coords (φ x) ⁻¹' O x
  have hcore : ∀ x, IsOpen (core x) := fun x =>
    (continuousOn_coords _).isOpen_inter_preimage (φ x).open_source (hW x).1.2.2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover core hcore
    fun x _ => mem_iUnion.2 ⟨x, hxφ x, hxO x⟩
  choose L hL hOL hLd hrest using fun x => (hW x).2
  have hK : ∀ x, IsCompact (param (φ x) '' (L x ∩ {z | 0 ≤ z 3})) := fun x =>
    ((hL x).inter_right (isClosed_le continuous_const (continuous_apply 3))).image_of_continuousOn
      ((continuousOn_param _).mono (hLd x))
  have hcl : ∀ x, closure (core x) ⊆ param (φ x) '' (L x ∩ {z | 0 ≤ z 3}) := fun x =>
    closure_minimal (fun y hy => ⟨coords (φ x) y,
      ⟨hOL x hy.2, nonneg_of_mem_domain (coords_mem_domain hy.1)⟩, param_coords hy.1⟩)
      (hK x).isClosed
  let el : Fin s.card → W := fun a => (s.equivFin.symm a).1
  refine ⟨{
    size := s.card
    chart := fun a => φ (el a)
    triv := fun a => i (el a)
    core := fun a => core (el a)
    isOrientedChart := fun a => (hW _).1.1
    source_subset := fun a => (hW _).1.2.1
    isOpen_core := fun a => hcore _
    isCompact_closure_core := fun a => (hK _).of_isClosed_subset isClosed_closure (hcl _)
    closure_core_subset := fun a y hy => by
      obtain ⟨z, hz, rfl⟩ := hcl _ hy
      exact param_mem_source (hLd _ hz)
    exists_mem_core := fun y => by
      obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hs (mem_univ y))
      refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
      simpa [el] using hx }, fun a => O (el a), fun a => ⟨hW _, rfl, ?_⟩⟩
  refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ?_
  · have h : coords (φ (el a)) (param (φ (el a)) z) ∈ O (el a) := hz.1.2.2
    rwa [coords_param hz.1.1] at h
  · have hd : z ∈ domain (φ (el a)) := hLd _ ⟨hOL _ hz.1, le_of_lt (a := (0 : ℝ)) hz.2⟩
    refine ⟨⟨hd, param_mem_source hd, ?_⟩, hz.2⟩
    rw [mem_preimage, coords_param hd]
    exact hz.1

/-- **The conjugated linearisation is Fredholm** if there are windows round all points. -/
theorem exists_isFredholm_of_windows (hf : IsInteriorSmooth f)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hwin : ∀ x : W, ∃ φ i O, IsWindow g o F f inc proj lam φ i O ∧ x ∈ φ.source ∧
      coords φ x ∈ O)
    (𝒰 : Atlas P o) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
      IsShiftedLinearisationOn g F f T ∧ T.IsFredholm := by
  obtain ⟨𝒱, O, hO⟩ := exists_windowAtlas hwin
  obtain ⟨T, hT⟩ := exists_isShiftedLinearisationOn hinc hproj hlie hf 𝒱 lam fun c =>
    ⟨O c, (hO c).1, (hO c).2.2.le.trans inter_subset_left⟩
  obtain ⟨small, hu, ho, hc⟩ := exists_iUnion_eq_closure_subset 𝒱.isOpen_core
    (fun _ => toFinite _) (eq_univ_of_forall fun x => mem_iUnion.2 (𝒱.exists_mem_core x))
  set A := fun c => coords (𝒱.chart c) '' closure (small c)
  have hA : ∀ c, IsCompact (A c) := fun c =>
    isClosed_closure.isCompact.image_of_continuousOn ((continuousOn_coords _).mono
      ((hc c).trans (subset_closure.trans (𝒱.closure_core_subset c))))
  have hAO : ∀ c, A c ⊆ O c := fun c => by
    rintro _ ⟨x, hx, rfl⟩
    exact ((hO c).2.1 ▸ hc c hx).2
  have hcov : ∀ x, ∃ c, x ∈ small c := fun x => mem_iUnion.1 (hu ▸ mem_univ x)
  obtain ⟨K, hK, C, hC⟩ := EdgeSobolev.exists_norm_le_of_hasLocalEstimate (T := T)
    (toEuclidean (E := (Fin 4 → 𝔸) × (Fin 4 → 𝔸))) (fun c => (hA c).measurableSet)
    (fun d z hz => by
      obtain ⟨c, hxc⟩ := hcov (param (𝒱.chart d) z)
      exact ⟨c, hc c (subset_closure hxc), ⟨_, subset_closure hxc, rfl⟩⟩)
    fun c => hT.hasLocalEstimate_of_window hf hinc hproj hlie (hO c).1 (hO c).2.2 (hA c) (hAO c)
  set L := (ContinuousLinearMap.compL ℝ (EdgeSobolev 𝒱 lam)
    (EdgeLebesgue 𝒱 (lam - 1)) ℝ).flip T
  set S := LinearMap.ker L.toLinearMap
  have hS : ∀ ℓ, ℓ ∈ S ↔ ℓ.comp T = 0 := fun ℓ => LinearMap.mem_ker
  have : CompleteSpace S := L.isClosed_ker.completeSpace_coe
  obtain ⟨K', hK', C', hC'⟩ := EdgeLebesgue.exists_isCompactOperator_norm_le (A := S) ho hcov
    fun c => hT.hasCompactBoundOn_of_window hinc hproj hlie hf S (fun ℓ h => (hS ℓ).1 h) c
      (hO c).1 (hO c).2.2 (hc c) (hAO c)
  have hF : T.IsFredholm :=
    NahmPole.isFredholm_of_annihilator_estimate T K hK hC S hS K' hK' hC'
  obtain ⟨e, e', h⟩ := exists_equiv_atlas_shifted (g := g) (F := F) hf 𝒱 𝒰 lam
  exact ⟨_, h T hT, (FloerAnalysis.isFredholm_equiv_comp hF e.symm e').1⟩

end Windows

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} {t : Fin 3 → Matrix n n ℂ}
  {k : ℕ} {K : Fin k → Set W} {H : Fin k → Matrix n n ℂ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V} {cl : Fin 3 → V →ₗ[ℝ] V}
  {μ ν : ℝ}

/-- **The Fredholm property along a link.**  For every label let a system have the symbols of the
linearisation and the zero order term of its model and let it have the two estimates at the
weights `(μ, ν)`, `ν` in `(-1/2, 3/2)`.  Then on the iterated-edge spaces of these weights the
linearisation is a Fredholm operator. -/
theorem exists_isFredholm_of_knotEstimates (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) (hν : ν ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hsys : ∀ j : Fin k, ∃ S : KnotEstimate.System (Blocks V),
      (∀ l : Fin 3, S.symbol l = symbolMap (Pi.single l.castSucc 1)) ∧
      (∀ A Φ, IsModelKnotSolution G t (H j) A Φ → ∀ z : Coord, 0 < z 3 → ∀ x,
        S.zero (Fin.tail z) x = remainderMap inc proj (0, A z, Φ z) x) ∧
      ∃ η > (0 : ℝ), ∃ C : ℝ,
        (∀ u f : Coord → Blocks V, ContDiff ℝ ∞ u → HasCompactSupport u →
          tsupport u ⊆ {z | 0 < z 3} → Continuous f →
          (∀ z, ‖f z - S.op u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3)) →
          (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) +
              (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) ≤
            C * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2) ∧
        (∀ v g : Coord → Blocks V, ContDiff ℝ ∞ v → HasCompactSupport v →
          tsupport v ⊆ {z | 0 < z 3} → Continuous g →
          (∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) →
          (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ (ν - 1) * ‖v z‖) ^ 2) +
              (∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖fderiv ℝ v z‖) ^ 2) ≤
            C * ∫ z, (axisDist z ^ (μ - ν) * z 3 ^ ν * ‖g z‖) ^ 2))
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} (hpole : IsKnotPole g o t K d H F)
    (𝒰 : Atlas P o) {ρ : W → ℝ} (hρ : IsKnotDistance K ρ) :
    ∃ T : IteratedEdgeSobolev 𝒰 hρ μ ν →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (μ - 1) (ν - 1),
      IsIteratedLinearisationOn g F T ∧ T.IsFredholm := by
  obtain ⟨f, hf⟩ := exists_isLogWeight hρ (μ - ν)
  obtain ⟨T, hT, hF⟩ := exists_isFredholm_of_windows (g := g) (F := F) (lam := ν)
    hf.isInteriorSmooth hinc hproj hlie (fun x => by
      by_cases hxK : x ∈ ⋃ j, K j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
        obtain ⟨S, hsymb, hzero, hest⟩ := hsys j
        exact exists_window_knot hG hpole hρ hf hproj S hsymb hzero hest hj
      rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x with hx | hx
      · exact exists_window_interior hf hx
      · exact exists_window_boundary hpole hρ hf hν hproj hcl hskew htr hC hx hxK) 𝒰
  exact exists_iterated_of_shifted hρ hf hT hF

end KapustinWitten

end
