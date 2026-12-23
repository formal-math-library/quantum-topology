import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdgeMeridian

/-!
# The loops round the edges of the cores of a surgery

In the result of surgery on a framed link the triangle about a new core of a positive tube has
linking vector minus the column of the linking matrix when the new tube is read with its disc
conjugated. Hence the loop of the halves of the dual edges round an edge of a new core links the
components as the linking matrix says, with the sign of the direction of the edge.

## Main results

* `Canon.Link.IsSurgeryGluing.evalChain_coreTriangleLoop`
* `Canon.Link.IsSurgeryGluing.evalChain_centreEdge_core`, `edgeCoefficient_core`
-/

noncomputable section

open Set Module Function Topology
open scoped Manifold ContDiff ComplexConjugate Real

namespace Canon

open SolidTorus (coverManifoldOrientation coverBasis)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A tube preserving the orientation at a point of its axis is positive there. -/
theorem isPositiveTubeAt_of_preservesOrientationAt {o : ManifoldOrientation (𝓡 3) M}
    {Φ : C(ℝ × ℂ, M)} {x : ℝ} (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (x, 0))
    (h : PreservesOrientationAt coverManifoldOrientation o Φ (x, 0)) :
    IsPositiveTubeAt o Φ x := by
  set D := differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (x, 0) with hD
  have hb : Bijective D.toLinearMap := PreservesOrientation.bijective h
  obtain ⟨hr, hframe⟩ := h
  let e := PropertyR.lineTimesPlane
  let L := e.trans (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  refine ⟨L, ?_, ?_⟩
  · have h1 : HasFDerivAt (extChartAt (𝓡 3) (Φ (x, 0)) ∘ Φ) D (x, 0) := by
      refine (?_ : HasFDerivWithinAt _ D univ (x, 0)).hasFDerivAt Filter.univ_mem
      have h0 := hd.hasMFDerivAt.2
      simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h0
      simp only [hD, differential, extChartAt, Function.comp_def]
      exact h0
    have h2 := h1.comp (e.symm (x, 0)) (g := extChartAt (𝓡 3) (Φ (x, 0)) ∘ Φ)
      (f := e) (by simpa using e.hasFDerivAt (x := e.symm (x, 0)))
    exact h2
  · have h3 := (hframe _).1 (isPositiveFrame_orientation_self
      (coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm)))
    refine (congrArg (IsPositiveFrame _) (funext fun k ↦ ?_)).mpr h3
    show D (e (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) 1)) = D _
    congr 1
    have hj : ∀ j : Fin 3, e (EuclideanSpace.single j 1) = coverBasis j := fun j ↦ by
      rw [show e (EuclideanSpace.single j 1) = ((EuclideanSpace.single j (1 : ℝ)) 0,
        (⟨(EuclideanSpace.single j (1 : ℝ)) 1, (EuclideanSpace.single j (1 : ℝ)) 2⟩ : ℂ)) from rfl]
      fin_cases j <;> simp [coverBasis]
    rw [hj, Basis.reindex_apply]
    rfl

namespace Link.IsSurgeryGluing

variable {o : ManifoldOrientation (𝓡 3) M}

section Tubes

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}
  (g : L.IsSurgeryGluing o τ ψ σ) (a : Fin L.numComponents)

/-- A new tube with its disc conjugated. -/
def reflectedTube : C(ℝ × ℂ, M) :=
  ⟨σ a ∘ discReflection,
    (g.isSurgeryExchange.target_tubes.isLocalDiffeomorph a).contMDiff.continuous.comp
      discReflection.continuous⟩

theorem reflectedTube_apply (p : ℝ × ℂ) : g.reflectedTube a p = σ a (p.1, conj p.2) := rfl

/-- It meets the cores on its axis alone. -/
theorem reflectedTube_mem_tubeCores_iff (p : ℝ × ℂ) :
    g.reflectedTube a p ∈ tubeCores σ ↔ p.2 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact (starRingEnd ℂ).injective
      (((g.isSurgeryExchange.target_tubes.eq_imp i a (t, 0) (p.1, conj p.2) ht).2.1).symm.trans
        (map_zero (starRingEnd ℂ)).symm)
  · intro h
    exact mem_iUnion.2 ⟨a, p.1, by simp [reflectedTube_apply, h]⟩

/-- It is injective over open intervals of length one. -/
theorem injOn_reflectedTube (x : ℝ) :
    InjOn (g.reflectedTube a) (Ioo (x - 1 / 2) (x + 1 / 2) ×ˢ univ) := by
  intro p hp q hq h
  obtain ⟨-, hz, k, hk⟩ := g.isSurgeryExchange.target_tubes.eq_imp a a _ _ h
  simp only [discReflection_apply] at hz hk
  have hk1 : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := by
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hk0 : k = 0 := by
    have h1 : -1 < k := by exact_mod_cast hk1.1
    have h2 : k < 1 := by exact_mod_cast hk1.2
    omega
  simp [hk0] at hk
  exact Prod.ext hk.symm ((starRingEnd ℂ).injective hz)

theorem isLocalDiffeomorph_reflectedTube :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g.reflectedTube a) := fun p ↦
  (discReflection.toDiffeomorph.isLocalDiffeomorph p).comp _ _
    (g.isSurgeryExchange.target_tubes.isLocalDiffeomorph a _)

variable [T2Space M]

omit [T2Space M] in
include g in
/-- The new tube of a positive tube is negative. -/
theorem preservesOrientationAt_solid_neg
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) p)
    (p : ℝ × ℂ) : PreservesOrientationAt coverManifoldOrientation (-o) (σ a) p :=
  g.isSurgeryExchange.negative_of_positive (fun q ↦
    (preservesOrientationAt_toSphereThree _).comp (hp q)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((g.tubes.smooth a).differentiable (by simp) q).mdifferentiableAt) p

omit [T2Space M] in
/-- With its disc conjugated the new tube of a positive tube is positive. -/
theorem isPositiveTubeAt_reflectedTube
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) p)
    (x : ℝ) : IsPositiveTubeAt o (g.reflectedTube a) x := by
  refine isPositiveTubeAt_of_preservesOrientationAt
    ((g.isLocalDiffeomorph_reflectedTube a _).mdifferentiableAt (by simp)) ?_
  have h1 := preservesOrientationAt_neg_neg_iff.2
    (g.preservesOrientationAt_solid_neg a hp (discReflection (x, 0)))
  rw [neg_neg] at h1
  exact h1.comp (preservesOrientationAt_neg_cover det_discReflection_neg _)
    ((g.isSurgeryExchange.target_tubes.isLocalDiffeomorph a _).mdifferentiableAt (by simp))
    (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

omit [T2Space M] in
/-- A cochain extending a linking cocycle vanishes on the boundaries off the cores. -/
theorem evalChain_boundary_eq_zero {b : Fin L.numComponents} {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s)
    {w : singularChains M 2} (hw : w ∈ chainsWithin (tubeCores σ)ᶜ 2) :
    evalChain f (singularBoundary M 1 w) = 0 := by
  obtain ⟨w', rfl⟩ := exists_pushChain_eq hw
  have h : (evalChain f).comp (pushChain (subtypeInclusion (tubeCores σ)ᶜ) 1) =
      evalChain (g.coresLinkingCocycle b) :=
    singularChains_addHom_ext fun s ↦ by
      rw [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain, evalChain_toChain, hf]
  rw [← pushChain_singularBoundary]
  exact (DFunLike.congr_fun h _).trans (g.evalChain_coresLinkingCocycle_boundary b w')

end Tubes

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}
  (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
  {a b : Fin F.numComponents}

include hτ in
/-- The loop `t ↦ τ a (-t, unitPoint y)` links a component as minus the linking matrix. -/
theorem linkingNumber_reversedLongitude {y : ℝ}
    (h : AreDisjointLoops (fun t ↦ τ a (-t, unitPoint y)) (F.curve b)) :
    Canon.linkingNumber h = -F.linkingMatrix a b := by
  have hd : ∀ z : ℂ, z ≠ 0 → AreDisjointLoops (F.curve b) fun t ↦ τ a (t, z) := fun z hz ↦
    { contDiff_left := (F.smooth b).of_le (by simp)
      contDiff_right :=
        ((hτ.1.smooth a).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      periodic_left := F.periodic b
      periodic_right := fun t ↦ hτ.1.periodic a t _
      apply_ne := fun s t e ↦
        hz (hτ.1.eq_imp a b _ _ (e.symm.trans (hτ.1.core b s).symm)).2.1 }
  have hu : ∀ s, unitPoint s ≠ 0 := fun s ↦ Circle.coe_ne_zero _
  have h1 : AreDisjointLoops (F.curve b) fun t ↦ τ a (t, ((1 : ℝ) : ℂ)) := hd _ (by simp)
  have key : Canon.linkingNumber h1 = Canon.linkingNumber (hd _ (hu y)) :=
    GridPolygon.linkingNumber_eq_of_deformation h1 (hd _ (hu y))
      (H := fun s t ↦ τ a (t, unitPoint (s * y)))
      ((hτ.1.smooth a).continuous.comp (continuous_snd.prodMk
        ((show Continuous unitPoint by unfold unitPoint; fun_prop).comp
          (continuous_fst.mul continuous_const))))
      (fun s ↦ by simpa using hτ.1.periodic a 0 (unitPoint (s * y)))
      (fun t ↦ by simp [unitPoint])
      (fun t ↦ by simp)
      fun s t r ↦ (hd _ (hu _)).apply_ne r t
  exact ((linkingNumber_comm h).symm.trans
    (linkingNumber_comp_neg_right (hd _ (hu y)))).trans
      (congrArg Neg.neg (key.symm.trans
        (SpatialFramedLink.linkingNumber_longitude_of_pos hτ a b one_pos h1)))

include hτ in
/-- The triangle about a new core, its disc conjugated, has minus the entry of the linking matrix
under a cochain extending a linking cocycle. -/
theorem evalChain_coreTriangleLoop {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) (y : ℝ) :
    evalChain f (coreTriangleLoop (g.reflectedTube a) y) = -F.linkingMatrix a b := by
  let Φ := g.reflectedTube a
  let G : C(EuclideanSpace ℝ (Fin 2), M) := Φ.comp ⟨fun v ↦ (y, ⟨v 0, v 1⟩), by
    refine continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (g := fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ)) (Continuous.prodMk ?_ ?_)) <;> fun_prop⟩
  have hG : MapsTo G ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) (tubeCores σ)ᶜ := fun v hv h ↦
    hv (by
      have h0 := (g.reflectedTube_mem_tubeCores_iff a _).1 h
      ext k
      fin_cases k
      exacts [congrArg Complex.re h0, congrArg Complex.im h0])
  obtain ⟨w, hw, hwe⟩ := FieldDegree.exists_boundary_circle_sub_triangle
  have hface : ∀ i : Fin 3,
      pushChain G 1 (SingularSimplex.toChain (FieldDegree.triangle.face i)) =
        tubePiece Φ (coreTriangle y ∘ i.succAbove) := fun i ↦ by
    rw [pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun s ↦ congrArg Φ ?_)
    show ((y, ⟨(FieldDegree.triangle.face i s) 0, (FieldDegree.triangle.face i s) 1⟩) : ℝ × ℂ) = _
    rw [show FieldDegree.triangle.face i s =
        straightSimplex (FieldDegree.triangleVertices ∘ i.succAbove) s from
      (straightSimplex_comp _ i.succAbove s).symm]
    have hs := stdSimplex.sum_eq_one s
    rw [Fin.sum_univ_two] at hs
    fin_cases i <;>
      simp [straightSimplex_apply, Fin.sum_univ_two, FieldDegree.triangleVertices, coreTriangle,
        Prod.ext_iff, Complex.ext_iff, Fin.succAbove] <;> linear_combination -y * hs
  have htri : pushChain G 1 (singularBoundary _ 1 FieldDegree.triangle.toChain) =
      coreTriangleLoop Φ y := by
    rw [singularBoundary_toChain, map_sum, Fin.sum_univ_three]
    simp only [map_zsmul, hface]
    rw [coreTriangleLoop,
      show coreTriangle y ∘ (0 : Fin 3).succAbove = ![coreTriangle y 1, coreTriangle y 2] from
        funext fun l ↦ by fin_cases l <;> rfl,
      show coreTriangle y ∘ (1 : Fin 3).succAbove = ![coreTriangle y 0, coreTriangle y 2] from
        funext fun l ↦ by fin_cases l <;> rfl,
      show coreTriangle y ∘ (2 : Fin 3).succAbove = ![coreTriangle y 0, coreTriangle y 1] from
        funext fun l ↦ by fin_cases l <;> rfl]
    simp [sub_eq_add_neg]
  have h0 := g.evalChain_boundary_eq_zero hf (pushChain_mem_chainsWithin G hG hw)
  rw [← pushChain_singularBoundary, hwe, map_sub, map_sub, htri, sub_eq_zero] at h0
  rw [← h0]
  -- the circle runs back along a longitude
  have hu : unitPoint y ≠ 0 := Circle.coe_ne_zero _
  let γ : C(unitInterval, ↥(tubeCores σ)ᶜ) :=
    ⟨fun t ↦ ⟨G (FieldDegree.circleCurve t), hG fun h ↦ by
        have := FieldDegree.inner_circleCurve (t : ℝ) t
        rw [show FieldDegree.circleCurve (t : ℝ) = 0 from h] at this
        simp at this⟩,
      (G.continuous.comp
        (FieldDegree.circleCurve.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hoff : ∀ t : unitInterval,
      toSphereThree (τ a (-(t : ℝ), unitPoint y)) ∉ F.toLink.sphereImage := fun t h ↦ by
    rw [← g.tubes.tubeCores_toSphereThree] at h
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    exact hu (g.tubes.eq_imp j a _ _ (toSphereThree_injective hs)).2.1.symm
  have hδ : AreDisjointLoops (fun t ↦ τ a (-t, unitPoint y)) (F.curve b) :=
    AreDisjointLoops.symm (AreDisjointLoops.comp_neg_right (γ := F.curve b)
      (δ := fun t ↦ τ a (t, unitPoint y))
      { contDiff_left := (F.smooth b).of_le (by simp)
        contDiff_right :=
          ((hτ.1.smooth a).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
        periodic_left := F.periodic b
        periodic_right := fun t ↦ hτ.1.periodic a t _
        apply_ne := fun s t e ↦
          hu (hτ.1.eq_imp a b _ _ (e.symm.trans (hτ.1.core b s).symm)).2.1 })
  have hγ : ∀ t : unitInterval,
      (γ t : M) = ψ (toSphereThree (τ a (-(t : ℝ), unitPoint y))) := fun t ↦ by
    have h := g.gluing a y (-(t : ℝ)) 1 one_pos
    simp only [Complex.ofReal_one, one_mul] at h
    rw [← h]
    show σ a (y, conj (⟨FieldDegree.circleCurve t 0, FieldDegree.circleCurve t 1⟩ : ℂ)) =
      σ a (y, unitPoint (-(t : ℝ)))
    congr 2
    rw [unitPoint, Circle.coe_exp, Complex.ext_iff, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp [FieldDegree.circleCurve]
  have hedge : pushChain G 1 (FieldDegree.arc 0 1) = SingularSimplex.toChain
      ((subtypeInclusion (tubeCores σ)ᶜ).comp (Canon.pathSimplex γ)) := by
    rw [FieldDegree.arc, FieldDegree.segmentChain, pushChain_toChain, pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun s ↦ ?_)
    show G (FieldDegree.circleCurve (straightSimplex ![0, 1] s)) = G (FieldDegree.circleCurve (s 1))
    simp [straightSimplex_apply, Fin.sum_univ_two]
  rw [hedge, evalChain_toChain, hf, g.coresLinkingCocycle_eq_linkingNumber b γ hδ hoff hγ,
    linkingNumber_reversedLongitude hτ hδ]

variable [T2Space M] {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq E]
  {n : ι → ℤ} {φ : ι → Fin 4 → κ} {φ' : κ → Fin 3 → E} {e : E} {s : ι → SingularSimplex M 3}
  {ρ : κ → SingularSimplex M 2} {u : ι → Fin 2 → Fin 4}

include hτ in
/-- The loop of the halves of the dual edges round an edge of a new core of a positive tube has
the linking matrix as linking numbers, with the sign of the direction of the edge along the
core. -/
theorem evalChain_centreEdge_core
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) p)
    (hs : ∀ t k, (s t).face k = ρ (φ t k))
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if φ t k = G then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)
    (hfund : IsFundamentalCycle o (∑ t, n t • SingularSimplex.toChain (s t)))
    (hK : ∀ t k j z, φ' (φ t k) j = e → (∀ i, 0 < z (Fin.succAbove k i)) → s t z ∉ tubeCores σ)
    {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ q, f ((subtypeInclusion (tubeCores σ)ᶜ).comp q) = g.coresLinkingCocycle b q)
    (θ : C(ClosedSimplex 1, ℝ)) (hθ : Injective θ)
    (hγ : ∀ t k j P, φ' (φ t k) j = e → s t (stdSimplex.map (u t) P) = σ a (θ P, 0))
    {te : ClosedSimplex 1} (hte : ∀ i, 0 < te i)
    (hq : ∀ t z, s t z = σ a (θ te, 0) → z = stdSimplex.map (u t) te ∧
      ∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e) :
    evalChain f (∑ t, ∑ k : Fin 4, dualEdgeWeight n φ φ' e t k •
        SingularSimplex.toChain (centreEdge (s t) k)) =
      (if θ (simplexVertex 0) < θ (simplexVertex 1) then 1 else -1) * F.linkingMatrix a b := by
  have hte1 : 0 < te 1 ∧ te 1 < 1 :=
    ⟨hte 1, by linarith [hte 0, (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one te)]⟩
  let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  have hpr : ∀ R, (pr R : ℝ) = R 1 := fun R ↦ rfl
  let θ' : unitInterval → ℝ := θ ∘ pr.symm
  have hθ'c : Continuous θ' := θ.continuous.comp pr.symm.continuous
  have hmono : StrictMono θ' ∨ StrictAnti θ' :=
    hθ'c.strictMono_of_inj (hθ.comp pr.symm.injective)
  set x := θ te with hx
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hθ'c.continuousAt (x := pr te)) (1 / 2)
    (by norm_num)
  set d := min (δ / 2) (min (te 1) (1 - te 1))
  have hd : 0 < d ∧ d < δ ∧ d ≤ te 1 ∧ d ≤ 1 - te 1 :=
    ⟨lt_min (by positivity) (lt_min hte1.1 (by linarith)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  let P := pr.symm ⟨te 1 - d, by linarith, by linarith⟩
  let Q := pr.symm ⟨te 1 + d, by linarith, by linarith⟩
  have hP1 : P 1 = te 1 - d := by rw [← hpr, Homeomorph.apply_symm_apply]
  have hQ1 : Q 1 = te 1 + d := by rw [← hpr, Homeomorph.apply_symm_apply]
  have hin : ∀ R, |R 1 - te 1| ≤ d → θ R ∈ Ioo (x - 1 / 2) (x + 1 / 2) := fun R hR ↦ by
    have h : |θ R - x| < 1 / 2 := by
      simpa [θ', Real.dist_eq, hx] using hball (x := pr R) (by
        rw [Subtype.dist_eq, hpr, hpr, Real.dist_eq]; exact hR.trans_lt hd.2.1)
    exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have hsign : (θ P - x) * (θ Q - x) < 0 ∧
      (θ P < θ Q ↔ θ (simplexVertex 0) < θ (simplexVertex 1)) := by
    have e : ∀ R, θ R = θ' (pr R) := fun R ↦ by simp [θ']
    have l1 : pr P < pr te := show (pr P : ℝ) < pr te by rw [hpr, hpr, hP1]; linarith
    have l2 : pr te < pr Q := show (pr te : ℝ) < pr Q by rw [hpr, hpr, hQ1]; linarith
    have l3 : pr (simplexVertex 0) < pr (simplexVertex 1) :=
      show (pr (simplexVertex 0) : ℝ) < pr (simplexVertex 1) by
        rw [hpr, hpr]; simp [simplexVertex]
    rw [hx, e P, e Q, e te, e (simplexVertex 0), e (simplexVertex 1)]
    rcases hmono with h | h
    · exact ⟨mul_neg_of_neg_of_pos (sub_neg.2 (h l1)) (sub_pos.2 (h l2)),
        iff_of_true (h (l1.trans l2)) (h l3)⟩
    · exact ⟨mul_neg_of_pos_of_neg (sub_pos.2 (h l1)) (sub_neg.2 (h l2)),
        iff_of_false (h (l1.trans l2)).not_gt (h l3).not_gt⟩
  have := IsManifold.of_le (I := 𝓡 3) (M := M) (m := (1 : ℕ∞ω)) (n := ∞) (by simp)
  have key := evalChain_centreEdge_loop (Φ := g.reflectedTube a)
    (convex_Ioo (x - 1 / 2) (x + 1 / 2))
    isOpen_Ioo (g.injOn_reflectedTube a x)
    (g.isLocalDiffeomorph_reflectedTube a).isLocalHomeomorph.isOpenMap hs hcyc hdd hu hfund
    (fun p _ ↦ g.reflectedTube_mem_tubeCores_iff a p) hK
    (fun w hw ↦ g.evalChain_boundary_eq_zero hf hw) (γ := fun P ↦ σ a (θ P, 0)) hγ hte hq
    (P := P) (Q := Q) (by linarith [hP1]) (by linarith [hQ1])
    (fun R h1 h2 ↦ ⟨(θ R, 0), ⟨hin R (abs_le.2 ⟨by linarith [hP1], by linarith [hQ1]⟩), trivial⟩,
      by simp [reflectedTube_apply]⟩)
    (x := x) (a := θ P) (b := θ Q) (by simp [reflectedTube_apply, hx])
    (by simp [reflectedTube_apply]) (by simp [reflectedTube_apply])
    (hin P (by rw [hP1, abs_le]; constructor <;> linarith))
    (hin Q (by rw [hQ1, abs_le]; constructor <;> linarith)) hsign.1
    (g.isPositiveTubeAt_reflectedTube a hp x)
  rw [key, g.evalChain_coreTriangleLoop hτ hf]
  simp only [← hsign.2]
  split_ifs <;> ring

include hτ in
/-- In the boundary of the triangles weighted by a linking cocycle on the halves of the dual edges
an edge of a new core has the entry of the linking matrix, with the opposite of the sign of the
direction of the edge along the core. -/
theorem edgeCoefficient_core
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) p)
    (hs : ∀ t k, (s t).face k = ρ (φ t k))
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if φ t k = G then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)
    (hfund : IsFundamentalCycle o (∑ t, n t • SingularSimplex.toChain (s t)))
    (hK : ∀ t k j z, φ' (φ t k) j = e → (∀ i, 0 < z (Fin.succAbove k i)) → s t z ∉ tubeCores σ)
    {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ q, f ((subtypeInclusion (tubeCores σ)ᶜ).comp q) = g.coresLinkingCocycle b q)
    (θ : C(ClosedSimplex 1, ℝ)) (hθ : Injective θ)
    (hγ : ∀ t k j P, φ' (φ t k) j = e → s t (stdSimplex.map (u t) P) = σ a (θ P, 0))
    {te : ClosedSimplex 1} (hte : ∀ i, 0 < te i)
    (hq : ∀ t z, s t z = σ a (θ te, 0) → z = stdSimplex.map (u t) te ∧
      ∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e) :
    edgeCoefficient φ' (faceCoefficient n φ fun t k ↦ f (centreEdge (s t) k)) e =
      -((if θ (simplexVertex 0) < θ (simplexVertex 1) then 1 else -1) *
        F.linkingMatrix a b) := by
  rw [edgeCoefficient_eq_neg_evalChain,
    ← g.evalChain_centreEdge_core hτ hp hs hcyc hdd hu hfund hK hf θ hθ hγ hte hq]
  rfl

end Link.IsSurgeryGluing

end Canon

end
