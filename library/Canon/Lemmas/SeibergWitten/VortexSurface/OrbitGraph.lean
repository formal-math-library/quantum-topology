/-
The cylinders over closed orbits among the surfaces of a current.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderTerm
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes
import Canon.Lemmas.SeibergWitten.VortexSurface.EndParts
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatChart

/-!
# The surfaces of a current

The surfaces of a rigid current are its curve, and the cylinders over the closed orbits of
multiplicity one that it contains. In a tube that is flat for the data the linear part of the
equation of the surfaces near such a cylinder depends on the angle alone, since the equation is
invariant under translations; so it is everywhere what it is at the ends.

## Main results

* `SeibergWitten.VortexSurface.exists_isOrbitGraph`: **the cylinder over a closed orbit**.
* `SeibergWitten.VortexSurface.exists_isCurrentGraphs`: **the surfaces of a current**.
-/

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter
open Manifold Manifold3 Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

variable (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hP R in
/-- Along a closed orbit the structure of `α` is the one of the tube. -/
theorem complexStructure_modelDeriv (i : ι) (t a b : ℝ) (h : ℂ) :
    complexStructure α J (T i (t, 0)) (a, modelDeriv (T i) (t, 0) (b, h)) =
      (-b, modelDeriv (T i) (t, 0) (a, I * h)) := by
  have h0 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
  rw [← R.structure_eq, leftMul_modelDeriv h0 ((hP.isAdapted i).field_eq _ h0)]
  simp [flow]

include hP R in
/-- The structure takes the discs of the tube to each other as on the complex numbers. -/
theorem structure_modelDeriv (i : ι) (t : ℝ) (h : ℂ) :
    J (T i (t, 0)) (modelDeriv (T i) (t, 0) (0, h)) = modelDeriv (T i) (t, 0) (0, I * h) := by
  have h1 := congrArg Prod.snd (complexStructure_modelDeriv hP R i t 0 0 h)
  refine Eq.trans ?_ h1
  exact (zero_add _).symm.trans (congrArg (· + _) (zero_smul ℝ _).symm)

include hP hα hJ R in
/-- A section of the contact planes that spans the discs along a closed orbit. -/
theorem exists_section_modelDeriv (i : ι) : ∃ ψ : (x : Y) → TangentSpace (𝓡 3) x,
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ x, α x (fun _ => ψ x) = 0) ∧ (∀ t, modelDeriv (T i) (t, 0) (0, 1) = ψ (T i (t, 0))) ∧
        ∀ t, Manifold.extDeriv (𝓡 3) α (T i (t, 0))
          ![ψ (T i (t, 0)), J (T i (t, 0)) (ψ (T i (t, 0)))] = 1 := by
  have hS := isStableStructure_of_isContactForm hα hJ
  have h1 := structure_modelDeriv hP R i
  have h2 (t : ℝ) : -P.frame 0 1 (T i (t, 0)) = modelDeriv (T i) (t, 0) (0, -1) := by
    refine (congrArg Neg.neg ((T i).mfderiv_one (t, 0)
      (by simpa using (T i).radius_pos)).symm).trans ((map_neg _ _).symm.trans ?_)
    exact congrArg _ (Prod.ext neg_zero rfl)
  have h3 (t : ℝ) : J (T i (t, 0)) (J (T i (t, 0)) (-P.frame 0 1 (T i (t, 0)))) =
      modelDeriv (T i) (t, 0) (0, 1) := by
    rw [h2, h1, h1, mul_neg_one, mul_neg, I_mul_I, neg_neg]
  have h4 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, P.frame 0 1 x⟩ : TangentBundle (𝓡 3) Y) :=
    fun x => ((P.isLocalFrameOn 0).contMDiffOn 1).contMDiffAt univ_mem
  refine ⟨fun x => J x (J x (-P.frame 0 1 x)),
    hS.contMDiff_complex (hS.contMDiff_complex h4.neg_section), fun x => hS.form_complex x _,
    fun t => (h3 t).symm, fun t => ?_⟩
  obtain ⟨ρ, H, B, hH, -⟩ := hP.exists_isContactTube i
  have h5 := hH.extDeriv_apply (p := (t, 0)) (by simpa using hH.radius_pos)
    (hα.1.differentiableWithinAt _) (0, 1) (0, I * 1)
  refine (congrArg (fun w => Manifold.extDeriv (𝓡 3) α (T i (t, 0)) ![w, J (T i (t, 0)) w])
    (h3 t)).trans ((congrArg (fun w => Manifold.extDeriv (𝓡 3) α (T i (t, 0))
      ![modelDeriv (T i) (t, 0) (0, 1), w]) (h1 t 1)).trans (h5.trans ?_))
  simp

include hP hα hn hJ in
/-- **The cylinder over a closed orbit** is a graph. -/
theorem exists_isOrbitGraph (i : ι) :
    ∃ (G : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) (p q : G.curve.Domain),
      IsOrbitGraph G (T i) (framedLoop (T i).period 0 1 fun t => R.flow i (1, t)) p q := by
  obtain ⟨ψ, hψ, hψα, hψT, hψ1⟩ := exists_section_modelDeriv hP hα hJ R i
  have hγ := hP.isReebOrbit i
  let u := orbitCylinder (fun t => T i (t, 0)) (T i).period
  let e (z : u.Domain) : ℝ × Space := (0, ψ (u.map z).2)
  obtain ⟨h1, h2, V, A, h3⟩ : IsEndFrame α J u cylinderSide ψ ∧
      IsLineFrame α J ψ u (normalPart α J u) cylinderSide 0 e ∧
        ∃ V A, IsFramedCurve α J u cylinderSide 0 e cylinderField V A :=
    isFramed_orbitCylinder hα hn hJ hγ hψ hψα hψ1
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ R.isLocalAddition h3
  have hX (z : u.Domain) :
      leftMul (P.isLocalFrameOn 0) v (u.map z).2 = complexStructure α J (u.map z).2 := by
    induction z using OnePoint.rec with
    | infty => exact R.structure_eq i 0
    | coe w => exact R.structure_eq i _
  have hG : (moved R.addition u (frameSection α J u e 0 ())).map = u.map :=
    map_constantMove_zero R.isLocalAddition
  have hu : moved R.addition u (frameSection α J u e 0 ()) = u :=
    congrArg (fun f : u.Domain → ℝ × Y => ({ u with map := f } : Parametrisation Y)) hG
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6, -⟩ := h3.isCurve
  let G : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
    { curve := u
      side := cylinderSide
      turn := 0
      frame := e
      field := cylinderField
      potential := V
      limit := A
      radius := r
      function := 0
      isFramedCurve := h3
      contMDiffOn := contMDiffOn_const
      exists_lt := ⟨0, hr, fun z _ =>
        ((congrArg norm (fieldJet_of_eventuallyEq (w := 0) .rfl)).trans (by simp)).le⟩
      exists_isNormalBox := ⟨n, x₀, κ, Ω, hbox, hcov⟩
      hasComplexPlanes := by
        rw [hu]
        exact fun z hz h => ⟨I * h, by
          rw [hX, GaugeAnalysis.curveDeriv_mul_I hα hJ (hu6 z hz)]⟩
      injOn := (injOn_orbitCylinder hγ).congr fun z _ => (congrFun hG z).symm }
  set τ := (T i).period
  have hmap {x z : u.Domain} (hx : x ∈ u.punctures) (hz : z ∈ u.interior) :
      let ζ := endCoordinate u x (cylinderSide x) z
      u.map z = (τ * ζ.re, T i (τ * ζ.im, 0)) := by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    intro ζ
    have h5 : exp (2 * Real.pi / τ * (τ * ζ)) = w := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ofReal_ne_zero.2 hγ.1.ne')]
      exact exp_endCoordinate_orbitCylinder hx hw
    have h6 := orbitCylinder_map_exp hγ.1 hγ.2.2.1 (τ * ζ)
    rw [h5] at h6
    simpa using h6
  have hend (x : u.Domain) (hx : x ∈ u.punctures) : HasTubeEnd G (T i) τ 0 0 1 x := by
    refine ⟨hx, ⟨fun W hW => ?_, ψ, 0, 1, h1, h2, hψT, fun t => by simp⟩, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr t
      rw [add_zero]
      exact subset_of_mem_nhdsSet hW (orbitCylinder_map_endPoint hγ.1 hγ.2.2.1 hx hr t)
    · exact tendsto_const_nhds.congr fun z => (fieldJet_of_eventuallyEq (w := 0) .rfl).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_interior x] with z hz
      exact (sub_eq_zero.2 (congrArg Prod.fst ((congrFun hG z).trans (hmap hx hz)))).symm
  let p : u.Domain := (OnePoint.infty : OnePoint ℂ)
  let q : u.Domain := ((0 : ℂ) : OnePoint ℂ)
  have hp : p ∈ u.punctures := mem_punctures_orbitCylinder.2 (.inl rfl)
  have hq : q ∈ u.punctures := mem_punctures_orbitCylinder.2 (.inr rfl)
  -- the equation at infinity is the equation at each point
  have hfd {z : u.Domain} (hz : z ∈ u.interior) (w : ℂ × ℂ × ℂ) :
      fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition u e cylinderField z) 0 w =
        -framedLoop τ 0 1 (fun t => R.flow i (1, t)) (endCoordinate u p 1 z).im w.1 := by
    obtain ⟨y, hy, rfl⟩ := mem_interior_orbitCylinder.1 hz
    refine eq_neg_of_add_eq_zero_left (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    have h5 : HasTubeEnd G (T i) ((1 : ℕ) * (T i).period) 0 0 1 p := by
      simpa using hend p hp
    obtain ⟨l, hl, hl0⟩ := (((tendsto_mul_atTop_infty hy).eventually
      (h5.eventually_norm_add_le hP hα hn hJ (ε := ε / (‖w‖ + 1)) (by positivity))).and
        (eventually_gt_atTop 0)).exists
    have h6 : ε / (‖w‖ + 1) * ‖w‖ ≤ 0 + ε := by
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have h7 : fieldJet G.field G.function ((l * y : ℂ) : OnePoint ℂ) = 0 :=
      fieldJet_of_eventuallyEq (w := 0) .rfl
    refine Eq.trans_le (congrArg norm (congrArg₂ (fun a b : ℂ => a + b) ?_ ?_)) ((hl w).trans h6)
    · rw [h7]
      refine Eq.trans ?_ (congrArg (· * _) (by simp [endTurn, G]) : (1 : ℂ) * _ = _)
      exact (one_mul _).symm.trans (congrArg (fun f => 1 * fderiv ℝ f 0 w)
        (graphTerm_orbitCylinder_mul hl0 hy).symm)
    · rw [Nat.cast_one, one_mul]
      exact congrArg (fun t => framedLoop τ 0 1 (fun t => R.flow i (1, t)) t w.1)
        (endCoordinate_infty_mul_im hl0 hy).symm
  have hfield {z : u.Domain} (hz : z ∈ u.interior) :
      curveDeriv u z (cylinderField z) = (τ, 0) := by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact (congrArg (curveDeriv u (w : OnePoint ℂ)) (mul_one _).symm).trans
      ((curveDeriv_orbitCylinder hα hγ hw 1).trans (by simp [τ]))
  refine ⟨G, p, q, ?_, chartInfty_eq, ?_, fun w hw => ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, hend,
    fun z hz => ?_, potential_orbitCylinder hα hJ hγ hψ hψα hψ1 h3,
    fun z hz => (congrFun hG z).trans (hmap hp hz), fun z hz => ?_, fun z w hz => ?_,
    fun δ z w hz => ?_⟩
  · ext z
    exact mem_punctures_orbitCylinder
  · exact Canon.Models.RiemannSphereOnePoint.chartZero_source.trans OnePoint.compl_infty.symm
  · have h0 : chartAt ℂ p p = 0 := Canon.Models.RiemannSphereOnePoint.chartZero_coe 0
    rw [h0] at hw ⊢
    rw [sub_zero]
    exact fieldInChart_cylinderField hw
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact (exp_endCoordinate_orbitCylinder hp hw).trans
      (exp_endCoordinate_orbitCylinder hq hw).symm
  · exact hfield hz
  · exact hfd hz w
  · have h5 : graphPart α J (leftMul (P.isLocalFrameOn 0) v) R.addition G.curve G.frame G.field
        G.function δ z = graphPart α J _ R.addition u e cylinderField 0 δ z := rfl
    refine (DFunLike.congr_fun h5 w).trans (graphPart_zero (v := u) (e := e) (Y := cylinderField)
      hα hJ R.isLocalAddition hz ?_ (hfd hz) (hfield hz) δ w)
    filter_upwards [h3.isCurve.isOpen_interior.mem_nhds hz] with z hz
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
    exact ⟨(hbox j).isInvertible_normalDeriv hζ (by simpa), hX _⟩

include hP hα hn hJ in
/-- **The surfaces of a current** exist. -/
theorem exists_isCurrentGraphs [Finite ι] (k : Fin R.card) : ∃ (n : ℕ)
    (G : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition)
    (i : Fin n → ι), IsCurrentGraphs (R.current k) G i := by
  choose G p q hG using fun i => exists_isOrbitGraph hP hα hn hJ R i
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {j // (R.current k).rest (T j).orbit = 1}
  have hX := isInvariantStructure_leftMul hP.isReebFrame
  refine ⟨n, Fin.cons ((R.current k).toNormalGraph hα hJ hX) fun j => G (e.symm j),
    fun j => e.symm j, fun _ _ _ => rfl, Subtype.val_injective.comp e.symm.injective,
    fun j => ⟨?_, fun h => ⟨e ⟨j, h⟩, by simp⟩⟩, fun j => ⟨p _, q _, hG (e.symm j)⟩⟩
  rintro ⟨j, rfl⟩
  exact (e.symm j).2

end SeibergWitten.VortexSurface
