/-
The degree on the complement of the flat sphere in the trace.
-/
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.SliceExterior.CoverPhase
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.SurgeryPhase
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeChart
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeGluing
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CapHomology
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Meridian

/-!
# The degree on the trace off the sphere

A degree on the complement of the slice disc extends to the complement of the sphere in the trace.
On the zero surgery it is the winding of any function that is the core coordinate on the new solid
torus, and it is one on the meridians of the core of the handle.

Route: Mayer–Vietoris for the two open pieces, and the meridian generates the homology of the
exterior of the knot.

## Main results

* `FarTopology.CG.surjective_integralH1_toSurgery`: the exterior carries the homology.
* `FarTopology.CG.exists_sign_degree_exterior`: degrees on the exterior.
* `FarTopology.CG.exists_traceDegree`: the degree and its cocycle.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularHomology CassonGordon Manifold3 SingularSimplex
open Knot.CassonGordon Knot.IsZeroSurgeryOfLift
open scoped Manifold Real

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- The image of the class of a loop is the class of the image. -/
theorem map_chainClass_ofPath {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} (γ : Path x x) :
    integralH1.map f (chainClass (Finsupp.single (ofPath γ) 1)) =
      chainClass (Finsupp.single (ofPath (γ.map f.continuous)) 1) := by
  rw [chainClass_ofPath, chainClass_ofPath, loopClass_path_map]

/-- **The exterior carries the first homology of the zero surgery.** -/
theorem surjective_integralH1_toSurgery (T : Tube L) :
    Surjective (integralH1.map T.toSurgery) := by
  have := L.pathConnectedSpace_complement_knot
  have : PathConnectedSpace T.exterior := Surjective.pathConnectedSpace
    (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
    T.exteriorRetraction.continuous
  obtain ⟨_, -, hfill⟩ := isDehnSurgeryVia_zeroSurgerySpace (T := T)
  exact hfill.surjective_map_h1

/-- **Degrees on the exterior.**  A degree on the complement of the disc is, on the exterior of
the knot, a sign times the winding of the core coordinate of the surgery. -/
theorem exists_sign_degree_exterior (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q)) (U : C(T.ZeroSurgerySpace, Circle))
    (hU : ∀ q, U (T.newTorus q) = q.2) {dQ : integralH1 ↥Dᶜ →+ ℤ} (hdQ : Surjective dQ)
    {κ : C(T.exterior, ↥Dᶜ)} (hκ : ∀ x, (κ x : Q) = e x) :
    ∃ ε : ℤ, IsUnit ε ∧ ∀ z, dQ (integralH1.map κ z) =
      ε * Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U (integralH1.map T.toSurgery z)) := by
  let μ : C(Circle, T.exterior) :=
    ⟨fun u => T.framingTorus (1, u), T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop)⟩
  have hμ : ∀ u, (μ u : Sphere₃) = T 0 (0, (u : ℂ)) := fun u => by
    show (T.framingTorus (1, u) : Sphere₃) = _
    rw [← Circle.exp_zero, T.framingTorus_exp]
  have hm : Surjective (integralH1.map (κ.comp μ)) :=
    surjective_map_meridian_compl hQ he heb T hD h1 hμ fun u => hκ (μ u)
  have hwind : U.comp (T.toSurgery.comp μ) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun u => by
    show U (T.toSurgery (μ u)) = u
    have hu : T.toSurgery (μ u) = T.newTorus (SolidTorusExtension.circleToDisc 1, u) :=
      T.toSurgery_eq_newTorus_iff.2 ⟨0, hμ u, by simp [SolidTorusExtension.circleToDisc]⟩
    rw [hu, hU]
  set ε := dQ (integralH1.map κ (integralH1.map μ integralH1.circleGenerator)) with hε
  refine ⟨ε, ?_, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := hdQ 1
    obtain ⟨c, rfl⟩ := hm x
    obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator c
    rw [map_zsmul, map_zsmul, integralH1.map_comp_apply, ← hε, smul_eq_mul] at hx
    exact IsUnit.of_mul_eq_one k (by rw [mul_comm, hx])
  · obtain ⟨c, rfl⟩ := T.surjective_map_meridian_exterior μ hμ z
    obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator c
    rw [← integralH1.map_comp_apply (T.toSurgery), ← integralH1.map_comp_apply U, hwind,
      integralH1.map_id, LinearMap.id_apply, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← hε,
      integralH1.circleHomologyOneEquiv_circleGenerator, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]

/-- **The degree on the trace off the sphere.**  Let a degree map the first homology of the
complement of the disc onto the integers.  Some degree on the complement of the sphere is a sign
times it on the filling, is the winding of the core coordinate on the zero surgery and is one on a
meridian of the core of the handle, and some cocycle reads it on cycles. -/
theorem exists_traceDegree (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)}
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (U : C(T.ZeroSurgerySpace, Circle)) (hU : ∀ q, U (T.newTorus q) = q.2)
    {dQ : integralH1 ↥Dᶜ →+ ℤ} (hdQ : Surjective dQ) :
    ∃ δ : integralH1 ↥(traceSphere T e D)ᶜ →+ ℤ,
      ∃ aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1,
        (∀ c : singularChain ↥(traceSphere T e D)ᶜ 1,
          singularChainBoundary ↥(traceSphere T e D)ᶜ 1 c = 0 →
            Finsupp.linearCombination ℤ aS c = δ (chainClass c)) ∧
        (∀ iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ), (∀ x, (iS x).1 = eP x) →
          (∀ c, δ (integralH1.map iS c) =
            Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U c)) ∧
          ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
            aS (ofPath (γ.map iS.continuous)) = phaseCochain U (ofPath γ)) ∧
        (∃ u : ℤ, IsUnit u ∧ ∀ jQ : C(↥Dᶜ, ↥(traceSphere T e D)ᶜ),
          (∀ x, (jQ x).1 = inlMap _ _ x.1) → ∀ c, δ (integralH1.map jQ c) = u * dQ c) ∧
        ∃ Φ : OpenPartialHomeomorph (Glued (e ∘ T.circleTubeMap) handleTorus)
            (EuclideanSpace ℝ (Fin 4)),
          Φ '' (Φ.source ∩ traceSphere T e D) = Φ.target ∩ coordPlane 4 2 ∧
          ∃ (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ), ζ ≠ 0 ∧
            (∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target) ∧
            ∃ (x₀ : ↥(traceSphere T e D)ᶜ) (c : Path x₀ x₀),
              (∀ s : unitInterval, (c s).1 =
                Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ)))) ∧
              aS (ofPath c) = 1 := by
  obtain ⟨A, B, sq, hOc, hlA, hrB, ρ, w, φ, hρ, hw, hφ, hhom⟩ :=
    exists_traceCover (T := T) hQ he heb hD
  have : PathConnectedSpace ↥(A ∩ B) := isPathConnected_iff_pathConnectedSpace.1 hOc
  have hκD : ∀ x : T.exterior, e x ∉ D := fun x h =>
    notMem_carrier_of_mem_exterior T x.2 ((mem_disc_iff he heb hD _).1 h)
  let κ : C(T.exterior, ↥Dᶜ) :=
    ⟨fun x => ⟨e x, hκD x⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ε, hε, hdeg⟩ :=
    exists_sign_degree_exterior hQ he heb hD h1 U hU hdQ (κ := κ) fun _ => rfl
  have hεε : ε * ε = 1 := Int.isUnit_mul_self hε
  let wind : integralH1 Circle →+ ℤ :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.toAddMonoidHom
  let dA : integralH1 ↥A →+ ℤ :=
    ((AddMonoidHom.mulLeft ε).comp dQ).comp (integralH1.map ρ).toAddMonoidHom
  let dB : integralH1 ↥B →+ ℤ := wind.comp (integralH1.map w).toAddMonoidHom
  have hO : (U.comp (T.toSurgery.comp φ)) = w.comp (ContinuousMap.inclusion sq.subset_right) :=
    ContinuousMap.ext fun o => by
      obtain ⟨q, hq, hq2⟩ := hφ o
      show U (T.toSurgery (φ o)) = _
      rw [hq, hU, hq2]
      rfl
  obtain ⟨δ, hδA, hδB⟩ := exists_hom_union sq dA dB fun z => by
    show ε * dQ (integralH1.map ρ (integralH1.map _ z)) =
      wind (integralH1.map w (integralH1.map _ z))
    rw [← integralH1.map_comp_apply ρ, integralH1.map_eq_of_homotopic (hhom κ fun _ => rfl),
      integralH1.map_comp_apply, hdeg, ← mul_assoc, hεε, one_mul, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ← hO]
    rfl
  obtain ⟨aS, haS, hval⟩ := exists_cocycle_chainClass δ
  have hloop : ∀ {x} (γ : Path x x),
      aS (ofPath γ) = δ (chainClass (Finsupp.single (ofPath γ) 1)) := fun γ => by
    rw [← hval _ (singularChainBoundary_ofPath γ), Finsupp.linearCombination_single, one_smul]
  refine ⟨δ, aS, haS, hval, fun iS hiS => ?_, ⟨ε, hε, fun jQ hjQ c => ?_⟩, ?_⟩
  · let jA : C(T.exterior, ↥A) := ⟨fun x => ⟨inlMap _ _ (e x), hlA _ (hκD x)⟩,
      ((inlMap _ _).continuous.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    have hi : iS.comp T.toSurgery = (ContinuousMap.inclusion sq.left_subset).comp jA :=
      ContinuousMap.ext fun x => Subtype.ext ((hiS _).trans (hext x))
    have hj : ρ.comp jA = κ := ContinuousMap.ext fun x => hρ ⟨e x, hκD x⟩ (hlA _ (hκD x))
    have hmap : ∀ c, δ (integralH1.map iS c) =
        Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U c) := fun c => by
      obtain ⟨c, rfl⟩ := surjective_integralH1_toSurgery T c
      rw [← integralH1.map_comp_apply iS, hi, integralH1.map_comp_apply, hδA]
      show ε * dQ (integralH1.map ρ (integralH1.map jA c)) = _
      rw [← integralH1.map_comp_apply, hj, hdeg, ← mul_assoc, hεε, one_mul]
    refine ⟨hmap, fun γ => ?_⟩
    rw [hloop, ← map_chainClass_ofPath, hmap, circleHomologyOneEquiv_map_chainClass_ofPath]
  · let jA : C(↥Dᶜ, ↥A) := ⟨fun x => ⟨inlMap _ _ x.1, hlA _ x.2⟩,
      ((inlMap _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩
    rw [show jQ = (ContinuousMap.inclusion sq.left_subset).comp jA from
      ContinuousMap.ext fun x => Subtype.ext (hjQ x), integralH1.map_comp_apply, hδA]
    show ε * dQ (integralH1.map ρ (integralH1.map jA c)) = _
    rw [← integralH1.map_comp_apply, show ρ.comp jA = ContinuousMap.id _ from
      ContinuousMap.ext fun x => hρ x (hlA _ x.2), integralH1.map_id, LinearMap.id_apply]
  · obtain ⟨Φ, hΦ, hchart⟩ := exists_coreChart (T := T) hQ he heb hD
    refine ⟨Φ, hΦ, 0, 1 / 2, by norm_num, fun z hz => (hchart z ?_).1, ?_⟩
    · exact hz.trans_lt (by norm_num)
    let z : Circle → ℂ := fun v => (1 / 2 : ℂ) * (v : ℂ)
    have hz : ∀ v, ‖z v‖ < 1 := fun v => by norm_num [z, Circle.norm_coe]
    have hmem : ∀ v, ((z v, 0) : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) 1 := fun v => by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (hz v).le
    have hB : ∀ v, inrMap (e ∘ T.circleTubeMap) handleTorus ⟨(z v, 0), hmem v⟩ ∈ B := fun v =>
      hrB _ (mul_ne_zero (by norm_num) (Circle.coe_ne_zero v)) (by simp)
    let g : C(Circle, ↥B) := ⟨fun v => ⟨_, hB v⟩, ((inrMap _ _).continuous.comp
      ((by fun_prop : Continuous fun v : Circle => ((z v, 0) : ℂ × ℂ)).subtype_mk hmem)).subtype_mk
        _⟩
    let γ : Path (g 1) (g 1) :=
      { toFun := fun s => g (Circle.exp (2 * π * s))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [Circle.exp_two_pi] }
    refine ⟨_, γ.map (ContinuousMap.inclusion sq.right_subset).continuous, fun s => ?_, ?_⟩
    · exact ((hchart _ (hz _)).2 _).symm
    · rw [hloop, ← map_chainClass_ofPath, hδB]
      refine (circleHomologyOneEquiv_map_chainClass_ofPath w γ).trans ?_
      refine (phaseCochain_ofPath_eq_iff w γ rfl ⟨fun s => 2 * π * s, by fun_prop⟩ (fun s => ?_)
        1).2 (by simp)
      show _ = w ⟨_, hB (Circle.exp (2 * π * s))⟩
      rw [hw]
      show _ = Complex.circleArg ((1 / 2 : ℂ) * _)
      rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num,
        Complex.circleArg_ofReal_mul_coe (by norm_num)]
      rfl

end FarTopology.CG
