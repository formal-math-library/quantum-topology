import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MeridianDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialSurface
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Isometry

/-!
# The meridian disc of the solid torus

In any space homeomorphic to the solid torus the meridian disc is an essential surface. In the solid
torus itself, a 3-manifold, it is two-sided and incompressible.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- The closed unit ball of the plane as the closed unit disc of `ℂ`. -/
def closedBallHomeomorphClosedDisc :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ClosedDisc :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun v => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

theorem norm_closedBallHomeomorphClosedDisc (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖(closedBallHomeomorphClosedDisc v : ℂ)‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v.1

theorem norm_closedBallHomeomorphClosedDisc_symm (w : ClosedDisc) :
    ‖(closedBallHomeomorphClosedDisc.symm w : EuclideanSpace ℝ (Fin 2))‖ = ‖(w : ℂ)‖ := by
  rw [← norm_closedBallHomeomorphClosedDisc, Homeomorph.apply_symm_apply]

/-- The level of the solid torus over a point of the circle is a disc. -/
def meridianLevelHomeomorph (z : Circle) :
    {p : SolidTorus | p.1 = z} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun p := closedBallHomeomorphClosedDisc.symm p.1.2
  invFun v := ⟨(z, closedBallHomeomorphClosedDisc v), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm (by simp))
  right_inv v := by simp
  continuous_toFun := closedBallHomeomorphClosedDisc.symm.continuous.comp
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    (continuous_const.prodMk closedBallHomeomorphClosedDisc.continuous).subtype_mk _

/-- The solid torus is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_solidTorus :
    IsTopologicalManifoldWithBoundary 3 SolidTorus := by
  have h := isTopologicalManifoldWithBoundary_closedDisc.prod_real
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Submonoid.unitSphere ℂ))
  refine ⟨inferInstance, inferInstance, fun ⟨z, w⟩ => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp t
  obtain ⟨c, hc⟩ := h.exists_chart (w, t)
  refine ⟨((e.prod (OpenPartialHomeomorph.refl ClosedDisc)).symm.trans
    (Homeomorph.prodComm ℝ ClosedDisc).toOpenPartialHomeomorph).trans c, ?_⟩
  have hm : Circle.exp t ∈ e.target := heq ▸ e.map_source he
  have hi : e.symm (Circle.exp t) = t := by rw [heq]; exact e.left_inv he
  simp [hm, hi, hc]

/-- Half a turn to either side is an open arc of the circle. -/
theorem isOpenEmbedding_circleExp_pi_mul :
    IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Circle.exp (Real.pi * t) := by
  refine ((isLocalHomeomorph_circleExp.comp
    (Homeomorph.mulLeft₀ Real.pi Real.pi_ne_zero).isLocalHomeomorph).comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    fun s t h => Subtype.ext ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 := s.2; have h2 := t.2
  have hlt : |(m : ℝ)| < 1 := by
    have hm' : Real.pi * (s : ℝ) = Real.pi * t + m * (2 * Real.pi) := hm
    rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  exact mul_left_cancel₀ Real.pi_ne_zero (by simpa using hm)

/-- The meridian disc of the solid torus is two-sided. -/
theorem isTwoSided_meridianLevel (z : Circle) : IsTwoSided {p : SolidTorus | p.1 = z} := by
  refine ⟨fun q => (Circle.exp (Real.pi * q.2.1) * z, q.1.1.2), ?_,
    fun x => Prod.ext (by simp [x.2.symm]) rfl⟩
  have h1 : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => Circle.exp (Real.pi * t) * z :=
    (Homeomorph.mulRight z).isOpenEmbedding.comp isOpenEmbedding_circleExp_pi_mul
  convert ((Homeomorph.prodComm _ _).isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap h1)).comp
      (((meridianLevelHomeomorph z).trans closedBallHomeomorphClosedDisc).prodCongr
        (Homeomorph.refl _)).isOpenEmbedding using 1
  ext q <;> simp [meridianLevelHomeomorph]

variable {M : Type*} [TopologicalSpace M]

/-- The meridian disc of a space homeomorphic to the solid torus is an essential surface. -/
theorem isEssentialSurface_image_meridianLevel (e : SolidTorus ≃ₜ M) (z : Circle) :
    IsEssentialSurface (e '' {p | p.1 = z}) := by
  set S : Set M := e '' {p | p.1 = z} with hS
  let D := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let h : S ≃ₜ D := ((e.image {p : SolidTorus | p.1 = z}).symm).trans (meridianLevelHomeomorph z)
  have hsymm : ∀ v : D, ((h.symm v : S) : M) = e (z, closedBallHomeomorphClosedDisc v) := fun _ =>
    rfl
  have hD : ContractibleSpace D :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace S := h.contractibleSpace
  have hbd3 : ∀ q, e q ∈ manifoldBoundary 3 M ↔ ‖(q.2 : ℂ)‖ = 1 := fun q =>
    (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph
      (mem_univ q)).symm.trans
      (mem_manifoldBoundary_solidTorus_iff q)
  have hbd2 : ∀ x : S, x ∈ manifoldBoundary 2 S ↔ ‖(h x : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun x => (OpenPartialHomeomorph.mem_manifoldBoundary_iff h.toOpenPartialHomeomorph
      (mem_univ x)).trans mem_manifoldBoundary_closedBall_iff
  have hinter : S ∩ manifoldBoundary 3 M = e '' {p | p.1 = z ∧ ‖(p.2 : ℂ)‖ = 1} := by
    ext y
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      exact ⟨q, ⟨hq, (hbd3 q).1 hy⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, (hbd3 q).2 hn⟩
  have hconn : ∀ x ∈ S, connectedComponentIn S x = S := by
    intro x hx
    exact (connectedComponentIn_subset S x).antisymm
      ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn hx
        subset_rfl)
  have hne : ¬ ∀ v : D, v ∈ manifoldInterior 2 D := fun hv => by
    refine (mem_manifoldBoundary_closedBall_iff
      (x := (⟨EuclideanSpace.single 0 1, mem_closedBall_zero_iff.2 (by simp)⟩ : D))).2 ?_ (hv _)
    simp
  have not_closed : ∀ (N : Type) [TopologicalSpace N], manifoldInterior 2 N = univ →
      IsEmpty (S ≃ₜ N) := fun N _ hN => ⟨fun g => hne fun v => by
    have hg : g (h.symm v) ∈ manifoldInterior 2 N := hN ▸ mem_univ _
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (h.symm.trans g).toOpenPartialHomeomorph (mem_univ v)).2 hg⟩
  have hproper : IsProperlyEmbeddedSurface S := by
    refine
      { isClosed := e.isClosedMap _ (isClosed_eq continuous_fst continuous_const)
        isSurface := isTopologicalManifoldWithBoundary_closedBall.of_homeomorph h.symm
        boundary_eq := ?_
        isLocallyBicollared :=
          (isTwoSided_meridianLevel z).isLocallyBicollared.image e.isOpenEmbedding }
    rw [hinter]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, rfl⟩ := h.symm.surjective x
      rw [hbd2, Homeomorph.apply_symm_apply] at hx
      exact ⟨_, ⟨rfl, (norm_closedBallHomeomorphClosedDisc v).trans hx⟩, (hsymm v).symm⟩
    · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
      subst ha
      refine ⟨h.symm (closedBallHomeomorphClosedDisc.symm w), (hbd2 _).2 ?_, ?_⟩
      · rw [Homeomorph.apply_symm_apply, norm_closedBallHomeomorphClosedDisc_symm]
        exact hw
      · rw [hsymm, Homeomorph.apply_symm_apply]
  refine
    { properlyEmbedded := hproper
      nonempty := ⟨e (z, ⟨0, by simp⟩), _, rfl, rfl⟩
      isPi1Injective := IsPi1Injective.of_simplyConnected
      isBoundaryIncompressible := ?_
      not_projectivePlane := fun x hx => by
        rw [hconn x hx]
        exact not_closed _ RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ
      sphere_not_boundsBall := fun x hx hh => by
        rw [hconn x hx] at hh
        exact absurd hh (not_nonempty_iff.2
          (not_closed _ (isClosedTopologicalManifold_sphere (n := 2)).interior_eq_univ))
      disc_not_boundsBall := ?_
      not_boundaryParallel := fun x hx _ hh => by
        rw [hconn x hx] at hh
        exact (hh.false h).elim }
  · refine ⟨hproper, ?_⟩
    intro a b ha hb α _ _
    let c : C(Circle, S) := ⟨fun w => h.symm (closedBallHomeomorphClosedDisc.symm
      ⟨w, sphere_subset_closedBall w.2⟩), by fun_prop⟩
    have hc : ∀ x : S, x ∈ manifoldBoundary 2 S → ∃ w, c w = x := fun x hx => by
      have hn := (norm_closedBallHomeomorphClosedDisc (h x)).trans ((hbd2 x).1 hx)
      refine ⟨⟨closedBallHomeomorphClosedDisc (h x), mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
      simp [c]
    obtain ⟨wa, rfl⟩ := hc a ha
    obtain ⟨wb, rfl⟩ := hc b hb
    have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace (by fun_prop)
    let γ := PathConnectedSpace.somePath wa wb
    refine ⟨γ.map c.continuous, fun t => ?_, SimplyConnectedSpace.paths_homotopic _ _⟩
    show c (γ t) ∈ manifoldBoundary 2 S
    rw [hbd2]
    show ‖(h (h.symm _) : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [Homeomorph.apply_symm_apply, norm_closedBallHomeomorphClosedDisc_symm]
    exact Circle.norm_coe _
  · intro x hx _ g hg hgr hgc _
    rw [hconn x hx, hinter] at hgc
    let r : D → Circle := fun v =>
      ⟨((e.symm (g v)).2 : ℂ), mem_sphere_zero_iff_norm.2 ((hbd3 _).1 (by
        rw [e.apply_symm_apply]; exact hgr ⟨v, rfl⟩))⟩
    have hr : Continuous r :=
      (continuous_subtype_val.comp
        (continuous_snd.comp (e.symm.continuous.comp hg.continuous))).subtype_mk _
    let i : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, D) :=
      ⟨fun u => ⟨u, sphere_subset_closedBall u.2⟩, continuous_subtype_val.subtype_mk _⟩
    let φ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) := (⟨r, hr⟩ : C(D, Circle)).comp i
    have hlev : ∀ u, (e.symm (g (i u))).1 = z := fun u => by
      have hu : g (i u) ∈ g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
        ⟨i u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩
      rw [hgc] at hu
      obtain ⟨q, ⟨hq, -⟩, hqe⟩ := hu
      rw [← hqe, e.symm_apply_apply]
      exact hq
    have hbij : Function.Bijective φ := by
      constructor
      · intro u v huv
        have h2 : e.symm (g (i u)) = e.symm (g (i v)) :=
          Prod.ext ((hlev u).trans (hlev v).symm) (Subtype.ext
            (congrArg (fun w : Circle => (w : ℂ)) huv :))
        have h3 := congrArg (Subtype.val) (hg.injective (e.symm.injective h2))
        exact Subtype.ext h3
      · intro w
        have hw : e (z, ⟨w, sphere_subset_closedBall w.2⟩) ∈
            g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
          hgc.symm ▸ ⟨_, ⟨rfl, Circle.norm_coe w⟩, rfl⟩
        obtain ⟨v, hv, hvw⟩ := hw
        refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext ?_⟩
        show ((e.symm (g v)).2 : ℂ) = w
        rw [hvw, e.symm_apply_apply]
    let ψ := (φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij))
    obtain ⟨c, hc⟩ := ((id_nullhomotopic D).comp_right (⟨r, hr⟩ : C(D, Circle))).comp_left i
    refine not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin 2)) ⟨ψ.symm c, ?_⟩
    have h1 := (ContinuousMap.Homotopic.refl
      (ψ.symm : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).comp hc
    rw [show ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      (ψ.symm : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp φ from
        ContinuousMap.ext fun u => (ψ.symm_apply_apply u).symm]
    exact h1

/-- The meridian disc of a space homeomorphic to the solid torus is flat in half-space charts. -/
theorem exists_flat_chart_meridianLevel (e : SolidTorus ≃ₜ M) (z : Circle) :
    ∀ p ∈ e '' {p | p.1 = z}, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      p ∈ c.source ∧ ∀ x ∈ c.source, x ∈ e '' {p | p.1 = z} ↔ (c x).1 2 = 0 := by
  rintro _ ⟨⟨u, w⟩, hu, rfl⟩
  obtain ⟨a₀, ha₀, heq⟩ := isLocalHomeomorph_circleExp 0
  let a := a₀.restrOpen (ball 0 Real.pi) isOpen_ball
  obtain ⟨c, hc⟩ := isTopologicalManifoldWithBoundary_closedDisc.exists_chart w
  let b := (Homeomorph.mulRight z⁻¹).toOpenPartialHomeomorph.trans a.symm
  let d := e.symm.toOpenPartialHomeomorph.trans
    ((Homeomorph.prodComm Circle ClosedDisc).toOpenPartialHomeomorph.trans
      (((OpenPartialHomeomorph.refl ClosedDisc).prod b).trans (prodLineChart c)))
  have ha : (0 : ℝ) ∈ a.source := ⟨ha₀, mem_ball_self Real.pi_pos⟩
  have hexp : ∀ t, a t = Circle.exp t := fun t => (congr_fun heq t).symm
  have h1 : (1 : Circle) ∈ a.target := by
    have := a.map_source ha
    rwa [hexp, Circle.exp_zero] at this
  obtain rfl : u = z := hu
  refine ⟨d, by simp [d, b, hc, h1], fun x hx => ?_⟩
  obtain ⟨⟨v, w'⟩, rfl⟩ := e.surjective x
  have hv : v * u⁻¹ ∈ a.target := by
    simp [d, b] at hx
    exact hx.1
  have h2 : (d (e (v, w'))).1 2 = a.symm (v * u⁻¹) := by
    show Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (c (e.symm (e (v, w'))).2).1)
      (b (e.symm (e (v, w'))).1) (Fin.last 2) = _
    rw [Fin.snoc_last, e.symm_apply_apply]
    rfl
  rw [e.injective.mem_set_image, h2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl : v = u := h
    rw [mul_inv_cancel, ← Circle.exp_zero, ← hexp, a.left_inv ha]
  · have := a.right_inv hv
    rw [h, hexp, Circle.exp_zero] at this
    exact mul_inv_eq_one.1 this.symm

/-- The meridian disc of the solid torus is incompressible. -/
theorem isIncompressible_meridianLevel (z : Circle) :
    IsIncompressible {p : SolidTorus | p.1 = z} := by
  have h := isEssentialSurface_image_meridianLevel (Homeomorph.refl SolidTorus) z
  rw [show ⇑(Homeomorph.refl SolidTorus) = id from rfl, image_id] at h
  have hconn : ∀ x ∈ {p : SolidTorus | p.1 = z},
      connectedComponentIn {p : SolidTorus | p.1 = z} x = {p | p.1 = z} := by
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact fun x hx => (isPreconnected_iff_preconnectedSpace.2 ((meridianLevelHomeomorph z).symm
      |>.surjective.denseRange.preconnectedSpace (meridianLevelHomeomorph z).symm.continuous)
      ).connectedComponentIn hx
  refine ⟨h.properlyEmbedded, h.isPi1Injective, fun x hx => ?_,
    h.not_projectivePlane, fun x hx _ => ?_⟩
  · rw [hconn x hx]
    refine ⟨fun g => ?_⟩
    have h2 := image_manifoldBoundary (n := 2) ((meridianLevelHomeomorph z).symm.trans g)
    rw [manifoldBoundary_eq_empty_iff.2
      (isClosedTopologicalManifold_sphere (n := 2)).interior_eq_univ, image_eq_empty] at h2
    exact h2.subset ((mem_manifoldBoundary_closedBall_iff
      (x := (⟨EuclideanSpace.single 0 1, by simp⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))).2 (by simp))
  · rw [hconn x hx]
    exact not_isBoundaryParallel_of_disc_retraction (meridianLevelHomeomorph z)
      ⟨fun p => closedBallHomeomorphClosedDisc.symm p.2,
        closedBallHomeomorphClosedDisc.symm.continuous.comp continuous_snd⟩ (fun _ => rfl)
      fun p hp => (norm_closedBallHomeomorphClosedDisc_symm p.2).trans
        ((mem_manifoldBoundary_solidTorus_iff p).1 hp)

end Canon
