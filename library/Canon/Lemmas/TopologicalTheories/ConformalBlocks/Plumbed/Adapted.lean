/-
Curves adapted to glueing maps exist.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.AdaptedPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.ComponentPoints

/-!
# Adapted curves exist

A glueing map is the map of rays of a linear map which reverses the orientation, so the conjugate
of a coordinate at `p` carried by it is the differential at `q` of a positive coordinate.  A
complex structure with these two differentials makes every pointed curve on it adapted, as the
tangent rays fix the directions of the coordinates.  Fresh points give one in each component.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_isAdapted`: an adapted curve.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isAdapted_two`: the same for two disjoint
  pairs of points.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S S₁ S₂ : MarkedSurface} {m : ℕ} {p q a b : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}

/-- Positive smooth coordinates at the two points of a glueing map, which it conjugates and the
first of which sends the tangent ray to `1`. -/
theorem exists_conjugate_coordinates (hg : S.IsGlueingMap p q g) :
    ∃ (e : Bool → OpenPartialHomeomorph S.surface.carrier ℂ)
      (A : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (q : S.surface.carrier)),
      ((p : S.surface.carrier) ∈ (e false).source ∧ (q : S.surface.carrier) ∈ (e true).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e i) (e i).source ∧
        ∀ y ∈ (e i).source, S.surface.orientation.PreservesAt planeOrientation (e i) y) ∧
      (∀ r, g r = Module.Ray.map A r) ∧ g (S.ray p) = S.ray q ∧
      coordinateDifferential (e false) (p : S.surface.carrier) (S.ray p).someVector = 1 ∧
      ∀ w, coordinateDifferential (e true) (q : S.surface.carrier) (A w) =
        conj (coordinateDifferential (e false) (p : S.surface.carrier) w) := by
  obtain ⟨C⟩ := exists_complexStructure S.surface
  obtain ⟨-, A, hgA, hor, hray⟩ := hg
  obtain ⟨ep, hep, hpe, -, hp1⟩ :=
    C.exists_coordinate (p : S.surface.carrier) (S.ray p).someVector_ne_zero
  obtain ⟨eq₀, heq, hqe, -, -⟩ :=
    C.exists_coordinate (q : S.surface.carrier) (S.ray q).someVector_ne_zero
  have hpos : ∀ {e : OpenPartialHomeomorph C.Curve ℂ},
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve →
      ContMDiffOn (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ∀ y : S.surface.carrier, y ∈ e.source →
        S.surface.orientation.PreservesAt planeOrientation (e : S.surface.carrier → ℂ) y :=
    fun {e} he => ⟨PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C he, fun y hy =>
      C.preservesAt_of_mem_maximalAtlas he hy
        (((PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C he).contMDiffAt
          (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))⟩
  let ep' : OpenPartialHomeomorph S.surface.carrier ℂ := ep
  let eq' : OpenPartialHomeomorph S.surface.carrier ℂ := eq₀
  obtain ⟨Ap₀, hAp, hAp'⟩ := (hpos hep).2 _ hpe
  obtain ⟨Aq₀, hAq, hAq'⟩ := (hpos heq).2 _ hqe
  let Ap : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ] ℂ := Ap₀
  let Aq : TangentSpace (𝓡 2) (q : S.surface.carrier) ≃ₗ[ℝ] ℂ := Aq₀
  -- the change of coordinate reverses the orientation of the plane
  let N : ℂ ≃ₗ[ℝ] ℂ := (Aq.symm.trans A.symm).trans Ap
  have hw : Orientation.map _ Aq (S.surface.orientation.toFun q) =
      Orientation.map _ Ap (S.surface.orientation.toFun p) :=
    (Orientation.reindex ℝ ℂ (finCongr Ap.finrank_eq)).injective (hAq'.trans hAp'.symm)
  have hcomp : ∀ {V W U : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      [AddCommGroup U] [Module ℝ U] (F : V ≃ₗ[ℝ] W) (G : W ≃ₗ[ℝ] U) {k : ℕ}
      (o : _root_.Orientation ℝ V (Fin k)),
      Orientation.map _ (F.trans G) o = Orientation.map _ G (Orientation.map _ F o) := by
    intro V W U _ _ _ _ _ _ F G k o
    induction o using Module.Ray.ind with | h v hv => rfl
  have hN : Orientation.map _ N (Orientation.map _ Aq (S.surface.orientation.toFun q)) =
      -Orientation.map _ Aq (S.surface.orientation.toFun q) := by
    have e1 : Orientation.map _ Aq.symm (Orientation.map _ Aq (S.surface.orientation.toFun q)) =
        S.surface.orientation.toFun q := by
      rw [← Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    have e2 : Orientation.map _ A.symm (S.surface.orientation.toFun q) =
        -S.surface.orientation.toFun p := by
      have h : Orientation.map _ A (-S.surface.orientation.toFun p) =
          S.surface.orientation.toFun q := by
        rw [Orientation.map_neg, hor]
        exact neg_neg (S.surface.orientation.toFun (q : S.surface.carrier))
      rw [← h, ← Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    rw [show N = (Aq.symm.trans A.symm).trans Ap from rfl, hcomp (Aq.symm.trans A.symm) Ap,
      hcomp Aq.symm A.symm, e1, e2, Orientation.map_neg, hw]
  have hdet : LinearMap.det (N : ℂ →ₗ[ℝ] ℂ) < 0 :=
    (Orientation.map_eq_neg_iff_det_neg _ N (by simp [Complex.finrank_real_complex])).1 hN
  let M : ℂ ≃L[ℝ] ℂ := N.toContinuousLinearEquiv.trans Complex.conjCLE
  have hM : 0 < (M : ℂ →L[ℝ] ℂ).det := by
    rw [show (M : ℂ →L[ℝ] ℂ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (N.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) from rfl, det_conjCLE_comp]
    exact neg_pos.2 hdet
  let f : OpenPartialHomeomorph S.surface.carrier ℂ := eq'.transHomeomorph M.toHomeomorph
  have hfs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f f.source :=
    M.contDiff.contMDiff.comp_contMDiffOn (hpos heq).1
  refine ⟨fun i => cond i f ep', A, ⟨hpe, hqe⟩, Bool.forall_bool.2 ⟨hpos hep, hfs, fun y hy => ?_⟩,
    hgA, hray, hp1, fun w => ?_⟩
  · exact (preservesAt_plane_of_det_pos M.hasFDerivAt hM).comp ((hpos heq).2 y hy)
      M.differentiableAt.mdifferentiableAt
      (((hpos heq).1.contMDiffAt (eq'.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  · have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) eq' (q : S.surface.carrier) :=
      ((hpos heq).1.contMDiffAt (eq'.open_source.mem_nhds hqe)).mdifferentiableAt (by simp)
    show coordinateDifferential (f : S.surface.carrier → ℂ) _ (A w) = _
    have hcomp : coordinateDifferential (f : S.surface.carrier → ℂ) (q : S.surface.carrier) (A w)
        = M (coordinateDifferential (eq' : S.surface.carrier → ℂ) (q : S.surface.carrier) (A w)) :=
      DFunLike.congr_fun ((M.hasFDerivAt.hasMFDerivAt).comp (f := eq') (q : S.surface.carrier)
        hd.hasMFDerivAt).mfderiv (A w)
    rw [hcomp, show coordinateDifferential (eq' : S.surface.carrier → ℂ) (q : S.surface.carrier)
      (A w) = Aq (A w) from (hAq _).symm]
    show conj (Ap (A.symm (Aq.symm (Aq (A w))))) = _
    rw [Aq.symm_apply_apply, A.symm_apply_apply]
    exact congrArg conj (hAp w)

namespace PointedCurve

/-- **Any pointed curve on a structure with conjugate differentials at the two points is
adapted.** -/
theorem isAdapted_of_conjugate (c : PointedCurve S m)
    {A : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (q : S.surface.carrier)}
    (hgA : ∀ r, g r = Module.Ray.map A r) (hray : g (S.ray p) = S.ray q)
    {ep eq : S.surface.carrier → ℂ}
    (hp1 : coordinateDifferential ep (p : S.surface.carrier) (S.ray p).someVector = 1)
    (hconj : ∀ w, coordinateDifferential eq (q : S.surface.carrier) (A w) =
      conj (coordinateDifferential ep (p : S.surface.carrier) w))
    (hp : ∀ f : S.surface.carrier → ℂ,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) f (p : S.surface.carrier) →
      ∃ k : ℂ, ∀ v, coordinateDifferential f (p : S.surface.carrier) v =
        k * coordinateDifferential ep (p : S.surface.carrier) v)
    (hq : ∀ f : S.surface.carrier → ℂ,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) f (q : S.surface.carrier) →
      ∃ k : ℂ, ∀ v, coordinateDifferential f (q : S.surface.carrier) v =
        k * coordinateDifferential eq (q : S.surface.carrier) v) :
    c.IsAdapted g := by
  have hhol : ∀ x : S.points, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
      (c.coord (Sum.inl x)) (x : S.surface.carrier) := fun x => by
    have h := c.insertion.2 (Sum.inl x)
    have hx : (x : S.surface.carrier) ∈ c.coordDomain (Sum.inl x) := by
      rw [← c.point_inl x]
      exact h.2.1
    exact ((contMDiffOn_of_mem_maximalAtlas h.1).contMDiffAt
      ((c.insertion.coord (Sum.inl x)).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨k, hk⟩ := hp _ (hhol p)
  obtain ⟨k', hk'⟩ := hq _ (hhol q)
  obtain ⟨ρ, hρ, hρv⟩ := c.exists_pos_coordinateDifferential_someVector p
  obtain ⟨σ, hσ, hσv⟩ := c.exists_pos_coordinateDifferential_someVector q
  rw [hk, hp1, mul_one] at hρv
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, 0 < s ∧ A (S.ray p).someVector = s • (S.ray q).someVector := by
    have hr := hray
    rw [← (S.ray p).someVector_ray, hgA, Module.Ray.map_apply, ← (S.ray q).someVector_ray] at hr
    obtain ⟨s, hs, h⟩ := ((ray_eq_iff _ _).1 hr).exists_pos_right
      (A.map_ne_zero_iff.2 (S.ray p).someVector_ne_zero) (S.ray q).someVector_ne_zero
    exact ⟨s, hs, h⟩
  have hk'v : k' = (σ * s : ℝ) := by
    have h := hconj (S.ray p).someVector
    rw [hp1, map_one, hsv, map_smul, Complex.real_smul] at h
    rw [hk'] at hσv
    rw [Complex.ofReal_mul, ← hσv, mul_assoc, mul_comm _ (s : ℂ), h, mul_one]
  intro v hv v' hv' he
  rw [hgA, Module.Ray.map_apply] at he
  obtain ⟨t, ht, hte⟩ := ((ray_eq_iff _ _).1 he).exists_pos_left (A.map_ne_zero_iff.2 hv) hv'
  have hne : coordinateDifferential ep (p : S.surface.carrier) v ≠ 0 := fun h0 => hv
    ((bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord
      (show (p : S.surface.carrier) ∈ c.coordDomain (Sum.inl p) by
        rw [← c.point_inl p]
        exact (c.insertion.2 (Sum.inl p)).2.1))).1
      ((hk v).trans ((congrArg (k * ·) h0).trans ((mul_zero k).trans (map_zero _).symm))))
  refine ⟨ρ * σ * s * t * Complex.normSq (coordinateDifferential ep (p : S.surface.carrier) v),
    mul_pos (by positivity) (Complex.normSq_pos.2 hne), ?_⟩
  rw [hk, hk', ← hte, map_smul, hconj, Complex.real_smul, hρv, hk'v]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- **Fresh points in each component**: every pointed curve has an extension with the same
structure and a further point in each component. -/
theorem exists_further_points (C : ComplexStructure S.surface) :
    ∃ (m : ℕ) (c : PointedCurve S m), c.complexStructure = C ∧
      ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x := by
  obtain ⟨n, c, hc⟩ := exists_pointedCurve_of_complexStructure C
  obtain ⟨m, x, hx, hcov⟩ := exists_embedding_meeting_components S.surface (finite_range c.point)
  obtain ⟨c', hc', -, hpt⟩ := c.exists_extension x hx
  exact ⟨_, c', hc'.trans hc, fun y => (hcov y).elim fun k hk =>
    ⟨Fin.natAdd n k, (hpt k).symm ▸ hk⟩⟩

/-- **A curve adapted to two glueings at disjoint pairs of points exists**, with a further point
in each component. -/
theorem exists_isAdapted_two (hg : S.IsGlueingMap p q g) (hd : S.IsGlueingMap a b d)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q) :
    ∃ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g ∧ c.IsAdapted d ∧
      ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x := by
  obtain ⟨e, A, he, hes, hgA, hray, h1, hconj⟩ := exists_conjugate_coordinates hg
  obtain ⟨f, B, hf, hfs, hdB, hray', h1', hconj'⟩ := exists_conjugate_coordinates hd
  let x : Bool × Bool → S.points := fun i => cond i.1 (cond i.2 b a) (cond i.2 q p)
  have hx : Function.Injective x := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all [x, hg.1, hg.1.symm, hd.1, hd.1.symm, Ne.symm hap, Ne.symm haq, Ne.symm hbp,
        Ne.symm hbq]
  obtain ⟨C, hC⟩ := exists_complexStructure_of_coordinates S.surface
    (fun i => (x i : S.surface.carrier)) (Subtype.val_injective.comp hx)
    (fun i => cond i.1 (f i.2) (e i.2)) (by rintro ⟨i, j⟩; cases i <;> cases j <;>
      [exact he.1; exact he.2; exact hf.1; exact hf.2])
    (by rintro ⟨i, j⟩; cases i <;> [exact (hes j).1; exact (hfs j).1])
    (by rintro ⟨i, j⟩; cases i <;> [exact (hes j).2; exact (hfs j).2])
  obtain ⟨m, c, rfl, hpts⟩ := exists_further_points C
  exact ⟨m, c, c.isAdapted_of_conjugate hgA hray h1 hconj (hC (false, false)) (hC (false, true)),
    c.isAdapted_of_conjugate hdB hray' h1' hconj' (hC (true, false)) (hC (true, true)), hpts⟩

/-- **A curve adapted to a glueing exists**, with a further point in each component. -/
theorem exists_isAdapted (G : S.Glueing p q g S₁) :
    ∃ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g ∧
      ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x := by
  obtain ⟨e, A, he, hes, hgA, hray, h1, hconj⟩ := exists_conjugate_coordinates G.isGlueingMap
  have hx : Function.Injective fun i : Bool => ((cond i q p : S.points) : S.surface.carrier) :=
    Subtype.val_injective.comp fun i j h => by
      cases i <;> cases j <;> simp_all [G.isGlueingMap.1, G.isGlueingMap.1.symm]
  obtain ⟨C, hC⟩ := exists_complexStructure_of_coordinates S.surface _ hx e
    (Bool.forall_bool.2 he) (fun i => (hes i).1) fun i => (hes i).2
  obtain ⟨m, c, rfl, hpts⟩ := exists_further_points C
  exact ⟨m, c, c.isAdapted_of_conjugate hgA hray h1 hconj (hC false) (hC true), hpts⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
