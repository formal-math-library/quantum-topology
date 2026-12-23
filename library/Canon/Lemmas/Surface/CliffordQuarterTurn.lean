/-
Regluing the 3-sphere along the Clifford torus by the quarter turn.
-/
import Canon.Lemmas.Surface.MappingClassRegluingRepresentative
import Canon.Lemmas.WRT.CliffordSplitting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The quarter turn changes the sphere

Regluing the two solid tori of the 3-sphere by the class of `(z, w) ↦ (w⁻¹, z)` makes the angles
around their cores agree on the torus.  The resulting map to the circle has degree one on a loop
of the torus, so the manifold obtained is not simply connected; in particular it is not the
sphere.

## Main results

* `Surface.IsMappingClassRegluing.not_simplyConnectedSpace_of_quarterTurn`: the manifold of the
  quarter turn is not simply connected.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IsMappingClassRegluing

open WRT.Clifford

private abbrev S3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The argument of a complex number that is not zero, as a point of the circle. -/
private def angle (a : {a : ℂ // a ≠ 0}) : Circle :=
  ⟨a.1 / ‖a.1‖, mem_sphere_zero_iff_norm.2 (by simp [a.2])⟩

private theorem continuous_angle : Continuous angle :=
  ((continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun a => by simp [a.2])).subtype_mk _

private theorem angle_mul {r : ℝ} (hr : 0 < r) (u : Circle) (h : (r : ℂ) * u ≠ 0) :
    angle ⟨(r : ℂ) * u, h⟩ = u := by
  ext
  simp [angle, Circle.norm_coe, abs_of_pos hr, hr.ne']

/-- The inclusion of the Clifford torus is an embedding onto the splitting surface. -/
private theorem clifford_torus :
    IsEmbedding (fun x : Circle × Circle => bicollar (x, 0)) ∧
      range (fun x : Circle × Circle => bicollar (x, 0)) =
        (upper : Set S3)ᶜ ∩ (↑lower)ᶜ := by
  refine ⟨((contMDiff_bicollar.continuous.comp (by fun_prop)).isClosedEmbedding
    fun a b h => (Prod.ext_iff.1 (injective_bicollar h)).1).isEmbedding, ?_⟩
  rw [← compl_union, union_comm, ← image_bicollar_zero]
  ext y
  simp

/-- **The quarter turn changes the sphere**: a manifold of its class is not simply connected. -/
theorem not_simplyConnectedSpace_of_quarterTurn
    {o₂ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {o₃ : Manifold.Orientation (𝓡 3) S3}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    {f : diffeoGroup o₂ (∅ : Set (Circle × Circle))}
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z))
    (h : IsMappingClassRegluing o₂ o₃ (upper : Set S3)ᶜ (↑lower)ᶜ
      (fun x => bicollar (x, 0)) (QuotientGroup.mk f) oN) : ¬ SimplyConnectedSpace N := by
  intro hN
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨he, hr⟩ := clifford_torus
  let e' := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  let ψ := e'.symm.trans ((f : Circle × Circle ≃ₜ Circle × Circle).trans e')
  have hval : ∀ x, (e' x : S3) = bicollar (x, 0) := fun x => rfl
  obtain ⟨g⟩ := h.isRegluing_extension (fun x hx => by simp [hr] at hx) rfl (ψ' := ψ)
    (fun y x hy => by
      obtain rfl : y = e' x := Subtype.ext hy
      simp [ψ, hval])
    fun y hy => absurd (hr.symm.subset y.2) hy
  have hc₁ : ∀ x : ↥((upper : Set S3)ᶜ), coord₁ (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x => by
    refine (normSq₁_pos_iff _).1 ?_
    have h1 := normSq_add x.1
    have h2 := mt (mem_upper_iff x.1).2 x.2
    linarith [not_lt.1 h2]
  have hc₂ : ∀ x : ↥((lower : Set S3)ᶜ), coord₂ (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x => by
    refine (normSq₂_pos_iff _).1 ?_
    have h2 := mt (mem_lower_iff x.1).2 x.2
    linarith [not_lt.1 h2]
  let u : ↥((upper : Set S3)ᶜ) ⊕ ↥((lower : Set S3)ᶜ) → Circle :=
    Sum.elim (fun x => angle ⟨_, hc₁ x⟩) fun x => angle ⟨_, hc₂ x⟩
  have hu : Continuous u :=
    (continuous_angle.comp ((contDiff_coord₁.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).sumElim
    (continuous_angle.comp ((contDiff_coord₂.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hw : ∀ x : Circle × Circle,
      u (Sum.inl ⟨e' x, (e' x).2.1⟩) = x.1 ∧ u (Sum.inr ⟨e' x, (e' x).2.2⟩) = x.2 := fun x => by
    have h1 := weight_pos 0
    have h2 := weight_lt_one 0
    constructor
    · simp only [u, Sum.elim_inl, hval, coord₁_bicollar]
      exact angle_mul (Real.sqrt_pos.2 (by linarith)) _ _
    · simp only [u, Sum.elim_inr, hval, coord₂_bicollar]
      exact angle_mul (Real.sqrt_pos.2 h1) _ _
  let p : C(N, Circle) := ⟨Quot.lift u (by
    rintro _ _ ⟨x, rfl, rfl⟩
    obtain ⟨⟨z, w⟩, rfl⟩ := e'.surjective x
    rw [(hw _).1]
    exact ((congrArg (fun y => u (Sum.inr ⟨y.1, y.2.2⟩))
      (show ψ (e' (z, w)) = e' (w⁻¹, z) by simp [ψ, hf])).trans (hw _).2).symm) ∘ g,
    (continuous_quot_lift _ hu).comp g.continuous⟩
  let γ : C(ℝ, N) := ⟨fun t => g.symm (Quot.mk _
      (Sum.inl ⟨e' (Circle.exp t, 1), (e' (Circle.exp t, 1)).2.1⟩)),
    g.symm.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp
      ((continuous_subtype_val.comp (e'.continuous.comp
        (Circle.exp.continuous.prodMk continuous_const))).subtype_mk _)))⟩
  have hpγ : ∀ t, p (γ t) = Circle.exp t := fun t => by
    simp only [p, γ, ContinuousMap.coe_mk, comp_apply, Homeomorph.apply_symm_apply]
    exact (hw _).1
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts p (γ 0)
    (0 : ℝ) (hpγ 0).symm
  have hGγ : G ∘ γ = id := Circle.isCoveringMap_exp.eq_of_comp_eq (G.continuous.comp γ.continuous)
    continuous_id (funext fun t => (congrFun hG (γ t)).trans (hpγ t)) 0 hG0
  have hloop : γ (2 * Real.pi) = γ 0 := by simp [γ]
  have := congrFun hGγ (2 * Real.pi)
  rw [comp_apply, hloop, hG0] at this
  simp [Real.pi_ne_zero] at this

end Surface.IsMappingClassRegluing
