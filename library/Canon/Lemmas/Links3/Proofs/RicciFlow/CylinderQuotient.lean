/-
The rigidity of kappa solutions in terms of quotients of the round cylinder.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Published3.RicciFlow.CylinderQuotient

/-!
# Quotients of the round cylinder

The proofs state that an orientable three-dimensional `κ`-solution without positive curvature is
covered by the round cylinder, injectively or with an inversion `x ↦ -c x / |x|²` as the only
identification.  A homothety turns this inversion into the one with `c = 1`, so that the solution is
the round cylinder or its antipodal quotient.

## Main results

* `Published3.Links.CylinderQuotient.isCylinderQuotient_iff`: quotients in terms of the maps that
  the proofs use.
* `Published3.Links.CylinderQuotient.hasCylinderRigidity_iff`: the two statements agree.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Published3.Links.CylinderQuotient

open _root_.Riemannian (Coord.Space)
open _root_.Riemannian.Surgery (IsCylinderMap)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {Q : ℝ} {σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A map exhibits a manifold as a quotient of the round cylinder exactly if it is a cylinder map in
the sense of the proofs, is surjective and has the orbits of the involution as its fibres. -/
theorem isCylinderQuotient_iff :
    RicciFlow.IsCylinderQuotient g Q σ φ ↔ IsCylinderMap g Q φ ∧ φ '' {0}ᶜ = univ ∧
      ∀ x ≠ 0, ∀ y ≠ 0, φ x = φ y ↔ y = x ∨ y = σ x := by
  constructor
  · intro h
    refine ⟨⟨?_, fun x hx => (h.contMDiffOn x hx).contMDiffAt (isOpen_compl_singleton.mem_nhds hx),
      h.pullback_eq⟩, h.surjOn.image_eq_of_mapsTo (mapsTo_univ _ _), h.eq_iff⟩
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he : e ≠ 0 := by simp [e]
    have h1 : Q * g.inner (φ e) (mfderiv (𝓡 3) (𝓡 3) φ e e) (mfderiv (𝓡 3) (𝓡 3) φ e e) =
        RicciFlow.roundCylinder e e e := by
      rw [← h.pullback_eq e he]
      rfl
    have h0 : 0 < RicciFlow.roundCylinder e e e := by
      have h2 := norm_pos_iff.2 he
      refine (?_ : (0 : ℝ) < _).trans_eq (_root_.Riemannian.Surgery.cylinder_apply e e e).symm
      rw [real_inner_self_eq_norm_sq]
      positivity
    refine pos_of_mul_pos_left (h0.trans_eq h1.symm) ?_
    rcases eq_or_ne (mfderiv (𝓡 3) (𝓡 3) φ e e) 0 with h2 | h2
    · simp [h2]
    · exact (g.pos _ _ h2).le
  · rintro ⟨h, h1, h2⟩
    exact ⟨h2, h.pullback_eq, h1.symm.subset, fun x hx => (h.contMDiffAt x hx).contMDiffWithinAt⟩

/-- A homothety of the cylinder composed with a cylinder map is one. -/
theorem isCylinderMap_comp_smul (h : IsCylinderMap g Q φ) {a : ℝ} (ha : a ≠ 0) :
    IsCylinderMap g Q fun x => φ (a • x) where
  scale_pos := h.scale_pos
  contMDiffAt x hx := by
    have h1 := h.contMDiffAt (a • x) (smul_ne_zero ha hx)
    exact h1.comp x (contDiff_const_smul a).contMDiff.contMDiffAt
  pullback_eq x hx := by
    have h1 := (h.contMDiffAt (a • x) (smul_ne_zero ha hx)).mdifferentiableAt (by simp)
    have h2 (u : Coord.Space 3) : mfderiv (𝓡 3) (𝓡 3) (fun x => φ (a • x)) x u =
        mfderiv (𝓡 3) (𝓡 3) φ (a • x) (a • u) := by
      have h3 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x : Coord.Space 3 => a • x) x
          (a • ContinuousLinearMap.id ℝ (Coord.Space 3)) :=
        ((hasFDerivAt_id x).const_smul a).hasMFDerivAt
      exact congrArg (fun L : Coord.Space 3 →L[ℝ] Coord.Space 3 => L u)
        (h1.hasMFDerivAt.comp x h3).mfderiv
    ext u v
    change Q * g.inner (φ (a • x)) (mfderiv (𝓡 3) (𝓡 3) (fun x => φ (a • x)) x u)
      (mfderiv (𝓡 3) (𝓡 3) (fun x => φ (a • x)) x v) = _
    rw [h2, h2, h.inner_eq (smul_ne_zero ha hx), _root_.Riemannian.Surgery.cylinder_apply,
      real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp

/-- **The rigidity of `κ`-solutions**: an orientable three-dimensional `κ`-solution whose curvature
is not positive is the round cylinder or its quotient by the antipodal involution. -/
theorem hasCylinderRigidity_iff (κ : ℝ) :
    _root_.Riemannian.KappaSolutions.HasCylinderRigidity κ ↔
      ∀ (H : Type) [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
        [MeasurableSpace H] [BorelSpace H]
        (h : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : H => TangentSpace (𝓡 3) x)), RicciFlow.IsKappaSolution κ h →
        Manifold.IsOrientableB (𝓡 3) H →
        ¬ _root_.Riemannian.KappaSolutions.HasPositiveSectionalCurvature (h 0) →
        ∃ Q φ, RicciFlow.IsCylinderQuotient (h 0) Q id φ ∨
          RicciFlow.IsCylinderQuotient (h 0) Q RicciFlow.cylinderAntipode φ := by
  constructor
  · intro hr H _ _ _ _ _ _ _ h hκ ho hp
    obtain ⟨Q, ρ, h1, h2, h3 | ⟨c, hc, h3⟩⟩ := hr H h
      ((KappaSolution.isKappaSolution_iff le_rfl).2 hκ) ho hp
    · exact ⟨Q, ρ, Or.inl (isCylinderQuotient_iff.2 ⟨h1, h2, fun x hx y hy => by
        rw [id, or_self, h3.eq_iff hx hy, eq_comm]⟩)⟩
    · have ha : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
      refine ⟨Q, fun x => ρ (√c • x), Or.inr (isCylinderQuotient_iff.2
        ⟨isCylinderMap_comp_smul h1 ha, ?_, fun x hx y hy => ?_⟩)⟩
      · rw [← h2]
        refine (image_comp ρ (√c • ·) {0}ᶜ).trans (congrArg (ρ '' ·) ?_)
        rw [image_compl_eq (MulAction.bijective₀ ha), image_singleton, smul_zero]
      · rw [h3 _ (smul_ne_zero ha hx) _ (smul_ne_zero ha hy), smul_right_inj ha]
        refine or_congr_right (Eq.congr_right ?_ |>.trans (smul_right_inj ha))
        rw [RicciFlow.cylinderAntipode, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt hc.le, div_mul_cancel_left₀ hc.ne', smul_neg, smul_comm]
  · intro hr H _ _ _ _ _ _ _ h hκ ho hp
    obtain ⟨Q, φ, h1 | h1⟩ := hr H h ((KappaSolution.isKappaSolution_iff le_rfl).1 hκ) ho hp
    · obtain ⟨h2, h3, h4⟩ := isCylinderQuotient_iff.1 h1
      exact ⟨Q, φ, h2, h3, Or.inl fun x hx y hy he =>
        ((h4 x hx y hy).1 he).elim Eq.symm Eq.symm⟩
    · obtain ⟨h2, h3, h4⟩ := isCylinderQuotient_iff.1 h1
      exact ⟨Q, φ, h2, h3, Or.inr ⟨1, one_pos, fun x hx y hy => by
        rw [h4 x hx y hy, RicciFlow.cylinderAntipode, one_div]⟩⟩

end Published3.Links.CylinderQuotient
