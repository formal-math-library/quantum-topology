/-
A smooth angle near a boundary torus with a prescribed winding.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Torus.Automorphism
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# A smooth angle near a boundary torus

A surjection of the group of a boundary torus of a smooth 3-manifold to the integers is the
winding of the first coordinate of a parametrisation of the torus by two circles that is smooth
there.  A collar carries this angle to a neighbourhood of the torus, which is pushed onto the
torus without changing it.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_torus_angle`
* `NormalSurfaces.TorusUniqueness.exists_collar_angle`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- A surjection to the integers of the group of a torus is the winding of the first coordinate
after a linear change of the two circles. -/
theorem exists_torus_angle {Y : Type*} [TopologicalSpace Y] (h : Y ≃ₜ Circle × Circle) (y₀ : Y)
    (χ : FundamentalGroup Y y₀ →* Multiplicative ℤ) (hχ : Surjective χ) :
    ∃ (a b c d : ℤ) (hdet : a * d - b * c = 1),
      ∀ x, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
          (h.trans (Torus.linDiffeomorph hdet).toHomeomorph : C(Y, Circle × Circle))) y₀ x) =
        χ x := by
  let p₁ : C(Y, Circle) := (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp h
  let p₂ : C(Y, Circle) := (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp h
  let w₁ := (Circle.fundamentalGroupEquiv (p₁ y₀)).toMonoidHom.comp (FundamentalGroup.map p₁ y₀)
  let w₂ := (Circle.fundamentalGroupEquiv (p₂ y₀)).toMonoidHom.comp (FundamentalGroup.map p₂ y₀)
  have hφ : Bijective (w₁.prod w₂) := by
    let f₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
    let f₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
    have hp : Bijective ((FundamentalGroup.map f₁ (h y₀)).prod
        (FundamentalGroup.map f₂ (h y₀))) := by
      refine ⟨fun γ δ e => ?_, fun p => ⟨Path.Homotopic.prod p.1 p.2, ?_⟩⟩
      · rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ]
        exact congrArg₂ Path.Homotopic.prod (congrArg Prod.fst e) (congrArg Prod.snd e)
      · exact Prod.ext (Path.Homotopic.projLeft_prod _ _) (Path.Homotopic.projRight_prod _ _)
    have := ((Circle.fundamentalGroupEquiv (p₁ y₀)).prodCongr
      (Circle.fundamentalGroupEquiv (p₂ y₀))).bijective.comp
        (hp.comp (Canon.bijective_fundamentalGroup_map_homeomorph h y₀))
    convert this using 1
    funext g
    induction g using Path.Homotopic.Quotient.ind with | mk l => rfl
  let Φ := MulEquiv.ofBijective _ hφ
  set a : ℤ := (χ (Φ.symm (Multiplicative.ofAdd 1, 1))).toAdd with ha
  set b : ℤ := (χ (Φ.symm (1, Multiplicative.ofAdd 1))).toAdd with hb
  have hlin : ∀ x, χ x = w₁ x ^ a * w₂ x ^ b := fun x => by
    have e : Φ x = (Multiplicative.ofAdd 1, 1) ^ (w₁ x).toAdd *
        (1, Multiplicative.ofAdd 1) ^ (w₂ x).toAdd := by
      refine Prod.ext ?_ ?_ <;> simp [Φ, ← ofAdd_zsmul]
    conv_lhs => rw [← Φ.symm_apply_apply x, e, map_mul, map_zpow, map_zpow, map_mul, map_zpow,
      map_zpow]
    refine Multiplicative.toAdd.injective ?_
    simp only [toAdd_mul, toAdd_zpow, smul_eq_mul, ← ha, ← hb]
    ring
  obtain ⟨x₁, hx₁⟩ := hχ (Multiplicative.ofAdd 1)
  set m : ℤ := (w₁ x₁).toAdd
  set n : ℤ := (w₂ x₁).toAdd
  have hdet : a * m - b * -n = 1 := by
    have := congrArg Multiplicative.toAdd ((hlin x₁).symm.trans hx₁)
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
    linarith
  refine ⟨a, b, -n, m, hdet, fun x => ?_⟩
  rw [hlin x]
  induction x using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨Γ₁, hΓ₁⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (l.map p₁.continuous)
  obtain ⟨Γ₂, hΓ₂⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (l.map p₂.continuous)
  set j₁ : ℤ := (w₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd
  set j₂ : ℤ := (w₂ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd
  have e₁ : Γ₁ 1 = Γ₁ 0 + j₁ * (2 * Real.pi) :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ₁ hΓ₁ j₁).1 rfl
  have e₂ : Γ₂ 1 = Γ₂ 0 + j₂ * (2 * Real.pi) :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ₂ hΓ₂ j₂).1 rfl
  let G : C(Y, Circle) := (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
    (h.trans (Torus.linDiffeomorph hdet).toHomeomorph : C(Y, Circle × Circle))
  have hres : Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (l.map G.continuous))) =
        Multiplicative.ofAdd (a * j₁ + b * j₂) := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map G.continuous)
      ⟨fun t => a * Γ₁ t + b * Γ₂ t, by fun_prop⟩ (fun t => ?_) _).2 ?_
    · show Circle.exp (a * Γ₁ t + b * Γ₂ t) = (p₁ (l t)) ^ a * (p₂ (l t)) ^ b
      rw [Circle.exp_add, show p₁ (l t) = Circle.exp (Γ₁ t) from (hΓ₁ t).symm,
        show p₂ (l t) = Circle.exp (Γ₂ t) from (hΓ₂ t).symm]
      rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]
    · show a * Γ₁ 1 + b * Γ₂ 1 = a * Γ₁ 0 + b * Γ₂ 0 + _
      rw [e₁, e₂]
      push_cast
      ring
  refine hres.trans ?_
  show _ = w₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ^ a *
    w₂ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ^ b
  refine Multiplicative.toAdd.injective ?_
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_zpow, smul_eq_mul, j₁, j₂]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- A boundary torus is parametrised by two circles, the first smooth on the boundary, with a
given winding. -/
private theorem exists_boundary_angle {C : Set X} (hC : C ⊆ Canon.manifoldBoundary 3 X)
    (hcl : IsClosed C) (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C))
    (e : ↥C ≃ₜ Circle × Circle) (y₀ : ↥C)
    (χ : FundamentalGroup ↥C y₀ →* Multiplicative ℤ) (hχ : Surjective χ) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
      Manifold.BoundaryChart.boundaryChartedSpace 3 X
    ∃ (η : ↥C ≃ₜ Circle × Circle) (O : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary X)),
      (∀ z, z ∈ O ↔ (z : X) ∈ C) ∧
      (∀ x, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
          (η : C(↥C, Circle × Circle))) y₀ x) = χ x) ∧
      ∃ G : ↥((𝓡∂ 3).boundary X) → Circle, (∀ z ∈ O, ContMDiffAt (𝓡 2) (𝓡 1) ∞ G z) ∧
        ∀ (z : ↥((𝓡∂ 3).boundary X)) (hz : (z : X) ∈ C), G z = (η ⟨z, hz⟩).1 := by
  classical
  have hbd : Canon.manifoldBoundary 3 X = (𝓡∂ 3).boundary X :=
    Canon.manifoldBoundary_eq_boundary
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 X
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary X) :=
    Manifold.BoundaryChart.isManifold_boundary 3 X
  let O : TopologicalSpace.Opens ↥((𝓡∂ 3).boundary X) :=
    ⟨Subtype.val ⁻¹' C, by
      rw [show (Subtype.val ⁻¹' C : Set ↥((𝓡∂ 3).boundary X)) =
        (Subtype.val ⁻¹' (Canon.manifoldBoundary 3 X \ C))ᶜ from Set.ext fun z =>
          ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨hbd.ge z.2, h'⟩⟩]
      exact (hrest.preimage continuous_subtype_val).isOpen_compl⟩
  let g : ↥O ≃ₜ ↥C :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun y => ⟨⟨y, hbd.le (hC y.2)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : CompactSpace ↥C := isCompact_iff_compactSpace.1 hcl.isCompact
  have : CompactSpace ↥O := g.symm.compactSpace
  obtain ⟨Φ, -⟩ := Canon.exists_diffeomorph_areIsotopic
    ((g.trans e).trans Canon.FlatTorus.torusDiffeomorph.toHomeomorph.symm)
  let h : ↥C ≃ₜ Circle × Circle :=
    g.symm.trans (Φ.toHomeomorph.trans Canon.FlatTorus.torusDiffeomorph.toHomeomorph)
  obtain ⟨a, b, c', d, hdet, hw⟩ := exists_torus_angle h y₀ χ hχ
  let η : ↥C ≃ₜ Circle × Circle := h.trans (Torus.linDiffeomorph hdet).toHomeomorph
  let G : ↥((𝓡∂ 3).boundary X) → Circle := fun z =>
    if hz : (z : X) ∈ C then (η ⟨z, hz⟩).1 else 1
  have hG : ∀ z : ↥((𝓡∂ 3).boundary X), z ∈ O → ContMDiffAt (𝓡 2) (𝓡 1) ∞ G z := fun z hz => by
    refine (contMDiffAt_subtype_iff (U := O) (x := ⟨z, hz⟩)).1 ?_
    have hsm : ContMDiff (𝓡 2) (𝓡 1) ∞ fun w : ↥O =>
        (Torus.linDiffeomorph hdet (Canon.FlatTorus.torusDiffeomorph (Φ w))).1 :=
      contMDiff_fst.comp ((Torus.linDiffeomorph hdet).contMDiff.comp
        (Canon.FlatTorus.torusDiffeomorph.contMDiff.comp Φ.contMDiff))
    exact (hsm ⟨z, hz⟩).congr_of_eventuallyEq (.of_forall fun w => dif_pos w.2)
  exact ⟨η, O, fun z => Iff.rfl, hw, G, hG, fun z hz => dif_pos hz⟩

/-- **The smooth angle of a boundary torus.**  A neighbourhood of the torus has a smooth angle
whose winding on the torus is a given surjection, that is one of the two circles of a
parametrisation of the torus, and it is pushed onto the torus without changing the angle. -/
theorem exists_collar_angle {C : Set X} (hC : C ⊆ Canon.manifoldBoundary 3 X) (hcl : IsClosed C)
    (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C)) (e : ↥C ≃ₜ Circle × Circle) (y₀ : ↥C)
    (χ : FundamentalGroup ↥C y₀ →* Multiplicative ℤ) (hχ : Surjective χ) :
    ∃ (η : ↥C ≃ₜ Circle × Circle) (θ : X → Circle) (U : Set X),
      (∀ x, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
          (η : C(↥C, Circle × Circle))) y₀ x) = χ x) ∧
      IsOpen U ∧ C ⊆ U ∧ ContMDiffOn (𝓡∂ 3) (𝓡 1) ∞ θ U ∧ (∀ y : ↥C, θ y = (η y).1) ∧
      ∃ H : C(I × ↥U, X), (∀ x : ↥U, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ C) ∧
        (∀ t (x : ↥U), H (t, x) ∈ U ∧ θ (H (t, x)) = θ x) ∧
        ∀ t (x : ↥U), (x : X) ∈ C → H (t, x) = x := by
  classical
  have hbd : Canon.manifoldBoundary 3 X = (𝓡∂ 3).boundary X :=
    Canon.manifoldBoundary_eq_boundary
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 X
  obtain ⟨η, O, hOC, hw, G, hG, hGη⟩ := exists_boundary_angle hC hcl hrest e y₀ χ hχ
  obtain ⟨c, hc, hce, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := X)
  let D : Set (EuclideanHalfSpace 1 × ↥((𝓡∂ 3).boundary X)) := {q | q.2 ∈ O}
  have hD : IsOpen D := O.isOpen.preimage continuous_snd
  let θ : X → Circle := Function.extend c (fun q => G q.2) 1
  have hθ : ∀ q, θ (c q) = G q.2 := fun q => hce.injective.extend_apply _ _ q
  let ε := hce.isEmbedding.toHomeomorph
  let U : Set X := c '' D
  have hsnd : ∀ x : ↥U, (ε.symm ⟨x, image_subset_range _ _ x.2⟩).2 ∈ O := fun x => by
    obtain ⟨q, hq, e⟩ := x.2
    rwa [show (⟨(x : X), _⟩ : range c) = ε q from Subtype.ext e.symm, ε.symm_apply_apply]
  have hlift : ∀ x : ↥U, c (ε.symm ⟨x, image_subset_range _ _ x.2⟩) = x := fun x =>
    congrArg Subtype.val (ε.apply_symm_apply _)
  let H : C(I × ↥U, X) :=
    ⟨fun p => c (Manifold.halfLineMk ((1 - (p.1 : ℝ)) *
        Manifold.halfLineCoord (ε.symm ⟨p.2, image_subset_range _ _ p.2.2⟩).1),
        (ε.symm ⟨p.2, image_subset_range _ _ p.2.2⟩).2), by
      have hε : Continuous fun p : I × ↥U => ε.symm ⟨p.2, image_subset_range _ _ p.2.2⟩ :=
        ε.symm.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
      exact hce.continuous.comp ((Manifold.continuous_halfLineMk.comp
        ((by fun_prop : Continuous fun p : I × ↥U => 1 - (p.1 : ℝ)).mul
          (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp hε)))).prodMk
        (continuous_snd.comp hε))⟩
  refine ⟨η, θ, U, hw, hce.isOpenMap _ hD, fun y hy => ⟨(Manifold.halfLineMk 0,
    ⟨y, hbd.le (hC hy)⟩), (hOC _).2 hy, hc0 _⟩, ?_, fun y => ?_, H, fun x => ?_, fun x => ?_,
    fun t x => ?_, fun t x hx => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Ψ, hqΨ, hΨ⟩ := hc q
    have hmem : c q ∈ Ψ.target := by rw [hΨ hqΨ]; exact Ψ.map_source hqΨ
    have h1 : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ Ψ.symm (c q) :=
      Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hmem)
    have h2 : (Ψ.symm (c q)).2 = q.2 := by rw [hΨ hqΨ]; exact congrArg Prod.snd (Ψ.left_inv hqΨ)
    refine (ContMDiffAt.congr_of_eventuallyEq ((h2 ▸ hG _ hq).comp (c q) h1.snd) ?_
      ).contMDiffWithinAt
    filter_upwards [Ψ.open_target.mem_nhds hmem] with x hx
    have hx' : x = c (Ψ.symm x) := by
      rw [hΨ (Ψ.symm.map_source hx)]
      exact (Ψ.right_inv hx).symm
    conv_lhs => rw [hx', hθ]
    rfl
  · have h := hθ (Manifold.halfLineMk 0, ⟨(y : X), hbd.le (hC y.2)⟩)
    rw [hc0] at h
    exact h.trans (hGη _ y.2)
  · show c (_, _) = (x : X)
    conv_rhs => rw [← hlift x]
    simp
  · show c (_, _) ∈ C
    rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_mul, hc0]
    exact (hOC _).1 (hsnd x)
  · refine ⟨⟨(Manifold.halfLineMk ((1 - (t : ℝ)) *
        Manifold.halfLineCoord (ε.symm ⟨x, image_subset_range _ _ x.2⟩).1), _), hsnd x, rfl⟩, ?_⟩
    show θ (c (_, _)) = _
    conv_rhs => rw [← hlift x]
    rw [hθ, hθ]
  · have hq : ε.symm ⟨x, image_subset_range _ _ x.2⟩ =
        (Manifold.halfLineMk 0, ⟨(x : X), hbd.le (hC hx)⟩) :=
      ε.injective ((ε.apply_symm_apply _).trans
        (Subtype.ext (hc0 ⟨(x : X), hbd.le (hC hx)⟩).symm))
    show c (_, _) = _
    rw [hq]
    simpa using hc0 ⟨(x : X), hbd.le (hC hx)⟩

end NormalSurfaces.TorusUniqueness
