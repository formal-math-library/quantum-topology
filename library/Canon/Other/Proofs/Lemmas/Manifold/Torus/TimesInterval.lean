import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# The torus and the thickened torus

The torus is a surface without boundary; the boundary of its product with an interval lies at the
two ends.
-/

noncomputable section

open Set Topology WithLp
open scoped unitInterval

namespace Canon

/-- The plane wrapped round the torus. -/
def torusWrap (v : EuclideanSpace ℝ (Fin 2)) : Torus := (Circle.exp (v 0), Circle.exp (v 1))

theorem isLocalHomeomorph_torusWrap : IsLocalHomeomorph torusWrap := by
  let π₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).trans Homeomorph.finTwoArrow
  have h : IsLocalHomeomorph (Prod.map Circle.exp Circle.exp) := fun q => by
    obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_circleExp q.1
    obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_circleExp q.2
    exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩, funext fun x => Prod.ext (congr_fun he₁ x.1) (congr_fun he₂ x.2)⟩
  exact h.comp π₂.isLocalHomeomorph

theorem surjective_torusWrap : Function.Surjective torusWrap := fun p => by
  obtain ⟨s, hs⟩ := Circle.exp_surjective p.1
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  exact ⟨!₂[s, t], Prod.ext (by simpa [torusWrap] using hs) (by simpa [torusWrap] using ht)⟩

theorem manifoldInterior_torus : manifoldInterior 2 Torus = univ :=
  eq_univ_of_forall fun p => by
    obtain ⟨v, rfl⟩ := surjective_torusWrap p
    obtain ⟨e, he, heq⟩ := isLocalHomeomorph_torusWrap v
    exact ⟨e.symm, by rw [heq]; exact e.map_source he⟩

theorem isTopologicalManifoldWithBoundary_torus : IsTopologicalManifoldWithBoundary 2 Torus :=
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Submonoid.unitSphere ℂ))
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ manifoldInterior_torus

/-- The product of a surface without boundary with the interval is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_prod_interval {A : Type*} [TopologicalSpace A]
    [T2Space A] [SecondCountableTopology A] (hA : manifoldInterior 2 A = univ) :
    IsTopologicalManifoldWithBoundary 3 (A × I) := by
  have h : IsTopologicalManifoldWithBoundary 3 ((I × ℝ) × ℝ) :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 1) (M := I)).prod_real.prod_real
  refine ⟨inferInstance, inferInstance, fun ⟨z, t⟩ => ?_⟩
  obtain ⟨e, he⟩ : z ∈ manifoldInterior 2 A := hA ▸ mem_univ z
  let π₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).trans Homeomorph.finTwoArrow
  let ψ : EuclideanSpace ℝ (Fin 2) × I ≃ₜ (I × ℝ) × ℝ :=
    ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl I).prodCongr π₂)).trans
      (Homeomorph.prodAssoc I ℝ ℝ).symm
  obtain ⟨c, hc⟩ := h.exists_chart (ψ (e z, t))
  exact ⟨((e.prod (OpenPartialHomeomorph.refl I)).trans ψ.toOpenPartialHomeomorph).trans c,
    by simp [he, hc]⟩

/-- The thickened torus is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_torus_prod_interval :
    IsTopologicalManifoldWithBoundary 3 (Torus × I) :=
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Submonoid.unitSphere ℂ))
  isTopologicalManifoldWithBoundary_prod_interval manifoldInterior_torus

/-- The boundary of the product of a surface without boundary with the interval lies at the two
ends. -/
theorem mem_manifoldBoundary_prod_interval_iff {A : Type*} [TopologicalSpace A]
    (hA : manifoldInterior 2 A = univ) (p : A × I) :
    p ∈ manifoldBoundary 3 (A × I) ↔ p.2 = 0 ∨ p.2 = 1 := by
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 2 ∈ Icc (0 : ℝ) 1}
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 := PiLp.continuous_apply 2 _ 2
  have hZc : IsClosed Z := isClosed_Icc.preimage hc
  have hZ : Convex ℝ Z := by
    intro a ha b hb s t hs ht hst
    simp only [Z, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at ha hb ⊢
    obtain rfl : t = 1 - s := by linarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha.2 hs, mul_le_mul_of_nonneg_left hb.2 ht]
  have hopen : IsOpenMap fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).isOpenMap
      fun t => ⟨EuclideanSpace.single 2 t, by simp⟩
  have hint : ∀ y, y ∈ interior Z ↔ y 2 ∈ Ioo (0 : ℝ) 1 := fun y => by
    have h := hopen.preimage_interior_eq_interior_preimage hc (Icc (0 : ℝ) 1)
    rw [interior_Icc] at h
    exact Set.ext_iff.1 h.symm y
  let ψ : Z ≃ₜ EuclideanSpace ℝ (Fin 2) × I :=
    { toFun := fun y => (!₂[y.1 0, y.1 1], ⟨y.1 2, y.2⟩)
      invFun := fun q => ⟨!₂[q.1 0, q.1 1, (q.2 : ℝ)], q.2.2⟩
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun q => by ext i <;> [fin_cases i <;> rfl; rfl]
      continuous_toFun := by
        refine ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun i => ?_)).prodMk
          ((hc.comp continuous_subtype_val).subtype_mk _)
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
          (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop }
  obtain ⟨z, t⟩ := p
  obtain ⟨c, hc'⟩ : z ∈ manifoldInterior 2 A := hA ▸ mem_univ z
  let g := ψ.toOpenPartialHomeomorph.trans (c.symm.prod (OpenPartialHomeomorph.refl I))
  have hx : ψ.symm (c z, t) ∈ g.source := by simp [g, c.map_source hc']
  have hgx : g (ψ.symm (c z, t)) = (z, t) := by simp [g, c.left_inv hc']
  rw [← hgx, ← OpenPartialHomeomorph.mem_manifoldBoundary_iff g hx,
    mem_manifoldBoundary_convex_iff hZ hZc ⟨!₂[0, 0, 1 / 2], (hint _).2 (by simp; norm_num)⟩,
    hZc.frontier_eq, mem_sdiff, hint, hgx]
  simp only [Subtype.coe_prop, true_and]
  change ¬ ((t : ℝ) ∈ Ioo (0 : ℝ) 1) ↔ t = 0 ∨ t = 1
  simp only [← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one, mem_Ioo, not_and_or, not_lt]
  refine or_congr ⟨fun h => le_antisymm h t.2.1, le_of_eq⟩
    ⟨fun h => le_antisymm t.2.2 h, fun h => h.ge⟩

/-- The boundary of the thickened torus lies at the two ends. -/
theorem mem_manifoldBoundary_torus_prod_interval_iff (p : Torus × I) :
    p ∈ manifoldBoundary 3 (Torus × I) ↔ p.2 = 0 ∨ p.2 = 1 :=
  mem_manifoldBoundary_prod_interval_iff manifoldInterior_torus p

end Canon
