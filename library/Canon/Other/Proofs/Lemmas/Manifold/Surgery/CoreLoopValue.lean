import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# The values of cocycles of a surgery on the new cores

A cocycle factors through the chains modulo boundaries, so it has a value on the class of a loop.
A new core of a positive tube, pushed to the parallel of radius one, is the meridian of the old
component, so a cocycle that is off the cores a combination of the linking cocycles up to a
coboundary takes the coefficient of the component on the core.

## Main results

* `Canon.exists_opcyclesHom_of_cocycle`
* `Canon.Link.IsSurgeryGluing.opcyclesHom_core`
-/

noncomputable section

open CategoryTheory Set Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- A cocycle of degree one factors through the chains modulo boundaries. -/
theorem exists_opcyclesHom_of_cocycle {X : Type} [TopologicalSpace X]
    {f : SingularSimplex X 1 → ℤ} (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) :
    ∃ F : (singularChainComplex X).opcycles 1 →+ ℤ,
      ∀ z, F (EulerChain.chainClass z) = evalChain f z := by
  let g : (singularChainComplex X).X 1 ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom
      { toFun := fun z => evalChain f z
        map_add' := map_add _
        map_smul' := fun n z => (congrArg (evalChain f) (int_smul_eq_zsmul _ n z)).trans
          ((map_zsmul (evalChain f) n z).trans (smul_eq_mul _ _)) }
  have hd : (singularChainComplex X).d 2 1 ≫ g = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun w => show evalChain f (singularBoundary X 1 w) = 0 from hf
        w)
  refine ⟨((singularChainComplex X).descOpcycles g 2 (ComplexShape.prev_eq' _ rfl)
    hd).hom.toAddMonoidHom, fun z => ?_⟩
  exact congrArg (fun φ => φ.hom z)
    ((singularChainComplex X).p_descOpcycles g 2 (ComplexShape.prev_eq' _ rfl) hd)

namespace Link.IsSurgeryGluing

open SolidTorus (coverManifoldOrientation)
open SphereThree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A cocycle that is off the cores a combination of the linking cocycles, up to a coboundary,
takes the coefficient of a component on its new core, run with the parameter of a positive
tube. -/
theorem opcyclesHom_core (g : L.IsSurgeryGluing o τ ψ σ) (a : Fin L.numComponents)
    (hp : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) 0)
    {f : SingularSimplex M 1 → ℤ} {x : Fin L.numComponents → ℤ} {P : ↥(tubeCores σ)ᶜ → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) =
      ∑ b, x b * g.coresLinkingCocycle b s + (P (s (simplexVertex 1)) - P (s (simplexVertex 0))))
    {F : (singularChainComplex M).opcycles 1 →+ ℤ}
    (hF : ∀ z, F (EulerChain.chainClass z) = evalChain f z) {γ : C(Circle, M)}
    (hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = σ a (t, 0)) :
    F (EulerChain.homologyClassHom (loopHomologyClass γ)) = x a := by
  have hσc : Continuous (σ a) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph a p).contMDiffAt.continuousAt
  let S : C(Circle × ℂ, M) := ⟨Link.onSolidTorus (σ a),
    Link.continuous_onSolidTorus (g.solid_periodic a) hσc⟩
  have hS : ∀ (t : ℝ) (z : ℂ), S (Circle.exp (2 * π * t), z) = σ a (t, z) := fun t z =>
    Link.onSolidTorus_tubeCover (g.solid_periodic a) (t, z)
  let γ₁ : C(Circle, M) := S.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ 1))
  have hcircle : ∀ w : Circle, ∃ t : ℝ, w = Circle.exp (2 * π * t) := fun w =>
    ⟨Complex.arg w / (2 * π), by
      rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Circle.exp_arg]⟩
  have hhom : γ.Homotopic γ₁ := ⟨{
    toFun := fun q => S (q.2, ((q.1 : ℝ) : ℂ))
    continuous_toFun := S.continuous.comp (continuous_snd.prodMk
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
    map_zero_left := fun w => by
      obtain ⟨t, rfl⟩ := hcircle w
      simpa using (hS t 0).trans (hγ t).symm
    map_one_left := fun w => by simp [γ₁] }⟩
  obtain ⟨z, hz, hzc⟩ := exists_cycleClass_eq_loopHomologyClass γ₁
  rw [loopHomologyClass_eq_of_homotopic hhom, ← hzc, EulerChain.homologyClassHom_cycleClass, hF,
    hz, evalChain_toChain]
  -- the pushed core runs along the meridian of the old component
  have hval : ∀ t : ℝ,
      γ₁ (Circle.exp (2 * π * t)) = ψ (toSphereThree (τ a (0, unitPoint t))) := fun t => by
    refine (hS t 1).trans ?_
    have h := g.gluing a t 0 1 one_pos
    simpa [unitPoint] using h
  have hoff : ∀ t : unitInterval, toSphereThree (τ a (0, unitPoint t)) ∉ L.sphereImage :=
    fun t h => by
      rw [← g.tubes.tubeCores_toSphereThree] at h
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact Circle.coe_ne_zero _
        (g.tubes.eq_imp j a _ _ (toSphereThree_injective hs)).2.1.symm
  have hmem : ∀ t : unitInterval, γ₁ (circlePath t) ∈ (tubeCores σ)ᶜ := fun t => by
    have e : γ₁ (circlePath t) = ψ (toSphereThree (τ a (0, unitPoint t))) := hval t
    rw [e, ← g.isSurgeryExchange.image_compl, g.tubes.tubeCores_toSphereThree]
    exact mem_image_of_mem ψ (hoff t)
  let c : C(unitInterval, ↥(tubeCores σ)ᶜ) :=
    ⟨fun t => ⟨γ₁ (circlePath t), hmem t⟩,
      (γ₁.continuous.comp circlePath.continuous).subtype_mk hmem⟩
  have hpath : Hurewicz.pathSimplex (circlePath.map γ₁.continuous) =
      (subtypeInclusion (tubeCores σ)ᶜ).comp (Canon.pathSimplex c) := rfl
  have hends : Canon.pathSimplex c (simplexVertex 1) = Canon.pathSimplex c (simplexVertex 0) := by
    have h0 : ∀ k : Fin 2, Canon.pathSimplex c (simplexVertex k) = c ⟨(k : ℕ), by
        constructor <;> fin_cases k <;> norm_num⟩ := fun k => by
      refine congrArg c (Subtype.ext ?_)
      show (simplexVertex k : ClosedSimplex 1) 1 = ((k : ℕ) : ℝ)
      fin_cases k <;> simp [simplexVertex]
    rw [h0, h0]
    refine Subtype.ext (congrArg γ₁ ?_)
    simp [circlePath]
  rw [hpath, hf, hends, sub_self, add_zero, Finset.sum_eq_single a]
  · have hd := g.tubes.areDisjointLoops_tubeMeridian a a
    rw [g.coresLinkingCocycle_eq_linkingNumber a c hd hoff fun t => hval t,
      g.tubes.linkingNumber_tubeMeridian_of_positive hp hd, if_pos rfl, mul_one]
  · intro b _ hb
    have hd := g.tubes.areDisjointLoops_tubeMeridian a b
    rw [g.coresLinkingCocycle_eq_linkingNumber b c hd hoff fun t => hval t,
      g.tubes.linkingNumber_tubeMeridian_of_positive hp hd, if_neg hb, mul_zero]
  · simp

end Link.IsSurgeryGluing

end Canon

end
