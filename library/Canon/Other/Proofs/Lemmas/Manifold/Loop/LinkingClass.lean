import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass

/-!
# The Gauss integral with a closed curve as a class

On a path connected space that maps into space off a closed curve, the Gauss integral of the curve
with the images of closed curves is a homomorphism on the first homology.

## Main results

* `Canon.exists_hom_gaussLinkingIntegral`
-/

noncomputable section

open Set Function
open scoped Real Topology

namespace Canon

open GaussIntegral

/-- The Gauss integral with a closed curve extends to the first homology of a space that maps off
it. -/
theorem exists_hom_gaussLinkingIntegral {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : ContDiff ℝ 1 δ) (hδp : Periodic δ 1)
    (ι : C(X, EuclideanSpace ℝ (Fin 3))) (hι : ∀ x s, δ s ≠ ι x) :
    ∃ χ : singularHomology 1 X →+ ℝ, ∀ (γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)) (γ : C(Circle, X)),
      ContDiff ℝ 1 γ₀ → (∀ t : ℝ, ι (γ (Circle.exp (2 * π * t))) = γ₀ t) →
        χ (loopHomologyClass γ) = gaussLinkingIntegral δ γ₀ := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty X)
  let θ : C(X, AddCircle (1 : ℝ)) := ⟨fun x => solidAngle δ (ι x), continuous_iff_continuousAt.2
    fun x => (continuousAt_solidAngle hδ hδp (hι x)).comp ι.continuous.continuousAt⟩
  let e : ∀ x, ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ x} := fun x =>
    ⟨_, (QuotientAddGroup.mk_surjective (θ x)).choose_spec⟩
  let φ : FundamentalGroup X w₀ →* Multiplicative ℤ :=
    (turns (e w₀)).comp (FundamentalGroup.map θ w₀)
  let H := AddEquiv.ofBijective (hurewiczHom w₀) (EulerSpider.bijective_hurewiczHom (x := w₀))
  let χ : singularHomology 1 X →+ ℝ := (Int.castAddHom ℝ).comp
    ((MonoidHom.toAdditiveLeft (Abelianization.lift φ)).comp H.symm.toAddMonoidHom)
  refine ⟨χ, fun γ₀ γ hγ₀ hγ => ?_⟩
  let l : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  have hl : ∀ t, ι (l t) = γ₀ t := fun t => hγ t
  have hd : AreDisjointLoops δ γ₀ := ⟨hδ, hγ₀, hδp, fun t => by
    rw [← hγ, ← hγ, mul_add, Circle.exp_add]
    simp, fun s t e => hι _ s (e.trans (hγ t).symm)⟩
  let a := PathConnectedSpace.somePath (γ 1) w₀
  let g : FundamentalGroup X w₀ := FundamentalGroup.fundamentalGroupMulEquivOfPath a
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  have hg : g = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((a.symm.trans l).trans a.symm.symm)) := by
    show (Path.Homotopic.Quotient.mk a).symm.trans ((Path.Homotopic.Quotient.mk l).trans
      (Path.Homotopic.Quotient.mk a)) = _
    rw [Path.symm_symm, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  have h1 : H.symm (loopHomologyClass γ) = abelianizedClass g := by
    refine H.symm_apply_eq.2 ?_
    show _ = hurewiczHom w₀ (abelianizedClass g)
    rw [hg, hurewiczHom_conj]
    rfl
  show ((MonoidHom.toAdditiveLeft (Abelianization.lift φ) (H.symm (loopHomologyClass γ)) : ℤ) : ℝ)
    = _
  rw [h1]
  show (((φ g).toAdd : ℤ) : ℝ) = _
  rw [show φ g = turns (e (γ 1)) (FundamentalGroup.map θ (γ 1)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) from
      turns_map_conj θ a (e (γ 1)) (e w₀) _]
  set G : C(unitInterval, ℝ) := ⟨fun t => (e (γ 1) : ℝ) +
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density δ γ₀ s u) / (4 * π), by
      have hJ := continuous_inner_integral hd.contDiff_left hd.contDiff_right hd.apply_ne
      have := intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
        (μ := MeasureTheory.volume)
      fun_prop⟩
  have h0 : G 0 = e (γ 1) := by simp [G]
  have hG : ∀ t, ((G t : ℝ) : AddCircle (1 : ℝ)) = (l.map θ.continuous) t := fun t => by
    show _ = solidAngle δ (ι (l t))
    rw [hl, solidAngle_comp_loop hd]
    have h1 : ((e (γ 1) : ℝ) : AddCircle (1 : ℝ)) = solidAngle δ (γ₀ 0) := by
      refine ((e (γ 1)).2 : ((e (γ 1) : ℝ) : AddCircle (1 : ℝ)) = θ (γ 1)).trans ?_
      show solidAngle δ (ι (γ 1)) = _
      rw [← hγ 0, mul_zero, Circle.exp_zero]
    show ((((e (γ 1) : ℝ) + _ : ℝ)) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, h1]
  have h2 := turns_eq (e (γ 1)) (l.map θ.continuous) G hG h0
  refine h2.trans ?_
  rw [h0, gaussLinkingIntegral_eq_density]
  simp [G, div_eq_mul_inv, mul_comm]

end Canon
