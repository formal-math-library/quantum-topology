/-
The surgery equation of Turaev's theorem on a manifold charted over the half-space.
-/
import Canon.Bridge.Proofs.EulerStructure.SurgeryPresentation
import Canon.Lemmas.SeibergWitten.Pullback
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryFromCharge
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryTranslate
import Canon.Manifold.Orientation.ModelChange
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink

/-!
# One link for the surgery equation

A closed oriented three-manifold charted over the half-space with a non-zero homomorphism `p` on
its first homology is surgery on one link for which all inputs of `hsurg` hold: a tube in the
3-sphere with a surgery map, meridian classes off the kernel of `p`, and for every structure a
field with a charge; for every field of charge `k` the equation holds for its structure as soon
as `z` is the polynomial of `k`, and all charged fields have one translate through a torsor `δ`.

* `SeibergWitten.TorsionSide.exists_surgery_equation`: the link and the equations.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex AddMonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SeibergWitten.TorsionSide

/-- **The surgery equations of a closed manifold.**  A copy `X` of `M`, a link with a tube `T` in
the 3-sphere and a surgery map onto `X`, the meridian classes `μ` off the kernel of `p`, for each
structure a field with a charge, and for every field of charge `k` the equation `hsurg` of its
structure for every reading `π` of a group of classes in the meridians. -/
theorem exists_surgery_equation {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (w : AlgebraicTopology.HomologyOrientation M)
    (p : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ) (hp : p ≠ 0) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace X.carrier)
      (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M) (L : Canon.SpatialFramedLink)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
      (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
      (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
      (fA : (Fin L.numComponents → ℂ) → ℂ),
      L.numComponents ≠ 0 ∧
      (Manifold.Orientation.ofOther X.orientation).Preserves o e ∧
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      Manifold3.IsSurgeryMap (_root_.Manifold.sphereOrientation 3)
        (Knot.Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere 0 1
        (Manifold.Orientation.ofOther X.orientation) ψ ∧
      (∀ i, ∃ (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
        Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ ∧
        (∀ z : Circle, γ' z =
          ψ ((Knot.Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere i (0, (z : ℂ)))) ∧
        μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ')))))) ∧
      (∀ i, p (μ i) ≠ 0) ∧
      L.toLink.IsAlexanderConwayFunction fA ∧
      (∀ S : SmoothEulerStructure (𝓡∂ 3) M, ∃ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k : Fin L.numComponents → ℤ), SmoothEulerStructure.mk v hv = S ∧
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k) ∧
      (∀ {T : TriangulationB M} [Topology.CWComplex (univ : Set M)]
          [Topology.CWComplex.Finite (univ : Set M)] {e₀ : Topology.CWComplex.EulerStructure M}
          (δ : SmoothEulerStructure (𝓡∂ 3) M → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
        (∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S) →
        ∀ (v v' : ∀ x : M, TangentSpace (𝓡∂ 3) x)
          (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
          (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v')
          (k k' : Fin L.numComponents → ℤ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k →
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv')) k' →
        ∀ c d d' : Fin L.numComponents → ℤ, (∀ j, k j = c j + 2 * d j) →
          (∀ j, k' j = c j + 2 * d' j) →
          δ (SmoothEulerStructure.mk v hv) - ∑ j, d j • μ j =
            δ (SmoothEulerStructure.mk v' hv') - ∑ j, d' j • μ j) ∧
      ∀ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
        (k : Fin L.numComponents → ℤ),
        L.toLink.HasCharge X.orientation τ ψ σ
          (SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
            (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv)) k →
        ∀ {G' κ : Type} [AddCommGroup G'] [Fintype κ] (π : G' →+ Fin L.numComponents → ℤ)
          (incl : G' →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
          (_ : ∀ c, incl c = ∑ i, π c i • μ i) (η : Fin L.numComponents → ℤˣ) (cl : κ → G')
          (a₀ : Fin L.numComponents → ℤ) (z : AddMonoidAlgebra ℤ G')
          (_ : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
            (∏ j, (exp (-(2 * ∑ i, (π (cl j) i : ℂ) * s i)) - 1)) *
                ((∏ i, exp ((k i : ℂ) * s i)) * fA s) =
              z.coeff.sum fun c r =>
                (r : ℂ) * exp (-(2 * ∑ i, ((a₀ i + π c i : ℤ) : ℂ) * s i))),
          ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3)
              (SmoothEulerStructure.mk v hv) w q₀ →
            q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
                (∏ b : Fin L.numComponents ⊕ κ,
                  (single (-(Sum.elim (fun i => (η i : ℤ) • μ i) (incl ∘ cl) b)) 1 - 1))) =
              algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
                ((ν' : ℤ) • mapDomain (fun c =>
                  -((∑ i, (a₀ i + if η i = 1 then 1 else 0) • μ i) + incl c)) z)) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold.OverEuclidean 3 M))
  have : IsManifold (𝓡 3) ∞ M :=
    inferInstanceAs (IsManifold (𝓡 3) ∞ (Manifold.OverEuclidean 3 M))
  have h₁ : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ M := Manifold.OverEuclidean.diffeomorph 3 M ∞
  have h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M) := Φ.contMDiff.of_le (by simp)
  have h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M) := Φ.symm.contMDiff.of_le (by simp)
  let o' : Manifold.Orientation (𝓡 3) M := Manifold.OverEuclidean.orientation (M := M) 3 o
  obtain ⟨X, hX, e, L, τ, ψ, σ, μ, hn, he, hτ, ⟨hg, hmap, hcirc⟩, hμ, hpμ, hk⟩ :=
    SmoothEulerStructure.exists_surgery_presentation o' p hp
  obtain ⟨fA, hfA⟩ := L.toLink.exists_isAlexanderConwayFunction hn
  let e' : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M := e.trans Φ.symm
  have he' : (Manifold.Orientation.ofOther X.orientation).Preserves o' e :=
    (Manifold.Orientation.preserves_toOther_iff _ o' e).1
      (by rwa [Manifold.Orientation.toOther_ofOther])
  have hμtor : ∀ i, ¬ IsOfFinAddOrder (μ i) := fun i hi => hpμ i
    ((isOfFinAddOrder_iff_eq_zero _).1 (p.isOfFinAddOrder hi))
  -- the two readings of a pulled back field
  have hread : ∀ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v),
      SmoothEulerStructure.pullField (Diffeomorph.refl (𝓡 3) X.carrier ∞) _
          (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e') hv) =
        SmoothEulerStructure.pullField e (fun x => mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v x))
          (hv.changeModel h h') := fun v hv => by
    have hf : ∀ x, (mfderiv (𝓡∂ 3) (𝓡 3) e'.symm (e' x) (v (e' x)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) e.symm (e x) (mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) (e x) (v (e x))) :=
      fun x => DFunLike.congr_fun (mfderiv_comp (e x) (e.symm.mdifferentiable (by simp) (e x))
        (h.mdifferentiableAt one_ne_zero (x := e x))) (v (e x))
    simp only [SmoothEulerStructure.pullField]
    congr 1
    funext x
    refine Eq.trans ?_ (hf x)
    show mfderiv (𝓡 3) (𝓡 3) (id : X.carrier → X.carrier) x _ = _
    rw [mfderiv_id]
    rfl
  refine ⟨X, hX, e', L, τ, ψ, σ, hg, μ, fA, hn, ?_, hτ, hmap, fun i => ?_, hpμ, hfA, fun S => ?_,
    fun {T} _ _ {e₀} δ hcan v v' hv hv' k k' hk₁ hk₂ c d d' hd hd' =>
      sub_sum_eq_of_hasCharge h h' δ hcan X e L τ ψ σ hτ μ hμ hv hv' (hread v hv ▸ hk₁)
        (hread v' hv' ▸ hk₂) c d d' hd hd',
    fun v hv k hk' {G' κ} _ _ π incl hincl η cl a₀ z hz =>
      exists_surgery_of_hasCharge h h' o' w X e he L τ ψ σ hτ v hv k (hread v hv ▸ hk') μ hμ hμtor
        hfA π incl hincl η cl a₀ z hz⟩
  · exact fun x => (Manifold.ModelChange.preservesAt_equiv_comp_iff
      (Manifold.contMDiffOn_halfSpaceInterior 3 1) (Manifold.contMDiffOn_halfSpaceInterior_symm 3 1)
      ((e'.mdifferentiable (by simp)) x)).1 (he' x)
  · obtain ⟨γ, hγ, hγT⟩ := hcirc i
    let γ' : C(Circle, X.carrier) := (Canon.SpatialFramedLink.exteriorInSpace hg).comp γ
    exact ⟨γ, γ', hγ, fun z => congrArg ψ (hγT z), hμ i γ γ' hγ fun _ => rfl⟩
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep S
    obtain ⟨k, hk'⟩ := hk _ (hv.changeModel h h')
    exact ⟨v, hv, k, rfl, (hread v hv).symm ▸ hk'⟩

end SeibergWitten.TorsionSide

end
