import Canon.Geometry.Manifold.CotangentBundle
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Homogeneous Hamiltonian isotopies of the punctured cotangent bundle

An isotopy `Φ` is written as a family `Φ t` of maps of `T*M`; only its values at times in the
given interval and on the covectors that are not zero (the set `Ṫ*M`) matter.
-/

open Set Bundle Function
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The punctured cotangent bundle `Ṫ*M`: the covectors different from zero. -/
def puncturedCotangent : Set (Manifold.CotangentBundle I M) :=
  {p | p.2 ≠ 0}

/-- The value at a nonzero covector `q` of the function `f_t` generating the isotopy `Φ` at time
`t`: if `q = Φ t p`, it is the pairing of `q` with the velocity of the base point of `Φ s p` at
`s = t`. Thus `f_t` is the Liouville form evaluated on the velocity field of the isotopy.

See more: standard notion (Guillermou–Kashiwara–Schapira, Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems, Appendix A).
Convention: the Liouville form is `ξ dx` and a function `f` generates the flow `ẋ = ∂f/∂ξ`, `ξ̇ = -∂f/∂x`; off the image of the punctured bundle and at times outside the interval the value is unused. -/
def generatingHamiltonian (Φ : ℝ → Manifold.CotangentBundle I M → Manifold.CotangentBundle I M)
    (t : ℝ) (q : Manifold.CotangentBundle I M) : ℝ :=
  haveI : Nonempty (Manifold.CotangentBundle I M) := ⟨q⟩
  (q.2 : E →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ) I
    (fun s => (Φ s (invFunOn (Φ t) (puncturedCotangent I) q)).proj) t (1 : ℝ))

variable [IsManifold I ∞ M]

/-- The Liouville form `p dq` is preserved at `p` by a map `F` of the cotangent bundle: the
covector `F p`, evaluated on the derivative of the base point of `F`, gives back `p` evaluated on
the derivative of the base point. -/
def PreservesLiouvilleAt (F : Manifold.CotangentBundle I M → Manifold.CotangentBundle I M)
    (p : Manifold.CotangentBundle I M) : Prop :=
  ((F p).2 : E →L[ℝ] ℝ).comp
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r => (F r).proj) p) =
    (p.2 : E →L[ℝ] ℝ).comp
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : Manifold.CotangentBundle I M => r.proj) p)

/-- `Φ` is a smooth homogeneous Hamiltonian isotopy of `Ṫ*M` over an interval `J` of times
containing `0`: it is smooth on `J × Ṫ*M`, is the identity at time `0`, and at each time is a
diffeomorphism of `Ṫ*M` that commutes with the scaling of covectors by positive numbers and
preserves the Liouville form.

See more: standard notion (Guillermou–Kashiwara–Schapira, Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems, §3 and Appendix A).
Convention: `J` may be any interval containing `0` and `M` any smooth manifold, the source's case being an open interval and finite dimension without boundary; for a homogeneous diffeomorphism preserving the Liouville form is being symplectic, so at interior times `generatingHamiltonian` generates it. -/
structure IsHomogeneousHamiltonianIsotopy (J : Set ℝ)
    (Φ : ℝ → Manifold.CotangentBundle I M → Manifold.CotangentBundle I M) : Prop where
  zero_mem : (0 : ℝ) ∈ J
  ordConnected : J.OrdConnected
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun z : ℝ × Manifold.CotangentBundle I M => Φ z.1 z.2) (J ×ˢ puncturedCotangent I)
  apply_zero : ∀ p ∈ puncturedCotangent I, Φ 0 p = p
  mapsTo : ∀ t ∈ J, MapsTo (Φ t) (puncturedCotangent I) (puncturedCotangent I)
  exists_inverse : ∀ t ∈ J, ∃ Ψ : Manifold.CotangentBundle I M → Manifold.CotangentBundle I M,
    MapsTo Ψ (puncturedCotangent I) (puncturedCotangent I) ∧
      InvOn Ψ (Φ t) (puncturedCotangent I) (puncturedCotangent I) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Ψ (puncturedCotangent I)
  homogeneous : ∀ t ∈ J, ∀ r : ℝ, 0 < r → ∀ p ∈ puncturedCotangent I,
    Φ t ⟨p.proj, r • p.2⟩ = ⟨(Φ t p).proj, r • (Φ t p).2⟩
  preservesLiouville : ∀ t ∈ J, ∀ p ∈ puncturedCotangent I, PreservesLiouvilleAt I (Φ t) p

/-- The subset `Λ_Φ ⊆ Ṫ*(M × M × J)` of an isotopy `Φ` over an open set `J` of times: the covectors
`((x, ξ), (y, -η), (t, τ))` with `(x, ξ) = Φ t (y, η)`, `η ≠ 0` and `τ = -f_t (x, ξ)`, for the
generating function `f_t` of `Φ`. It is the graph of the isotopy lifted by the time covariable.

See more: standard notion (Guillermou–Kashiwara–Schapira, Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems, Appendix A). -/
def isotopyLagrangian (J : TopologicalSpace.Opens ℝ)
    (Φ : ℝ → Manifold.CotangentBundle I M → Manifold.CotangentBundle I M) :
    Set (Manifold.CotangentBundle (I.prod (I.prod 𝓘(ℝ, ℝ))) (M × M × J)) :=
  {P | ∃ p ∈ puncturedCotangent I, ∃ (t : J),
    P.proj = ((Φ (t : ℝ) p).proj, p.proj, t) ∧
      (P.2 : E × E × ℝ →L[ℝ] ℝ) =
        ((Φ (t : ℝ) p).2 : E →L[ℝ] ℝ).coprod ((-(p.2 : E →L[ℝ] ℝ)).coprod
          ((-generatingHamiltonian I Φ (t : ℝ) (Φ (t : ℝ) p)) • ContinuousLinearMap.id ℝ ℝ))}

end MicrolocalSheaf
