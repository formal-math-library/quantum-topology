/-
The points of the quotient stack of a representation variety on trivial torsors.
-/
import Canon.CharacterStack.Basic
import Canon.Lemmas.CharacterStack.TrivialCoaction

/-!
# Points on trivial torsors

A homomorphism from `Γ` to the points of `G` with values in `R` gives a point of the quotient stack
`[Hom(Γ, G) / G]` over `R`, on the trivial torsor.  Every point becomes one of these over its own
torsor.

## Main results

* `Published5.trivialPoint σ`: the point of a homomorphism `σ`.
* `Published5.isHom_trivialPoint`: the map of points over a map of algebras.
* `Published5.isHom_coact`: the map from a point to the point of its own homomorphism, over its
  torsor.
-/

open AffineGroup CharacterStack TensorProduct

universe u w

noncomputable section

namespace Published5

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {Γ : Type w} [Group Γ]

/-- The conjugates of a homomorphism `σ` by all points of the group scheme, as a homomorphism to the
points with values in `R ⊗ H`: at the point `(t, g)` of `Spec R × G` it is `g⁻¹ * σ t * g`. -/
def conjugates (σ : Γ →* Points k H R) : Γ →* Points k H (R ⊗[k] H) :=
  (MulAut.conj (Torsor.universalPoint k H R)⁻¹).toMonoidHom.comp
    ((Points.map (Torsor.trivialStr k H R)).comp σ)

/-- The value of the conjugates at an element of the group. -/
theorem conjugates_apply (σ : Γ →* Points k H R) (γ : Γ) :
    conjugates σ γ = (Torsor.universalPoint k H R)⁻¹ *
      Points.map (Torsor.trivialStr k H R) (σ γ) * Torsor.universalPoint k H R := by
  simp [conjugates]

/-- The **point of a homomorphism** `σ` of the quotient stack `[Hom(Γ, G) / G]`: the trivial torsor
`Spec R × G` with the equivariant map `(t, g) ↦ g⁻¹ * σ t * g` to the representation variety. -/
def trivialPoint (σ : Γ →* Points k H R) : HomQuotientPoint k H Γ R :=
  ⟨⟨Torsor.trivial k H R, conjugates σ⟩, fun γ => by
    change Points.map (Torsor.trivialCoact k H R) (conjugates σ γ) = (Torsor.pointOuter R)⁻¹ *
      Points.map Algebra.TensorProduct.includeLeft (conjugates σ γ) * Torsor.pointOuter R
    rw [conjugates_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
      Torsor.map_trivialCoact_universalPoint, Torsor.map_includeLeft_universalPoint,
      Torsor.map_trivialCoact_map_trivialStr]
    group⟩

/-- A map of algebras that sends one homomorphism to another gives a map of their points. -/
theorem isHom_trivialPoint (f : R →ₐ[k] S) (σ : Γ →* Points k H R) (τ : Γ →* Points k H S)
    (h : ∀ γ, Points.map f (σ γ) = τ γ) :
    HomQuotientPoint.IsHom f (trivialPoint σ) (trivialPoint τ)
      (Algebra.TensorProduct.map f (AlgHom.id k H)) := by
  refine ⟨⟨fun r => ?_, fun b => ?_⟩, fun γ => ?_⟩
  · exact Algebra.TensorProduct.map_tmul f (AlgHom.id k H) r 1
  · change Torsor.trivialCoact k H S (Algebra.TensorProduct.map f (AlgHom.id k H) b) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (AlgHom.id k H)
        (Torsor.trivialCoact k H R b)
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul r h =>
      rw [Algebra.TensorProduct.map_tmul, Torsor.trivialCoact_tmul, Torsor.trivialCoact_tmul,
        AlgHom.id_apply]
      induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  · change Points.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (conjugates σ γ) =
      conjugates τ γ
    have h₁ : Points.map (Algebra.TensorProduct.map f (AlgHom.id k H))
        (Torsor.universalPoint k H R) = Torsor.universalPoint k H S :=
      Points.ext fun h => by simp [Torsor.universalPoint]
    have h₂ : (Algebra.TensorProduct.map f (AlgHom.id k H)).comp (Torsor.trivialStr k H R) =
        (Torsor.trivialStr k H S).comp f :=
      Algebra.TensorProduct.map_comp_includeLeft _ _
    rw [conjugates_apply, conjugates_apply, map_mul, map_mul, map_inv, ← h, h₁, ← Points.map_comp,
      h₂, Points.map_comp]

/-- The coaction on the functions on the torsor of a point is a map from the point to the point of
its homomorphism, over the functions on the torsor. -/
theorem isHom_coact (y : HomQuotientPoint k H Γ R) :
    HomQuotientPoint.IsHom y.torsor.str y (trivialPoint y.rep) y.torsor.coact := by
  refine ⟨⟨fun r => y.torsor.coact_str r, fun b => ?_⟩, fun γ => ?_⟩
  · change Torsor.trivialCoact k H y.torsor.carrier (y.torsor.coact b) =
      Algebra.TensorProduct.map y.torsor.coact (AlgHom.id k H) (y.torsor.coact b)
    refine (TensorProduct.assoc k y.torsor.carrier H H).injective ?_
    refine Eq.trans ?_ (y.torsor.coassoc b).symm
    exact LinearEquiv.apply_symm_apply _ _
  · exact (y.2 γ).trans (conjugates_apply y.rep γ).symm

end Published5
