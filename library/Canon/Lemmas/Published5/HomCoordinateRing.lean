/-
The universal property of the ring of functions on a representation variety.
-/
import Canon.Published5.HomCoordinateRing

/-!
# The universal homomorphism of a representation variety

The ring of functions on the representation variety `Hom(Γ, G)` carries a universal homomorphism
from `Γ` to the points of `G`, and every other homomorphism is its image under an evaluation.

## Main results

* `Published5.HomCoordinateRing.universal`: the universal homomorphism.
* `Published5.HomCoordinateRing.eval ρ`: the evaluation of functions at a homomorphism `ρ`.
* `Published5.HomCoordinateRing.map_eval_universal`: `ρ` is the image of the universal
  homomorphism under the evaluation at `ρ`.
* `Published5.HomCoordinateRing.algHom_ext`: a map out of the ring of functions is determined by
  the image of the universal homomorphism.
-/

open AffineGroup

universe u

noncomputable section

namespace Published5.HomCoordinateRing

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]

/-- The function given by a polynomial in the coordinates. -/
def mk : MvPolynomial (Γ × H) k →ₐ[k] HomCoordinateRing k H Γ :=
  Ideal.Quotient.mkₐ k (vanishingIdeal k H Γ)

/-- Two polynomials in the coordinates are the same function when they take the same value at
every homomorphism. -/
theorem mk_eq_mk_iff {p q : MvPolynomial (Γ × H) k} :
    mk p = mk q ↔ ∀ (R : CommAlgCat.{u} k) (ρ : Γ →* Points k H R),
      MvPolynomial.aeval (fun x : Γ × H => (ρ x.1).hom x.2) p =
        MvPolynomial.aeval (fun x : Γ × H => (ρ x.1).hom x.2) q := by
  refine (Ideal.Quotient.eq (I := vanishingIdeal k H Γ)).trans ?_
  simp only [vanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Coordinates are additive in the function on the group scheme. -/
theorem coordinate_apply_add (γ : Γ) (a b : H) :
    (coordinate γ (a + b) : HomCoordinateRing k H Γ) = coordinate γ a + coordinate γ b := by
  change mk (MvPolynomial.X (γ, a + b)) = mk (MvPolynomial.X (γ, a)) + mk (MvPolynomial.X (γ, b))
  rw [← map_add, mk_eq_mk_iff]
  simp

/-- Coordinates are linear in the function on the group scheme. -/
theorem coordinate_apply_smul (γ : Γ) (c : k) (a : H) :
    (coordinate γ (c • a) : HomCoordinateRing k H Γ) = c • coordinate γ a := by
  change mk (MvPolynomial.X (γ, c • a)) = c • mk (MvPolynomial.X (γ, a))
  rw [← map_smul, mk_eq_mk_iff]
  simp

/-- The coordinate of the function one is one. -/
@[simp]
theorem coordinate_apply_one (γ : Γ) : (coordinate γ 1 : HomCoordinateRing k H Γ) = 1 := by
  change mk (MvPolynomial.X (γ, 1)) = 1
  rw [← map_one (mk (k := k) (H := H) (Γ := Γ)), mk_eq_mk_iff]
  simp

/-- Coordinates are multiplicative in the function on the group scheme. -/
theorem coordinate_apply_mul (γ : Γ) (a b : H) :
    (coordinate γ (a * b) : HomCoordinateRing k H Γ) = coordinate γ a * coordinate γ b := by
  change mk (MvPolynomial.X (γ, a * b)) = mk (MvPolynomial.X (γ, a)) * mk (MvPolynomial.X (γ, b))
  rw [← map_mul, mk_eq_mk_iff]
  simp

/-- The coordinates at an element of the group are a point of the group scheme. -/
def point (γ : Γ) : Points k H (HomCoordinateRing k H Γ) :=
  Points.of <| AlgHom.ofLinearMap ⟨⟨coordinate γ, coordinate_apply_add γ⟩, coordinate_apply_smul γ⟩
    (coordinate_apply_one γ) (coordinate_apply_mul γ)

/-- The coordinates are compatible with the multiplication of the group. -/
theorem point_mul (γ δ : Γ) : (point (γ * δ) : Points k H (HomCoordinateRing k H Γ)) =
    point γ * point δ := by
  ext a
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) a)
  have hr : ∀ {R : Type u} [CommRing R] [Algebra k R] (g h : Points k H R),
      (g * h).hom a = ∑ i ∈ s, g.hom i.1 * h.hom i.2 := by
    intro R _ _ g h
    rw [Points.mul_hom]
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.hom h.hom
      (Coalgebra.comul (R := k) a)) = _
    rw [hs]
    simp
  rw [hr]
  change mk (MvPolynomial.X (γ * δ, a)) =
    ∑ i ∈ s, mk (MvPolynomial.X (γ, i.1)) * mk (MvPolynomial.X (δ, i.2))
  simp only [← map_mul, ← map_sum]
  rw [mk_eq_mk_iff]
  intro R ρ
  simp only [MvPolynomial.aeval_X, map_mul, map_sum, hr]

/-- The **universal homomorphism** from `Γ` to the points of `Spec H` with values in the functions
on the representation variety: it sends `γ` to the point `h ↦ (ρ ↦ h (ρ γ))`. -/
def universal : Γ →* Points k H (HomCoordinateRing k H Γ) :=
  MonoidHom.mk' point point_mul

/-- The universal homomorphism is given by the coordinates. -/
@[simp]
theorem universal_hom_apply (γ : Γ) (h : H) :
    (universal (k := k) γ).hom h = coordinate γ h :=
  rfl

/-- The **evaluation** of the functions on the representation variety at a homomorphism `ρ` from
`Γ` to the points of `Spec H` with values in `R`. -/
def eval (ρ : Γ →* Points k H R) : HomCoordinateRing k H Γ →ₐ[k] R :=
  Ideal.Quotient.liftₐ (vanishingIdeal k H Γ)
    (MvPolynomial.aeval fun x : Γ × H => (ρ x.1).hom x.2) fun p hp => by
      simp only [vanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker] at hp
      exact hp (CommAlgCat.of k R) ρ

/-- The value of a coordinate function. -/
@[simp]
theorem eval_coordinate (ρ : Γ →* Points k H R) (γ : Γ) (h : H) :
    eval ρ (coordinate γ h) = (ρ γ).hom h :=
  MvPolynomial.aeval_X _ (γ, h)

/-- Every homomorphism is the image of the universal one under the evaluation at it. -/
@[simp]
theorem map_eval_universal (ρ : Γ →* Points k H R) (γ : Γ) :
    Points.map (eval ρ) (universal γ) = ρ γ :=
  Points.ext fun h => eval_coordinate ρ γ h

/-- Maps out of the ring of functions are equal when they agree on the universal
homomorphism. -/
theorem algHom_ext {f g : HomCoordinateRing k H Γ →ₐ[k] R}
    (h : ∀ γ : Γ, Points.map f (universal γ) = Points.map g (universal γ)) : f = g := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
  exact AlgHom.congr_fun (congrArg Points.hom (h x.1)) x.2

end Published5.HomCoordinateRing
