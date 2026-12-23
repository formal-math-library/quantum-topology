/-
Transports and homomorphisms of fundamental groups.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain

/-!
# Transports from homomorphisms

The loops closed up along chosen paths are a transport with values in the fundamental group, and
every transport with values in a commutative group is the image of it under the homomorphism on
loops, up to its values on the chosen paths.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.closedUpTransport`, `loopValueHom`, `toFun_eq_loopValueHom`,
  `loopValueHom_map_closedUpTransport`.
-/

open Goldman MulOpposite

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The loops closed up along chosen paths, inverted, as a transport. -/
def closedUpTransport (q : ∀ y, Path x y) : PathTransport X (FundamentalGroup X x) where
  toFun γ := (closedUp q γ)⁻¹
  map_trans {a b e} γ γ' := by
    rw [← mul_inv_rev, inv_inj, closedUp, closedUp, closedUp, FundamentalGroup.mul_def]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
      (Path.Homotopic.Quotient.mk (q b)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  map_homotopic {a b γ γ'} h := by
    rw [closedUp, closedUp, Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.refl (q a)).hcomp
      (h.hcomp (Path.Homotopic.refl (q b).symm)))]

variable {A : Type} [CommGroup A]

/-- The values of a transport on the loops at a point, inverted. -/
def loopValueHom (σ : PathTransport X A) (x : X) : FundamentalGroup X x →* A :=
  (σ.loopHom x).comp (MulEquiv.inv' _).toMonoidHom

theorem loopValueHom_mk (σ : PathTransport X A) (γ : Path x x) :
    loopValueHom σ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (σ.toFun γ)⁻¹ := by
  rw [← σ.loopHom_apply γ, ← map_inv]
  rfl

/-- **A transport is given by its homomorphism on loops and its values on the chosen paths.** -/
theorem toFun_eq_loopValueHom (σ : PathTransport X A) (q : ∀ y, Path x y) {a b : X}
    (γ : Path a b) :
    σ.toFun γ = loopValueHom σ x ((closedUpTransport q).toFun γ) *
      (σ.toFun (q b) * (σ.toFun (q a))⁻¹) := by
  show _ = loopValueHom σ x (closedUp q γ)⁻¹ * _
  rw [map_inv, closedUp, loopValueHom_mk, inv_inv, σ.map_trans, σ.map_trans,
    PathTransport.toFun_symm]
  simp [mul_comm, mul_left_comm]

/-- The transport of a homomorphism has that homomorphism on loops. -/
theorem loopValueHom_map_closedUpTransport (q : ∀ y, Path x y) (c : FundamentalGroup X x →* A) :
    loopValueHom ((closedUpTransport q).map c) x = c := by
  refine MonoidHom.ext fun p => ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine (loopValueHom_mk _ γ).trans ?_
  show (c (closedUp q γ)⁻¹)⁻¹ = _
  have h : closedUp q γ = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q x)))⁻¹ *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q x)) := by
    rw [closedUp, FundamentalGroup.inv_def, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [h, map_inv, inv_inv, map_mul, map_mul, map_inv, mul_comm _ (c _), mul_inv_cancel_left]

omit [CommGroup A] in
/-- The value on a path depends only on its points. -/
theorem toFun_congr {G : Type} [Group G] (σ : PathTransport X G) {a b a' b' : X} (γ : Path a b)
    (γ' : Path a' b') (h : ∀ t, γ t = γ' t) : σ.toFun γ = σ.toFun γ' := by
  obtain rfl : a = a' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : b = b' := by rw [← γ.target, ← γ'.target, h]
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

end LowDimensionalTopology.BoundarySign
