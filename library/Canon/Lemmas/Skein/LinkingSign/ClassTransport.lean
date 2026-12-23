/-
The class modulo 2 of a framed link, through path transports.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Skein.LinkingSign.ModTwoClass

/-!
# The class modulo 2 of a framed link, through path transports

A path transport on a space `X` with values in a commutative group has a value on every free
loop: the transport of the loop run from any of its points.  The holonomy of the transport at a
base point sends every element representing the free loop to the inverse of this value.

For a framed link `L` in a connected manifold `M` and a path transport `ρ` with values in
`{1, -1}`, the value on `L` of the character given by the holonomy of `ρ` is therefore the
product of the transports of the core curves of `L`.  Every character is such a holonomy, so
the class modulo 2 of `L` is `1` exactly when every path transport with values in `{1, -1}` has
the product `1` on the core curves.

## Main results

* `PathTransport.holonomyHom_of_representsLoop`: the holonomy on an element representing a free
  loop.
* `PathTransport.exists_holonomyHom_eq_units`: every character modulo 2 of a path-connected
  space is the holonomy of a path transport.
* `Skein.FramedLink.HasCores.characterValue_holonomyHom`: the value of a holonomy on a framed
  link.
* `Skein.FramedLink.HasCores.modTwoClass_eq_one_iff_forall_pathTransport`: a framed link is
  null-homologous modulo 2 exactly when every path transport with values in `{1, -1}` has the
  product `1` on its core curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace PathTransport

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **The holonomy of a path transport on a free loop.**  For a path transport with values in a
commutative group, the holonomy at `x` of an element of `π₁(X, x)` representing the free loop
`c` is the inverse of the transport of the loop `t ↦ c (exp (2πit))`. -/
theorem holonomyHom_of_representsLoop {G : Type*} [CommGroup G] (τ : PathTransport X G) {x : X}
    {g : FundamentalGroup X x} {c : C(Circle, X)} (h : FundamentalGroup.RepresentsLoop g c) :
    τ.holonomyHom x g = (τ.toFun (FundamentalGroup.circleLoop c))⁻¹ := by
  obtain ⟨q, hq⟩ := h
  induction g using Quotient.inductionOn with
  | _ p =>
    have hq' : Path.Homotopic.Quotient.mk (q.symm.trans (p.trans q)) =
        Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c) := hq
    have hh := τ.map_homotopic (Path.Homotopic.Quotient.exact hq')
    rw [τ.map_trans, τ.map_trans, τ.toFun_symm, inv_mul_cancel_comm_assoc] at hh
    change (τ.toFun p)⁻¹ = _
    rw [hh]

/-- **Every character modulo 2 is a holonomy.**  On a path-connected space every homomorphism
from the fundamental group at `x` to `{1, -1}` is the holonomy at `x` of a path transport. -/
theorem exists_holonomyHom_eq_units [PathConnectedSpace X] (x : X)
    (α : FundamentalGroup X x →* ℤˣ) : ∃ τ : PathTransport X ℤˣ, τ.holonomyHom x = α := by
  let β : FundamentalGroup X x →* ℤˣᵐᵒᵖ :=
    (MulOpposite.opMulEquiv (M := ℤˣ)).toMonoidHom.comp α
  refine ⟨ofMonoidHom β, ((eq_holonomyHom_iff _ α).2 fun p => ?_).symm⟩
  change α _ = (loopValue β _)⁻¹
  rw [loopValue_trans, loopValue_trans, loopValue_symm, mul_inv_cancel_comm_assoc,
    Int.units_inv_eq_self]
  rfl

end PathTransport

namespace Skein.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]

/-- **The value of a holonomy on a framed link.**  For a path transport `ρ` with values in
`{1, -1}` on a connected manifold, the value on a framed link of the character given by the
holonomy of `ρ` is the product of the transports of the core curves of the link. -/
theorem HasCores.characterValue_holonomyHom {L : FramedLink I M} {n : ℕ}
    {c : Fin n → C(Circle, M)} (hc : L.HasCores c) (x : M) (ρ : PathTransport M ℤˣ) :
    L.characterValue x (ρ.holonomyHom x) =
      ∏ i, ρ.toFun (FundamentalGroup.circleLoop (c i)) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
  rw [hc.characterValue_eq hγ]
  exact Finset.prod_congr rfl fun i _ => by
    rw [ρ.holonomyHom_of_representsLoop (hγ i), Int.units_inv_eq_self]

/-- **Null-homologous modulo 2, through path transports.**  The class modulo 2 of a framed link
in a connected manifold is `1` exactly when every path transport with values in `{1, -1}` has
the product `1` on the core curves of the link. -/
theorem HasCores.modTwoClass_eq_one_iff_forall_pathTransport {L : FramedLink I M} {n : ℕ}
    {c : Fin n → C(Circle, M)} (hc : L.HasCores c) (x : M) :
    L.modTwoClass x = 1 ↔
      ∀ ρ : PathTransport M ℤˣ, ∏ i, ρ.toFun (FundamentalGroup.circleLoop (c i)) = 1 := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  rw [FramedLink.modTwoClass_eq_one_iff]
  constructor
  · intro h ρ
    rw [← hc.characterValue_holonomyHom x ρ]
    exact h _
  · intro h α
    obtain ⟨ρ, rfl⟩ := PathTransport.exists_holonomyHom_eq_units x α
    rw [hc.characterValue_holonomyHom x ρ]
    exact h ρ

end Skein.FramedLink
