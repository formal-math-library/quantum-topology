/-
The covering of a compact surface that belongs to the kernel of a surjection of its fundamental
group onto a group.
-/
import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Surface.KernelCovering.Basic

/-!
# The covering of a surface for the kernel of a homomorphism

A surface of type `(g, n, p)` is a connected topological surface with boundary, so it is
path-connected, locally path-connected and semilocally simply connected, and its coverings are
classified by its fundamental group.

* `Surface.IsOfType.pathConnectedSpace`, `Surface.IsOfType.locallyPathConnectedSpace`,
  `Surface.IsOfType.semilocallySimplyConnected`: the three properties.
* `Surface.IsOfType.exists_covering_of_surjective`: a homomorphism of the fundamental group onto
  a group `Q` is the holonomy of a connected quotient covering map for an action of `Q`, whose
  total space has the kernel as fundamental group.
-/

universe u v

namespace Surface.IsOfType

variable {S : Type u} [TopologicalSpace S] {g n p : ℕ}

/-- A surface of type `(g, n, p)` is semilocally simply connected. -/
theorem semilocallySimplyConnected (hS : IsOfType S g n p) : SemilocallySimplyConnected S :=
  hS.isTopologicalManifold.semilocallySimplyConnected

/-- **The covering of a kernel.**  Over a surface of type `(g, n, p)`, a homomorphism `β` of the
fundamental group at `x` onto a group `Q` is the holonomy of a quotient covering map `q : E → S`
for an action of `Q` with `E` path-connected, and `q` identifies the fundamental group of `E` at
a point `e` over `x` with the kernel of `β`: the class of a loop goes to the class of its
image. -/
theorem exists_covering_mulEquiv_ker (hS : IsOfType S g n p) (x : S) {Q : Type v} [Group Q]
    (β : FundamentalGroup S x →* Q) (hβ : Function.Surjective β) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction Q E) (q : E → S)
      (hq : IsQuotientCoveringMap q Q) (e : q ⁻¹' {x})
      (hx : (⟨q, hq.continuous⟩ : C(E, S)) e.1 = x) (φ : FundamentalGroup E e.1 ≃* β.ker),
      PathConnectedSpace E ∧
      ∀ γ, (φ γ : FundamentalGroup S x) = FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ hx γ :=
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker hS.semilocallySimplyConnected x β hβ

/-- Over a surface of type `(g, n, p)`, a homomorphism `β` of the fundamental group onto a group
`Q` is the holonomy of a connected quotient covering map for an action of `Q` whose total space
has fundamental group the kernel of `β`. -/
theorem exists_covering_of_surjective (hS : IsOfType S g n p) (x : S) {Q : Type v} [Group Q]
    (β : FundamentalGroup S x →* Q) (hβ : Function.Surjective β) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction Q E) (q : E → S) (e : E),
      IsQuotientCoveringMap q Q ∧ ConnectedSpace E ∧ q e = x ∧
      Nonempty (FundamentalGroup E e ≃* β.ker) := by
  obtain ⟨E, tE, aE, q, hq, e, -, φ, hE, -⟩ := hS.exists_covering_mulEquiv_ker x β hβ
  exact ⟨E, tE, aE, q, e.1, hq, inferInstance, e.2, ⟨φ⟩⟩

end Surface.IsOfType
