/-
Bordism models of the compact orientable surfaces of finite type.
-/
import Canon.Lemmas.Bordism.ComponentCount
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Surface.DiscTheorem

/-!
# Compact surfaces of finite type as smooth bordisms

A compact orientable surface of genus `g` with `n` boundary circles (`Surface.IsOfType S g n 0`)
is, up to homeomorphism, the carrier of a smooth oriented two-dimensional bordism from the empty
one-manifold to the disjoint union of `n` circles.  The bordism is a representative of the
handled spider `BordismB.hspider g (n - 1)` if `n > 0`, and of the closed surface
`BordismB.closedSurface g` if `n = 0`: both classes are connected of genus `g`, the
classification `BordismB.isTyped` computes the type of their representatives, and the type
determines the surface (`Surface.nonempty_homeomorph_of_isOfType`).

## Main results

* `BordismB.isOfType_carrier_of_connectedSpace`: a connected two-dimensional bordism `W` from
  `M` to `N` has the type `(genus W c, m + n, 0)`, with `m` and `n` the numbers of circles of
  `M` and of `N`.
* `Surface.IsOfType.exists_bordism_tensorPow`: a surface of type `(g, n, 0)` is homeomorphic to
  the carrier of a connected bordism from the empty manifold to `n` circles whose component has
  genus `g`.
* `Surface.IsOfType.exists_bordism`: the same, keeping only the homeomorphism.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 1}

/-- A bordism with exactly one component is connected. -/
theorem connectedSpace_of_card_connectedComponents_eq_one (W : BordismB M N)
    (h : Fintype.card (ConnectedComponents W.carrier) = 1) : ConnectedSpace W.carrier := by
  obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 h
  obtain ⟨x₀, -⟩ := ConnectedComponents.surjective_coe c₀
  have : PreconnectedSpace W.carrier :=
    preconnectedSpace_iff_connectedComponent.2 fun x => Set.eq_univ_of_forall fun y =>
      ConnectedComponents.coe_eq_coe'.1 ((hc₀ _).trans (hc₀ _).symm)
  exact ⟨⟨x₀⟩⟩

/-- In a connected two-dimensional bordism every circle of the two ends lies in the only
component. -/
theorem endCount_of_connectedSpace (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) :
    endCount W c = Fintype.card (ConnectedComponents M.carrier) +
      Fintype.card (ConnectedComponents N.carrier) := by
  rw [endCount, ← Fintype.card_sum, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun e => Subsingleton.elim _ _)

/-- A connected two-dimensional bordism is a compact orientable surface of finite type: its
genus is the genus of its component, and it has one boundary circle for each circle of its two
ends. -/
theorem isOfType_carrier_of_connectedSpace (W : BordismB M N) [ConnectedSpace W.carrier]
    (c : ConnectedComponents W.carrier) :
    Surface.IsOfType W.carrier (genus W c)
      (Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents N.carrier)) 0 := by
  have hfib : (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = Set.univ :=
    Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
  have h := isTyped W c
  rw [endCount_of_connectedSpace] at h
  exact h.of_homeomorph ((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ W.carrier))

/-- There is a connected class of genus `g` from the empty one-manifold to `n` circles: the
closed surface if `n = 0`, a handled spider otherwise. -/
theorem exists_hom_compCount_eq_one_genusSum_eq (g n : ℕ) :
    ∃ f : 𝟙_ (ClosedOrientedManifold 1) ⟶ BraidRep.tensorPow circle n,
      Hom.compCount f = 1 ∧ Hom.genusSum f = g := by
  cases n with
  | zero => exact ⟨closedSurface g, compCount_closedSurface g, genusSum_closedSurface g⟩
  | succ k => exact ⟨hspider g k, compCount_hspider g k, genusSum_hspider g k⟩

end BordismB

namespace Surface

open BordismB ClosedOrientedManifold

variable {S : Type*} [TopologicalSpace S] {g n : ℕ}

/-- **Bordism models of the surfaces of finite type.**  A compact orientable surface of genus
`g` with `n` boundary circles is homeomorphic to the carrier of a connected smooth oriented
bordism from the empty one-manifold to the disjoint union of `n` circles, whose component has
genus `g`. -/
theorem IsOfType.exists_bordism_tensorPow (hS : IsOfType S g n 0) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n),
      ConnectedSpace W.carrier ∧ (∀ c, genus W c = g) ∧ Nonempty (W.carrier ≃ₜ S) := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_hom_compCount_eq_one_genusSum_eq g n
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [Hom.compCount_mk] at hf₁
  rw [Hom.genusSum_mk] at hf₂
  have hconn : ConnectedSpace W.carrier := connectedSpace_of_card_connectedComponents_eq_one W hf₁
  have hgenus : ∀ c, genus W c = g := fun c => by
    rw [← hf₂]
    exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm
  refine ⟨W, hconn, hgenus, ?_⟩
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)
  rw [hgenus, card_circles_unit, card_circles_tensorPow_circle, Nat.zero_add] at h
  exact nonempty_homeomorph_of_isOfType h hS

/-- A compact orientable surface of finite type is homeomorphic to the carrier of a smooth
oriented two-dimensional bordism with empty incoming end. -/
theorem IsOfType.exists_bordism (hS : IsOfType S g n 0) :
    ∃ (N : ClosedOrientedManifold 1) (W : BordismB (ClosedOrientedManifold.empty 1) N),
      Nonempty (W.carrier ≃ₜ S) := by
  obtain ⟨W, -, -, h⟩ := hS.exists_bordism_tensorPow
  exact ⟨_, W, h⟩

end Surface
