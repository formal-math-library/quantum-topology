/-
Group valued cocycles and homomorphisms of the fundamental group.
-/
import Canon.Lemmas.CassonGordon.Twisted.Complex
import Canon.Lemmas.TopologicalTheories.Rho.Transport

/-!
# Group valued cocycles of degree one

A group valued cocycle takes equal values on homotopic paths and multiplies on concatenation, so
on the loops at a point it is, up to inversion, a homomorphism of the fundamental group. On a path
connected space every homomorphism is obtained, over any given cocycle of a quotient group with a
section, and two cocycles with equal values on the loops differ by a function on the points that
is one at the base point.

## Main results

* `FarTopology.Rank.Linking.inducesHom_cocycleHom`: the homomorphism of a cocycle.
* `FarTopology.Rank.Linking.exists_gauge_of_eq_on_loops`: uniqueness.
* `FarTopology.Rank.Linking.exists_lift_inducesHom`: existence over a cocycle of a quotient.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex SingularCochain
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank.Linking

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
variable (ha : IsGroupCocycle a)
include ha

/-- The homomorphism of the fundamental group given by a cocycle: a class goes to the inverse of
the value on a loop of it. -/
def cocycleHom (x : X) : FundamentalGroup X x →* Γ where
  toFun p := Quotient.lift (s := Path.Homotopic.setoid x x) (fun γ => (a (ofPath γ))⁻¹)
    (fun _ _ h => congrArg Inv.inv ((isCocycle_of_isGroupCocycle ha).ofPath_eq_of_homotopic h))
    (FundamentalGroup.toPath p)
  map_one' := show (a (ofPath (Path.refl x)))⁻¹ = 1 by
    rw [(isCocycle_of_isGroupCocycle ha).ofPath_refl, inv_one]
  map_mul' p q := by
    rw [FundamentalGroup.mul_def]
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
    show Quotient.lift _ _ (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath q)
      (FundamentalGroup.toPath p)) = _
    rw [← hγ, ← hδ, ← Path.Homotopic.Quotient.mk_trans]
    show (a (ofPath (δ.trans γ)))⁻¹ = (a (ofPath γ))⁻¹ * (a (ofPath δ))⁻¹
    rw [(isCocycle_of_isGroupCocycle ha).ofPath_trans, mul_inv_rev]

/-- The value of that homomorphism on the class of a loop. -/
theorem cocycleHom_mk (x : X) (γ : Path x x) :
    cocycleHom ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (a (ofPath γ))⁻¹ :=
  rfl

/-- A cocycle induces its homomorphism. -/
theorem inducesHom_cocycleHom (x : X) : InducesHom a x (cocycleHom ha x) := fun γ => by
  rw [Rho.pathSimplex_eq_ofPath]
  exact (inv_inv (a (ofPath γ))).symm

/-- **Uniqueness.** On a path connected space two cocycles with the same values on the loops at a
point differ by a function on the points that is one at that point. -/
theorem exists_gauge_of_eq_on_loops [PathConnectedSpace X] {a' : singularCochain X Γ 1}
    (ha' : IsGroupCocycle a') (x : X) (h : ∀ γ : Path x x, a' (ofPath γ) = a (ofPath γ)) :
    ∃ g : X → Γ, g x = 1 ∧ ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      a' e = (g (toMap e (stdSimplex.vertex 0)))⁻¹ * a e *
        g (toMap e (stdSimplex.vertex 1)) := by
  let p : ∀ y : X, Path x y := fun y => PathConnectedSpace.somePath x y
  have hc := isCocycle_of_isGroupCocycle ha
  have hc' := isCocycle_of_isGroupCocycle ha'
  refine ⟨fun y => (a (ofPath (p y)))⁻¹ * a' (ofPath (p y)), by simp only [h, inv_mul_cancel],
    fun e => ?_⟩
  have h0 := h (((p _).trans (edgePath e)).trans (p _).symm)
  simp only [hc.ofPath_trans, hc.ofPath_symm, hc'.ofPath_trans, hc'.ofPath_symm, ofPath_edgePath,
    mul_inv_eq_iff_eq_mul] at h0
  rw [eq_inv_mul_iff_mul_eq.2 h0]
  group

omit ha in
/-- **Existence.** Over a cocycle `a` of a quotient group with a section, every homomorphism of
the fundamental group lying over that of `a` is induced by a cocycle lying over `a`. -/
theorem exists_lift_inducesHom [PathConnectedSpace X] (ha : IsGroupCocycle a) {Γ' : Type}
    [Group Γ'] (π : Γ' →* Γ) (s : Γ →* Γ') (hs : ∀ g, π (s g) = g) (x : X)
    (φ : FundamentalGroup X x →* Γ') (hφ : π.comp φ = cocycleHom ha x) :
    ∃ a' : singularCochain X Γ' 1, IsGroupCocycle a' ∧ (∀ e, π (a' e) = a e) ∧
      InducesHom a' x φ := by
  obtain ⟨b, hb, hbloop⟩ := Twisted.exists_cocycle_of_hom x φ
  have hπb : IsGroupCocycle fun e => π (b e) := Rho.isGroupCocycle_of_isCocycle fun t => by
    simp only [← map_mul, hb t]
  obtain ⟨g, hgx, hg⟩ := exists_gauge_of_eq_on_loops hπb ha x fun γ => by
    show a (ofPath γ) = π (b (ofPath γ))
    rw [hbloop, map_inv, ← MonoidHom.comp_apply, hφ]
    exact (inv_inv (a (ofPath γ))).symm
  refine ⟨Twisted.gauge (s ∘ g) b, Rho.isGroupCocycle_of_isCocycle (hb.gauge _), fun e => ?_,
    fun γ => ?_⟩
  · simp only [Twisted.gauge, Function.comp_apply, map_mul, map_inv, hs]
    exact (hg e).symm
  · rw [Rho.pathSimplex_eq_ofPath]
    simp [Twisted.gauge, toMap_ofPath, hgx, hbloop]

end FarTopology.Rank.Linking
