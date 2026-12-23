import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Developing an isomorphism of boundary path structures

An isomorphism of boundary path structures lifts to the simply connected coverings: the points
over the boundary go to points over the boundary, transport along paths corresponds, and deck
elements go to deck elements by an injective homomorphism.

## Main results

* `IsQuotientCoveringMap.eq_map_of_monodromy_eq`
* `Canon.BoundaryPathIso.exists_developing`
-/

noncomputable section

open Function Topology
open Path.Homotopic (Quotient)

/-- Over a simply connected covering a class of paths is given by where it carries one point. -/
theorem IsQuotientCoveringMap.eq_map_of_monodromy_eq {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    [SimplyConnectedSpace E] {x y : X} {γ : Quotient x y} {e : p ⁻¹' {x}} {e' : p ⁻¹' {y}}
    (h : hp.isCoveringMap.monodromy γ e = e') :
    γ = ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.1 e'.1)).map ⟨p,
      hp.continuous⟩).cast
      e.2.symm e'.2.symm := by
  subst h
  rw [Subsingleton.elim (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.1 _))
    (hp.isCoveringMap.liftPathQuotient γ e), hp.isCoveringMap.map_liftPathQuotient γ e]
  exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

namespace Canon

variable {A A' X X' E E' G G' : Type*} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E] [TopologicalSpace E']
  [Group G] [Group G'] [MulAction G E] [MulAction G' E']
  {i : C(A, X)} {i' : C(A', X')} {b : C(A, A')}

/-- An isomorphism of boundary path structures develops into simply connected coverings. -/
theorem BoundaryPathIso.exists_developing [SimplyConnectedSpace E] [SimplyConnectedSpace E']
    [Nonempty A] (Θ : BoundaryPathIso i i' b) {p : E → X} {p' : E' → X'}
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G') :
    ∃ (F : ∀ u, p ⁻¹' {i u} → p' ⁻¹' {i' (b u)}) (ψ : G →* G'), Injective ψ ∧
      (∀ u g w, F u (hp.toPermFiber _ g w) = hp'.toPermFiber _ (ψ g) (F u w)) ∧
      ∀ u v w γ, F v (hp.isCoveringMap.monodromy γ w) =
        hp'.isCoveringMap.monodromy (Θ.toEquiv u v γ) (F u w) := by
  obtain ⟨u₀⟩ := ‹Nonempty A›
  obtain ⟨e₀, he₀⟩ := hp.surjective (i u₀)
  obtain ⟨f₀, hf₀⟩ := hp'.surjective (i' (b u₀))
  let w₀ : p ⁻¹' {i u₀} := ⟨e₀, he₀⟩
  let y₀ : p' ⁻¹' {i' (b u₀)} := ⟨f₀, hf₀⟩
  let c : ∀ u, p ⁻¹' {i u} → Quotient (i u₀) (i u) := fun u w =>
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ w.1)).map ⟨p, hp.continuous⟩).cast
      he₀.symm w.2.symm
  have hc : ∀ u w, hp.isCoveringMap.monodromy (c u w) w₀ = w := fun u w =>
    hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath e₀ w.1))
      ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  let F : ∀ u, p ⁻¹' {i u} → p' ⁻¹' {i' (b u)} := fun u w =>
    hp'.isCoveringMap.monodromy (Θ.toEquiv u₀ u (c u w)) y₀
  have hF : ∀ u v w γ, F v (hp.isCoveringMap.monodromy γ w) =
      hp'.isCoveringMap.monodromy (Θ.toEquiv u v γ) (F u w) := fun u v w γ => by
    have e : c v (hp.isCoveringMap.monodromy γ w) = (c u w).trans γ :=
      (hp.eq_map_of_monodromy_eq (e := w₀)
        ((hp.isCoveringMap.monodromy_trans_apply _ _ _).trans
          (congrArg (hp.isCoveringMap.monodromy γ) (hc u w)))).symm
    simp only [F, e, Θ.map_trans, IsCoveringMap.monodromy_trans_apply]
  have hbase : F u₀ w₀ = y₀ := by
    have e : c u₀ w₀ = .refl _ :=
      (hp.eq_map_of_monodromy_eq (congrFun hp.isCoveringMap.monodromy_refl w₀)).symm
    simp only [F, e, Θ.map_refl]
    exact congrFun hp'.isCoveringMap.monodromy_refl y₀
  choose σ hσ using fun g =>
    hp'.exists_toPermFiber_eq y₀ (F u₀ (hp.toPermFiber _ g w₀))
  have hequiv : ∀ u g w, F u (hp.toPermFiber _ g w) = hp'.toPermFiber _ (σ g) (F u w) :=
    fun u g w => by
      calc F u (hp.toPermFiber _ g w)
          = F u (hp.isCoveringMap.monodromy (c u w) (hp.toPermFiber _ g w₀)) := by
            rw [hp.monodromy_toPermFiber, hc]
        _ = _ := by
            rw [hF, ← hσ g, hp'.monodromy_toPermFiber]
  have hmul : ∀ g h, σ (g * h) = σ g * σ h := fun g h =>
    hp'.toPermFiber_ext _ y₀ <| by
      rw [map_mul, Equiv.Perm.mul_apply, hσ, hσ, ← hequiv, map_mul, Equiv.Perm.mul_apply]
  refine ⟨F, MonoidHom.mk' σ hmul, (injective_iff_map_eq_one _).2 fun g hg => ?_, hequiv, hF⟩
  have h₁ : F u₀ (hp.toPermFiber _ g w₀) = y₀ := by
    rw [← hσ g, show σ g = 1 from hg, map_one, Equiv.Perm.one_apply]
  have h₂ : Θ.toEquiv u₀ u₀ (c u₀ (hp.toPermFiber _ g w₀)) = Θ.toEquiv u₀ u₀ (.refl _) := by
    rw [Θ.map_refl, hp'.eq_map_of_monodromy_eq h₁,
      hp'.eq_map_of_monodromy_eq (congrFun hp'.isCoveringMap.monodromy_refl y₀)]
    rfl
  have h₃ := hc u₀ (hp.toPermFiber _ g w₀)
  rw [(Θ.toEquiv u₀ u₀).injective h₂, hp.isCoveringMap.monodromy_refl] at h₃
  exact hp.toPermFiber_ext _ w₀ (by rw [← h₃, map_one]; rfl)

end Canon
