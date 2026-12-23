/-
The intersection of two connected open sets covering a space without classes of degree one.
-/
import Canon.Lemmas.SingularCohomology.Connecting
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The intersection of two sets covering a space without first cohomology

If two path-connected open sets cover a space without classes of degree one, over a nonzero ring,
their intersection is connected: the indicator of a clopen part would be connected by
Mayer–Vietoris to the zero class, so would be constant.

## Main results

* `AlgebraicTopology.isPreconnected_inter_of_subsingleton`: the intersection is connected.
-/

open Set

noncomputable section

namespace AlgebraicTopology

/-- **The intersection is connected** when two path-connected open sets cover a space without
classes of degree one. -/
theorem isPreconnected_inter_of_subsingleton (R : Type) [CommRing R] [Nontrivial R] {X : Type}
    [TopologicalSpace X] [Subsingleton (singularCohomologyB R X R (0 + 1))] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) : IsPreconnected (U ∩ V) := by
  classical
  refine isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_clopen.2 fun s hs => ?_)
  let f : ↥(U ∩ V) → R := fun x => if x ∈ s then 1 else 0
  have hf : ∀ x y : ↥(U ∩ V), Joined x y → f x = f y := fun x y ⟨p⟩ => by
    have : p ⁻¹' s = univ ∨ p ⁻¹' s = ∅ :=
      (isClopen_iff.1 (hs.preimage p.continuous)).symm
    rcases this with e | e
    · have hx : p 0 ∈ s := show (0 : unitInterval) ∈ p ⁻¹' s from e.ge (mem_univ _)
      have hy : p 1 ∈ s := show (1 : unitInterval) ∈ p ⁻¹' s from e.ge (mem_univ _)
      rw [p.source] at hx; rw [p.target] at hy
      simp [f, hx, hy]
    · have hx : p 0 ∉ s := fun h => e.le (show (0 : unitInterval) ∈ p ⁻¹' s from h)
      have hy : p 1 ∉ s := fun h => e.le (show (1 : unitInterval) ∈ p ⁻¹' s from h)
      rw [p.source] at hx; rw [p.target] at hy
      simp [f, hx, hy]
  let c := (singularCocyclesZeroEquiv R ↥(U ∩ V) R).symm (ZerothHomotopy.lift f fun x y p =>
    hf x y ⟨p⟩)
  have hc : ∀ x, c.1 (SingularSimplex.vertexAt x) = f x := fun x => by
    have h := congrFun ((singularCocyclesZeroEquiv R ↥(U ∩ V) R).apply_symm_apply
      (ZerothHomotopy.lift f fun x y p => hf x y ⟨p⟩)) (ZerothHomotopy.mk x)
    exact h
  obtain ⟨γ, hγ⟩ := IsMayerVietorisLift.exists_left hU hV hUV
    (Submodule.Quotient.mk c : singularCohomologyB R ↥(U ∩ V) R 0)
  rw [Subsingleton.elim γ 0] at hγ
  obtain ⟨α, β, h⟩ := hγ.exists_of_eq_zero
  obtain ⟨p, rfl⟩ := singularCohomologyB.exists_mk_eq α
  obtain ⟨q, rfl⟩ := singularCohomologyB.exists_mk_eq β
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, ← singularCohomologyB.mk_add] at h
  have h' := mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
  have hconst : ∀ {T : Set X}, IsPathConnected T → ∀ r : singularCocyclesB R ↥T R 0, ∀ x y : ↥T,
      r.1 (SingularSimplex.vertexAt x) = r.1 (SingularSimplex.vertexAt y) := fun hT r x y =>
    mem_singularCocycles_zero_iff.1 r.2 x y ((hT.joinedIn x x.2 y y.2).joined_subtype)
  have hval : ∀ x : ↥(U ∩ V), f x = p.1 (SingularSimplex.vertexAt ⟨x.1, x.2.1⟩) +
      q.1 (SingularSimplex.vertexAt ⟨x.1, x.2.2⟩) := fun x => by
    rw [← hc x]
    exact (sub_eq_zero.1 (congrFun h' (SingularSimplex.vertexAt x))).symm
  by_contra! hne
  obtain ⟨⟨x, hx⟩, hne'⟩ := And.intro hne.1 hne.2
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hne'
  have e := hval x
  rw [hconst hUc p ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩, hconst hVc q ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩, ← hval y] at e
  simp [f, hx, hy] at e

end AlgebraicTopology

end
