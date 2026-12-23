/-
The second Stiefel–Whitney class of a topological manifold, computed near the diagonal.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.TopManifold.SecondStiefelWhitney

/-!
# The second Stiefel–Whitney class near the diagonal

The second Stiefel–Whitney class of a manifold `M` can be computed in a neighbourhood of the
diagonal of `M × M`, from a map to another pair with a class that satisfies Thom's formula.

* `TopManifold.isSecondStiefelWhitneyClass_of_map`.
* `TopManifold.IsSecondStiefelWhitneyClass.map`: the class restricts along open embeddings.
-/

open AlgebraicTopology

namespace TopManifold

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The product with a cocycle commutes with maps of pairs. -/
theorem map_cupLeft (f : C(X, Y)) {S : Set X} {T : Set Y} (hf : Set.MapsTo f S T) {p : ℕ}
    (φ : singularCocyclesB (ZMod 2) Y (ZMod 2) p) (n : ℕ)
    (u : relativeCohomology (ZMod 2) Y (ZMod 2) T n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) (p + n) f hf (cupLeft φ T n u) =
      cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) p f φ) S n
        (relativeCohomology.map (ZMod 2) (ZMod 2) n f hf u) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (singularCochainMap_cochainCup f (LinearMap.mul (ZMod 2) (ZMod 2)) p n φ.1 ψ.1))

/-- Let `V` be a neighbourhood of the diagonal of `M × M` and `G : V → Y` a map that sends the pairs
of different points to `T`.  Suppose that a class `u` of `H^n(Y, T; ℤ/2)` satisfies `ψ ∪ u = Sq² u`,
that `G` pulls `ψ` back to the cocycle `φ` on the first factor, and that the restrictions of the
pull-back of `u` to the fibres are not zero.  Then `φ` represents the second Stiefel–Whitney class
of `M`. -/
theorem isSecondStiefelWhitneyClass_of_map {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {V : Set (M × M)} (hV : IsOpen V) (hΔ : Set.diagonal M ⊆ V) (G : C(↥V, Y)) {T : Set Y}
    (hG : Set.MapsTo G (Subtype.val ⁻¹' (Set.diagonal M)ᶜ) T)
    {ψ : singularCocyclesB (ZMod 2) Y (ZMod 2) 2} {φ : singularCocyclesB (ZMod 2) M (ZMod 2) 2}
    (hψ : singularCochainMap (ZMod 2) (ZMod 2) 2 G ψ.1 =
      singularCochainMap (ZMod 2) (ZMod 2) 2 (⟨fun p => p.1.1, by fun_prop⟩ : C(↥V, M)) φ.1)
    {u : relativeCohomology (ZMod 2) Y (ZMod 2) T n}
    (hu : cupLeft ψ T n u = steenrodSq 2 T (Nat.add_comm n 2) u)
    (hfib : ∀ x : M, ∃ (W : Type) (_ : TopologicalSpace W) (j : C(W, M)) (hj : ∀ y, (x, j y) ∈ V),
      ∀ hm : Set.MapsTo (G.comp ⟨fun y => ⟨(x, j y), hj y⟩, by fun_prop⟩) (j ⁻¹' {x}ᶜ) T,
        relativeCohomology.map (ZMod 2) (ZMod 2) n _ hm u ≠ 0) :
    IsSecondStiefelWhitneyClass n M (Submodule.Quotient.mk φ) := by
  let i : C(↥V, M × M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : ∀ k, Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) k i
      (Set.mapsTo_preimage i (Set.diagonal M)ᶜ)) := fun k =>
    relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) i Topology.IsEmbedding.subtypeVal _
      (by
        rw [show Set.range i = V from Subtype.range_coe, hV.interior_eq,
          isClosed_diagonal.isOpen_compl.interior_eq, Set.eq_univ_iff_forall]
        intro p
        by_cases hp : p ∈ Set.diagonal M
        · exact Or.inl (hΔ hp)
        · exact Or.inr hp) k _
  obtain ⟨v, hv⟩ := (hi n).2 (relativeCohomology.map (ZMod 2) (ZMod 2) n G hG u)
  refine ⟨v, fun x hx => ?_, φ, rfl, (hi (2 + n)).1 ?_⟩
  · obtain ⟨W, _, j, hj, h⟩ := hfib x
    let s : C(W, ↥V) := ⟨fun y => ⟨(x, j y), hj y⟩, by fun_prop⟩
    have hs : Set.MapsTo s (j ⁻¹' {x}ᶜ) (i ⁻¹' (Set.diagonal M)ᶜ) := fun y hy e => hy (Eq.symm e)
    let d : C(M, M × M) := ⟨fun y => (x, y), by fun_prop⟩
    have hd : Set.MapsTo d {x}ᶜ (Set.diagonal M)ᶜ := fun _ h e => h (Eq.symm e)
    have hx' : relativeCohomology.map (ZMod 2) (ZMod 2) n d hd v = 0 := hx
    have hdj : Set.MapsTo (d.comp j) (j ⁻¹' {x}ᶜ) (Set.diagonal M)ᶜ := fun y hy => hd hy
    have his : Set.MapsTo (i.comp s) (j ⁻¹' {x}ᶜ) (Set.diagonal M)ᶜ := fun y hy => hs hy
    have e : i.comp s = d.comp j := rfl
    refine h (fun y hy => hG (hs hy)) ?_
    refine (relativeCohomology.map_map (ZMod 2) (ZMod 2) n G s hG hs u _).symm.trans ?_
    rw [← hv, relativeCohomology.map_map (ZMod 2) (ZMod 2) n i s _ hs v his,
      relativeCohomology.map_congr (ZMod 2) (ZMod 2) n his hdj e,
      ← relativeCohomology.map_map (ZMod 2) (ZMod 2) n d j hd (fun _ hy => hy) v hdj, hx', map_zero]
  · rw [map_cupLeft, map_steenrodSq, hv, ← map_steenrodSq, ← hu, map_cupLeft]
    refine congrArg (fun c => cupLeft c _ n _) (Subtype.ext ?_)
    refine Eq.trans ?_ hψ.symm
    exact (LinearMap.congr_fun (singularCochainMap_comp ..) φ.1).symm

/-- The second Stiefel–Whitney class restricts along open embeddings. -/
theorem IsSecondStiefelWhitneyClass.map {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space N] {n : ℕ} {w : singularCohomologyB (ZMod 2) N (ZMod 2) 2}
    (h : IsSecondStiefelWhitneyClass n N w) {f : C(M, N)} (hf : Topology.IsOpenEmbedding f) :
    IsSecondStiefelWhitneyClass n M (singularCohomologyB.map (ZMod 2) (ZMod 2) 2 f w) := by
  have : T2Space M := hf.isEmbedding.t2Space
  obtain ⟨u, hu, φ, rfl, h⟩ := h
  let G : C(↥(Set.univ : Set (M × M)), N × N) := ⟨fun p => (f p.1.1, f p.1.2), by fun_prop⟩
  refine isSecondStiefelWhitneyClass_of_map (φ := singularCocycleMap (ZMod 2) (ZMod 2) 2 f φ)
    isOpen_univ (Set.subset_univ _) G (T := (Set.diagonal N)ᶜ) (fun p hp e => hp (hf.injective e))
    rfl h fun x => ?_
  refine ⟨M, inferInstance, ContinuousMap.id M, fun _ => trivial, fun hm h0 => hu (f x) ?_⟩
  have hS : ({x}ᶜ : Set M) = f ⁻¹' {f x}ᶜ := Set.ext fun y => not_congr hf.injective.eq_iff.symm
  have key : ∀ hm, Function.Injective (relativeCohomology.map (ZMod 2) (ZMod 2) n f
      (S := {x}ᶜ) (T := {f x}ᶜ) hm) := by
    rw [hS]
    exact fun hm => (relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) f hf.isEmbedding _
      (by
        rw [hf.isOpen_range.interior_eq, isOpen_compl_singleton.interior_eq,
          Set.eq_univ_iff_forall]
        intro y
        by_cases hy : y = f x
        · exact Or.inl ⟨x, hy.symm⟩
        · exact Or.inr hy) n hm).1
  let d : C(N, N × N) := ⟨fun y => (f x, y), by fun_prop⟩
  have hd : Set.MapsTo d {f x}ᶜ (Set.diagonal N)ᶜ := fun _ h e => h (Eq.symm e)
  exact key hS.le ((relativeCohomology.map_map (ZMod 2) (ZMod 2) n d f hd hS.le u hm).trans
    (h0.trans (map_zero _).symm))

end TopManifold
