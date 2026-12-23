/-
The frontier and finiteness conditions near the points of a compact space.
-/
import Canon.Lemmas.OrientedStratified.FrontierFinite

/-!
# Frontier and finiteness conditions from local ones

A stratified manifold in a compact space satisfies the frontier and finiteness conditions if near
each point of the compact space the strata consist of finitely many connected parts, and if near
each point of the manifold each part has the stratum of the point in its closure.

## Main result

* `OrientedStratified.Stratification.isFrontierFinite_of_forall_exists`
-/

open Set Topology

universe u

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type u} [TopologicalSpace X]
  {S : Stratification C n X} {T : Type*} [Finite T] {f : X → T} {W : Type*} [TopologicalSpace W]
  [CompactSpace W]

/-- **The frontier and finiteness conditions are local.**  Let the points of `X` have marks in a
finite set which determine the dimensions of their strata, and let `X` be mapped to a compact space
each point of which has a neighbourhood whose points with a given mark are connected.  Let each
point `x` of `X` have such an open neighbourhood, in which moreover the points with the mark of any
of its points have the nearby points of the stratum of `x` in their closure.  Then `X` satisfies the
conditions. -/
theorem isFrontierFinite_of_forall_exists
    (hf : ∀ {x y j}, f x = f y → x ∈ S.stratum j → y ∈ S.stratum j)
    (hX : ∀ x, ∃ N, IsOpen N ∧ x ∈ N ∧ (∀ t, IsPreconnected {y ∈ N | f y = t}) ∧
      ∀ b ∈ N, ∀ y ∈ N, (∀ j, x ∈ S.stratum j → y ∈ S.stratum j) →
        y ∈ closure {z ∈ N | f z = f b})
    (i : X → W) (hW : ∀ w, ∃ O ∈ 𝓝 w, ∀ t, IsPreconnected {y | i y ∈ O ∧ f y = t}) :
    S.IsFrontierFinite univ := by
  have hpart {N : Set X} (hN : ∀ t, IsPreconnected {y ∈ N | f y = t}) {b : X} (hb : b ∈ N)
      {A : Set X} (hA : A ∈ S.strataIn univ) (hbA : b ∈ A) : {y ∈ N | f y = f b} ⊆ A := by
    obtain ⟨j, hj⟩ := S.exists_mem_stratum b
    rw [eq_component_of_mem_strataIn hA hbA hj]
    exact (hN _).subset_connectedComponentIn ⟨hb, rfl⟩ fun y hy => ⟨hf hy.2.symm hj, trivial⟩
  refine ⟨fun A hA B hB hAB => ?_, ?_⟩
  · choose N hNo hxN hpre hcl using hX
    have hloc : ∀ x ∈ A ∩ closure B, A ∩ N x ⊆ closure B := fun x hx y hy => by
      obtain ⟨b, hb, hbB⟩ := mem_closure_iff.1 hx.2 _ (hNo x) (hxN x)
      obtain ⟨j, hj⟩ := subset_of_mem_strataIn hA
      refine closure_mono (hpart (hpre x) hb hB hbB) (hcl x b hb y hy.2 fun i hi => ?_)
      obtain rfl := S.stratum_unique hi (hj hx.1).1
      exact (hj hy.1).1
    have hpA : IsPreconnected A := by
      obtain ⟨j, x, -, rfl⟩ := hA
      exact isPreconnected_connectedComponentIn
    by_contra hsub
    obtain ⟨y, hy, hyB⟩ := not_subset.1 hsub
    obtain ⟨x, hx⟩ := hAB
    obtain ⟨z, hz, hzO, hzB⟩ := hpA (⋃ x ∈ A ∩ closure B, N x) (closure B)ᶜ
      (isOpen_biUnion fun x _ => hNo x) isClosed_closure.isOpen_compl (fun z hz => by
        by_cases hzB : z ∈ closure B
        · exact .inl (mem_biUnion ⟨hz, hzB⟩ (hxN z))
        · exact .inr hzB)
      ⟨x, hx.1, mem_biUnion hx (hxN x)⟩ ⟨y, hy, hyB⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzO
    exact hzB (hloc w hw ⟨hz, hzw⟩)
  · choose O hO hpre using hW
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O hO
    have h1 (A : S.strataIn univ) : ∃ p : t × T, ∃ b ∈ A.1, i b ∈ O p.1 ∧ f b = p.2 := by
      obtain ⟨_, j, b, hb, rfl⟩ := A
      obtain ⟨w, hw, hbw⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ (i b) : i b ∈ ⋃ w ∈ t, O w)
      exact ⟨(⟨w, hw⟩, f b), b, mem_connectedComponentIn hb, hbw, rfl⟩
    choose g b hbA hbO hbg using h1
    refine finite_coe_iff.1 (Finite.of_injective g fun A A' hAA => Subtype.ext ?_)
    refine strataIn_eq_of_mem A.2 A'.2 (hpart (N := i ⁻¹' O (g A).1) (hpre _) (hbO A) A.2 (hbA A)
      ⟨?_, ?_⟩) (hbA A')
    · rw [hAA]
      exact hbO A'
    · rw [hbg, hbg, hAA]

end OrientedStratified.Stratification
