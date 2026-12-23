/-
Manifolds that deform into a compact subset.
-/
import Canon.Lemmas.CassonGordon.SliceCover.CompactRetract
import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# Manifolds that deform into a compact subset

A manifold which is deformed into a compact subset has homology of finite type: finitely generated
in every degree, and zero in large degrees.

## Main result

* `AlgebraicTopology.exists_isHomologyFinite_of_homotopic`
-/

open Set CategoryTheory

noncomputable section

namespace AlgebraicTopology

/-- A manifold that deforms into a compact subset has homology of finite type. -/
theorem exists_isHomologyFinite_of_homotopic {S : Type} [TopologicalSpace S] [T2Space S] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] {K : Set S} (hK : IsCompact K) {f : C(S, S)}
    (hf : (ContinuousMap.id S).Homotopic f) (hfK : ∀ x, f x ∈ K) : ∃ N, IsHomologyFinite S N := by
  obtain ⟨V, -, hKV, hVU, m, hV⟩ :=
    CassonGordon.isImageFinite_of_isCompact (n := n) hK univ isOpen_univ (subset_univ _)
  obtain ⟨H⟩ := id hf
  refine ⟨m, CassonGordon.finite_homology_of_deformation (n := n) K hK H.toContinuousMap
    H.map_zero_left (fun x => (H.map_one_left x).symm.subst (motive := (· ∈ K)) (hfK x)),
    fun k hk => ?_⟩
  -- the identity factors through the zero map
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let r : C(S, ↥V) := ⟨fun x => ⟨f x, hKV (hfK x)⟩, by fun_prop⟩
  let j : C(↥V, ↥(univ : Set S)) := restrictPair (ContinuousMap.id S) fun _ hx => hVU hx
  let v : C(↥(univ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hid : F.map (TopCat.ofHom (v.comp (j.comp r))) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic _ k hf.symm
  have hz : ∀ x : F.obj (TopCat.of S), x = 0 := fun x => by
    have h2 := congrArg (fun φ => φ.hom x) hid
    have h3 : (F.map (TopCat.ofHom j)).hom ((F.map (TopCat.ofHom r)).hom x) = 0 :=
      DFunLike.congr_fun ((hV k).2 hk) _
    simp only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h2
    rw [← h2, h3, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end AlgebraicTopology

end
