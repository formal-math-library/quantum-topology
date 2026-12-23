import Canon.Lemmas.Port.Topology.SingularHomology.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Homology of a product with the circle

`Hₙ₊₁(S¹ × X) ≅ Hₙ₊₁(X) × Hₙ(X)` for `n ≥ 1`, by the Mayer–Vietoris sequence of the cover by the
products of `X` with the circle minus one point. In particular `H₂(S¹ × S²)` and `H₂(S¹ × S¹)` are
infinite cyclic.
-/

noncomputable section

open Set Metric Complex

namespace Port

variable {X : Type} [TopologicalSpace X] {n : ℕ}

section DisjointUnion

variable {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
  (hdisj : Disjoint A B)

include hA hB hcover hdisj

/-- A class of a space split into two open pieces is a sum of classes of the pieces. -/
lemma exists_eq_add_of_disjoint (x : ReducedHomology X (n + 1)) :
    ∃ (u : ReducedHomology A (n + 1)) (v : ReducedHomology B (n + 1)),
      reducedMap (subtypeInclusion A) _ u + reducedMap (subtypeInclusion B) _ v = x := by
  have : IsEmpty ↥(A ∩ B) := by
    rw [hdisj.inter_eq]; infer_instance
  have hchains : ∀ k, Subsingleton (singularChains ↥(A ∩ B) k) := fun k ↦
    subsingleton_of_forall_eq 0 fun c ↦ DFunLike.congr_fun
      (singularChains_addHom_ext (f := AddMonoidHom.id _) (g := 0)
        fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) c
  refine exists_eq_add_of_connectingMap_eq_zero hA hB hcover ?_
  obtain ⟨z, hz⟩ := reducedClass_surjective (connectingMap hA hB hcover n x)
  rw [← hz, Subsingleton.elim z 0, map_zero]

/-- The two pieces of a disjoint open cover contribute independently. -/
lemma eq_zero_of_add_eq_zero_of_disjoint {u : ReducedHomology A n} {v : ReducedHomology B n}
    (h : reducedMap (subtypeInclusion A) _ u + reducedMap (subtypeInclusion B) _ v = 0) : u = 0 := by
  obtain ⟨a, rfl⟩ := reducedClass_surjective u
  obtain ⟨b, rfl⟩ := reducedClass_surjective v
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add] at h
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
  replace hw : singularBoundary X n w =
      pushChain (subtypeInclusion A) n a.1 + pushChain (subtypeInclusion B) n b.1 := hw
  obtain ⟨c, hc, hcw⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i A B)
    (bool_isOpen hA hB) (bool_cover hcover)
    (z := pushChain (subtypeInclusion A) n a.1 + pushChain (subtypeInclusion B) n b.1)
    (add_mem (chainsWithin_le_smallChains _ true (pushChain_mem (subtypeInclusion A) (fun x ↦ x.2) _))
      (chainsWithin_le_smallChains _ false (pushChain_mem (subtypeInclusion B) (fun x ↦ x.2) _))) hw
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hc
  rw [map_add] at hcw
  set d := pushChain (subtypeInclusion A) n a.1 - singularBoundary X n p with hd
  have hdA : d ∈ chainsWithin A n :=
    sub_mem (pushChain_mem (subtypeInclusion A) (fun x ↦ x.2) _) (singularBoundary_mem_chainsWithin hp)
  have hdB : d ∈ chainsWithin B n := by
    rw [show d = singularBoundary X n q - pushChain (subtypeInclusion B) n b.1 by
      rw [hd, sub_eq_sub_iff_add_eq_add, add_comm _ (singularBoundary X n p), hcw]]
    exact sub_mem (singularBoundary_mem_chainsWithin hq)
      (pushChain_mem (subtypeInclusion B) (fun x ↦ x.2) _)
  have hd0 : d = 0 := by
    have hle : chainsWithin (A ∩ B) n ≤ ⊥ := by
      rw [hdisj.inter_eq]
      exact chainsOf_le fun σ hσ ↦ absurd (hσ ⟨stdSimplex.vertex 0, rfl⟩) (notMem_empty _)
    exact (AddSubgroup.mem_bot).1 (hle (mem_chainsWithin_inter hdA hdB))
  obtain ⟨p', rfl⟩ := exists_pushChain_eq hp
  exact reducedClass_eq_zero.2
    ⟨p', (singularBoundary_pushChain_eq_iff p' a.1).1 (sub_eq_zero.1 hd0).symm⟩

end DisjointUnion

end Port
