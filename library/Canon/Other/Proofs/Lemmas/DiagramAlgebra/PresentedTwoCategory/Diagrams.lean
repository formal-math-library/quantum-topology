import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory

/-!
# Combinations of diagrams in a 2-quiver

Adding paths on both sides of a diagram respects boundaries and degrees.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace GradedTwoQuiver

open MonoidAlgebra

variable {Q : GradedTwoQuiver.{w} L X Γ}

lemma whisker_whisker (u v u' v' : List L) (a : Q.DiagramAlgebra k) :
    Q.whisker k u v (Q.whisker k u' v' a) = Q.whisker k (u ++ u') (v' ++ v) a := by
  refine congrFun (congrArg DFunLike.coe (?_ : (Q.whisker k u v).comp (Q.whisker k u' v') =
    Q.whisker k (u ++ u') (v' ++ v))) a
  rw [whisker, whisker, whisker, ← MonoidAlgebra.mapDomainAlgHom_comp]
  congr 1
  exact FreeMonoid.hom_eq fun s => by simp [Slice.whisker_whisker]

lemma diagramDegree_whisker (lam : X) (u v : List L) (p : List (Q.Slice)) :
    diagramDegree lam (p.map (Slice.whisker u v)) =
      diagramDegree (lam + Q.pathWeight v) p := by
  rw [diagramDegree, diagramDegree, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  simp [Slice.degree, Slice.whisker, add_comm (Q.pathWeight v), add_assoc]

lemma whisker_mem_homogeneousDiagrams {lam mu : X} {x y : List L} {n : Γ}
    (u v : List L) (hv : lam + Q.pathWeight v = mu) {a : Q.DiagramAlgebra k}
    (ha : a ∈ Q.homogeneousDiagrams k mu x y n) :
    Q.whisker k u v a ∈ Q.homogeneousDiagrams k lam (u ++ x ++ v) (u ++ y ++ v) n :=
  whisker_mem_supported ha fun p hp => by
    refine ⟨by simpa [FreeMonoid.toList_map] using IsDiagram.whisker hp.1 u v, ?_⟩
    simpa [FreeMonoid.toList_map, diagramDegree_whisker, hv] using hp.2


lemma single_cons (s : Q.Slice) (p : List (Q.Slice)) :
    (single (FreeMonoid.ofList (s :: p)) 1 : Q.DiagramAlgebra k) =
      Q.slice k s.left s.gen s.right * single (FreeMonoid.ofList p) 1 := by
  simp [slice, FreeMonoid.ofList_cons]

lemma whisker_slice (u v l : List L) (g : Q.Gen) (r : List L) :
    Q.whisker k u v (Q.slice k l g r) = Q.slice k (u ++ l) g (r ++ v) := by
  simp [slice, whisker, Slice.whisker]

lemma single_mem_diagrams {x y : List L} {p : List (Q.Slice)} (h : IsDiagram x p y) :
    (single (FreeMonoid.ofList p) 1 : Q.DiagramAlgebra k) ∈ Q.diagrams k x y := by
  rw [diagrams, supported_eq_span_single]
  exact Submodule.subset_span ⟨_, by simpa using h, rfl⟩

lemma slice_mem_homogeneousDiagrams {lam : X} {x y : List L} {n : Γ} (l : List L) (g : Q.Gen)
    (r : List L) (hx : l ++ Q.source g ++ r = x) (hy : l ++ Q.target g ++ r = y)
    (hn : Q.degree (lam + Q.pathWeight r) g = n) :
    Q.slice k l g r ∈ Q.homogeneousDiagrams k lam x y n := by
  rw [homogeneousDiagrams, supported_eq_span_single]
  refine Submodule.subset_span ⟨FreeMonoid.of ⟨l, g, r⟩, ⟨?_, ?_⟩, rfl⟩
  · simp [IsDiagram, Slice.source, Slice.target, ← hx, ← hy]
  · simp [diagramDegree, Slice.degree, hn]

lemma pow_mem_homogeneousDiagrams_nsmul {lam : X} {x : List L} {n : Γ} {a : Q.DiagramAlgebra k}
    (ha : a ∈ Q.homogeneousDiagrams k lam x x n) (m : ℕ) :
    a ^ m ∈ Q.homogeneousDiagrams k lam x x (m • n) := by
  induction m with
  | zero => simpa using one_mem_homogeneousDiagrams (k := k) (Q := Q) lam x
  | succ m ih => rw [pow_succ]; exact mul_mem_homogeneousDiagrams ih ha (succ_nsmul n m).symm

end GradedTwoQuiver

end Canon
