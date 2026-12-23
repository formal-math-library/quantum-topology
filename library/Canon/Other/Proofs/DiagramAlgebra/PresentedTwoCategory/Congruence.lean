import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Horizontal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Calculation with congruent diagrams

Congruence of combinations of diagrams modulo the relations of a presented 2-category, the ring of
endomorphisms of a path in all degrees, and the mate of an endomorphism along a dual pair of paths.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  (S : TwoPresentation.{w} k L X Γ)

namespace GradedTwoQuiver

variable {Q : GradedTwoQuiver.{w} L X Γ}

@[simp] lemma whisker_nil_nil (a : Q.DiagramAlgebra k) :
    Q.whisker k [] [] a = a := by
  have : Slice.whisker (Q := Q) [] [] = id := funext fun s => by simp [Slice.whisker]
  simp [whisker, this, FreeMonoid.map_id, MonoidAlgebra.mapDomainAlgHom_id]

end GradedTwoQuiver

namespace TwoPresentation

open GradedTwoQuiver

/-- Two combinations of diagrams from `x` to `y` are congruent when their difference vanishes in
the presented 2-category. -/
def Congr (lam : X) (x y : List L) (a b : S.quiver.DiagramAlgebra k) : Prop :=
  a - b ∈ S.relations lam x y

variable {S} {lam : X} {x y z : List L} {a b c d : S.quiver.DiagramAlgebra k}

namespace Congr

lemma refl (a : S.quiver.DiagramAlgebra k) : S.Congr lam x y a a := by simp [Congr]

lemma of_eq (h : a = b) : S.Congr lam x y a b := h ▸ refl a

lemma symm (h : S.Congr lam x y a b) : S.Congr lam x y b a := by
  simpa [Congr] using neg_mem h

lemma trans (h : S.Congr lam x y a b) (h' : S.Congr lam x y b c) : S.Congr lam x y a c := by
  simpa [Congr] using add_mem h h'

lemma add (h : S.Congr lam x y a b) (h' : S.Congr lam x y c d) :
    S.Congr lam x y (a + c) (b + d) := by
  show a + c - (b + d) ∈ _
  rw [add_sub_add_comm]
  exact add_mem h h'

lemma sub (h : S.Congr lam x y a b) (h' : S.Congr lam x y c d) :
    S.Congr lam x y (a - c) (b - d) := by
  show a - c - (b - d) ∈ _
  rw [sub_sub_sub_comm]
  exact sub_mem h h'

lemma mul_left (ha : a ∈ S.quiver.diagrams k x y) (h : S.Congr lam y z b c) :
    S.Congr lam x z (a * b) (a * c) := by
  show a * b - a * c ∈ _
  rw [← mul_sub]
  exact mul_mem_relations_left ha h

lemma mul_right (h : S.Congr lam x y a b) (hc : c ∈ S.quiver.diagrams k y z) :
    S.Congr lam x z (a * c) (b * c) := by
  show a * c - b * c ∈ _
  rw [← sub_mul]
  exact mul_mem_relations_right h hc

lemma whisker (u v : List L) (h : S.Congr (lam + S.quiver.pathWeight v) x y a b) :
    S.Congr lam (u ++ x ++ v) (u ++ y ++ v) (S.quiver.whisker k u v a)
      (S.quiver.whisker k u v b) := by
  show _ - _ ∈ _
  rw [← map_sub]
  exact whisker_mem_relations u v rfl h

lemma of_relation {s t : List L} {r : S.quiver.DiagramAlgebra k} (h : S.relation lam s t r) :
    r ∈ S.relations lam s t := by
  refine Submodule.subset_span ⟨[], [], s, t, r, 1, 1, by simpa using LocalRelation.given h,
    ?_, ?_, ?_⟩
  · simpa using one_mem_diagrams s
  · simpa using one_mem_diagrams t
  · simp

lemma of_relation_sub {s t : List L} (h : S.relation lam s t (a - b)) : S.Congr lam s t a b :=
  of_relation h

end Congr

/-- Two diagrams separated by the path `m` slide past each other inside the paths `u`, `v`. -/
lemma slide {p p' q q' u m v : List L} (ha : a ∈ S.quiver.diagrams k p p')
    (hb : b ∈ S.quiver.diagrams k q q') :
    S.Congr lam (u ++ p ++ m ++ q ++ v) (u ++ p' ++ m ++ q' ++ v)
      (S.quiver.whisker k u (m ++ q ++ v) a * S.quiver.whisker k (u ++ p' ++ m) v b)
      (S.quiver.whisker k (u ++ p ++ m) v b * S.quiver.whisker k u (m ++ q' ++ v) a) := by
  have h := interchange (S := S) (lam + S.quiver.pathWeight v) ha
    (show S.quiver.whisker k m [] b ∈ S.quiver.diagrams k (m ++ q) (m ++ q') by
      simpa using whisker_mem_diagrams m [] hb)
  have h' := whisker_mem_relations u v rfl h
  simpa [Congr, whisker_whisker] using h'

/-! ### Endomorphisms in all degrees -/

variable (S)

/-- The combinations of diagrams from a path to itself, as a subalgebra. -/
def endDiagrams (x : List L) : Subalgebra k (S.quiver.DiagramAlgebra k) :=
  (S.quiver.diagrams k x x).toSubalgebra (one_mem_diagrams x) fun _ _ ha hb =>
    mul_mem_diagrams ha hb

/-- The vanishing combinations among endomorphisms of a path, as an ideal. -/
def endRelations (lam : X) (x : List L) : Ideal (S.endDiagrams x) where
  carrier := {a | (a : S.quiver.DiagramAlgebra k) ∈ S.relations lam x x}
  add_mem' ha hb := (S.relations lam x x).add_mem ha hb
  zero_mem' := (S.relations lam x x).zero_mem
  smul_mem' a _ hb := mul_mem_relations_left a.2 hb

lemma mem_endRelations {a : S.endDiagrams x} :
    a ∈ S.endRelations lam x ↔ (a : S.quiver.DiagramAlgebra k) ∈ S.relations lam x x :=
  Iff.rfl

instance (lam : X) (x : List L) : (S.endRelations lam x).IsTwoSided :=
  ⟨fun {a} b ha => (S.mem_endRelations).2 <| by
    rw [MulMemClass.coe_mul]
    exact mul_mem_relations_right ((S.mem_endRelations).1 ha) b.2⟩

/-- The ring of endomorphisms of a path in all degrees. -/
def EndRing (lam : X) (x : List L) := S.endDiagrams x ⧸ S.endRelations lam x

instance (lam : X) (x : List L) : Ring (S.EndRing lam x) :=
  inferInstanceAs (Ring (S.endDiagrams x ⧸ S.endRelations lam x))

/-- The endomorphism given by a combination of diagrams. -/
def toEndRing (lam : X) (x : List L) : S.endDiagrams x →+* S.EndRing lam x :=
  Ideal.Quotient.mk _

lemma toEndRing_surjective (lam : X) (x : List L) : Function.Surjective (S.toEndRing lam x) :=
  Ideal.Quotient.mk_surjective

lemma toEndRing_eq_iff {a b : S.endDiagrams x} :
    S.toEndRing lam x a = S.toEndRing lam x b ↔
      S.Congr lam x x (a : S.quiver.DiagramAlgebra k) b := by
  rw [toEndRing]
  exact Ideal.Quotient.eq.trans S.mem_endRelations

/-! ### Mates -/

/-- A unit `u` and a counit `c` exhibit the path `N` as right dual to the path `P` around every
object, and their degrees add up to zero. -/
structure IsDualPair (P N : List L) (u c : S.quiver.DiagramAlgebra k) : Prop where
  unit_mem : u ∈ S.quiver.diagrams k [] (N ++ P)
  counit_mem : c ∈ S.quiver.diagrams k (P ++ N) []
  weight_add : S.quiver.pathWeight P + S.quiver.pathWeight N = 0
  zigzag_right : ∀ lam, S.Congr lam N N (S.quiver.whisker k [] N u * S.quiver.whisker k N [] c) 1
  zigzag_left : ∀ lam, S.Congr lam P P (S.quiver.whisker k P [] u * S.quiver.whisker k [] P c) 1
  degree_add : ∀ lam, ∃ m : Γ,
    u ∈ S.quiver.homogeneousDiagrams k (lam + S.quiver.pathWeight N) [] (N ++ P) m ∧
      c ∈ S.quiver.homogeneousDiagrams k lam (P ++ N) [] (-m)

/-- The mate of an endomorphism of `P`, an endomorphism of its right dual `N`. -/
def mate (N : List L) (u c a : S.quiver.DiagramAlgebra k) : S.quiver.DiagramAlgebra k :=
  S.quiver.whisker k [] N u * S.quiver.whisker k N N a * S.quiver.whisker k N [] c

variable {S} {P N : List L} {u : S.quiver.DiagramAlgebra k}

namespace IsDualPair

lemma mate_mem_homogeneous (h : S.IsDualPair P N u c) {n : Γ}
    (ha : a ∈ S.quiver.homogeneousDiagrams k (lam + S.quiver.pathWeight N) P P n) :
    S.mate N u c a ∈ S.quiver.homogeneousDiagrams k lam N N n := by
  obtain ⟨m, hu, hc⟩ := h.degree_add lam
  refine mul_mem_homogeneousDiagrams (y := N ++ P ++ N) (m := m + n) (n := -m)
    (mul_mem_homogeneousDiagrams (y := N ++ P ++ N) ?_
      (whisker_mem_homogeneousDiagrams N N rfl ha) rfl) ?_ (by abel)
  · simpa using whisker_mem_homogeneousDiagrams [] N rfl hu
  · simpa using whisker_mem_homogeneousDiagrams N [] (by simp) hc

lemma mate_congr (h : S.IsDualPair P N u c)
    (hab : S.Congr (lam + S.quiver.pathWeight N) P P a b) :
    S.Congr lam N N (S.mate N u c a) (S.mate N u c b) := by
  refine Congr.mul_right (y := N ++ P ++ N) (Congr.mul_left (y := N ++ P ++ N) ?_
    (hab.whisker N N)) ?_
  · simpa using whisker_mem_diagrams [] N h.unit_mem
  · simpa using whisker_mem_diagrams N [] h.counit_mem

/-- Taking mates reverses products. -/
lemma mate_mul (h : S.IsDualPair P N u c) (ha : a ∈ S.quiver.diagrams k P P)
    (hb : b ∈ S.quiver.diagrams k P P) :
    S.Congr lam N N (S.mate N u c a * S.mate N u c b) (S.mate N u c (b * a)) := by
  set f := u * S.quiver.whisker k N [] b with hf
  set g := S.quiver.whisker k [] N a * c with hg
  have hfm : f ∈ S.quiver.diagrams k [] (N ++ P) :=
    mul_mem_diagrams h.unit_mem (by simpa using whisker_mem_diagrams N [] hb)
  have hgm : g ∈ S.quiver.diagrams k (P ++ N) [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams [] N ha) h.counit_mem
  have huN : S.quiver.whisker k [] N u ∈ S.quiver.diagrams k N (N ++ P ++ N) := by
    simpa using whisker_mem_diagrams [] N h.unit_mem
  have hNc : S.quiver.whisker k N [] c ∈ S.quiver.diagrams k (N ++ P ++ N) N := by
    simpa using whisker_mem_diagrams N [] h.counit_mem
  have hfN : S.quiver.whisker k [] N f ∈ S.quiver.diagrams k N (N ++ P ++ N) := by
    simpa using whisker_mem_diagrams [] N hfm
  have hNg : S.quiver.whisker k N [] g ∈ S.quiver.diagrams k (N ++ P ++ N) N := by
    simpa using whisker_mem_diagrams N [] hgm
  have s₁ : S.Congr lam (N ++ P ++ N) (N ++ P ++ N)
      (S.quiver.whisker k N [] g * S.quiver.whisker k [] N f)
      (S.quiver.whisker k [] (N ++ P ++ N) f * S.quiver.whisker k (N ++ P ++ N) [] g) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := N) (v := []) hfm hgm).symm
  have s₂ : S.Congr lam N (N ++ P ++ N ++ P ++ N)
      (S.quiver.whisker k [] N u * S.quiver.whisker k [] (N ++ P ++ N) f)
      (S.quiver.whisker k [] N f * S.quiver.whisker k (N ++ P) N u) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := []) (v := N) hfm h.unit_mem).symm
  have s₃ : S.Congr lam (N ++ P ++ N ++ P ++ N) N
      (S.quiver.whisker k (N ++ P ++ N) [] g * S.quiver.whisker k N [] c)
      (S.quiver.whisker k N (P ++ N) c * S.quiver.whisker k N [] g) := by
    simpa using (slide (S := S) (lam := lam) (u := N) (m := []) (v := []) h.counit_mem hgm).symm
  have hz : S.Congr lam (N ++ P ++ N) (N ++ P ++ N)
      (S.quiver.whisker k (N ++ P) N u * S.quiver.whisker k N (P ++ N) c) 1 := by
    simpa [whisker_whisker] using (h.zigzag_left (lam + S.quiver.pathWeight N)).whisker N N
  have hw : S.quiver.whisker k (N ++ P ++ N) [] g ∈
      S.quiver.diagrams k (N ++ P ++ N ++ P ++ N) (N ++ P ++ N) := by
    simpa using whisker_mem_diagrams (N ++ P ++ N) [] hgm
  have e₁ : S.mate N u c a * S.mate N u c b = S.quiver.whisker k [] N u *
      ((S.quiver.whisker k N [] g * S.quiver.whisker k [] N f) * S.quiver.whisker k N [] c) := by
    simp [mate, hf, hg, mul_assoc, whisker_whisker]
  have e₂ : S.mate N u c (b * a) = S.quiver.whisker k [] N f * S.quiver.whisker k N [] g := by
    simp [mate, hf, hg, mul_assoc, whisker_whisker]
  rw [e₁, e₂]
  refine (Congr.mul_left huN (s₁.mul_right hNc)).trans ((Congr.of_eq (mul_assoc _ _ _).symm).trans
    (((Congr.of_eq (mul_assoc _ _ _).symm).trans (s₂.mul_right hw)).mul_right hNc |>.trans ?_))
  refine (Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (y := N ++ P ++ N ++ P ++ N) ?_
    s₃).trans ?_)
  · exact mul_mem_diagrams hfN (by simpa using whisker_mem_diagrams (N ++ P) N h.unit_mem)
  · have := (Congr.mul_left hfN hz).mul_right hNg
    simpa [mul_assoc] using this

/-- The dual of a composite path is the composite of the duals in the opposite order. -/
lemma comp {P' N' : List L} {u' c' : S.quiver.DiagramAlgebra k} (h : S.IsDualPair P N u c)
    (h' : S.IsDualPair P' N' u' c') :
    S.IsDualPair (P ++ P') (N' ++ N) (u' * S.quiver.whisker k N' P' u)
      (S.quiver.whisker k P N c' * c) where
  unit_mem := mul_mem_diagrams h'.unit_mem
    (by simpa using whisker_mem_diagrams N' P' h.unit_mem)
  counit_mem := mul_mem_diagrams (by simpa using whisker_mem_diagrams P N h'.counit_mem)
    h.counit_mem
  weight_add := by
    have h₁ := h.weight_add
    have h₂ := h'.weight_add
    rw [GradedTwoQuiver.pathWeight_append, GradedTwoQuiver.pathWeight_append,
      add_comm (S.quiver.pathWeight N'), add_add_add_comm, h₁, h₂, add_zero]
  zigzag_right lam := by
    have hu₁ : S.quiver.whisker k N' (P' ++ N' ++ N) u ∈
        S.quiver.diagrams k (N' ++ P' ++ N' ++ N) (N' ++ N ++ P ++ P' ++ N' ++ N) := by
      simpa using whisker_mem_diagrams N' (P' ++ N' ++ N) h.unit_mem
    have hu' : S.quiver.whisker k [] (N' ++ N) u' ∈
        S.quiver.diagrams k (N' ++ N) (N' ++ P' ++ N' ++ N) := by
      simpa using whisker_mem_diagrams [] (N' ++ N) h'.unit_mem
    have hc₁ : S.quiver.whisker k (N' ++ N) [] c ∈
        S.quiver.diagrams k (N' ++ N ++ P ++ N) (N' ++ N) := by
      simpa using whisker_mem_diagrams (N' ++ N) [] h.counit_mem
    have hc' : S.quiver.whisker k N' N c' ∈ S.quiver.diagrams k (N' ++ P' ++ N' ++ N) (N' ++ N) :=
        by
      simpa using whisker_mem_diagrams N' N h'.counit_mem
    have hu₂ : S.quiver.whisker k N' N u ∈
        S.quiver.diagrams k (N' ++ N) (N' ++ N ++ P ++ N) := by
      simpa using whisker_mem_diagrams N' N h.unit_mem
    have s : S.Congr lam (N' ++ P' ++ N' ++ N) (N' ++ N ++ P ++ N)
        (S.quiver.whisker k N' (P' ++ N' ++ N) u * S.quiver.whisker k (N' ++ N ++ P) N c')
        (S.quiver.whisker k N' N c' * S.quiver.whisker k N' N u) := by
      simpa using slide (S := S) (lam := lam) (u := N') (m := []) (v := N) h.unit_mem h'.counit_mem
    have z' : S.Congr lam (N' ++ N) (N' ++ N)
        (S.quiver.whisker k [] (N' ++ N) u' * S.quiver.whisker k N' N c') 1 := by
      simpa [whisker_whisker] using (h'.zigzag_right (lam + S.quiver.pathWeight N)).whisker [] N
    have z : S.Congr lam (N' ++ N) (N' ++ N)
        (S.quiver.whisker k N' N u * S.quiver.whisker k (N' ++ N) [] c) 1 := by
      simpa [whisker_whisker] using (h.zigzag_right (lam + S.quiver.pathWeight [])).whisker N' []
    have := (Congr.mul_left hu' (s.mul_right hc₁)).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans
        ((z'.mul_right (mul_mem_diagrams hu₂ hc₁)).trans
          ((Congr.of_eq (one_mul _)).trans z)))
    simpa [whisker_whisker, mul_assoc] using this
  zigzag_left lam := by
    have hu : S.quiver.whisker k (P ++ P') [] u' ∈
        S.quiver.diagrams k (P ++ P') (P ++ P' ++ N' ++ P') := by
      simpa using whisker_mem_diagrams (P ++ P') [] h'.unit_mem
    have hc : S.quiver.whisker k [] (P ++ P') c ∈
        S.quiver.diagrams k (P ++ N ++ P ++ P') (P ++ P') := by
      simpa using whisker_mem_diagrams [] (P ++ P') h.counit_mem
    have hu₂ : S.quiver.whisker k P P' u ∈ S.quiver.diagrams k (P ++ P') (P ++ N ++ P ++ P') := by
      simpa using whisker_mem_diagrams P P' h.unit_mem
    have s : S.Congr lam (P ++ P' ++ N' ++ P') (P ++ N ++ P ++ P')
        (S.quiver.whisker k (P ++ P' ++ N') P' u * S.quiver.whisker k P (N ++ P ++ P') c')
        (S.quiver.whisker k P P' c' * S.quiver.whisker k P P' u) := by
      simpa using
        (slide (S := S) (lam := lam) (u := P) (m := []) (v := P') h'.counit_mem h.unit_mem).symm
    have z' : S.Congr lam (P ++ P') (P ++ P')
        (S.quiver.whisker k (P ++ P') [] u' * S.quiver.whisker k P P' c') 1 := by
      simpa [whisker_whisker] using (h'.zigzag_left (lam + S.quiver.pathWeight [])).whisker P []
    have z : S.Congr lam (P ++ P') (P ++ P')
        (S.quiver.whisker k P P' u * S.quiver.whisker k [] (P ++ P') c) 1 := by
      simpa [whisker_whisker] using (h.zigzag_left (lam + S.quiver.pathWeight P')).whisker [] P'
    have := (Congr.mul_left hu (s.mul_right hc)).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans
        ((z'.mul_right (mul_mem_diagrams hu₂ hc)).trans
          ((Congr.of_eq (one_mul _)).trans z)))
    simpa [whisker_whisker, mul_assoc] using this
  degree_add lam := by
    obtain ⟨m, hu, hc⟩ := h.degree_add lam
    obtain ⟨m', hu', hc'⟩ := h'.degree_add (lam + S.quiver.pathWeight N)
    refine ⟨m' + m, mul_mem_homogeneousDiagrams (y := N' ++ P') ?_ ?_ rfl,
      mul_mem_homogeneousDiagrams (y := P ++ N) ?_ hc (m := -m') (by abel)⟩
    · rwa [GradedTwoQuiver.pathWeight_append, add_comm (S.quiver.pathWeight N'), ← add_assoc]
    · have hw : lam + S.quiver.pathWeight (N' ++ N) + S.quiver.pathWeight P' =
          lam + S.quiver.pathWeight N := by
        have h₂ := h'.weight_add
        rw [GradedTwoQuiver.pathWeight_append, add_comm (S.quiver.pathWeight N'), ← add_assoc,
            add_assoc,
          add_comm (S.quiver.pathWeight N'), h₂, add_zero]
      simpa using whisker_mem_homogeneousDiagrams N' P' hw hu
    · simpa using whisker_mem_homogeneousDiagrams P N rfl hc'

end IsDualPair

end TwoPresentation

end Canon
