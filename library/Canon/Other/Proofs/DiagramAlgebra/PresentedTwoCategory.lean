import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Algebra.Algebra.Operations

/-!
# Linear 2-categories presented by generators and relations

A 2-quiver has objects, generating 1-arrows between them and generating 2-arrows between paths of
1-arrows. We treat graded 2-quivers in which the objects form an abelian group and every generating
1-arrow is a translation, so that one label gives an arrow out of each object, and in which a
generating 2-arrow has a degree in an abelian group, depending on the object to its right. A 2-arrow
of the presented linear 2-category is a combination of stacks of whiskered generators modulo
interchange and the given relations; the 1-arrows come with shifts. The categorified quantum
group and the 2-Kac–Moody algebras are instances: their objects are weights, their labels signed
simple indices.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

/-- A graded 2-quiver whose objects are the elements of an abelian group `X`: each label `l : L`
is a generating 1-arrow `μ ⟶ μ + weight l` for every object `μ`, and each `g : Gen` is, for every
object, a generating 2-arrow between two paths with equal total weight, with a degree in `Γ` that
may depend on the object. These are the generators of a graded linear 2-category such as the
categorified quantum group.



-/
structure GradedTwoQuiver (L X Γ : Type*) [AddCommGroup X] [AddCommGroup Γ] where
  /-- The displacement of a generating 1-arrow. -/
  weight : L → X
  /-- The generating 2-arrows. -/
  Gen : Type w
  /-- The path at the bottom of a generating 2-arrow. -/
  source : Gen → List L
  /-- The path at the top of a generating 2-arrow. -/
  target : Gen → List L
  weight_target : ∀ g, ((target g).map weight).sum = ((source g).map weight).sum
  /-- The degree of a generating 2-arrow with the given object to its right. -/
  degree : X → Gen → Γ

namespace GradedTwoQuiver

variable {L X Γ : Type*} [AddCommGroup X] [AddCommGroup Γ] (Q : GradedTwoQuiver.{w} L X Γ)

/-- The total displacement of a path. -/
def pathWeight (x : List L) : X := (x.map Q.weight).sum

@[simp] lemma pathWeight_nil : Q.pathWeight [] = 0 := rfl

@[simp] lemma pathWeight_cons (l : L) (x : List L) :
    Q.pathWeight (l :: x) = Q.weight l + Q.pathWeight x := rfl

@[simp] lemma pathWeight_append (x y : List L) :
    Q.pathWeight (x ++ y) = Q.pathWeight x + Q.pathWeight y := by
  simp [pathWeight]

/-- A slice: a generating 2-arrow with paths to its left and to its right. -/
structure Slice where
  /-- The path to the left. -/
  left : List L
  /-- The generating 2-arrow. -/
  gen : Q.Gen
  /-- The path to the right. -/
  right : List L

variable {Q}

namespace Slice

/-- The bottom boundary of a slice. -/
def source (s : Q.Slice) : List L := s.left ++ Q.source s.gen ++ s.right

/-- The top boundary of a slice. -/
def target (s : Q.Slice) : List L := s.left ++ Q.target s.gen ++ s.right

/-- A slice with further paths on both sides. -/
def whisker (u v : List L) (s : Q.Slice) : Q.Slice :=
  { left := u ++ s.left, gen := s.gen, right := s.right ++ v }

/-- The degree of a slice with `lam` as rightmost object. -/
def degree (lam : X) (s : Q.Slice) : Γ := Q.degree (lam + Q.pathWeight s.right) s.gen

lemma pathWeight_target (s : Q.Slice) : Q.pathWeight s.target = Q.pathWeight s.source := by
  simp [source, target, pathWeight, Q.weight_target]

lemma whisker_whisker (u v u' v' : List L) (s : Q.Slice) :
    (s.whisker u' v').whisker u v = s.whisker (u ++ u') (v' ++ v) := by
  simp [whisker]

end Slice

/-- A list of slices is a diagram from `x` to `y` when they are stacked from `x` up to `y`. -/
def IsDiagram (x : List L) : List Q.Slice → List L → Prop
  | [], y => x = y
  | s :: p, y => x = s.source ∧ IsDiagram s.target p y

lemma IsDiagram.append {x y z : List L} {p p' : List Q.Slice} (h : IsDiagram x p y)
    (h' : IsDiagram y p' z) : IsDiagram x (p ++ p') z := by
  induction p generalizing x with
  | nil => cases h; exact h'
  | cons s p ih => exact ⟨h.1, ih h.2⟩

lemma IsDiagram.pathWeight_eq {x y : List L} {p : List Q.Slice} (h : IsDiagram x p y) :
    Q.pathWeight x = Q.pathWeight y := by
  induction p generalizing x with
  | nil => cases h; rfl
  | cons s p ih => rw [h.1, ← Slice.pathWeight_target, ih h.2]

lemma IsDiagram.whisker {x y : List L} {p : List Q.Slice} (h : IsDiagram x p y) (u v : List L) :
    IsDiagram (u ++ x ++ v) (p.map (Slice.whisker u v)) (u ++ y ++ v) := by
  induction p generalizing x with
  | nil => cases h; rfl
  | cons s p ih =>
    refine ⟨by simp [h.1, Slice.source, Slice.whisker], ?_⟩
    have := ih h.2
    simpa [Slice.target, Slice.whisker] using this

/-- The degree of a diagram with `lam` as rightmost object: the sum over its slices. -/
def diagramDegree (lam : X) (p : List Q.Slice) : Γ := (p.map (Slice.degree lam)).sum

variable (Q) (k : Type*) [CommRing k]

/-- Formal combinations of lists of slices; the product stacks the second factor on top of the
first.
-/
abbrev DiagramAlgebra := MonoidAlgebra k (FreeMonoid Q.Slice)

/-- The element given by one slice. -/
def slice (l : List L) (g : Q.Gen) (r : List L) : Q.DiagramAlgebra k :=
  MonoidAlgebra.single (FreeMonoid.of ⟨l, g, r⟩) 1

/-- Adding the path `u` on the left and `v` on the right of every diagram. -/
def whisker (u v : List L) : Q.DiagramAlgebra k →ₐ[k] Q.DiagramAlgebra k :=
  MonoidAlgebra.mapDomainAlgHom k k (FreeMonoid.map (Slice.whisker u v))

/-- The combinations of diagrams from `x` to `y`. -/
def diagrams (x y : List L) : Submodule k (Q.DiagramAlgebra k) :=
  MonoidAlgebra.supported k k {p | IsDiagram x (FreeMonoid.toList p) y}

/-- The combinations of diagrams from `x` to `y` of degree `n`, with `lam` as rightmost object.



-/
def homogeneousDiagrams (lam : X) (x y : List L) (n : Γ) :
    Submodule k (MonoidAlgebra k (FreeMonoid Q.Slice)) :=
  MonoidAlgebra.supported k k
    {p | IsDiagram x (FreeMonoid.toList p) y ∧ diagramDegree lam (FreeMonoid.toList p) = n}

open MonoidAlgebra

variable {k} {Q}

lemma mul_mem_supported {M : Type*} [Monoid M] {s t u : Set M} {a b : MonoidAlgebra k M}
    (ha : a ∈ supported k k s) (hb : b ∈ supported k k t)
    (h : ∀ p ∈ s, ∀ q ∈ t, p * q ∈ u) : a * b ∈ supported k k u := by
  rw [supported_eq_span_single] at ha hb ⊢
  have := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨p * q, h p hp q hq, by simp⟩

lemma mul_mem_diagrams {x y z : List L} {a b : Q.DiagramAlgebra k}
    (ha : a ∈ Q.diagrams k x y) (hb : b ∈ Q.diagrams k y z) :
    a * b ∈ Q.diagrams k x z :=
  mul_mem_supported ha hb fun _ hp _ hq => by
    simpa [FreeMonoid.toList_mul] using IsDiagram.append hp hq

lemma one_mem_diagrams (x : List L) :
    (1 : Q.DiagramAlgebra k) ∈ Q.diagrams k x x := by
  rw [diagrams, supported_eq_span_single]
  exact Submodule.subset_span ⟨1, rfl, rfl⟩

lemma whisker_single (u v : List L) (p : FreeMonoid Q.Slice) (c : k) :
    Q.whisker k u v (single p c) = single (FreeMonoid.map (Slice.whisker u v) p) c := by
  simp [whisker]

lemma whisker_mem_supported {s t : Set (FreeMonoid (Q.Slice))} {u v : List L}
    {a : Q.DiagramAlgebra k} (ha : a ∈ supported k k s)
    (h : ∀ p ∈ s, FreeMonoid.map (Slice.whisker u v) p ∈ t) :
    Q.whisker k u v a ∈ supported k k t := by
  rw [supported_eq_span_single] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    exact Submodule.subset_span ⟨_, h p hp, (whisker_single u v p 1).symm⟩
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma whisker_mem_diagrams {x y : List L} (u v : List L)
    {a : Q.DiagramAlgebra k} (ha : a ∈ Q.diagrams k x y) :
    Q.whisker k u v a ∈ Q.diagrams k (u ++ x ++ v) (u ++ y ++ v) :=
  whisker_mem_supported ha fun _ hp => by
    simpa [FreeMonoid.toList_map] using IsDiagram.whisker hp u v

lemma slice_mem_diagrams (l : List L) (g : Q.Gen) (r : List L) :
    Q.slice k l g r ∈ Q.diagrams k (l ++ Q.source g ++ r) (l ++ Q.target g ++ r) := by
  rw [diagrams, supported_eq_span_single]
  exact Submodule.subset_span ⟨FreeMonoid.of ⟨l, g, r⟩, ⟨rfl, rfl⟩, rfl⟩

lemma slice_mem_diagrams_of_eq {x y : List L} (l : List L) (g : Q.Gen) (r : List L)
    (hx : l ++ Q.source g ++ r = x) (hy : l ++ Q.target g ++ r = y) :
    Q.slice k l g r ∈ Q.diagrams k x y :=
  hx ▸ hy ▸ slice_mem_diagrams l g r

lemma pow_mem_diagrams {x : List L} {a : Q.DiagramAlgebra k} (ha : a ∈ Q.diagrams k x x)
    (m : ℕ) : a ^ m ∈ Q.diagrams k x x := by
  induction m with
  | zero => simpa using one_mem_diagrams x
  | succ m ih => rw [pow_succ]; exact mul_mem_diagrams ih ha

lemma homogeneousDiagrams_le (lam : X) (x y : List L) (n : Γ) :
    Q.homogeneousDiagrams k lam x y n ≤ Q.diagrams k x y :=
  supported_mono fun _ h => h.1

lemma mul_mem_homogeneousDiagrams {lam : X} {x y z : List L} {m n p : Γ}
    {a b : Q.DiagramAlgebra k} (ha : a ∈ Q.homogeneousDiagrams k lam x y m)
    (hb : b ∈ Q.homogeneousDiagrams k lam y z n) (hp : m + n = p) :
    a * b ∈ Q.homogeneousDiagrams k lam x z p :=
  mul_mem_supported ha hb fun p hp' q hq => by
    refine ⟨by simpa [FreeMonoid.toList_mul] using IsDiagram.append hp'.1 hq.1, ?_⟩
    rw [← hp, ← hp'.2, ← hq.2]
    simp [FreeMonoid.toList_mul, diagramDegree]

lemma one_mem_homogeneousDiagrams (lam : X) (x : List L) :
    (1 : Q.DiagramAlgebra k) ∈ Q.homogeneousDiagrams k lam x x 0 := by
  rw [homogeneousDiagrams, supported_eq_span_single]
  exact Submodule.subset_span ⟨1, ⟨rfl, rfl⟩, rfl⟩

end GradedTwoQuiver

/-- A presentation of a `k`-linear 2-category: a graded 2-quiver and a set of relations,
each relation being a 2-arrow between two paths with a given rightmost object, that is, a
combination of diagrams from the one path to the other, that is to vanish.


-/
structure TwoPresentation (k L X Γ : Type*) [CommRing k] [AddCommGroup X] [AddCommGroup Γ] where
  /-- The generators. -/
  quiver : GradedTwoQuiver.{w} L X Γ
  /-- The combinations that are to vanish. -/
  relation : X → List L → List L → quiver.DiagramAlgebra k → Prop
  /-- A relation is a 2-arrow from `s` to `t`. -/
  relation_mem : ∀ x s t r, relation x s t r → r ∈ quiver.diagrams k s t

namespace TwoPresentation

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  (S : TwoPresentation.{w} k L X Γ)

/-- The relations together with the interchange of two generators separated by a path, with
nothing outside them; `relations` adds the outer paths by whiskering.


-/
inductive LocalRelation : X → List L → List L → S.quiver.DiagramAlgebra k → Prop
  | interchange (x : X) (g h : S.quiver.Gen) (m : List L) :
      LocalRelation x (S.quiver.source g ++ m ++ S.quiver.source h)
        (S.quiver.target g ++ m ++ S.quiver.target h)
        (S.quiver.slice k [] g (m ++ S.quiver.source h) *
            S.quiver.slice k (S.quiver.target g ++ m) h [] -
          S.quiver.slice k (S.quiver.source g ++ m) h [] *
            S.quiver.slice k [] g (m ++ S.quiver.target h))
  | given {x : X} {s t : List L} {r : S.quiver.DiagramAlgebra k} (h : S.relation x s t r) :
      LocalRelation x s t r

/-- The subspace of vanishing combinations of diagrams from `x` to `y` with rightmost object
`lam`: spanned by the relations whiskered on both sides, with diagrams below and above. -/
def relations (lam : X) (x y : List L) : Submodule k (S.quiver.DiagramAlgebra k) :=
  Submodule.span k {e | ∃ (u v s t : List L) (r a b : S.quiver.DiagramAlgebra k),
    S.LocalRelation (lam + S.quiver.pathWeight v) s t r ∧
      a ∈ S.quiver.diagrams k x (u ++ s ++ v) ∧ b ∈ S.quiver.diagrams k (u ++ t ++ v) y ∧
        e = a * S.quiver.whisker k u v r * b}

variable {S}

open GradedTwoQuiver

lemma mul_mem_relations_left {lam : X} {x y z : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x y) (hb : b ∈ S.relations lam y z) :
    a * b ∈ S.relations lam x z := by
  induction hb using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    exact Submodule.subset_span ⟨u, v, s, t, r, a * p, q, hr, mul_mem_diagrams ha hp, hq,
      by simp only [mul_assoc]⟩
  | zero => simp
  | add e e' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul c e _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

lemma mul_mem_relations_right {lam : X} {x y z : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.relations lam x y) (hb : b ∈ S.quiver.diagrams k y z) :
    a * b ∈ S.relations lam x z := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    exact Submodule.subset_span ⟨u, v, s, t, r, p, q * b, hr, hp, mul_mem_diagrams hq hb,
      by simp only [mul_assoc]⟩
  | zero => simp
  | add e e' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c e _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

variable (S)

/-- The relations among combinations of diagrams of degree `n`.

-/
def homogeneousRelations (lam : X) (x y : List L) (n : Γ) :
    Submodule k (S.quiver.homogeneousDiagrams k lam x y n) :=
  (S.relations lam x y).comap (S.quiver.homogeneousDiagrams k lam x y n).subtype

/-- The space of 2-arrows of degree `n` from the path `x` to the path `y` in the presented linear
2-category, `lam` being the rightmost object.


-/
abbrev TwoHom (lam : X) (x y : List L) (n : Γ) :=
  S.quiver.homogeneousDiagrams k lam x y n ⧸ S.homogeneousRelations lam x y n

/-- A path from `lam` to `mu` with a shift in `Γ`, written `E_i 1_λ{t}` for the categorified
quantum group. The formal finite direct sums of shifted paths are formed in
`TwoPresentation.Completion`.



-/
structure ShiftedPath (lam mu : X) where
  /-- The underlying path. -/
  path : List L
  /-- The path leads from `lam` to `mu`. -/
  weight_eq : lam + S.quiver.pathWeight path = mu
  /-- The shift. -/
  shift : Γ

variable {S}

/-- Vertical composition on representatives, with values in classes. -/
def verticalAux (lam : X) (x y z : List L) (m n p : Γ) (h : m + n = p) :
    S.quiver.homogeneousDiagrams k lam x y m →ₗ[k] S.quiver.homogeneousDiagrams k lam y z n →ₗ[k]
      S.TwoHom lam x z p :=
  LinearMap.mk₂ k (fun a b => Submodule.Quotient.mk
      ⟨(a : S.quiver.DiagramAlgebra k) * b, mul_mem_homogeneousDiagrams a.2 b.2 h⟩)
    (fun a a' b => by rw [← Submodule.Quotient.mk_add]; simp [add_mul])
    (fun c a b => by rw [← Submodule.Quotient.mk_smul]; simp)
    (fun a b b' => by rw [← Submodule.Quotient.mk_add]; simp [mul_add])
    (fun c a b => by rw [← Submodule.Quotient.mk_smul]; simp)

/-- Vertical composition of 2-arrows: the second is stacked on top of the first.


-/
def vertical {lam : X} {x y z : List L} {m n p : Γ} (h : m + n = p) :
    S.TwoHom lam x y m →ₗ[k] S.TwoHom lam y z n →ₗ[k] S.TwoHom lam x z p :=
  LinearMap.liftQ₂ _ _ (verticalAux lam x y z m n p h)
    (fun a ha => by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2
        (mul_mem_relations_right ha (homogeneousDiagrams_le _ _ _ _ b.2)))
    (fun b hb => by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun a => ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2
        (mul_mem_relations_left (homogeneousDiagrams_le _ _ _ _ a.2) hb))

@[simp] lemma vertical_mk {lam : X} {x y z : List L} {m n p : Γ} (h : m + n = p)
    (a : S.quiver.homogeneousDiagrams k lam x y m) (b : S.quiver.homogeneousDiagrams k lam y z n) :
    vertical (S := S) h (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨a.1 * b.1, mul_mem_homogeneousDiagrams a.2 b.2 h⟩ :=
  rfl

variable (S) in
/-- The identity 2-arrow of a path.

-/
def idHom (lam : X) (x : List L) : S.TwoHom lam x x 0 :=
  Submodule.Quotient.mk ⟨1, one_mem_homogeneousDiagrams lam x⟩

lemma slice_self_mem (lam : X) (g : S.quiver.Gen) :
    S.quiver.slice k [] g [] ∈ S.quiver.homogeneousDiagrams k lam (S.quiver.source g)
      (S.quiver.target g) (S.quiver.degree lam g) := by
  rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
  refine Submodule.subset_span ⟨FreeMonoid.of ⟨[], g, []⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [FreeMonoid.toList_of]
    exact ⟨by simp [GradedTwoQuiver.Slice.source],
      by simp [GradedTwoQuiver.IsDiagram, GradedTwoQuiver.Slice.target]⟩
  · simp [GradedTwoQuiver.diagramDegree, GradedTwoQuiver.Slice.degree]

variable (S) in
/-- The 2-arrow of a generator with the object `lam` to its right.

-/
def generatorHom (lam : X) (g : S.quiver.Gen) :
    S.TwoHom lam (S.quiver.source g) (S.quiver.target g) (S.quiver.degree lam g) :=
  Submodule.Quotient.mk ⟨S.quiver.slice k [] g [], slice_self_mem lam g⟩

namespace ShiftedPath

variable {lam mu nu : X}

instance : Category (S.ShiftedPath lam mu) where
  Hom M N := S.TwoHom lam M.path N.path (M.shift - N.shift)
  id M := Submodule.Quotient.mk ⟨1, by simpa using one_mem_homogeneousDiagrams lam M.path⟩
  comp f g := vertical (sub_add_sub_cancel _ _ _) f g
  id_comp f := by
    induction f using Submodule.Quotient.induction_on with
    | H a => simp
  comp_id f := by
    induction f using Submodule.Quotient.induction_on with
    | H a => simp
  assoc f g h := by
    induction f using Submodule.Quotient.induction_on with
    | H a =>
      induction g using Submodule.Quotient.induction_on with
      | H b =>
        induction h using Submodule.Quotient.induction_on with
        | H c => simp [mul_assoc]

instance (M N : S.ShiftedPath lam mu) : AddCommGroup (M ⟶ N) :=
  inferInstanceAs (AddCommGroup (S.TwoHom lam M.path N.path _))

instance (M N : S.ShiftedPath lam mu) : Module k (M ⟶ N) :=
  inferInstanceAs (Module k (S.TwoHom lam M.path N.path _))

lemma comp_def {M N M' : S.ShiftedPath lam mu} (f : M ⟶ N) (g : N ⟶ M') :
    f ≫ g = vertical (S := S) (lam := lam) (sub_add_sub_cancel M.shift N.shift M'.shift) f g :=
  rfl

instance : Preadditive (S.ShiftedPath lam mu) where
  add_comp M N M' f f' g := by
    simp only [comp_def]
    exact LinearMap.map_add₂ _ _ _ _
  comp_add M N M' f g g' := by
    simp only [comp_def]
    exact map_add _ _ _

instance : Linear k (S.ShiftedPath lam mu) where
  smul_comp M N M' c f g := by
    simp only [comp_def]
    exact LinearMap.map_smul₂ _ _ _ _
  comp_smul M N M' f c g := by
    simp only [comp_def]
    exact map_smul _ _ _

/-- The 2-arrow given by a combination of diagrams of the required degree. -/
def homMk {M N : S.ShiftedPath lam mu} (a : S.quiver.DiagramAlgebra k)
    (h : a ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift)) : M ⟶ N :=
  Submodule.Quotient.mk ⟨a, h⟩

lemma homMk_comp {M N M' : S.ShiftedPath lam mu} (a b : S.quiver.DiagramAlgebra k)
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam N.path M'.path (N.shift - M'.shift)) :
    homMk a ha ≫ homMk b hb =
      homMk (a * b) (mul_mem_homogeneousDiagrams ha hb (sub_add_sub_cancel _ _ _)) :=
  rfl

lemma homMk_eq {M N : S.ShiftedPath lam mu} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (h : a - b ∈ S.relations lam M.path N.path) : homMk (M := M) (N := N) a ha = homMk b hb :=
  (Submodule.Quotient.eq _).2 h

variable (S) in
/-- The identity 1-arrow of an object. -/
def identity (lam : X) : S.ShiftedPath lam lam := ⟨[], by simp, 0⟩

/-- Composition of 1-arrows: paths are concatenated and shifts are added.
-/
def hcomp (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) : S.ShiftedPath lam nu :=
  ⟨F.path ++ G.path, by
    rw [GradedTwoQuiver.pathWeight_append, add_comm (S.quiver.pathWeight F.path), ← add_assoc,
      G.weight_eq, F.weight_eq], F.shift + G.shift⟩

/-- Shifting a 1-arrow by `n`. -/
def shiftBy (n : Γ) (M : S.ShiftedPath lam mu) : S.ShiftedPath lam mu :=
  ⟨M.path, M.weight_eq, M.shift + n⟩

end ShiftedPath

end TwoPresentation

end Canon
