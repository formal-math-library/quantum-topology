import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.CategoryTheory.Endomorphism

/-!
# Evaluation of diagrams in an action

In a representation, that is, an action on objects with weights satisfying the quiver Hecke
relations in which the comparisons are invertible, every combination of diagrams evaluates to a
morphism, compatibly with stacking and whiskering.

## Main statements

* `Canon.TwoKacMoody.Action.eval_mul`: stacking evaluates to composition.
* `Canon.TwoKacMoody.Action.eval_whisker`: whiskering evaluates to the functor of the left path at
  the object reached by the right path.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} {X Γ : Type*} [AddCommGroup X] [AddCommGroup Γ] {Ca : GeneralizedCartanMatrix I}

namespace Action

variable (A : Action k C I)

/-- A polynomial in the dots of the left and of the right strand of two upward strands. -/
def evalTwo (p : MvPolynomial (Fin 2) k) (i j : I) (M : C) :
    (A.G (pos i)).obj ((A.G (pos j)).obj M) ⟶ (A.G (pos i)).obj ((A.G (pos j)).obj M) :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p •
    ((A.dotPow i (m 0)).app _ ≫ (A.G (pos i)).map ((A.dotPow j (m 1)).app M))

/-- The divided difference of a polynomial in the dots of three upward strands coloured `i j i`. -/
def evalDiff (p : MvPolynomial (Fin 2) k) (i j : I) (M : C) :
    (A.G (pos i)).obj ((A.G (pos j)).obj ((A.G (pos i)).obj M)) ⟶
      (A.G (pos i)).obj ((A.G (pos j)).obj ((A.G (pos i)).obj M)) :=
  ∑ m ∈ p.support, MvPolynomial.coeff m p • ∑ n ∈ Finset.range (m 0),
    ((A.dotPow i n).app _ ≫
      (A.G (pos i)).map ((A.G (pos j)).map ((A.dotPow i (m 0 - 1 - n)).app M))) ≫
        (A.G (pos i)).map ((A.dotPow j (m 1)).app _)

/-- The action is a representation of the 2-Kac–Moody algebra with parameters `Q` on the objects
with weights: the functors shift weights by the roots, the quiver Hecke relations and the zigzags
hold there and the comparisons are invertible. -/
structure IsRepresentation (R : GeneralizedRootDatum Ca X)
    (Q : I → I → MvPolynomial (Fin 2) k) (HasWeight : C → X → Prop) : Prop where
  map_weight : ∀ s {M x}, HasWeight M x → HasWeight ((A.G s).obj M) (x + R.signedRoot s)
  zigzag_pos : ∀ i {M x}, HasWeight M x →
    (A.G (pos i)).map (A.unitApp i M) ≫ A.counitApp i ((A.G (pos i)).obj M) = 𝟙 _
  zigzag_neg : ∀ i {M x}, HasWeight M x →
    A.unitApp i ((A.G (neg i)).obj M) ≫ (A.G (neg i)).map (A.counitApp i M) = 𝟙 _
  nilHecke_left : ∀ i {M x}, HasWeight M x →
    (A.dot i).app ((A.G (pos i)).obj M) ≫ A.crossApp i i M -
      A.crossApp i i M ≫ (A.G (pos i)).map ((A.dot i).app M) = 𝟙 _
  nilHecke_right : ∀ i {M x}, HasWeight M x →
    A.crossApp i i M ≫ (A.dot i).app ((A.G (pos i)).obj M) -
      (A.G (pos i)).map ((A.dot i).app M) ≫ A.crossApp i i M = 𝟙 _
  dotSlide_left : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    (A.dot i).app ((A.G (pos j)).obj M) ≫ A.crossApp i j M =
      A.crossApp i j M ≫ (A.G (pos j)).map ((A.dot i).app M)
  dotSlide_right : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    (A.G (pos i)).map ((A.dot j).app M) ≫ A.crossApp i j M =
      A.crossApp i j M ≫ (A.dot j).app ((A.G (pos i)).obj M)
  cross_square : ∀ i j {M x}, HasWeight M x →
    A.crossApp i j M ≫ A.crossApp j i M = A.evalTwo (Q i j) i j M
  braid : ∀ i j l, (i = l → i = j) → ∀ {M x}, HasWeight M x →
    A.crossApp i j ((A.G (pos l)).obj M) ≫ (A.G (pos j)).map (A.crossApp i l M) ≫
        A.crossApp j l ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (A.crossApp j l M) ≫ A.crossApp i l ((A.G (pos j)).obj M) ≫
        (A.G (pos l)).map (A.crossApp i j M)
  braid_difference : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    A.crossApp i j ((A.G (pos i)).obj M) ≫ (A.G (pos j)).map (A.crossApp i i M) ≫
        A.crossApp j i ((A.G (pos i)).obj M) -
      (A.G (pos i)).map (A.crossApp j i M) ≫ A.crossApp i i ((A.G (pos j)).obj M) ≫
        (A.G (pos i)).map (A.crossApp i j M) = A.evalDiff (Q i j) i j M
  isIso_sigma : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x → IsIso (A.sigma i j M)
  exists_inverse : ∀ i {M x}, HasWeight M x →
    ∃ e : A.Entries i M, IsInverse (R.coroot i x) e

variable (R : GeneralizedRootDatum Ca X) (deg : X → Generator I → Γ)

open scoped Classical in
/-- The inverse of a comparison of distinct colours, zero where it is not invertible. -/
def sigmaInv (i j : I) (M : C) :
    (A.G (neg j)).obj ((A.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((A.G (neg j)).obj M) :=
  if _ : IsIso (A.sigma i j M) then inv (A.sigma i j M) else 0

open scoped Classical in
/-- Entries that invert the comparison of index `n`, zero if there are none. -/
def entries (n : ℤ) (i : I) (M : C) : A.Entries i M :=
  if h : ∃ e : A.Entries i M, IsInverse n e then h.choose else ⟨0, fun _ => 0, fun _ => 0⟩

open scoped Classical in
/-- The morphism of a generator at an object with the weight `x`. -/
def genApp (x : X) (M : C) : ∀ g : Generator I, A.pathObj g.source M ⟶ A.pathObj g.target M
  | .dot i => (A.dot i).app M
  | .cross i j => (A.cross i j).app M
  | .unit i => (A.unit i).app M
  | .counit i => (A.counit i).app M
  | .crossInv i j => if h : i = j then h ▸ (A.entries (R.coroot i x) i M).crossInv
      else A.sigmaInv i j M
  | .cupInv i m => (A.entries (R.coroot i x) i M).cupInv m
  | .capInv i m => (A.entries (R.coroot i x) i M).capInv m

variable {A R} {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop}

lemma entries_spec {n : ℤ} {i : I} {M : C} (h : ∃ e : A.Entries i M, IsInverse n e) :
    IsInverse n (A.entries n i M) := by
  rw [entries, dif_pos h]
  exact h.choose_spec

lemma genApp_crossInv_self (x : X) (M : C) (i : I) :
    A.genApp R x M (.crossInv i i) = (A.entries (R.coroot i x) i M).crossInv := by
  simp [genApp]; rfl

lemma genApp_crossInv_of_ne (x : X) (M : C) {i j : I} (h : i ≠ j) :
    A.genApp R x M (.crossInv i j) = A.sigmaInv i j M := by
  simp [genApp, h]; rfl

variable (hA : A.IsRepresentation R Q HasWeight)

include hA in
lemma IsRepresentation.genApp_natural {x : X} {M N : C} (hM : HasWeight M x) (hN : HasWeight N x)
    (f : M ⟶ N) (g : Generator I) :
    A.pathMap g.source f ≫ A.genApp R x N g = A.genApp R x M g ≫ A.pathMap g.target f := by
  cases g with
  | dot i => exact (A.dot i).naturality f
  | cross i j => exact (A.cross i j).naturality f
  | unit i => exact (A.unit i).naturality f
  | counit i => exact (A.counit i).naturality f
  | crossInv i j =>
    show (A.G (neg j)).map ((A.G (pos i)).map f) ≫ _ = _ ≫ (A.G (pos i)).map ((A.G (neg j)).map f)
    by_cases h : i = j
    · subst h
      rw [genApp_crossInv_self, genApp_crossInv_self]
      exact (entries_spec (hA.exists_inverse i hM)).crossInv_natural
        (entries_spec (hA.exists_inverse i hN)) f
    · rw [genApp_crossInv_of_ne x N h, genApp_crossInv_of_ne x M h]
      have := hA.isIso_sigma i j h hM
      have := hA.isIso_sigma i j h hN
      rw [sigmaInv, dif_pos ‹_›, sigmaInv, dif_pos ‹_›, IsIso.comp_inv_eq, Category.assoc,
        IsIso.eq_inv_comp]
      exact (A.sigma_naturality i j f).symm
  | cupInv i m =>
    exact (entries_spec (hA.exists_inverse i hM)).cupInv_natural
      (entries_spec (hA.exists_inverse i hN)) f m
  | capInv i m =>
    exact (entries_spec (hA.exists_inverse i hM)).capInv_natural
      (entries_spec (hA.exists_inverse i hN)) f m

include hA in
lemma IsRepresentation.pathObj_weight {M : C} {x : X} (h : HasWeight M x) (w : SignedSequence I) :
    HasWeight (A.pathObj w M) (x + (quiver R deg).pathWeight w) := by
  induction w with
  | nil => simpa using h
  | cons s w ih =>
    rw [GradedTwoQuiver.pathWeight_cons, add_left_comm, add_comm]
    exact hA.map_weight s ih

section evaluation

variable (A R) (lam : X) (M : C)

/-- The morphism of a slice. -/
def sliceApp (s : (quiver R deg).Slice) : A.pathObj s.source M ⟶ A.pathObj s.target M :=
  eqToHom (by simp [GradedTwoQuiver.Slice.source, pathObj_append]) ≫
    A.pathMap s.left (A.genApp R (lam + (quiver R deg).pathWeight s.right)
      (A.pathObj s.right M) s.gen) ≫
    eqToHom (by simp [GradedTwoQuiver.Slice.target, pathObj_append])

open scoped Classical in
/-- The morphism of a list of slices, zero if it is no diagram. -/
def evalList (y : SignedSequence I) : ∀ (x : SignedSequence I),
    List (quiver R deg).Slice → (A.pathObj x M ⟶ A.pathObj y M)
  | x, [] => if h : x = y then eqToHom (congrArg (A.pathObj · M) h) else 0
  | x, s :: p => if h : x = s.source then
      eqToHom (congrArg (A.pathObj · M) h) ≫ A.sliceApp R deg lam M s ≫
        evalList y s.target p
    else 0

/-- The morphism of a combination of diagrams. -/
def eval (x y : SignedSequence I) :
    (quiver R deg).DiagramAlgebra k →ₗ[k] (A.pathObj x M ⟶ A.pathObj y M) :=
  (Finsupp.linearCombination k fun p => A.evalList R deg lam M y x (FreeMonoid.toList p)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

variable {A R deg lam M}

lemma eval_single (x y : SignedSequence I) (p : FreeMonoid (quiver R deg).Slice) (c : k) :
    A.eval R deg lam M x y (MonoidAlgebra.single p c) =
      c • A.evalList R deg lam M y x (FreeMonoid.toList p) := by
  simp [eval]

lemma eval_one (x : SignedSequence I) : A.eval R deg lam M x x 1 = 𝟙 _ := by
  rw [MonoidAlgebra.one_def, eval_single, one_smul, FreeMonoid.toList_one, evalList, dif_pos rfl,
    eqToHom_refl]

lemma evalList_append {x y z : SignedSequence I} (p q : List (quiver R deg).Slice)
    (hp : GradedTwoQuiver.IsDiagram x p y) :
    A.evalList R deg lam M z x (p ++ q) =
      A.evalList R deg lam M y x p ≫ A.evalList R deg lam M z y q := by
  induction p generalizing x with
  | nil =>
    cases hp
    rw [evalList, dif_pos rfl, List.nil_append, eqToHom_refl, Category.id_comp]
  | cons s p ih =>
    rw [List.cons_append, evalList, dif_pos hp.1, evalList, dif_pos hp.1, ih hp.2]
    simp

/-- Stacking evaluates to composition. -/
lemma eval_mul {x y z : SignedSequence I} {a b : (quiver R deg).DiagramAlgebra k}
    (ha : a ∈ (quiver R deg).diagrams k x y) (hb : b ∈ (quiver R deg).diagrams k y z) :
    A.eval R deg lam M x z (a * b) =
      A.eval R deg lam M x y a ≫ A.eval R deg lam M y z b := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at ha hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ h h' => simp [add_mul, h, h']
  | smul c a _ h => simp [h]
  | mem a ha =>
    obtain ⟨p, hp, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | zero => simp
    | add b b' _ _ h h' => simp [mul_add, h, h']
    | smul c b _ h => simp [h]
    | mem b hb =>
      obtain ⟨q, hq, rfl⟩ := hb
      rw [MonoidAlgebra.single_mul_single, eval_single, eval_single, eval_single, one_mul,
        one_smul, one_smul, one_smul, FreeMonoid.toList_mul]
      exact evalList_append _ _ hp

lemma evalList_whisker {x y : SignedSequence I} (u v : SignedSequence I)
    (p : List (quiver R deg).Slice) (hp : GradedTwoQuiver.IsDiagram x p y) :
    A.evalList R deg lam M (u ++ y ++ v) (u ++ x ++ v)
        (p.map (GradedTwoQuiver.Slice.whisker u v)) =
      eqToHom (by rw [pathObj_append, pathObj_append]) ≫
        A.pathMap u (A.evalList R deg (lam + (quiver R deg).pathWeight v) (A.pathObj v M) y x p) ≫
          eqToHom (by rw [pathObj_append, pathObj_append]) := by
  induction p generalizing x with
  | nil =>
    cases hp
    simp [evalList]
  | cons s p ih =>
    obtain ⟨rfl, hp⟩ := hp
    have hs : u ++ s.source ++ v = (s.whisker u v).source := by
      simp [GradedTwoQuiver.Slice.source, GradedTwoQuiver.Slice.whisker]
    have ht : (s.whisker u v).target = u ++ s.target ++ v := by
      simp [GradedTwoQuiver.Slice.target, GradedTwoQuiver.Slice.whisker]
    have hcast : ∀ {a b : SignedSequence I} (h : a = b) (q : List (quiver R deg).Slice),
        A.evalList R deg lam M (u ++ y ++ v) a q = eqToHom (congrArg (A.pathObj · M) h) ≫
          A.evalList R deg lam M (u ++ y ++ v) b q := by
      rintro a b rfl q
      simp
    rw [List.map_cons, evalList, dif_pos hs, hcast ht, ih hp, evalList, dif_pos rfl]
    rcases s with ⟨l, g, r⟩
    have hcast' : ∀ (x : X) {M' M'' : C} (h : M' = M''),
        A.genApp R x M' g = eqToHom (congrArg (A.pathObj g.source) h) ≫ A.genApp R x M'' g ≫
          eqToHom (congrArg (A.pathObj g.target) h).symm := by
      rintro x M' M'' rfl
      simp
    simp only [sliceApp, GradedTwoQuiver.Slice.whisker, pathMap_comp, pathMap_eqToHom,
      eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans_assoc,
      GradedTwoQuiver.pathWeight_append]
    rw [hcast' _ (A.pathObj_append r v M), add_comm ((quiver R deg).pathWeight r), ← add_assoc,
      pathMap_append]
    simp only [Category.assoc, pathMap_comp, pathMap_eqToHom]
    repeat erw [eqToHom_trans_assoc]

/-- Whiskering evaluates to the functor of the left path at the object of the right path. -/
lemma eval_whisker {x y : SignedSequence I} (u v : SignedSequence I)
    {a : (quiver R deg).DiagramAlgebra k} (ha : a ∈ (quiver R deg).diagrams k x y) :
    A.eval R deg lam M (u ++ x ++ v) (u ++ y ++ v) ((quiver R deg).whisker k u v a) =
      eqToHom (by rw [pathObj_append, pathObj_append]) ≫
        A.pathMap u (A.eval R deg (lam + (quiver R deg).pathWeight v) (A.pathObj v M) x y a) ≫
          eqToHom (by rw [pathObj_append, pathObj_append]) := by
  rw [GradedTwoQuiver.diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ h h' => simp [h, h']
  | smul c a _ h => simp [h]
  | mem a ha =>
    obtain ⟨p, hp, rfl⟩ := ha
    rw [GradedTwoQuiver.whisker_single, eval_single, eval_single, one_smul, one_smul,
      FreeMonoid.toList_map]
    exact evalList_whisker u v _ hp

/-- A diagram with coefficient one evaluates through its list of slices. -/
lemma eval_single_one (x y : SignedSequence I) (p : FreeMonoid (quiver R deg).Slice) :
    A.eval R deg lam M x y (MonoidAlgebra.single p 1) =
      A.evalList R deg lam M y x (FreeMonoid.toList p) := by
  rw [eval_single, one_smul]

omit [Preadditive C] in
/-- Composites of morphisms that agree up to casts agree up to casts. -/
lemma heq_comp' {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc
  rw [eq_of_heq hf, eq_of_heq hg]

lemma sliceApp_heq (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    A.sliceApp R deg lam M ⟨l, g, r⟩ ≍
      A.pathMap l (A.genApp R (lam + (quiver R deg).pathWeight r) (A.pathObj r M) g) := by
  simp only [sliceApp]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

lemma evalList_cons_self {y : SignedSequence I} (s : (quiver R deg).Slice)
    (p : List (quiver R deg).Slice) :
    A.evalList R deg lam M y s.source (s :: p) =
      A.sliceApp R deg lam M s ≫ A.evalList R deg lam M y s.target p := by
  rw [evalList, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- Peeling the lowest slice off a diagram, up to casts. -/
lemma evalList_step {y : SignedSequence I} (l : SignedSequence I) (g : Generator I)
    (r : SignedSequence I) {p : List (quiver R deg).Slice}
    {f : A.pathObj l (A.pathObj g.target (A.pathObj r M)) ⟶ A.pathObj y M}
    (h : A.evalList R deg lam M y (l ++ g.target ++ r) p ≍ f) :
    A.evalList R deg lam M y (l ++ g.source ++ r) (⟨l, g, r⟩ :: p) ≍
      A.pathMap l (A.genApp R (lam + (quiver R deg).pathWeight r) (A.pathObj r M) g) ≫ f := by
  rw [show l ++ g.source ++ r = (⟨l, g, r⟩ : (quiver R deg).Slice).source from rfl,
    evalList_cons_self]
  exact heq_comp' (by simp [GradedTwoQuiver.Slice.source, pathObj_append])
    (by simp [GradedTwoQuiver.Slice.target, pathObj_append]) rfl (sliceApp_heq l g r) h

/-- The diagram of a single slice, up to casts. -/
lemma evalList_last (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    A.evalList R deg lam M (l ++ g.target ++ r) (l ++ g.source ++ r) [⟨l, g, r⟩] ≍
      A.pathMap l (A.genApp R (lam + (quiver R deg).pathWeight r) (A.pathObj r M) g) := by
  rw [show l ++ g.source ++ r = (⟨l, g, r⟩ : (quiver R deg).Slice).source from rfl,
    evalList_cons_self, show l ++ g.target ++ r = (⟨l, g, r⟩ :
        (quiver R deg).Slice).target from rfl,
    evalList, dif_pos rfl, eqToHom_refl, Category.comp_id]
  exact sliceApp_heq l g r

end evaluation

end Action

end Canon.TwoKacMoody
