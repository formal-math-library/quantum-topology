import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.RingTheory.Noetherian.Basic

/-!
# A strict 2-category of graded 2-vector spaces

An object is a finite set of vertices, which are lists of one length of labelled elements of a
monoid `M` of degrees.  A 1-morphism is a finite set of paths with one number of steps, each from
a vertex of the source to a vertex of the target of the same degree, and paths compose by
concatenation, so that composition is strictly associative and unital.  A 2-morphism is a matrix
on paths with the same ends.

## Main definitions

* `ShortProofs.GradedPaths.Space M`: the objects.
* `ShortProofs.GradedPaths.Span`: the 1-morphisms.
* `ShortProofs.GradedPaths.Cell`: the 2-morphisms.
* `ShortProofs.GradedPaths.Sends`: a 2-morphism sends a path to a path.
-/

open CategoryTheory
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

/-- A vertex: a list of labelled degrees. -/
abbrev Vertex (M : Type) : Type := List (ℕ × M)

/-- A path: a vertex and a list of labelled steps, each given by the vertex that it reaches. -/
abbrev Path (M : Type) : Type := Vertex M × List (ℕ × Vertex M)

variable {k : Type} {M : Type}

/-- The last vertex of the steps `w` from `i`. -/
def tip : Vertex M → List (ℕ × Vertex M) → Vertex M
  | i, [] => i
  | _, s :: w => tip s.2 w

theorem tip_append (i : Vertex M) (w w' : List (ℕ × Vertex M)) :
    tip i (w ++ w') = tip (tip i w) w' := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => exact ih s.2

/-- The first `n` steps of a path. -/
def head (n : ℕ) (x : Path M) : Path M := (x.1, x.2.take n)

/-- A path after its first `n` steps. -/
def rest (n : ℕ) (x : Path M) : Path M := (tip x.1 (x.2.take n), x.2.drop n)

theorem tip_rest (n : ℕ) (x : Path M) : tip (rest n x).1 (rest n x).2 = tip x.1 x.2 := by
  rw [rest, ← tip_append, List.take_append_drop]

theorem head_head (m n : ℕ) (x : Path M) : head m (head (m + n) x) = head m x := by
  simp [head, List.take_take]

theorem rest_head (m n : ℕ) (x : Path M) : rest m (head (m + n) x) = head n (rest m x) := by
  simp [rest, head, List.take_take, List.drop_take]

theorem rest_rest (m n : ℕ) (x : Path M) : rest n (rest m x) = rest (m + n) x := by
  simp only [rest, List.drop_drop]
  rw [← tip_append, ← List.take_add]

/-- The concatenation of two paths. -/
def join (p q : Path M) : Path M := (p.1, p.2 ++ q.2)

theorem tip_join (p q : Path M) (h : tip p.1 p.2 = q.1) :
    tip (join p q).1 (join p q).2 = tip q.1 q.2 := by
  rw [join, tip_append, h]

theorem head_join {n : ℕ} {p : Path M} (hp : p.2.length = n) (q : Path M) :
    head n (join p q) = p := by
  subst hp
  simp [head, join]

theorem rest_join {n : ℕ} {p q : Path M} (hp : p.2.length = n) (h : tip p.1 p.2 = q.1) :
    rest n (join p q) = q := by
  subst hp
  simp [rest, join, h]

theorem join_head_rest (n : ℕ) (x : Path M) : join (head n x) (rest n x) = x := by
  simp [join, head, rest]

variable [Monoid M]

/-- The degree of a vertex. -/
def deg (v : Vertex M) : M := (v.map Prod.snd).prod

theorem deg_append (v w : Vertex M) : deg (v ++ w) = deg v * deg w := by simp [deg]

/-- An object: a finite set of vertices of one length. -/
@[ext]
structure Space (k M : Type) : Type where
  /-- The length of the vertices. -/
  len : ℕ
  /-- The vertices. -/
  pts : Finset (Vertex M)
  /-- They have one length. -/
  length_eq : ∀ v ∈ pts, v.length = len

/-- A 1-morphism: a finite set of paths with one number of steps that keep degrees. -/
@[ext]
structure Span (X Y : Space k M) : Type where
  /-- The number of steps. -/
  steps : ℕ
  /-- The paths. -/
  paths : Finset (Path M)
  /-- They have one number of steps. -/
  length_eq : ∀ x ∈ paths, x.2.length = steps
  /-- They start in the source. -/
  src_mem : ∀ x ∈ paths, x.1 ∈ X.pts
  /-- They end in the target. -/
  tgt_mem : ∀ x ∈ paths, tip x.1 x.2 ∈ Y.pts
  /-- They keep the degree. -/
  deg_eq : ∀ x ∈ paths, deg (tip x.1 x.2) = deg x.1

/-- The identity: one empty path at each vertex. -/
def Span.id (X : Space k M) : Span X X where
  steps := 0
  paths := X.pts.image fun v => (v, [])
  length_eq := by simp
  src_mem := by simp
  tgt_mem := by simp [tip]
  deg_eq := by simp [tip]

/-- The composite: the concatenations of paths that meet. -/
def Span.comp {X Y Z : Space k M} (f : Span X Y) (g : Span Y Z) : Span X Z where
  steps := f.steps + g.steps
  paths := ((f.paths ×ˢ g.paths).filter fun p => tip p.1.1 p.1.2 = p.2.1).image
    fun p => join p.1 p.2
  length_eq := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro _ ⟨p, ⟨⟨h₁, h₂⟩, -⟩, rfl⟩
    simp [join, f.length_eq _ h₁, g.length_eq _ h₂]
  src_mem := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro _ ⟨p, ⟨⟨h₁, -⟩, -⟩, rfl⟩
    exact f.src_mem p.1 h₁
  tgt_mem := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro _ ⟨p, ⟨⟨-, h₂⟩, h⟩, rfl⟩
    rw [tip_join _ _ h]
    exact g.tgt_mem _ h₂
  deg_eq := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro _ ⟨p, ⟨⟨h₁, h₂⟩, h⟩, rfl⟩
    rw [tip_join _ _ h, g.deg_eq _ h₂, ← h, f.deg_eq _ h₁]
    rfl

instance : CategoryStruct (Space k M) where
  Hom := Span
  id := Span.id
  comp := Span.comp

theorem mem_id {X : Space k M} {x : Path M} :
    x ∈ (𝟙 X : X ⟶ X).paths ↔ x.1 ∈ X.pts ∧ x.2 = [] := by
  change x ∈ (Span.id X).paths ↔ _
  simp only [Span.id, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨h, h'⟩; exact ⟨x.1, h, Prod.ext rfl h'.symm⟩

theorem mem_comp {X Y Z : Space k M} {f : X ⟶ Y} {g : Y ⟶ Z} {x : Path M} :
    x ∈ (f ≫ g).paths ↔ head f.steps x ∈ f.paths ∧ rest f.steps x ∈ g.paths := by
  change x ∈ (Span.comp f g).paths ↔ _
  simp only [Span.comp, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨p, ⟨⟨h₁, h₂⟩, h⟩, rfl⟩
    rw [head_join (f.length_eq _ h₁), rest_join (f.length_eq _ h₁) h]
    exact ⟨h₁, h₂⟩
  · exact fun h => ⟨(head f.steps x, rest f.steps x), ⟨h, rfl⟩, join_head_rest _ _⟩

theorem join_mem_comp {X Y Z : Space k M} {f : X ⟶ Y} {g : Y ⟶ Z} {p q : Path M}
    (hp : p ∈ f.paths) (hq : q ∈ g.paths) (h : tip p.1 p.2 = q.1) :
    join p q ∈ (f ≫ g).paths :=
  mem_comp.2 ⟨(head_join (f.length_eq p hp) q).symm ▸ hp,
    (rest_join (f.length_eq p hp) h).symm ▸ hq⟩

theorem span_id_comp {X Y : Space k M} (f : X ⟶ Y) : 𝟙 X ≫ f = f := by
  refine Span.ext (Nat.zero_add _) (Finset.ext fun x => ?_)
  rw [mem_comp, mem_id]
  change ((head 0 x).1 ∈ _ ∧ (head 0 x).2 = []) ∧ rest 0 x ∈ _ ↔ _
  simp only [head, rest, List.take_zero, List.drop_zero, tip, and_true, Prod.mk.eta]
  exact ⟨And.right, fun h => ⟨f.src_mem x h, h⟩⟩

theorem span_comp_id {X Y : Space k M} (f : X ⟶ Y) : f ≫ 𝟙 Y = f := by
  refine Span.ext (Nat.add_zero _) (Finset.ext fun x => ?_)
  rw [mem_comp, mem_id]
  constructor
  · rintro ⟨h, -, h'⟩
    have : head f.steps x = x := Prod.ext rfl
      (List.take_of_length_le (List.drop_eq_nil_iff.1 h'))
    rwa [this] at h
  · intro h
    have hl : x.2.length ≤ f.steps := (f.length_eq x h).le
    refine ⟨?_, ?_, List.drop_eq_nil_iff.2 hl⟩
    · rwa [head, List.take_of_length_le hl]
    · rw [rest, List.take_of_length_le hl]
      exact f.tgt_mem x h

theorem span_assoc {W X Y Z : Space k M} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  refine Span.ext (Nat.add_assoc _ _ _) (Finset.ext fun x => ?_)
  rw [mem_comp, mem_comp, mem_comp, mem_comp]
  change (head f.steps (head (f.steps + g.steps) x) ∈ _ ∧
      rest f.steps (head (f.steps + g.steps) x) ∈ _) ∧ rest (f.steps + g.steps) x ∈ _ ↔ _
  rw [head_head, rest_head, rest_rest, and_assoc]

variable [Field k]

/-- A 2-morphism: a matrix on paths with the same ends. -/
@[ext]
structure Cell {X Y : Space k M} (f g : X ⟶ Y) : Type where
  /-- The matrix. -/
  mat : Path M → Path M → k
  /-- It vanishes off the paths with the same ends. -/
  supp : ∀ x y, mat x y ≠ 0 →
    x ∈ f.paths ∧ y ∈ g.paths ∧ x.1 = y.1 ∧ tip x.1 x.2 = tip y.1 y.2

theorem Cell.mat_eq_zero_left {X Y : Space k M} {f g : X ⟶ Y} (η : Cell f g) {x : Path M}
    (h : x ∉ f.paths) (y : Path M) : η.mat x y = 0 :=
  not_not.1 fun h' => h (η.supp x y h').1

theorem Cell.mat_eq_zero_right {X Y : Space k M} {f g : X ⟶ Y} (η : Cell f g) (x : Path M)
    {y : Path M} (h : y ∉ g.paths) : η.mat x y = 0 :=
  not_not.1 fun h' => h (η.supp x y h').2.1

instance homCategory (X Y : Space k M) : Category (X ⟶ Y) where
  Hom := Cell
  id f := ⟨fun x y => if x = y ∧ x ∈ f.paths then 1 else 0, fun x y h => by
    obtain ⟨rfl, hm⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨hm, hm, rfl, rfl⟩⟩
  comp {f g h} η θ := ⟨fun x y => ∑ z ∈ g.paths, η.mat x z * θ.mat z y, fun x y hne => by
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h₁, -, e₁, e₂⟩ := η.supp x z (left_ne_zero_of_mul hz)
    obtain ⟨-, h₂, e₃, e₄⟩ := θ.supp z y (right_ne_zero_of_mul hz)
    exact ⟨h₁, h₂, e₁.trans e₃, e₂.trans e₄⟩⟩
  id_comp {f g} η := Cell.ext <| funext fun x => funext fun y => by
    by_cases hx : x ∈ f.paths
    · simp [hx]
    · simp [η.mat_eq_zero_left hx, hx]
  comp_id {f g} η := Cell.ext <| funext fun x => funext fun y => by
    dsimp only
    by_cases hy : y ∈ g.paths
    · rw [Finset.sum_eq_single y]
      · simp [hy]
      · intro z _ hz; simp [hz]
      · exact fun h => absurd hy h
    · rw [η.mat_eq_zero_right x hy]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [if_neg, mul_zero]
      rintro ⟨rfl, -⟩
      exact hy hz
  assoc η θ κ := Cell.ext <| funext fun x => funext fun y => by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- The matrix of a 2-morphism. -/
abbrev mat {X Y : Space k M} {f g : X ⟶ Y} (η : f ⟶ g) : Path M → Path M → k := Cell.mat η

theorem cell_ext {X Y : Space k M} {f g : X ⟶ Y} {η θ : f ⟶ g}
    (h : ∀ x y, mat η x y = mat θ x y) : η = θ :=
  Cell.ext (funext fun x => funext fun y => h x y)

theorem mat_supp {X Y : Space k M} {f g : X ⟶ Y} (η : f ⟶ g) {x y : Path M}
    (h : mat η x y ≠ 0) :
    x ∈ f.paths ∧ y ∈ g.paths ∧ x.1 = y.1 ∧ tip x.1 x.2 = tip y.1 y.2 :=
  Cell.supp η x y h

theorem mat_id {X Y : Space k M} (f : X ⟶ Y) (x y : Path M) :
    mat (𝟙 f) x y = if x = y ∧ x ∈ f.paths then 1 else 0 := rfl

theorem mat_comp {X Y : Space k M} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (x y : Path M) :
    mat (η ≫ θ) x y = ∑ z ∈ g.paths, mat η x z * mat θ z y := rfl

theorem mat_eqToHom {X Y : Space k M} {f g : X ⟶ Y} (h : f = g) (x y : Path M) :
    mat (eqToHom h) x y = if x = y ∧ x ∈ f.paths then 1 else 0 := by
  subst h; rfl

theorem mat_eqToHom_comp {X Y : Space k M} {f g h : X ⟶ Y} (e : f = g) (η : g ⟶ h) :
    mat (eqToHom e ≫ η) = mat η := by
  subst e; rw [eqToHom_refl, Category.id_comp]

theorem mat_comp_eqToHom {X Y : Space k M} {f g h : X ⟶ Y} (η : f ⟶ g) (e : g = h) :
    mat (η ≫ eqToHom e) = mat η := by
  subst e; rw [eqToHom_refl, Category.comp_id]

theorem mat_injective {X Y : Space k M} {f g : X ⟶ Y} :
    Function.Injective (mat : (f ⟶ g) → _) := fun _ _ h => Cell.ext h

section Linear

variable {X Y : Space k M} {f g : X ⟶ Y}

instance : Zero (f ⟶ g) := ⟨⟨fun _ _ => 0, fun _ _ h => absurd rfl h⟩⟩

instance : Add (f ⟶ g) :=
  ⟨fun η θ => ⟨fun x y => mat η x y + mat θ x y, fun x y h => by
    by_cases h₁ : mat η x y = 0
    · rw [h₁, zero_add] at h; exact mat_supp θ h
    · exact mat_supp η h₁⟩⟩

instance : Neg (f ⟶ g) :=
  ⟨fun η => ⟨fun x y => -mat η x y, fun _ _ h => mat_supp η (neg_ne_zero.1 h)⟩⟩

instance : Sub (f ⟶ g) :=
  ⟨fun η θ => ⟨fun x y => mat η x y - mat θ x y, fun x y h => by
    by_cases h₁ : mat η x y = 0
    · rw [h₁, zero_sub, neg_ne_zero] at h; exact mat_supp θ h
    · exact mat_supp η h₁⟩⟩

instance {S : Type*} [SMulZeroClass S k] : SMul S (f ⟶ g) :=
  ⟨fun r η => ⟨fun x y => r • mat η x y, fun x y h => by
    by_cases h₁ : mat η x y = 0
    · rw [h₁, smul_zero] at h; exact absurd rfl h
    · exact mat_supp η h₁⟩⟩

instance homAddCommGroup : AddCommGroup (f ⟶ g) :=
  mat_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance homModule : Module k (f ⟶ g) :=
  mat_injective.module k
    { toFun := fun η : f ⟶ g => mat η, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

theorem mat_zero (x y : Path M) : mat (0 : f ⟶ g) x y = 0 := rfl

theorem mat_add (η θ : f ⟶ g) (x y : Path M) :
    mat (η + θ) x y = mat η x y + mat θ x y := rfl

theorem mat_smul (r : k) (η : f ⟶ g) (x y : Path M) : mat (r • η) x y = r * mat η x y := rfl

end Linear

instance (X Y : Space k M) : Preadditive (X ⟶ Y) where
  homGroup _ _ := homAddCommGroup
  add_comp _ _ _ η η' θ := cell_ext fun x y => by
    simp [mat_comp, mat_add, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ η θ θ' := cell_ext fun x y => by
    simp [mat_comp, mat_add, mul_add, Finset.sum_add_distrib]

instance (X Y : Space k M) : Linear k (X ⟶ Y) where
  homModule _ _ := homModule
  smul_comp _ _ _ r η θ := cell_ext fun x y => by
    simp [mat_comp, mat_smul, Finset.mul_sum, mul_assoc]
  comp_smul _ _ _ η r θ := cell_ext fun x y => by
    simp [mat_comp, mat_smul, Finset.mul_sum, mul_left_comm]

variable {X Y Z : Space k M}

/-- Whiskering on the left with `f`. -/
def wLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  ⟨fun x y => if head f.steps x = head f.steps y ∧ head f.steps x ∈ f.paths then
      mat η (rest f.steps x) (rest f.steps y) else 0, fun x y hne => by
    obtain ⟨⟨e, hm⟩, hne⟩ := ite_ne_right_iff.1 hne
    obtain ⟨h₁, h₂, -, e'⟩ := mat_supp η hne
    refine ⟨mem_comp.2 ⟨hm, h₁⟩, mem_comp.2 ⟨e ▸ hm, h₂⟩, (Prod.ext_iff.1 e).1, ?_⟩
    rwa [tip_rest, tip_rest] at e'⟩

/-- Whiskering on the right with `g`. -/
def wRight {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) : f ≫ g ⟶ f' ≫ g :=
  ⟨fun x y => if rest f.steps x = rest f'.steps y ∧ rest f.steps x ∈ g.paths then
      mat η (head f.steps x) (head f'.steps y) else 0, fun x y hne => by
    obtain ⟨⟨e, hm⟩, hne⟩ := ite_ne_right_iff.1 hne
    obtain ⟨h₁, h₂, e', -⟩ := mat_supp η hne
    refine ⟨mem_comp.2 ⟨h₁, hm⟩, mem_comp.2 ⟨h₂, e ▸ hm⟩, e', ?_⟩
    rw [← tip_rest f.steps, ← tip_rest f'.steps y, e]⟩

theorem mat_wLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) (x y : Path M) :
    mat (wLeft f η) x y = if head f.steps x = head f.steps y ∧ head f.steps x ∈ f.paths then
      mat η (rest f.steps x) (rest f.steps y) else 0 := rfl

theorem mat_wRight {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (x y : Path M) :
    mat (wRight η g) x y = if rest f.steps x = rest f'.steps y ∧ rest f.steps x ∈ g.paths then
      mat η (head f.steps x) (head f'.steps y) else 0 := rfl

theorem mat_wLeft_pos (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) {x y : Path M}
    (e : head f.steps x = head f.steps y) (hm : head f.steps x ∈ f.paths) :
    mat (wLeft f η) x y = mat η (rest f.steps x) (rest f.steps y) :=
  if_pos ⟨e, hm⟩

theorem mat_wLeft_neg (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) {x y : Path M}
    (e : head f.steps x ≠ head f.steps y) : mat (wLeft f η) x y = 0 :=
  if_neg fun h => e h.1

theorem mat_wRight_pos {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) {x y : Path M}
    (e : rest f.steps x = rest f'.steps y) (hm : rest f.steps x ∈ g.paths) :
    mat (wRight η g) x y = mat η (head f.steps x) (head f'.steps y) :=
  if_pos ⟨e, hm⟩

theorem mat_wRight_neg {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) {x y : Path M}
    (e : rest f.steps x ≠ rest f'.steps y) : mat (wRight η g) x y = 0 :=
  if_neg fun h => e h.1

/-- A sum over the composites with a given first factor is a sum over the second factors. -/
theorem sum_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} {p : Path M} (hp : p ∈ f.paths) (F : Path M → k)
    (hF : ∀ q ∈ g.paths, F q ≠ 0 → tip p.1 p.2 = q.1) :
    (∑ z ∈ (f ≫ g).paths, if head f.steps z = p then F (rest f.steps z) else 0) =
      ∑ q ∈ g.paths, F q := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun z _ _ => rest f.steps z) (fun z hz _ => ?_)
    (fun z hz _ z' hz' _ e => ?_) (fun q hq hne => ?_) fun _ _ _ => rfl
  · exact (mem_comp.1 (Finset.mem_filter.1 hz).1).2
  · rw [← join_head_rest f.steps z, ← join_head_rest f.steps z', e,
      (Finset.mem_filter.1 hz).2, (Finset.mem_filter.1 hz').2]
  · have e := hF q hq hne
    exact ⟨join p q, Finset.mem_filter.2 ⟨join_mem_comp hp hq e,
      head_join (f.length_eq p hp) q⟩, by rwa [rest_join (f.length_eq p hp) e],
      rest_join (f.length_eq p hp) e⟩

/-- A sum over the composites with a given second factor is a sum over the first factors. -/
theorem sum_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} {q : Path M} (hq : q ∈ g.paths)
    (F : Path M → k) (hF : ∀ p ∈ f.paths, F p ≠ 0 → tip p.1 p.2 = q.1) :
    (∑ z ∈ (f ≫ g).paths, if rest f.steps z = q then F (head f.steps z) else 0) =
      ∑ p ∈ f.paths, F p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun z _ _ => head f.steps z) (fun z hz _ => ?_)
    (fun z hz _ z' hz' _ e => ?_) (fun p hp hne => ?_) fun _ _ _ => rfl
  · exact (mem_comp.1 (Finset.mem_filter.1 hz).1).1
  · rw [← join_head_rest f.steps z, ← join_head_rest f.steps z', e,
      (Finset.mem_filter.1 hz).2, (Finset.mem_filter.1 hz').2]
  · have e := hF p hp hne
    exact ⟨join p q, Finset.mem_filter.2 ⟨join_mem_comp hp hq e,
      rest_join (f.length_eq p hp) e⟩, by rwa [head_join (f.length_eq p hp)],
      head_join (f.length_eq p hp) q⟩

theorem wLeft_id (f : X ⟶ Y) (g : Y ⟶ Z) : wLeft f (𝟙 g) = 𝟙 (f ≫ g) := cell_ext fun x y => by
  rw [mat_wLeft, mat_id, mat_id]
  by_cases h : x = y ∧ x ∈ (f ≫ g).paths
  · obtain ⟨rfl, hm⟩ := h
    rw [if_pos ⟨rfl, (mem_comp.1 hm).1⟩, if_pos ⟨rfl, (mem_comp.1 hm).2⟩, if_pos ⟨rfl, hm⟩]
  · rw [if_neg h]
    split_ifs with h₁ h₂
    · exact absurd ⟨by rw [← join_head_rest f.steps x, h₁.1, h₂.1, join_head_rest],
        mem_comp.2 ⟨h₁.2, h₂.2⟩⟩ h
    all_goals rfl

theorem wRight_id (f : X ⟶ Y) (g : Y ⟶ Z) : wRight (𝟙 f) g = 𝟙 (f ≫ g) := cell_ext fun x y => by
  rw [mat_wRight, mat_id, mat_id]
  by_cases h : x = y ∧ x ∈ (f ≫ g).paths
  · obtain ⟨rfl, hm⟩ := h
    rw [if_pos ⟨rfl, (mem_comp.1 hm).2⟩, if_pos ⟨rfl, (mem_comp.1 hm).1⟩, if_pos ⟨rfl, hm⟩]
  · rw [if_neg h]
    split_ifs with h₁ h₂
    · exact absurd ⟨by rw [← join_head_rest f.steps x, h₁.1, h₂.1, join_head_rest],
        mem_comp.2 ⟨h₂.2, h₁.2⟩⟩ h
    all_goals rfl

theorem wLeft_comp (f : X ⟶ Y) {g h i : Y ⟶ Z} (η : g ⟶ h) (θ : h ⟶ i) :
    wLeft f (η ≫ θ) = wLeft f η ≫ wLeft f θ := cell_ext fun x y => by
  rw [mat_wLeft, mat_comp (wLeft f η)]
  by_cases hx : head f.steps x = head f.steps y ∧ head f.steps x ∈ f.paths
  · rw [if_pos hx, mat_comp, ← sum_comp_left hx.2 _ fun q _ hne => ?_]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [mat_wLeft, mat_wLeft]
      by_cases e : head f.steps z = head f.steps x
      · rw [if_pos e, if_pos ⟨e.symm, hx.2⟩, if_pos ⟨e.trans hx.1, e ▸ hx.2⟩]
      · rw [if_neg e, if_neg fun h => e h.1.symm, zero_mul]
    · exact (mat_supp η (left_ne_zero_of_mul hne)).2.2.1
  · rw [if_neg hx]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    rw [mat_wLeft, mat_wLeft]
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁.1.trans h₂.1, h₁.2⟩ hx
    all_goals simp

theorem wRight_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (i : Y ⟶ Z) :
    wRight (η ≫ θ) i = wRight η i ≫ wRight θ i := cell_ext fun x y => by
  rw [mat_wRight, mat_comp (wRight η i)]
  by_cases hx : rest f.steps x = rest h.steps y ∧ rest f.steps x ∈ i.paths
  · rw [if_pos hx, mat_comp, ← sum_comp_right hx.2 _ fun p _ hne => ?_]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [mat_wRight, mat_wRight]
      by_cases e : rest g.steps z = rest f.steps x
      · rw [if_pos e, if_pos ⟨e.symm, hx.2⟩, if_pos ⟨e.trans hx.1, e ▸ hx.2⟩]
      · rw [if_neg e, if_neg fun h => e h.1.symm, zero_mul]
    · exact (mat_supp η (left_ne_zero_of_mul hne)).2.2.2.symm
  · rw [if_neg hx]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    rw [mat_wRight, mat_wRight]
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁.1.trans h₂.1, h₁.2⟩ hx
    all_goals simp

theorem wLeft_id_left {g h : X ⟶ Y} (η : g ⟶ h) (x y : Path M) :
    mat (wLeft (𝟙 X) η) x y = mat η x y := by
  rw [mat_wLeft]
  change (if head 0 x = head 0 y ∧ head 0 x ∈ _ then mat η (rest 0 x) (rest 0 y) else 0) = _
  simp only [rest, head, List.take_zero, List.drop_zero, tip, Prod.mk.eta, mem_id]
  by_cases hne : mat η x y = 0
  · simp [hne]
  · obtain ⟨h₁, -, e, -⟩ := mat_supp η hne
    exact if_pos ⟨by rw [e], g.src_mem x h₁, trivial⟩

theorem wRight_id_right {f g : X ⟶ Y} (η : f ⟶ g) (x y : Path M) :
    mat (wRight η (𝟙 Y)) x y = mat η x y := by
  rw [mat_wRight]
  by_cases h : x.2.length ≤ f.steps ∧ y.2.length ≤ g.steps
  · have hx : head f.steps x = x := Prod.ext rfl (List.take_of_length_le h.1)
    have hy : head g.steps y = y := Prod.ext rfl (List.take_of_length_le h.2)
    rw [hx, hy]
    by_cases hne : mat η x y = 0
    · simp [hne]
    · obtain ⟨h₁, -, -, e⟩ := mat_supp η hne
      refine if_pos ⟨?_, mem_id.2 ⟨?_, List.drop_eq_nil_iff.2 h.1⟩⟩
      · simp only [rest, List.take_of_length_le h.1, List.take_of_length_le h.2,
          List.drop_eq_nil_iff.2 h.1, List.drop_eq_nil_iff.2 h.2, e]
      · simp only [rest, List.take_of_length_le h.1]
        exact f.tgt_mem x h₁
  · rw [if_neg]
    · by_contra hne
      obtain ⟨h₁, h₂, -, -⟩ := mat_supp η (Ne.symm hne)
      exact h ⟨(f.length_eq x h₁).le, (g.length_eq y h₂).le⟩
    · rintro ⟨e, e'⟩
      obtain ⟨-, hd⟩ := mem_id.1 e'
      have hd' := congrArg Prod.snd e
      rw [hd] at hd'
      exact h ⟨List.drop_eq_nil_iff.1 hd, List.drop_eq_nil_iff.1 hd'.symm⟩

/-- A double condition is a single one. -/
theorem ite_eq_ite_ite {α : Type} {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : P ↔ Q ∧ R) (a b : α) : (if P then a else b) = if Q then (if R then a else b) else b := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [h, hQ, hR]

variable {W : Space k M}

theorem wLeft_comp_left (f : W ⟶ X) (g : X ⟶ Y) {h i : Y ⟶ Z} (η : h ⟶ i) (x y : Path M) :
    mat (wLeft (f ≫ g) η) x y = mat (wLeft f (wLeft g η)) x y := by
  simp only [mat_wLeft, rest_rest]
  change (if head (f.steps + g.steps) x = head (f.steps + g.steps) y ∧ _ then
    mat η (rest (f.steps + g.steps) x) (rest (f.steps + g.steps) y) else 0) = _
  refine ite_eq_ite_ite ?_ _ _
  change _ ∧ head (f.steps + g.steps) x ∈ (f ≫ g).paths ↔ _
  rw [mem_comp, head_head, rest_head]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    exact ⟨⟨by rw [← head_head _ g.steps x, e, head_head], h₁⟩,
      by rw [← rest_head, e, rest_head], h₂⟩
  · rintro ⟨⟨e₁, h₁⟩, e₂, h₂⟩
    refine ⟨?_, h₁, h₂⟩
    rw [← join_head_rest f.steps (head _ x), ← join_head_rest f.steps (head _ y),
      head_head, head_head, rest_head, rest_head, e₁, e₂]

theorem wRight_comp_right {f g : W ⟶ X} (η : f ⟶ g) (h : X ⟶ Y) (i : Y ⟶ Z) (x y : Path M) :
    mat (wRight η (h ≫ i)) x y = mat (wRight (wRight η h) i) x y := by
  simp only [mat_wRight]
  change _ = if rest (f.steps + h.steps) x = rest (g.steps + h.steps) y ∧
      rest (f.steps + h.steps) x ∈ i.paths then
    (if rest f.steps (head (f.steps + h.steps) x) = rest g.steps (head (g.steps + h.steps) y) ∧
      rest f.steps (head (f.steps + h.steps) x) ∈ h.paths then
      mat η (head f.steps (head (f.steps + h.steps) x))
        (head g.steps (head (g.steps + h.steps) y)) else 0) else 0
  rw [head_head, head_head, rest_head, rest_head]
  refine ite_eq_ite_ite ?_ _ _
  rw [mem_comp, rest_rest]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    exact ⟨⟨by rw [← rest_rest, e, rest_rest], h₂⟩, by rw [e], h₁⟩
  · rintro ⟨⟨e₁, h₂⟩, e₂, h₁⟩
    refine ⟨?_, h₁, h₂⟩
    rw [← join_head_rest h.steps (rest f.steps x), ← join_head_rest h.steps (rest g.steps y),
      rest_rest, rest_rest, e₁, e₂]

theorem wRight_wLeft (f : W ⟶ X) {g g' : X ⟶ Y} (η : g ⟶ g') (h : Y ⟶ Z) (x y : Path M) :
    mat (wRight (wLeft f η) h) x y = mat (wLeft f (wRight η h)) x y := by
  simp only [mat_wLeft, mat_wRight]
  change (if rest (f.steps + g.steps) x = rest (f.steps + g'.steps) y ∧
      rest (f.steps + g.steps) x ∈ h.paths then
    (if head f.steps (head (f.steps + g.steps) x) = head f.steps (head (f.steps + g'.steps) y) ∧
      head f.steps (head (f.steps + g.steps) x) ∈ f.paths then
      mat η (rest f.steps (head (f.steps + g.steps) x))
        (rest f.steps (head (f.steps + g'.steps) y)) else 0) else 0) = _
  rw [head_head, head_head, rest_head, rest_head, rest_rest, rest_rest]
  split_ifs <;> rfl

theorem wLeft_wRight {f g : X ⟶ Y} {h i : Y ⟶ Z} (η : f ⟶ g) (θ : h ⟶ i) :
    wLeft f θ ≫ wRight η i = wRight η h ≫ wLeft g θ := cell_ext fun x y => by
  rw [mat_comp (wLeft f θ), mat_comp (wRight η h)]
  trans mat η (head f.steps x) (head g.steps y) * mat θ (rest f.steps x) (rest g.steps y)
  · by_cases hne : mat η (head f.steps x) (head g.steps y) *
        mat θ (rest f.steps x) (rest g.steps y) = 0
    · rw [hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [mat_wLeft, mat_wRight]
      split_ifs with h₁ h₂
      · rw [mul_comm, ← h₁.1, h₂.1]
        exact hne
      all_goals simp
    · obtain ⟨p₁, p₂, -, e₁⟩ := mat_supp η (left_ne_zero_of_mul hne)
      obtain ⟨q₁, q₂, e₂, -⟩ := mat_supp θ (right_ne_zero_of_mul hne)
      have e₁' : tip (head g.steps y).1 (head g.steps y).2 = (rest g.steps y).1 := rfl
      have e : tip (head f.steps x).1 (head f.steps x).2 = (rest g.steps y).1 :=
        e₁.trans e₁'
      have hl := f.length_eq _ p₁
      rw [Finset.sum_eq_single (join (head f.steps x) (rest g.steps y))]
      · rw [mat_wLeft, mat_wRight, head_join hl, rest_join hl e, if_pos ⟨rfl, p₁⟩,
          if_pos ⟨rfl, q₂⟩, mul_comm]
      · intro z _ hz
        rw [mat_wLeft, mat_wRight]
        split_ifs with h₁ h₂
        · exact absurd (by rw [h₁.1, ← h₂.1, join_head_rest]) hz
        all_goals simp
      · exact fun h => absurd (join_mem_comp p₁ q₂ e) h
  · by_cases hne : mat η (head f.steps x) (head g.steps y) *
        mat θ (rest f.steps x) (rest g.steps y) = 0
    · rw [hne]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      rw [mat_wLeft, mat_wRight]
      split_ifs with h₁ h₂
      · rw [h₂.1, ← h₁.1]
        exact hne
      all_goals simp
    · obtain ⟨p₁, p₂, -, e₁⟩ := mat_supp η (left_ne_zero_of_mul hne)
      obtain ⟨q₁, q₂, -, -⟩ := mat_supp θ (right_ne_zero_of_mul hne)
      have e : tip (head g.steps y).1 (head g.steps y).2 = (rest f.steps x).1 := e₁.symm
      have hl := g.length_eq _ p₂
      rw [Finset.sum_eq_single (join (head g.steps y) (rest f.steps x))]
      · rw [mat_wLeft, mat_wRight, head_join hl, rest_join hl e, if_pos ⟨rfl, q₁⟩,
          if_pos ⟨rfl, p₂⟩]
      · intro z _ hz
        rw [mat_wLeft, mat_wRight]
        split_ifs with h₁ h₂
        · exact absurd (by rw [h₁.1, ← h₂.1, join_head_rest]) hz
        all_goals simp
      · exact fun h => absurd (join_mem_comp p₂ q₁ e) h

theorem wLeft_eqToHom (f : X ⟶ Y) {g h : Y ⟶ Z} (e : g = h) :
    wLeft f (eqToHom e) = eqToHom (congrArg (f ≫ ·) e) := by
  subst e; exact wLeft_id f g

theorem wRight_eqToHom {f g : X ⟶ Y} (e : f = g) (h : Y ⟶ Z) :
    wRight (eqToHom e) h = eqToHom (congrArg (· ≫ h) e) := by
  subst e; exact wRight_id f h

section

omit W X Y Z

instance : Bicategory.{0, 0} (Space k M) where
  homCategory := homCategory
  whiskerLeft f _ _ η := wLeft f η
  whiskerRight η g := wRight η g
  associator f g h := eqToIso (span_assoc f g h)
  leftUnitor f := eqToIso (span_id_comp f)
  rightUnitor f := eqToIso (span_comp_id f)
  whiskerLeft_id := wLeft_id
  whiskerLeft_comp f _ _ _ η θ := wLeft_comp f η θ
  id_whiskerLeft η := cell_ext fun x y => by
    simp only [eqToIso.hom, eqToIso.inv, mat_eqToHom_comp, mat_comp_eqToHom, wLeft_id_left]
  comp_whiskerLeft f g _ _ η := cell_ext fun x y => by
    simp only [eqToIso.hom, eqToIso.inv, mat_eqToHom_comp, mat_comp_eqToHom, wLeft_comp_left]
  id_whiskerRight := wRight_id
  comp_whiskerRight η θ i := wRight_comp η θ i
  whiskerRight_id η := cell_ext fun x y => by
    simp only [eqToIso.hom, eqToIso.inv, mat_eqToHom_comp, mat_comp_eqToHom, wRight_id_right]
  whiskerRight_comp η g h := cell_ext fun x y => by
    simp only [eqToIso.hom, eqToIso.inv, mat_eqToHom_comp, mat_comp_eqToHom, wRight_comp_right]
  whisker_assoc f _ _ η h := cell_ext fun x y => by
    simp only [eqToIso.hom, eqToIso.inv, mat_eqToHom_comp, mat_comp_eqToHom, wRight_wLeft]
  whisker_exchange η θ := wLeft_wRight η θ
  pentagon f g h i := by simp [wLeft_eqToHom, wRight_eqToHom]
  triangle f g := by simp [wLeft_eqToHom, wRight_eqToHom]

instance : Bicategory.Strict (Space k M) where
  id_comp := span_id_comp
  comp_id := span_comp_id
  assoc := span_assoc

open Bicategory in
instance : LocallyLinear k (Space k M) where
  homFinite X Y := ⟨fun f g => by
    let L : (f ⟶ g) →ₗ[k] (f.paths → g.paths → k) :=
      { toFun := fun η x y => mat η x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective L fun η θ h => cell_ext fun x y => ?_
    by_cases hx : x ∈ f.paths
    · by_cases hy : y ∈ g.paths
      · exact congrFun (congrFun h ⟨x, hx⟩) ⟨y, hy⟩
      · exact (Cell.mat_eq_zero_right η x hy).trans (Cell.mat_eq_zero_right θ x hy).symm
    · exact (Cell.mat_eq_zero_left η hx y).trans (Cell.mat_eq_zero_left θ hx y).symm⟩
  whiskerLeft_add f _ _ η θ := cell_ext fun x y => by
    change mat (wLeft f (η + θ)) x y = mat (wLeft f η) x y + mat (wLeft f θ) x y
    rw [mat_wLeft, mat_wLeft, mat_wLeft]
    split_ifs <;> simp [mat_add]
  whiskerLeft_smul f _ _ r η := cell_ext fun x y => by
    change mat (wLeft f (r • η)) x y = r * mat (wLeft f η) x y
    rw [mat_wLeft, mat_wLeft]
    split_ifs <;> simp [mat_smul]
  add_whiskerRight η θ g := cell_ext fun x y => by
    change mat (wRight (η + θ) g) x y = mat (wRight η g) x y + mat (wRight θ g) x y
    rw [mat_wRight, mat_wRight, mat_wRight]
    split_ifs <;> simp [mat_add]
  smul_whiskerRight r η g := cell_ext fun x y => by
    change mat (wRight (r • η) g) x y = r * mat (wRight η g) x y
    rw [mat_wRight, mat_wRight]
    split_ifs <;> simp [mat_smul]

end

end ShortProofs.GradedPaths
