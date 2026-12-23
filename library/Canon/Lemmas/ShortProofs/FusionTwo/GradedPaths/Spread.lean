import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Basic

/-!
# Spreading paths over a set of vertices

Joining every vertex of a path to one fixed vertex, for each vertex of a fixed set, is a strict
linear 2-functor of the 2-category of paths.  Tensoring with an object on either side is an
instance.

## Main definitions

* `ShortProofs.GradedPaths.twoCat k M`: paths as a linear strict 2-category.
* `ShortProofs.GradedPaths.Spread`: the data of such a 2-functor.
* `ShortProofs.GradedPaths.Spread.twoFun`: the 2-functor.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

/-- The linear strict 2-category of spaces, spans and cells. -/
abbrev twoCat (k M : Type) [Field k] [Monoid M] : LinearTwoCat.{0, 0} k where
  Obj := Space k M

variable {k M : Type} [Monoid M]

/-- A path with every vertex moved by `a`. -/
def push (a : Vertex M → Vertex M) (x : Path M) : Path M :=
  (a x.1, x.2.map fun s => (s.1, a s.2))

omit [Monoid M] in
theorem tip_push (a : Vertex M → Vertex M) (i : Vertex M) (w : List (ℕ × Vertex M)) :
    tip (a i) (w.map fun s => (s.1, a s.2)) = a (tip i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => exact ih s.2

omit [Monoid M] in
theorem tip_push' (a : Vertex M → Vertex M) (x : Path M) :
    tip (push a x).1 (push a x).2 = a (tip x.1 x.2) :=
  tip_push a x.1 x.2

omit [Monoid M] in
theorem head_push (a : Vertex M → Vertex M) (n : ℕ) (x : Path M) :
    head n (push a x) = push a (head n x) := by
  simp [head, push, List.map_take]

omit [Monoid M] in
theorem rest_push (a : Vertex M → Vertex M) (n : ℕ) (x : Path M) :
    rest n (push a x) = push a (rest n x) := by
  simp only [rest, push, ← List.map_take, ← List.map_drop, tip_push]

omit [Monoid M] in
theorem join_push (a : Vertex M → Vertex M) (p q : Path M) :
    join (push a p) (push a q) = push a (join p q) := by
  simp [join, push]

omit [Monoid M] in
theorem push_injective {a : Vertex M → Vertex M} (ha : Function.Injective a) :
    Function.Injective (push a) := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have hi : Function.Injective fun s : ℕ × Vertex M => (s.1, a s.2) := fun s t e =>
    Prod.ext (Prod.ext_iff.1 e).1 (ha (Prod.ext_iff.1 e).2)
  exact Prod.ext (ha h₁) (List.map_injective_iff.2 hi h₂)

variable [Field k] {X Y Z : Space k M}

/-- Two 2-morphisms are equal when their entries on paths of source and target are. -/
theorem cell_ext_mem {f g : X ⟶ Y} {η θ : f ⟶ g}
    (h : ∀ x ∈ f.paths, ∀ y ∈ g.paths, mat η x y = mat θ x y) : η = θ := cell_ext fun x y => by
  by_cases hx : x ∈ f.paths
  · by_cases hy : y ∈ g.paths
    · exact h x hx y hy
    · exact (Cell.mat_eq_zero_right η x hy).trans (Cell.mat_eq_zero_right θ x hy).symm
  · exact (Cell.mat_eq_zero_left η hx y).trans (Cell.mat_eq_zero_left θ hx y).symm

/-- The data of spreading: a finite set of vertices, each of which moves all vertices injectively,
different ones to different places, keeping equalities of degrees. -/
structure Spread (k M : Type) [Field k] [Monoid M] where
  /-- The set. -/
  pts : Finset (Vertex M)
  /-- The map of objects. -/
  obj : Space k M → Space k M
  /-- The motion by a vertex. -/
  act : Vertex M → Vertex M → Vertex M
  /-- The vertices of an image. -/
  mem_obj : ∀ (X : Space k M) (x : Vertex M),
    x ∈ (obj X).pts ↔ ∃ p ∈ pts, ∃ v ∈ X.pts, act p v = x
  /-- Different vertices move to different places. -/
  act_inj : ∀ p ∈ pts, ∀ p' ∈ pts, ∀ v v' : Vertex M, act p v = act p' v' → p = p' ∧ v = v'
  /-- Equal degrees stay equal. -/
  deg_act : ∀ (p v w : Vertex M), deg v = deg w → deg (act p v) = deg (act p w)

namespace Spread

variable (S : Spread k M)

theorem push_inj {p p' : Vertex M} (hp : p ∈ S.pts) (hp' : p' ∈ S.pts) {x y : Path M}
    (h : push (S.act p) x = push (S.act p') y) : p = p' ∧ x = y := by
  obtain rfl := (S.act_inj p hp p' hp' _ _ (Prod.ext_iff.1 h).1).1
  exact ⟨rfl, push_injective (fun v w e => (S.act_inj p hp p hp v w e).2) h⟩

/-- The image of a 1-morphism. -/
def span (f : X ⟶ Y) : S.obj X ⟶ S.obj Y where
  steps := f.steps
  paths := (S.pts ×ˢ f.paths).image fun r => push (S.act r.1) r.2
  length_eq := by
    simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨r, ⟨-, h⟩, rfl⟩
    simp [push, f.length_eq _ h]
  src_mem := by
    simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨r, ⟨h₁, h⟩, rfl⟩
    exact (S.mem_obj _ _).2 ⟨r.1, h₁, r.2.1, f.src_mem _ h, rfl⟩
  tgt_mem := by
    simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨r, ⟨h₁, h⟩, rfl⟩
    exact (S.mem_obj _ _).2 ⟨r.1, h₁, _, f.tgt_mem _ h, (tip_push' _ _).symm⟩
  deg_eq := by
    simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨r, ⟨-, h⟩, rfl⟩
    rw [tip_push']
    exact S.deg_act _ _ _ (f.deg_eq _ h)

theorem mem_span {f : X ⟶ Y} {x : Path M} :
    x ∈ (S.span f).paths ↔ ∃ p ∈ S.pts, ∃ q ∈ f.paths, push (S.act p) q = x := by
  simp only [span, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

theorem push_mem {f : X ⟶ Y} {p : Vertex M} (hp : p ∈ S.pts) {q : Path M} (hq : q ∈ f.paths) :
    push (S.act p) q ∈ (S.span f).paths :=
  S.mem_span.2 ⟨p, hp, q, hq, rfl⟩

/-- The image of a 2-morphism. -/
def cell {f g : X ⟶ Y} (η : f ⟶ g) : S.span f ⟶ S.span g :=
  ⟨fun x y => ∑ p ∈ S.pts, ∑ q ∈ f.paths, ∑ r ∈ g.paths,
      if push (S.act p) q = x ∧ push (S.act p) r = y then mat η q r else 0, fun x y h => by
    obtain ⟨p, hp, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨r, hr, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨⟨rfl, rfl⟩, hne⟩ := ite_ne_right_iff.1 h
    obtain ⟨-, -, e₁, e₂⟩ := mat_supp η hne
    exact ⟨S.push_mem hp hq, S.push_mem hp hr, congrArg (S.act p) e₁,
      by rw [tip_push', tip_push', e₂]⟩⟩

theorem mat_cell {f g : X ⟶ Y} (η : f ⟶ g) {p p' : Vertex M} (hp : p ∈ S.pts)
    (hp' : p' ∈ S.pts) {q r : Path M} (hq : q ∈ f.paths) (hr : r ∈ g.paths) :
    mat (S.cell η) (push (S.act p) q) (push (S.act p') r) =
      if p = p' then mat η q r else 0 := by
  change (∑ a ∈ S.pts, ∑ b ∈ f.paths, ∑ c ∈ g.paths,
    if push (S.act a) b = push (S.act p) q ∧ push (S.act a) c = push (S.act p') r then
      mat η b c else 0) = _
  by_cases e : p = p'
  · subst e
    rw [if_pos rfl, Finset.sum_eq_single p, Finset.sum_eq_single q, Finset.sum_eq_single r,
      if_pos ⟨rfl, rfl⟩]
    · exact fun c _ hc => if_neg fun h => hc (S.push_inj hp hp h.2).2
    · exact fun h => absurd hr h
    · exact fun b _ hb => Finset.sum_eq_zero fun c _ =>
        if_neg fun h => hb (S.push_inj hp hp h.1).2
    · exact fun h => absurd hq h
    · exact fun a ha hne => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        if_neg fun h => hne (S.push_inj ha hp h.1).1
    · exact fun h => absurd hp h
  · rw [if_neg e]
    exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun c _ => if_neg fun h => e ((S.push_inj ha hp h.1).1.symm.trans (S.push_inj ha hp' h.2).1)

/-- Equality of 2-morphisms between images, checked on images of paths. -/
theorem cell_ext_push {f g : X ⟶ Y} {η θ : S.span f ⟶ S.span g}
    (h : ∀ p ∈ S.pts, ∀ p' ∈ S.pts, ∀ q ∈ f.paths, ∀ r ∈ g.paths,
      mat η (push (S.act p) q) (push (S.act p') r) =
        mat θ (push (S.act p) q) (push (S.act p') r)) : η = θ :=
  cell_ext_mem fun x hx y hy => by
    obtain ⟨p, hp, q, hq, rfl⟩ := S.mem_span.1 hx
    obtain ⟨p', hp', r, hr, rfl⟩ := S.mem_span.1 hy
    exact h p hp p' hp' q hq r hr

theorem span_id (X : Space k M) : S.span (𝟙 X) = 𝟙 (S.obj X) := by
  refine Span.ext rfl (Finset.ext fun x => ?_)
  rw [mem_span, mem_id]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_id.1 hq
    exact ⟨(S.mem_obj _ _).2 ⟨p, hp, _, h₁, rfl⟩, by simp [push, h₂]⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p, hp, v, hv, e⟩ := (S.mem_obj _ _).1 h₁
    exact ⟨p, hp, (v, []), mem_id.2 ⟨hv, rfl⟩, Prod.ext e (by simp [push, h₂])⟩

theorem span_comp (f : X ⟶ Y) (g : Y ⟶ Z) : S.span (f ≫ g) = S.span f ≫ S.span g := by
  refine Span.ext rfl (Finset.ext fun x => ?_)
  rw [mem_comp, mem_span]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_comp.1 hq
    change head f.steps _ ∈ _ ∧ rest f.steps _ ∈ _
    rw [head_push, rest_push]
    exact ⟨S.push_mem hp h₁, S.push_mem hp h₂⟩
  · rintro ⟨h₁, h₂⟩
    change head f.steps x ∈ _ at h₁
    change rest f.steps x ∈ _ at h₂
    obtain ⟨p, hp, q, hq, e⟩ := S.mem_span.1 h₁
    obtain ⟨p', hp', r, hr, e'⟩ := S.mem_span.1 h₂
    have hact : S.act p (tip q.1 q.2) = S.act p' r.1 := by
      rw [← tip_push' (S.act p) q, e]
      exact (congrArg Prod.fst e').symm
    obtain ⟨rfl, ht⟩ := S.act_inj p hp p' hp' _ _ hact
    exact ⟨p, hp, join q r, join_mem_comp hq hr ht,
      by rw [← join_push, e, e', join_head_rest]⟩

/-- The functor on a category of 1-morphisms. -/
def functor (X Y : Space k M) : (X ⟶ Y) ⥤ (S.obj X ⟶ S.obj Y) where
  obj f := S.span f
  map η := S.cell η
  map_id f := S.cell_ext_push fun p hp p' hp' q hq r hr => by
    rw [S.mat_cell _ hp hp' hq hr, mat_id, mat_id]
    by_cases e : p = p' ∧ q = r
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, S.push_mem hp hq⟩]
    · rw [if_neg (c := push (S.act p) q = push (S.act p') r ∧ _)
        fun h => e (S.push_inj hp hp' h.1)]
      split_ifs with h₁ h₂
      · exact absurd ⟨h₁, h₂.1⟩ e
      all_goals rfl
  map_comp {f g h} η θ := S.cell_ext_push fun p hp p' hp' q hq r hr => by
    rw [S.mat_cell _ hp hp' hq hr, mat_comp, mat_comp]
    change _ = ∑ z ∈ ((S.pts ×ˢ g.paths).image fun r => push (S.act r.1) r.2), _
    rw [Finset.sum_image fun a ha b hb e =>
      Prod.ext_iff.2 (S.push_inj (Finset.mem_product.1 ha).1 (Finset.mem_product.1 hb).1 e),
      Finset.sum_product, Finset.sum_eq_single p]
    · split_ifs with e
      · subst e
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [S.mat_cell _ hp hp hq hz, S.mat_cell _ hp hp hz hr, if_pos rfl, if_pos rfl]
      · refine (Finset.sum_eq_zero fun z hz => ?_).symm
        rw [S.mat_cell _ hp hp' hz hr, if_neg e, mul_zero]
    · intro a ha hne
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [S.mat_cell _ hp ha hq hz, if_neg (Ne.symm hne), zero_mul]
    · exact fun h => absurd hp h

/-- Spreading as a strict linear 2-functor. -/
def twoFun : LinearTwoFun (twoCat k M) (twoCat k M) S.obj where
  map := S.functor
  linear X Y := by
    refine ⟨⟨fun {f g η θ} => ?_⟩, ⟨fun {f g} η c => ?_⟩⟩
    · exact S.cell_ext_push fun p hp p' hp' q hq r hr => by
        change mat (S.cell (η + θ)) _ _ = mat (S.cell η) _ _ + mat (S.cell θ) _ _
        rw [S.mat_cell _ hp hp' hq hr, S.mat_cell _ hp hp' hq hr, S.mat_cell _ hp hp' hq hr]
        split_ifs <;> simp [mat_add]
    · exact S.cell_ext_push fun p hp p' hp' q hq r hr => by
        change mat (S.cell (c • η)) _ _ = c * mat (S.cell η) _ _
        rw [S.mat_cell _ hp hp' hq hr, S.mat_cell _ hp hp' hq hr]
        split_ifs <;> simp [mat_smul]
  map_id := S.span_id
  map_comp := S.span_comp
  map_whiskerLeft {X Y Z} f {g h} θ := S.cell_ext_push fun p hp p' hp' x hx y hy => by
    obtain ⟨x₁, x₂⟩ := mem_comp.1 hx
    obtain ⟨y₁, y₂⟩ := mem_comp.1 hy
    refine Eq.trans ?_
      (congrFun (congrFun ((mat_eqToHom_comp _ _).trans (mat_comp_eqToHom _ _)).symm _) _)
    change mat (S.cell (wLeft f θ)) _ _ = mat (wLeft (S.span f) (S.cell θ)) _ _
    rw [S.mat_cell _ hp hp' hx hy]
    by_cases e : p = p' ∧ head f.steps x = head f.steps y
    · obtain ⟨rfl, e⟩ := e
      rw [if_pos rfl, mat_wLeft_pos f θ e x₁,
        mat_wLeft_pos (S.span f) (S.cell θ)
          ((head_push _ _ _).trans ((congrArg _ e).trans (head_push _ _ _).symm))
          ((head_push (S.act p) f.steps x).symm ▸ S.push_mem hp x₁)]
      change _ = mat (S.cell θ) (rest f.steps _) (rest f.steps _)
      rw [rest_push, rest_push, S.mat_cell _ hp hp x₂ y₂, if_pos rfl]
    · rw [mat_wLeft_neg (S.span f) (S.cell θ) fun h => e (S.push_inj hp hp'
        ((head_push (S.act p) f.steps x).symm.trans (h.trans (head_push _ _ _))))]
      split_ifs with h
      · exact mat_wLeft_neg f θ fun h' => e ⟨h, h'⟩
      · rfl
  map_whiskerRight {X Y Z} {f g} η i := S.cell_ext_push fun p hp p' hp' x hx y hy => by
    obtain ⟨x₁, x₂⟩ := mem_comp.1 hx
    obtain ⟨y₁, y₂⟩ := mem_comp.1 hy
    refine Eq.trans ?_
      (congrFun (congrFun ((mat_eqToHom_comp _ _).trans (mat_comp_eqToHom _ _)).symm _) _)
    change mat (S.cell (wRight η i)) _ _ = mat (wRight (S.cell η) (S.span i)) _ _
    rw [S.mat_cell _ hp hp' hx hy]
    by_cases e : p = p' ∧ rest f.steps x = rest g.steps y
    · obtain ⟨rfl, e⟩ := e
      rw [if_pos rfl, mat_wRight_pos η i e x₂,
        mat_wRight_pos (S.cell η) (S.span i)
          ((rest_push _ _ _).trans ((congrArg _ e).trans (rest_push _ _ _).symm))
          ((rest_push (S.act p) f.steps x).symm ▸ S.push_mem hp x₂)]
      change _ = mat (S.cell η) (head f.steps _) (head g.steps _)
      rw [head_push, head_push, S.mat_cell _ hp hp x₁ y₁, if_pos rfl]
    · rw [mat_wRight_neg (S.cell η) (S.span i) fun h => e (S.push_inj hp hp'
        ((rest_push (S.act p) f.steps x).symm.trans (h.trans (rest_push _ _ _))))]
      split_ifs with h
      · exact mat_wRight_neg η i fun h' => e ⟨h, h'⟩
      · rfl

end Spread

end ShortProofs.GradedPaths
