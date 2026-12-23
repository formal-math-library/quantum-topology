/-
Categories over the cube with unique factorisations are determined by their edges and faces.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Mathlib.CategoryTheory.Quotient

/-!
# Categories over the cube with unique factorisations

Let every object of a category lie over a vertex of the cube.  Suppose that a morphism can be
factorised in exactly one way through every vertex between those of its source and its target, and
that there is at most one morphism along an edge between two given objects.  Then the category is
determined by its objects, its edges and its squares of edges: if the objects of two such categories
are matched with each other, or the objects of an interval in each, so that the same edges exist and
the same squares commute, then their morphisms correspond to each other.  This is the argument of
Lemma 4.5 of Lawson, Lipshitz and Sarkar, *Khovanov homotopy type, Burnside category, and products*,
for the morphisms of a category in the place of the elements of correspondences.

## Main definitions

* `StatementNotions.ResolutionFlow.IsFactorising π`: the unique factorisations.
* `StatementNotions.ResolutionFlow.IsMatching r r' π π' R`: the relation `R` matches the objects of
  two intervals, with the same edges and squares.
* `StatementNotions.ResolutionFlow.Corresponds π R f f'`: the morphisms `f` and `f'` are composites of
  matching chains of edges.

## Main results

* `StatementNotions.ResolutionFlow.existsUnique_corresponds`: every morphism corresponds to exactly
  one morphism of the other category.
-/

open CategoryTheory Burnside

namespace StatementNotions.ResolutionFlow

variable {n : ℕ} {S S' S'' : Type*} [Category S] [Category S'] [Category S''] {π : S → Cube n}
  {π' : S' → Cube n} {π'' : S'' → Cube n} {R : S → S' → Prop}

/-- The objects `x` of a category lie over the vertices `π x` of the cube, and its morphisms have
unique factorisations: a morphism goes from a higher vertex to a lower one, it is in exactly one way
a composite through an object over any vertex between the two, and there is at most one morphism
from an object to another along an edge. -/
structure IsFactorising (π : S → Cube n) : Prop where
  /-- A morphism lies over a morphism of the cube category. -/
  nonempty_hom : ∀ {x y : S}, (x ⟶ y) → Nonempty (π x ⟶ π y)
  /-- A morphism is a composite through every vertex between its source and its target. -/
  exists_comp : ∀ {x y : S} (f : x ⟶ y) {w : Cube n}, (π x ⟶ w) → (w ⟶ π y) →
    ∃ (z : S) (k : x ⟶ z) (l : z ⟶ y), π z = w ∧ k ≫ l = f
  /-- The two factors are unique. -/
  comp_inj : ∀ {x y z w : S} (k : x ⟶ z) (l : z ⟶ y) (k' : x ⟶ w) (l' : w ⟶ y),
    π z = π w → k ≫ l = k' ≫ l' → (⟨z, k, l⟩ : Σ z : S, (x ⟶ z) × (z ⟶ y)) = ⟨w, k', l'⟩
  /-- There is at most one morphism along an edge. -/
  subsingleton : ∀ {x y : S}, Cube.IsEdge (π x) (π y) → Subsingleton (x ⟶ y)

namespace IsFactorising

/-- A morphism between objects over one vertex is an identity. -/
theorem eq_id (h : IsFactorising π) {x y : S} (f : x ⟶ y) (e : π x = π y) :
    (⟨y, f⟩ : Σ y : S, x ⟶ y) = ⟨x, 𝟙 x⟩ := by
  have := h.comp_inj f (𝟙 _) (𝟙 _) f e.symm (by rw [Category.comp_id, Category.id_comp])
  exact congrArg (fun k : Σ z : S, (x ⟶ z) × (z ⟶ y) => (⟨k.1, k.2.1⟩ : Σ z : S, x ⟶ z)) this

/-- An endomorphism is an identity. -/
theorem eq_id_self (h : IsFactorising π) {x : S} (f : x ⟶ x) : f = 𝟙 x :=
  eq_of_heq (Sigma.mk.inj (h.eq_id f rfl)).2

end IsFactorising

/-- The morphisms `f` and `f'` of two categories over the cube **correspond to each other** along a
relation `R` between the objects: they are composites of chains of edges that run through related
objects. -/
inductive Corresponds (π : S → Cube n) (R : S → S' → Prop) :
    ∀ {x y : S} {x' y' : S'}, (x ⟶ y) → (x' ⟶ y') → Prop
  /-- Identities of related objects correspond to each other. -/
  | id {x : S} {x' : S'} (h : R x x') : Corresponds π R (𝟙 x) (𝟙 x')
  /-- An edge may be added in front of both. -/
  | comp {x z y : S} {x' z' y' : S'} (h : R x x') (e : Cube.IsEdge (π x) (π z)) (k : x ⟶ z)
      (k' : x' ⟶ z') {l : z ⟶ y} {l' : z' ⟶ y'} (r : Corresponds π R l l') :
      Corresponds π R (k ≫ l) (k' ≫ l')

namespace Corresponds

variable {x y z : S} {x' y' z' : S'}

/-- The sources are related. -/
theorem source {f : x ⟶ y} {f' : x' ⟶ y'} (r : Corresponds π R f f') : R x x' := by
  cases r with
  | id h => exact h
  | comp h => exact h

/-- The targets are related. -/
theorem target {f : x ⟶ y} {f' : x' ⟶ y'} (r : Corresponds π R f f') : R y y' := by
  induction r with
  | id h => exact h
  | comp _ _ _ _ _ ih => exact ih

/-- Morphisms that correspond to each other along a relation do so along a weaker one. -/
theorem mono {Q : S → S' → Prop} (h : ∀ x x', R x x' → Q x x') {f : x ⟶ y} {f' : x' ⟶ y'}
    (r : Corresponds π R f f') : Corresponds π Q f f' := by
  induction r with
  | id hx => exact .id (h _ _ hx)
  | comp hx e k k' _ ih => exact .comp (h _ _ hx) e k k' ih

/-- The relation is symmetric. -/
theorem symm (h : ∀ x x', R x x' → π x = π' x') {f : x ⟶ y} {f' : x' ⟶ y'}
    (r : Corresponds π R f f') : Corresponds π' (fun x' x => R x x') f' f := by
  induction r with
  | id hx => exact .id hx
  | comp hx e k k' r ih =>
    rw [h _ _ hx, h _ _ r.source] at e
    exact .comp (R := fun x' x => R x x') hx e k' k ih

/-- Composites of corresponding morphisms correspond to each other. -/
theorem trans {f : x ⟶ y} {f' : x' ⟶ y'} (r : Corresponds π R f f') {g : y ⟶ z} {g' : y' ⟶ z'}
    (q : Corresponds π R g g') : Corresponds π R (f ≫ g) (f' ≫ g') := by
  induction r with
  | id => rwa [Category.id_comp, Category.id_comp]
  | comp h e k k' _ ih => rw [Category.assoc, Category.assoc]; exact .comp h e k k' (ih q)

/-- Corresponding morphisms are identities, or both begin with an edge. -/
theorem exists_eq {f : x ⟶ y} {f' : x' ⟶ y'} (r : Corresponds π R f f') : x = y ∨
    ∃ (z : S) (z' : S') (_ : Cube.IsEdge (π x) (π z)) (k : x ⟶ z) (k' : x' ⟶ z') (l : z ⟶ y)
      (l' : z' ⟶ y'), Corresponds π R l l' ∧ k ≫ l = f ∧ k' ≫ l' = f' := by
  cases r with
  | id => exact .inl rfl
  | comp _ h k k' r => exact .inr ⟨_, _, h, k, k', _, _, r, rfl, rfl⟩

end Corresponds

/-- The relation `R` **matches** the objects of an interval in a category over the cube with those
of an interval in another one: related objects lie over one vertex, every object has at most one
partner, the objects between two of the interval belong to it, the same edges exist, and the same
squares of edges commute. That a square commutes is understood up to the relations `r` and `r'`. -/
structure IsMatching (r : HomRel S) (r' : HomRel S') (π : S → Cube n) (π' : S' → Cube n)
    (R : S → S' → Prop) : Prop where
  /-- Related objects lie over one vertex. -/
  vertex_eq : ∀ {x : S} {x' : S'}, R x x' → π x = π' x'
  /-- An object of the second category has at most one partner. -/
  left_unique : ∀ {x y : S} {x' : S'}, R x x' → R y x' → x = y
  /-- An object of the first category has at most one partner. -/
  right_unique : ∀ {x : S} {x' y' : S'}, R x x' → R x y' → x' = y'
  /-- An object between two objects with partners has a partner. -/
  exists_right : ∀ {x y z : S} {x' y' : S'}, R x x' → R y y' → (x ⟶ z) → (z ⟶ y) → ∃ z', R z z'
  /-- The same for the second category. -/
  exists_left : ∀ {x y : S} {x' y' z' : S'}, R x x' → R y y' → (x' ⟶ z') → (z' ⟶ y') → ∃ z, R z z'
  /-- The edges of both categories agree. -/
  nonempty_iff : ∀ {x y : S} {x' y' : S'}, R x x' → R y y' → Cube.IsEdge (π x) (π y) →
    (Nonempty (x ⟶ y) ↔ Nonempty (x' ⟶ y'))
  /-- The squares of both categories agree. -/
  comp_iff : ∀ {x z w y : S} {x' z' w' y' : S'}, R x x' → R z z' → R w w' → R y y' →
    Cube.IsEdge (π x) (π z) → Cube.IsEdge (π z) (π y) → Cube.IsEdge (π x) (π w) →
    Cube.IsEdge (π w) (π y) → π z ≠ π w → ∀ (k : x ⟶ z) (l : z ⟶ y) (m : x ⟶ w) (p : w ⟶ y)
      (k' : x' ⟶ z') (l' : z' ⟶ y') (m' : x' ⟶ w') (p' : w' ⟶ y'),
      r (k ≫ l) (m ≫ p) ↔ r' (k' ≫ l') (m' ≫ p')

/-- The inverse of a matching is a matching. -/
theorem IsMatching.symm {r : HomRel S} {r' : HomRel S'} (h : IsMatching r r' π π' R) :
    IsMatching r' r π' π fun x' x => R x x' where
  vertex_eq hx := (h.vertex_eq hx).symm
  left_unique := h.right_unique
  right_unique := h.left_unique
  exists_right := h.exists_left
  exists_left := h.exists_right
  nonempty_iff hx hy e :=
    (h.nonempty_iff hx hy (h.vertex_eq hx ▸ h.vertex_eq hy ▸ e)).symm
  comp_iff hx hz hw hy h₁ h₂ h₃ h₄ hne k l m p k' l' m' p' := by
    rw [← h.vertex_eq hx, ← h.vertex_eq hz] at h₁
    rw [← h.vertex_eq hz, ← h.vertex_eq hy] at h₂
    rw [← h.vertex_eq hx, ← h.vertex_eq hw] at h₃
    rw [← h.vertex_eq hw, ← h.vertex_eq hy] at h₄
    rw [← h.vertex_eq hz, ← h.vertex_eq hw] at hne
    exact (h.comp_iff hx hz hw hy h₁ h₂ h₃ h₄ hne k' l' m' p' k l m p).symm

/-- Every morphism corresponds to a morphism of the other category. -/
theorem exists_corresponds (ha : IsFactorising π)
    (h : IsMatching (fun _ _ => Eq) (fun _ _ => Eq) π π' R) (v : Cube n) :
    ∀ {x y : S} {x' y' : S'}, R x x' → R y y' → ∀ f : x ⟶ y, π x = v →
      ∃ f' : x' ⟶ y', Corresponds π R f f' := by
  induction v using Cube.induction_vertex with
  | h v ih =>
    intro x y x' y' hx hy f hv
    obtain ⟨q⟩ := ha.nonempty_hom f
    by_cases e : π x = π y
    · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (ha.eq_id f e)
      obtain rfl := h.right_unique hx hy
      rw [eq_of_heq hf]
      exact ⟨_, .id hx⟩
    · obtain ⟨m, hm, hmy⟩ := Cube.exists_isEdge_of_ne q e
      obtain ⟨z, k, l, rfl, rfl⟩ := ha.exists_comp f hm.hom ⟨⟨hmy⟩⟩
      obtain ⟨z', hz⟩ := h.exists_right hx hy k l
      obtain ⟨k'⟩ := (h.nonempty_iff hx hz hm).1 ⟨k⟩
      obtain ⟨l', r⟩ := ih (π z) (hv ▸ hm.lt) hz hy l rfl
      exact ⟨k' ≫ l', .comp hx hm k k' r⟩

/-- A morphism corresponds to at most one morphism of the other category. -/
theorem Corresponds.unique (ha : IsFactorising π) (hb : IsFactorising π')
    (h : IsMatching (fun _ _ => Eq) (fun _ _ => Eq) π π' R) (v : Cube n) :
    ∀ {x y : S} {x' y' : S'} {f : x ⟶ y} {f' f'' : x' ⟶ y'}, π x = v →
      Corresponds π R f f' → Corresponds π R f f'' → f' = f'' := by
  induction v using Cube.induction_vertex with
  | h v ih =>
    intro x y x' y' f f' f'' hv r r'
    have hx := r.source
    have hy := r.target
    rcases r.exists_eq with rfl | ⟨z, z', hxz, k, k', l, l', hl, rfl, rfl⟩
    · obtain rfl := h.right_unique hx hy
      rw [hb.eq_id_self f', hb.eq_id_self f'']
    rcases r'.exists_eq with rfl | ⟨w, w', hxw, m, m', p, p', hp, e, rfl⟩
    · obtain rfl := h.right_unique hx hy
      rw [hb.eq_id_self (k' ≫ l'), hb.eq_id_self f'']
    have hz := hl.source
    have hw := hp.source
    obtain ⟨i⟩ := ha.nonempty_hom l
    obtain ⟨j⟩ := ha.nonempty_hom p
    by_cases hzw : π z = π w
    · obtain ⟨rfl, e⟩ := Sigma.mk.inj (ha.comp_inj k l m p hzw e.symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e)
      obtain rfl := h.right_unique hz hw
      have := hb.subsingleton (h.vertex_eq hx ▸ h.vertex_eq hz ▸ hxz)
      rw [Subsingleton.elim k' m', ih (π z) (hv ▸ hxz.lt) rfl hl hp]
    · obtain ⟨q, hzq, hwq, hq⟩ :=
        Cube.exists_isEdge_isEdge hxz hxw hzw i.down.down j.down.down
      obtain ⟨t, c, l₂, rfl, rfl⟩ := ha.exists_comp l hzq.hom ⟨⟨hq⟩⟩
      obtain ⟨t₂, c', p₂, ht, rfl⟩ := ha.exists_comp p hwq.hom ⟨⟨hq⟩⟩
      rw [← Category.assoc, ← Category.assoc] at e
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj (ha.comp_inj _ _ _ _ ht e)
      obtain ⟨hc, rfl⟩ := Prod.mk.inj (eq_of_heq e')
      obtain ⟨t', ht'⟩ := h.exists_right hz hy c p₂
      obtain ⟨d⟩ := (h.nonempty_iff hz ht' hzq).1 ⟨c⟩
      obtain ⟨d'⟩ := (h.nonempty_iff hw ht' hwq).1 ⟨c'⟩
      obtain ⟨s, hs⟩ := exists_corresponds ha h _ ht' hy p₂ rfl
      rw [ih (π z) (hv ▸ hxz.lt) rfl hl (.comp hz hzq c d hs),
        ih (π w) (hv ▸ hxw.lt) rfl hp (.comp hw hwq c' d' hs), ← Category.assoc, ← Category.assoc,
        (h.comp_iff hx hz hw ht' hxz hzq hxw hwq hzw k c m c' k' d m' d').1 hc.symm]

/-- **Categories over the cube with unique factorisations are determined by their edges and
squares**: every morphism between two objects with partners corresponds to exactly one morphism
between the partners. -/
theorem existsUnique_corresponds (ha : IsFactorising π) (hb : IsFactorising π')
    (h : IsMatching (fun _ _ => Eq) (fun _ _ => Eq) π π' R) {x y : S} {x' y' : S'} (hx : R x x')
    (hy : R y y') (f : x ⟶ y) :
    ∃! f' : x' ⟶ y', Corresponds π R f f' := by
  obtain ⟨f', hf⟩ := exists_corresponds ha h _ hx hy f rfl
  exact ⟨f', hf, fun f'' hf' => hf'.unique ha hb h _ rfl hf⟩

/-- Morphisms of two categories that correspond to one morphism of a third one correspond to each
other. -/
theorem Corresponds.trans_left {Q : S → S'' → Prop} {T : S' → S'' → Prop} (ha : IsFactorising π)
    (hc : IsFactorising π'') (h : ∀ x x', R x x' → π x = π' x')
    (hQ : IsMatching (fun _ _ => Eq) (fun _ _ => Eq) π π'' Q)
    (hT : ∀ x x' x'', R x x' → Q x x'' → T x' x'') {x y : S} {x' y' : S'} {x'' y'' : S''}
    {f : x ⟶ y} {f' : x' ⟶ y'} {f'' : x'' ⟶ y''} (r : Corresponds π R f f')
    (q : Corresponds π Q f f'') : Corresponds π' T f' f'' := by
  induction r generalizing x'' with
  | id hx =>
    obtain rfl := hQ.right_unique q.source q.target
    rw [hc.eq_id_self f'']
    exact .id (hT _ _ _ hx q.source)
  | @comp _ _ _ _ _ _ hx e k k' l l' r ih =>
    obtain ⟨z'', hz⟩ := hQ.exists_right q.source q.target k l
    obtain ⟨k''⟩ := (hQ.nonempty_iff q.source hz e).1 ⟨k⟩
    obtain ⟨l'', hl⟩ := exists_corresponds ha hQ _ hz q.target l rfl
    rw [q.unique ha hc hQ _ rfl (.comp q.source e k k'' hl)]
    rw [h _ _ hx, h _ _ r.source] at e
    exact .comp (hT _ _ _ hx q.source) e k' k'' (ih hl)

end StatementNotions.ResolutionFlow
