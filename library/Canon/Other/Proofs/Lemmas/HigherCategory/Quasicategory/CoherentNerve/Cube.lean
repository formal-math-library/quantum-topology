import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Data.Finset.Image

/-!
# Chains of paths to a last vertex

The simplices of the slice of a coherent nerve with the other vertices at one object are given by
maps out of a cosimplicial simplicial set: its `l`-simplices in level `n` are the chains of `l + 1`
sets of vertices in `[n]`, increasing, the first being a vertex and all above that vertex. The last
vertices of the sets give a map to the standard simplex, which is a weak equivalence, also over
every subcomplex given by a family of sets of vertices.

## Main definitions

* `Canon.coherentNerve.cube`
* `Canon.coherentNerve.lastVertex`

## Main results

* `Canon.coherentNerve.isWeakEquivalence_lastVertexOn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

/-- A chain of sets of vertices of a simplex which starts at one vertex and stays above it. -/
@[ext]
structure Chain (n : SimplexCategory) (l : SimplexCategoryᵒᵖ) : Type u where
  /-- The sets of the chain. -/
  set : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))
  monotone : Monotone set
  card_zero : (set 0).card = 1
  le_of_mem : ∀ k, ∀ a ∈ set 0, ∀ b ∈ set k, a ≤ b

namespace Chain

variable {n n' : SimplexCategory} {l l' : SimplexCategoryᵒᵖ} (T : Chain.{u} n l)

theorem nonempty (k : Fin (l.unop.len + 1)) : (T.set k).Nonempty :=
  (Finset.card_pos.1 (T.card_zero.symm ▸ Nat.one_pos : 0 < (T.set 0).card)).mono
  (T.monotone (Fin.zero_le k))

/-- The largest element of a set of the chain. -/
def top (k : Fin (l.unop.len + 1)) : Fin (n.len + 1) :=
  (T.set k).max' (T.nonempty k)

theorem top_mem (k : Fin (l.unop.len + 1)) : T.top k ∈ T.set k :=
  Finset.max'_mem _ _

theorem le_top {k : Fin (l.unop.len + 1)} {b : Fin (n.len + 1)} (h : b ∈ T.set k) :
    b ≤ T.top k :=
  Finset.le_max' _ _ h

theorem top_mono : Monotone T.top := fun i k h ↦
  T.le_top (T.monotone h (T.top_mem i))

theorem top_zero_le {k : Fin (l.unop.len + 1)} {b : Fin (n.len + 1)} (h : b ∈ T.set k) :
    T.top 0 ≤ b :=
  T.le_of_mem k _ (T.top_mem 0) b h

theorem set_zero : T.set 0 = {T.top 0} :=
  Finset.eq_singleton_iff_unique_mem.2
    ⟨T.top_mem 0, fun _ h ↦ le_antisymm (T.le_top h) (T.top_zero_le h)⟩

/-- A chain read along a map of indices, above the largest element of its new first set. -/
def restrict (g : l ⟶ l') : Chain.{u} n l' where
  set k := (T.set (g.unop.toOrderHom k)).filter (T.top (g.unop.toOrderHom 0) ≤ ·)
  monotone i k h := Finset.filter_subset_filter _ (T.monotone (g.unop.toOrderHom.monotone h))
  card_zero := Finset.card_eq_one.2 ⟨T.top (g.unop.toOrderHom 0),
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨T.top_mem _, le_rfl⟩,
      fun _ h ↦ le_antisymm (T.le_top (Finset.mem_filter.1 h).1) (Finset.mem_filter.1 h).2⟩⟩
  le_of_mem _ _ ha _ hb :=
    (T.le_top (Finset.mem_filter.1 ha).1).trans (Finset.mem_filter.1 hb).2

theorem top_restrict (g : l ⟶ l') (k : Fin (l'.unop.len + 1)) :
    (T.restrict g).top k = T.top (g.unop.toOrderHom k) :=
  le_antisymm (T.le_top (Finset.mem_filter.1 ((T.restrict g).top_mem k)).1)
    ((T.restrict g).le_top (Finset.mem_filter.2
      ⟨T.top_mem _, T.top_mono (g.unop.toOrderHom.monotone (Fin.zero_le k))⟩))

/-- A chain carried along a map of simplices. -/
def image (f : n ⟶ n') : Chain.{u} n' l where
  set k := (T.set k).image f.toOrderHom
  monotone _ _ h := Finset.image_subset_image (T.monotone h)
  card_zero := by simp [T.set_zero]
  le_of_mem k a ha b hb := by
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    exact f.toOrderHom.monotone (T.le_of_mem k a ha' b hb')

theorem top_image (f : n ⟶ n') (k : Fin (l.unop.len + 1)) :
    (T.image f).top k = f.toOrderHom (T.top k) := by
  refine le_antisymm ?_ ((T.image f).le_top (Finset.mem_image_of_mem _ (T.top_mem k)))
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 ((T.image f).top_mem k)
  exact e ▸ f.toOrderHom.monotone (T.le_top hb)

theorem image_restrict (f : n ⟶ n') (g : l ⟶ l') :
    (T.image f).restrict g = (T.restrict g).image f := by
  refine Chain.ext (funext fun k ↦ Finset.ext fun b ↦ ?_)
  change b ∈ ((T.set (g.unop.toOrderHom k)).image f.toOrderHom).filter
      ((T.image f).top (g.unop.toOrderHom 0) ≤ ·) ↔
    b ∈ ((T.set (g.unop.toOrderHom k)).filter
      (T.top (g.unop.toOrderHom 0) ≤ ·)).image f.toOrderHom
  rw [top_image]
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    by_cases h' : T.top (g.unop.toOrderHom 0) ≤ a
    · exact ⟨a, ⟨ha, h'⟩, rfl⟩
    · exact ⟨T.top (g.unop.toOrderHom 0),
        ⟨T.monotone (g.unop.toOrderHom.monotone (Fin.zero_le k)) (T.top_mem _), le_rfl⟩,
        le_antisymm h (f.toOrderHom.monotone (le_of_not_ge h'))⟩
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, f.toOrderHom.monotone h⟩

theorem restrict_id : T.restrict (𝟙 l) = T :=
  Chain.ext (funext fun k ↦ Finset.filter_true_of_mem fun _ h ↦ T.top_zero_le h)

theorem restrict_comp {l'' : SimplexCategoryᵒᵖ} (g : l ⟶ l') (h : l' ⟶ l'') :
    T.restrict (g ≫ h) = (T.restrict g).restrict h := by
  refine Chain.ext (funext fun k ↦ Finset.ext fun b ↦ ?_)
  change b ∈ (T.set _).filter _ ↔ b ∈ ((T.set _).filter _).filter _
  rw [top_restrict]
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, (T.top_mono (g.unop.toOrderHom.monotone (Fin.zero_le _))).trans h₂⟩,
    h₂⟩, fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

theorem image_id : T.image (𝟙 n) = T :=
  Chain.ext (funext fun _ ↦ Finset.image_id)

theorem image_comp {n'' : SimplexCategory} (f : n ⟶ n') (f' : n' ⟶ n'') :
    T.image (f ≫ f') = (T.image f).image f' :=
  Chain.ext (funext fun k ↦ ((Finset.image_image (s := T.set k) (f := f.toOrderHom)
    (g := f'.toOrderHom))).symm)

end Chain

/-- The simplicial sets of chains of paths to a last vertex. -/
def cube : SimplexCategory ⥤ SSet.{u} where
  obj n :=
    { obj := fun l ↦ Chain.{u} n l
      map := fun g ↦ ↾fun T ↦ T.restrict g
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun T ↦ T.restrict_id
      map_comp := fun g h ↦ ConcreteCategory.hom_ext _ _ fun T ↦ T.restrict_comp g h }
  map f :=
    { app := fun _ ↦ ↾fun T ↦ T.image f
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun T ↦ (T.image_restrict f g).symm }
  map_id _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun T ↦ T.image_id
  map_comp f f' := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun T ↦ T.image_comp f f'

/-- The map to the standard simplex taking the largest elements of the sets of a chain. -/
def lastVertex : cube.{u} ⟶ SSet.stdSimplex where
  app n :=
    { app := fun _ ↦ ↾fun T ↦
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨T.top, T.top_mono⟩)
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun T ↦
        SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun k ↦ by exact T.top_restrict g k))) }
  naturality _ _ f := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun T ↦
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun k ↦ by exact T.top_image f k)))

section Family

variable {n : SimplexCategory}

/-- The simplices of a standard simplex whose vertices lie in a set of a family. -/
def simplexOn (P : List (Finset (Fin (n.len + 1)))) :
    (SSet.stdSimplex.{u}.obj n).Subcomplex where
  obj _ := {x | ∃ F ∈ P, ∀ k, (SSet.stdSimplex.objEquiv x).toOrderHom k ∈ F}
  map _ _ := fun ⟨F, hF, h⟩ ↦ ⟨F, hF, fun _ ↦ h _⟩

/-- The chains whose last set lies in a set of a family. -/
def cubeOn (P : List (Finset (Fin (n.len + 1)))) : (cube.{u}.obj n).Subcomplex where
  obj _ := {T | ∃ F ∈ P, ∀ k, Chain.set T k ⊆ F}
  map _ _ := fun ⟨F, hF, h⟩ ↦ ⟨F, hF, fun _ ↦ (Finset.filter_subset _ _).trans (h _)⟩

theorem mem_simplexOn_of_mem_cubeOn {P : List (Finset (Fin (n.len + 1)))} {l : SimplexCategoryᵒᵖ}
    {T : Chain.{u} n l} (h : T ∈ (cubeOn P).obj l) :
    ((lastVertex.app n).app l T : (SSet.stdSimplex.{u}.obj n).obj l) ∈ (simplexOn P).obj l := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, fun k ↦ (h k (T.top_mem k) : T.top k ∈ F)⟩

/-- The last vertices of the chains of a family. -/
def lastVertexOn (P : List (Finset (Fin (n.len + 1)))) :
    (cubeOn.{u} P : SSet.{u}) ⟶ (simplexOn.{u} P : SSet.{u}) :=
  SSet.Subcomplex.lift ((cubeOn P).ι ≫ lastVertex.app n) (by
    rintro l - ⟨T, rfl⟩
    exact mem_simplexOn_of_mem_cubeOn T.2)

theorem mem_face {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ}
    {x : (SSet.stdSimplex.{u}.obj n).obj l} (h : x ∈ (simplexOn [F]).obj l)
    (k : Fin (l.unop.len + 1)) : (SSet.stdSimplex.objEquiv x).toOrderHom k ∈ F := by
  obtain ⟨_, hG, h⟩ := h
  exact List.mem_singleton.1 hG ▸ h k

theorem subset_face {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ}
    {T : Chain.{u} n l} (h : T ∈ (cubeOn [F]).obj l) (k : Fin (l.unop.len + 1)) :
    T.set k ⊆ F := by
  obtain ⟨_, hG, h⟩ := h
  exact List.mem_singleton.1 hG ▸ h k

/-- The chain of the elements of a face between the first and each vertex of a simplex in it. -/
def spread {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ}
    (a : Fin (l.unop.len + 1) →o Fin (n.len + 1)) (ha : ∀ k, a k ∈ F) : Chain.{u} n l where
  set k := F.filter fun b ↦ a 0 ≤ b ∧ b ≤ a k
  monotone i k h := fun b hb ↦ by
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1, hb.2.2.trans (a.monotone h)⟩
  card_zero := Finset.card_eq_one.2 ⟨a 0, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨ha 0, le_rfl, le_rfl⟩,
      fun _ h ↦ le_antisymm (Finset.mem_filter.1 h).2.2 (Finset.mem_filter.1 h).2.1⟩⟩
  le_of_mem _ _ h _ h' := (Finset.mem_filter.1 h).2.2.trans (Finset.mem_filter.1 h').2.1

theorem top_spread {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ}
    (a : Fin (l.unop.len + 1) →o Fin (n.len + 1)) (ha : ∀ k, a k ∈ F)
    (k : Fin (l.unop.len + 1)) : (spread.{u} a ha).top k = a k :=
  le_antisymm (Finset.mem_filter.1 ((spread a ha).top_mem k)).2.2
    ((spread a ha).le_top (Finset.mem_filter.2 ⟨ha k, a.monotone (Fin.zero_le k), le_rfl⟩))

theorem spread_restrict {F : Finset (Fin (n.len + 1))} {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l')
    (a : Fin (l.unop.len + 1) →o Fin (n.len + 1)) (ha : ∀ k, a k ∈ F) :
    (spread.{u} a ha).restrict g = spread (a.comp g.unop.toOrderHom) fun _ ↦ ha _ := by
  refine Chain.ext (funext fun k ↦ Finset.ext fun b ↦ ?_)
  change b ∈ (F.filter _).filter _ ↔ b ∈ F.filter _
  rw [top_spread]
  simp only [Finset.mem_filter, OrderHom.comp_coe, Function.comp_apply]
  exact ⟨fun ⟨⟨hb, _, h₂⟩, h⟩ ↦ ⟨hb, h, h₂⟩,
    fun ⟨hb, h, h₂⟩ ↦ ⟨⟨hb, (a.monotone (Fin.zero_le _)).trans h, h₂⟩, h⟩⟩

/-- The section of the last vertices over a face. -/
def spreadMap (F : Finset (Fin (n.len + 1))) :
    (simplexOn.{u} [F] : SSet.{u}) ⟶ (cubeOn.{u} [F] : SSet.{u}) where
  app _ := ↾fun x ↦ ⟨spread (SSet.stdSimplex.objEquiv x.1).toOrderHom (mem_face x.2),
    F, List.mem_singleton_self F, fun _ ↦ Finset.filter_subset _ _⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext
    (spread_restrict g (SSet.stdSimplex.objEquiv x.1).toOrderHom (mem_face x.2)).symm

/-- The chain grown to the elements of the face below its last vertices, from where the interval
is at its end. -/
def grow {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ} (T : Chain.{u} n l)
    (hT : ∀ k, T.set k ⊆ F) (t : Fin (l.unop.len + 1) →o Fin 2) : Chain.{u} n l where
  set k := if t k = 0 then T.set k else F.filter fun b ↦ T.top 0 ≤ b ∧ b ≤ T.top k
  monotone i k h := fun b hb ↦ by
    dsimp only at hb ⊢
    by_cases hk : t k = 0
    · have hi : t i = 0 := le_antisymm (hk ▸ t.monotone h) (Fin.zero_le _)
      rw [if_pos hk]
      rw [if_pos hi] at hb
      exact T.monotone h hb
    rw [if_neg hk]
    refine Finset.mem_filter.2 ?_
    by_cases hi : t i = 0
    · rw [if_pos hi] at hb
      exact ⟨hT i hb, T.top_zero_le hb, (T.le_top hb).trans (T.top_mono h)⟩
    · rw [if_neg hi] at hb
      obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.1 hb
      exact ⟨h₁, h₂, h₃.trans (T.top_mono h)⟩
  card_zero := by
    split_ifs
    · exact T.card_zero
    · exact Finset.card_eq_one.2 ⟨T.top 0, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨hT 0 (T.top_mem 0), le_rfl, le_rfl⟩,
          fun _ h ↦ le_antisymm (Finset.mem_filter.1 h).2.2 (Finset.mem_filter.1 h).2.1⟩⟩
  le_of_mem k a ha b hb := by
    have ha' : a ≤ T.top 0 := by
      split_ifs at ha
      exacts [T.le_top ha, (Finset.mem_filter.1 ha).2.2]
    refine ha'.trans ?_
    split_ifs at hb
    exacts [T.top_zero_le hb, (Finset.mem_filter.1 hb).2.1]

theorem top_grow {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ} (T : Chain.{u} n l)
    (hT : ∀ k, T.set k ⊆ F) (t : Fin (l.unop.len + 1) →o Fin 2) (k : Fin (l.unop.len + 1)) :
    (grow T hT t).top k = T.top k := by
  refine le_antisymm ?_ ((grow T hT t).le_top ?_)
  · have h := (grow T hT t).top_mem k
    change _ ∈ (if t k = 0 then _ else _) at h
    split_ifs at h
    exacts [T.le_top h, (Finset.mem_filter.1 h).2.2]
  · change _ ∈ (if t k = 0 then _ else _)
    split_ifs
    exacts [T.top_mem k, Finset.mem_filter.2
      ⟨hT k (T.top_mem k), T.top_mono (Fin.zero_le k), le_rfl⟩]

theorem grow_subset {F : Finset (Fin (n.len + 1))} {l : SimplexCategoryᵒᵖ} (T : Chain.{u} n l)
    (hT : ∀ k, T.set k ⊆ F) (t : Fin (l.unop.len + 1) →o Fin 2) (k : Fin (l.unop.len + 1)) :
    (grow T hT t).set k ⊆ F := by
  change (if t k = 0 then _ else _) ⊆ F
  split_ifs
  exacts [hT k, Finset.filter_subset _ _]

theorem grow_restrict {F : Finset (Fin (n.len + 1))} {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l')
    (T : Chain.{u} n l) (hT : ∀ k, T.set k ⊆ F) (t : Fin (l.unop.len + 1) →o Fin 2) :
    (grow T hT t).restrict g = grow (T.restrict g)
      (fun _ ↦ (Finset.filter_subset _ _).trans (hT _)) (t.comp g.unop.toOrderHom) := by
  refine Chain.ext (funext fun k ↦ Finset.ext fun b ↦ ?_)
  change b ∈ (if t _ = 0 then T.set _ else F.filter _).filter _ ↔
    b ∈ (if t (g.unop.toOrderHom k) = 0 then (T.set _).filter _ else F.filter _)
  rw [top_grow]
  split_ifs
  · exact Iff.rfl
  · simp only [Chain.top_restrict, Finset.mem_filter]
    exact ⟨fun ⟨⟨hb, _, h₂⟩, h⟩ ↦ ⟨hb, h, h₂⟩,
      fun ⟨hb, h, h₂⟩ ↦ ⟨⟨hb, (T.top_mono (Fin.zero_le _)).trans h, h₂⟩, h⟩⟩

/-- The homotopy from the chains of a face to the section of their last vertices. -/
def growMap (F : Finset (Fin (n.len + 1))) :
    (cubeOn.{u} [F] : SSet.{u}) ⊗ Δ[1] ⟶ (cubeOn.{u} [F] : SSet.{u}) where
  app l := ↾fun x ↦ ⟨grow x.1.1 (subset_face x.1.2) (SSet.stdSimplex.asOrderHom x.2),
    F, List.mem_singleton_self F, fun k ↦ grow_subset _ _ _ k⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext
    (grow_restrict g x.1.1 (subset_face x.1.2) (SSet.stdSimplex.asOrderHom x.2)).symm

/-- The last vertices of the chains of a face are a weak equivalence. -/
theorem isWeakEquivalence_lastVertexOn_singleton (F : Finset (Fin (n.len + 1))) :
    IsWeakEquivalence (lastVertexOn.{u} [F]) := by
  refine .of_isHomotopic (g := spreadMap F) (.symm (.of_homotopy (growMap F) ?_ ?_)) (.of_eq ?_)
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun T ↦ Subtype.ext ?_
    exact Chain.ext (funext fun k ↦ by
      show (if (0 : Fin 2) = 0 then T.1.set k else F.filter fun b ↦ T.1.top 0 ≤ b ∧ b ≤ T.1.top k) =
        T.1.set k
      exact if_pos rfl)
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun T ↦ Subtype.ext ?_
    exact Chain.ext (funext fun k ↦ by
      show (if (1 : Fin 2) = 0 then T.1.set k else F.filter fun b ↦ T.1.top 0 ≤ b ∧ b ≤ T.1.top k) =
        F.filter fun b ↦ T.1.top 0 ≤ b ∧ b ≤ T.1.top k
      exact if_neg (by decide))
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun k ↦ by exact top_spread.{u} _ (mem_face x.2) k)))

theorem simplexOn_cons (F : Finset (Fin (n.len + 1))) (P : List (Finset (Fin (n.len + 1)))) :
    SSet.Subcomplex.BicartSq (simplexOn.{u} (P.map (F ∩ ·))) (simplexOn [F]) (simplexOn P)
      (simplexOn (F :: P)) := by
  constructor
  · refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro (⟨G, hG, h⟩ | ⟨G, hG, h⟩)
      · exact ⟨G, List.mem_cons.2 (.inl (List.mem_singleton.1 hG)), h⟩
      · exact ⟨G, List.mem_cons_of_mem _ hG, h⟩
    · rintro ⟨G, hG, h⟩
      rcases List.mem_cons.1 hG with e | hG
      · exact .inl ⟨G, List.mem_singleton.2 e, h⟩
      · exact .inr ⟨G, hG, h⟩
  · refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨hF, ⟨G, hG, h⟩⟩
      exact ⟨F ∩ G, List.mem_map.2 ⟨G, hG, rfl⟩,
        fun k ↦ Finset.mem_inter.2 ⟨mem_face hF k, h k⟩⟩
    · rintro ⟨_, hH, h⟩
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hH
      exact ⟨⟨F, List.mem_singleton_self F, fun k ↦ (Finset.mem_inter.1 (h k)).1⟩,
        G, hG, fun k ↦ (Finset.mem_inter.1 (h k)).2⟩

theorem cubeOn_cons (F : Finset (Fin (n.len + 1))) (P : List (Finset (Fin (n.len + 1)))) :
    SSet.Subcomplex.BicartSq (cubeOn.{u} (P.map (F ∩ ·))) (cubeOn [F]) (cubeOn P)
      (cubeOn (F :: P)) := by
  constructor
  · refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro (⟨G, hG, h⟩ | ⟨G, hG, h⟩)
      · exact ⟨G, List.mem_cons.2 (.inl (List.mem_singleton.1 hG)), h⟩
      · exact ⟨G, List.mem_cons_of_mem _ hG, h⟩
    · rintro ⟨G, hG, h⟩
      rcases List.mem_cons.1 hG with e | hG
      · exact .inl ⟨G, List.mem_singleton.2 e, h⟩
      · exact .inr ⟨G, hG, h⟩
  · refine Subfunctor.ext (funext fun l ↦ Set.ext fun x ↦ ⟨?_, ?_⟩)
    · rintro ⟨hF, ⟨G, hG, h⟩⟩
      exact ⟨F ∩ G, List.mem_map.2 ⟨G, hG, rfl⟩,
        fun k ↦ Finset.subset_inter (subset_face hF k) (h k)⟩
    · rintro ⟨_, hH, h⟩
      obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hH
      exact ⟨⟨F, List.mem_singleton_self F, fun k ↦ (h k).trans Finset.inter_subset_left⟩,
        G, hG, fun k ↦ (h k).trans Finset.inter_subset_right⟩

/-- The last vertices of the chains of a family of faces are a weak equivalence. -/
theorem isWeakEquivalence_lastVertexOn :
    ∀ P : List (Finset (Fin (n.len + 1))), IsWeakEquivalence (lastVertexOn.{u} P)
  | [] => by
    let g : (simplexOn.{u} ([] : List (Finset (Fin (n.len + 1)))) : SSet.{u}) ⟶
        (cubeOn.{u} ([] : List (Finset (Fin (n.len + 1)))) : SSet.{u}) :=
      { app := fun _ ↦ ↾fun x ↦ absurd x.2 (fun ⟨_, h, _⟩ ↦ List.not_mem_nil h)
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          absurd x.2 (fun ⟨_, h, _⟩ ↦ List.not_mem_nil h) }
    exact .of_isHomotopic (g := g)
      (.of_eq (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        absurd x.2 (fun ⟨_, h, _⟩ ↦ List.not_mem_nil h)))
      (.of_eq (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        absurd x.2 (fun ⟨_, h, _⟩ ↦ List.not_mem_nil h)))
  | F :: P =>
    IsWeakEquivalence.of_isPushout_map (cubeOn_cons F P).isPushout
      (simplexOn_cons F P).isPushout (a := lastVertexOn _) (b := lastVertexOn _)
      (c := lastVertexOn _) (p := lastVertexOn _) rfl rfl rfl rfl
      (isWeakEquivalence_lastVertexOn (P.map (F ∩ ·)))
      (isWeakEquivalence_lastVertexOn_singleton F) (isWeakEquivalence_lastVertexOn P)
  termination_by P => P.length

end Family

end Canon.coherentNerve
