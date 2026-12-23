/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Swap
import Mathlib.Data.Set.Countable

/-!
# Independence of the state sum of the orders of the simplices

The state sum of a label model on an oriented singular manifold whose simplices are ordered does
not change when the vertices are renamed by a map that is injective on them, whatever the orders
of the simplices of the image, provided that the label model has the symmetry
`LabelModel.SwapData` (`StateSum.LabelModel.combSum_map`).  In particular it does not depend on
the orders of the simplices, which need not come from one total order of all the vertices.

The proof compares the given orders with a total order of the vertices, one vertex at a time.
For a map `f` into a totally ordered type and a set `T` of vertices, `StateSum.loweredLT f T`
orders a pair of vertices by `f` if one of them belongs to `T`, and as before otherwise.  If
every vertex of `T` is below every other vertex in the order of `f`, this relation orders the
simplices again (`StateSum.isVertexOrder_loweredLT`); adding to `T` the lowest remaining vertex
moves that vertex down in every simplex that contains it, past the vertices not in `T`, which
does not change the state sum (`StateSum.LabelModel.combSum_map_of_forall_lt`); and for the set
of all vertices the relation is the order of `f`.
-/

namespace StateSum

open PreAbstractSimplicialComplex

/-- A copy of a type of vertices on which `<` is a given relation. -/
def OrderCopy {V : Type*} (_r : V → V → Prop) : Type _ := V

namespace OrderCopy

variable {V : Type*} (r : V → V → Prop)

instance : LT (OrderCopy r) := ⟨r⟩

instance [DecidableEq V] : DecidableEq (OrderCopy r) := inferInstanceAs (DecidableEq V)

/-- The identity, as a map to the copy. -/
def of : V → OrderCopy r := id

/-- The map to the copy is injective. -/
theorem of_injective : Function.Injective (of r) := fun _ _ h => h

variable {r}

/-- The identity, as a map from the copy. -/
def val : OrderCopy r → V := id

end OrderCopy

section Lowered

variable {V W : Type*} [LT V] [LinearOrder W]

/-- The relation on the vertices that orders a pair by the map `f` if one of its members belongs
to the set `T`, and by the relation `<` otherwise. -/
def loweredLT (f : V → W) (T : Set V) (x y : V) : Prop :=
  ((x ∈ T ∨ y ∈ T) ∧ f x < f y) ∨ (x ∉ T ∧ y ∉ T ∧ x < y)

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {f : V → W}
  {T : Set V}

omit [DecidableEq V] in
/-- If the members of a set `T` of vertices are below all other vertices in the order of a map
`f` that is injective on the vertices, the relation that orders by `f` the pairs that meet `T`
orders the simplices. -/
theorem isVertexOrder_loweredLT (hf : Set.InjOn f K.vertices)
    (hT : ∀ x ∈ T, ∀ y ∈ K.vertices, y ∉ T → f x < f y) :
    K.IsVertexOrder (loweredLT f T) := by
  intro s hs
  have hv : ∀ x ∈ s, x ∈ K.vertices := fun x hx => subset_vertices_of_mem hs (Finset.mem_coe.2 hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro v hvs (⟨-, h⟩ | ⟨-, -, h⟩)
    · exact lt_irrefl _ h
    · exact IsOrdered.ne_of_lt hs hvs h rfl
  · rintro u hu v hvs w hw (⟨huv, h1⟩ | ⟨huT, hvT, h1⟩) (⟨hvw, h2⟩ | ⟨hvT', hwT, h2⟩)
    · have huT : u ∈ T := by
        by_contra huT
        exact lt_asymm h1 (hT v (huv.resolve_left huT) u (hv u hu) huT)
      exact Or.inl ⟨Or.inl huT, h1.trans h2⟩
    · have huT : u ∈ T := huv.resolve_right hvT'
      exact Or.inl ⟨Or.inl huT, hT u huT w (hv w hw) hwT⟩
    · exact absurd (hT w (hvw.resolve_left hvT) v (hv v hvs) hvT) (lt_asymm h2)
    · exact Or.inr ⟨huT, hwT, IsOrdered.lt_trans_of_mem hs hu hvs hw h1 h2⟩
  · intro v hvs w hw hne
    by_cases h : v ∈ T ∨ w ∈ T
    · rcases lt_or_gt_of_ne (fun e => hne (hf (hv v hvs) (hv w hw) e)) with h' | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h.symm, h'⟩)
    · rw [not_or] at h
      rcases IsOrdered.lt_or_gt_of_ne hs hvs hw hne with h' | h'
      · exact Or.inl (Or.inr ⟨h.1, h.2, h'⟩)
      · exact Or.inr (Or.inr ⟨h.2, h.1, h'⟩)

omit [LT V] [LinearOrder W] [K.IsOrdered] in
/-- A relation that orders the simplices of a complex orders the simplices of its copy. -/
theorem isOrdered_map_of {r : V → V → Prop} (hr : K.IsVertexOrder r) :
    (K.map (OrderCopy.of r)).IsOrdered := by
  refine ⟨fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 ht
  obtain ⟨h1, h2, h3⟩ := hr s hs
  have key : ∀ x : OrderCopy r, x ∈ s.image (OrderCopy.of r) → x ∈ s := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hy
  exact ⟨fun v hv => h1 v (key v hv),
    fun u hu v hv w hw => h2 u (key u hu) v (key v hv) w (key w hw),
    fun v hv w hw => h3 v (key v hv) w (key w hw)⟩

end Lowered

namespace LabelModel

universe u v w x

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  (M : LabelModel.{u, v, w, x} k J I₀)
  {V W : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

/-- The state sum of a label model with a swap symmetry takes the same value on an oriented
singular manifold whose simplices are ordered and on its image under a map to a totally ordered
type that is injective on the vertices. -/
theorem combSum_map_of_linearOrder [LinearOrder W] (D : M.SwapData)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (f : V → W)
    (hf : Set.InjOn f K.vertices) :
    M.combSum (K.map f) ((f ∘ ·) '' P) = M.combSum K P := by
  have hfin : K.vertices.Finite := finite_vertices hK.1
  -- the complex with the orders of `loweredLT f T`
  have step : ∀ (n : ℕ) (T : Set V), T ⊆ K.vertices →
      (∀ x ∈ T, ∀ y ∈ K.vertices, y ∉ T → f x < f y) → (K.vertices \ T).ncard = n →
      ∀ hO : (K.map (OrderCopy.of (loweredLT f T))).IsOrdered,
        M.combSum (K.map f) ((f ∘ ·) '' P) =
          M.combSum (K.map (OrderCopy.of (loweredLT f T)))
            ((OrderCopy.of (loweredLT f T) ∘ ·) '' P) := by
    intro n
    induction n with
    | zero =>
      intro T hTK hT hn hO
      have hall : K.vertices ⊆ T := by
        rw [← Set.sdiff_eq_empty]
        exact (Set.ncard_eq_zero (hfin.subset Set.sdiff_subset)).1 hn
      let c := OrderCopy.of (loweredLT f T)
      let g : OrderCopy (loweredLT f T) → W := fun x => f (OrderCopy.val x)
      have hc : Set.InjOn c K.vertices := (OrderCopy.of_injective _).injOn
      have e1 : (K.map c).map g = K.map f := map_map K c g
      have e2 : (g ∘ ·) '' ((c ∘ ·) '' P) = (f ∘ ·) '' P := Set.image_image _ _ _
      have hO' : ((K.map c).map g).IsOrdered := isOrdered_of_linearOrder _
      have hgc : Set.InjOn g (K.map c).vertices := by
        rw [vertices_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
        exact congrArg c (hf hx hy h)
      have key := M.combSum_map_of_isLoweringPattern (K := K.map c) (f := g) D
        (hK.map_of_injOn hc) (hP.map_of_injOn hc) hgc fun σ =>
          OrdTetrahedron.isLoweringPattern_of_forall_lt hgc (v := σ.1.1) (by
            rintro s hs x hx y hy hxy -
            obtain ⟨s', hs', rfl⟩ := mem_faces_map.1 hs
            obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
            rcases hxy with ⟨-, h⟩ | ⟨hxT, -, -⟩
            · exact h
            · exact absurd (hall (subset_vertices_of_mem hs' (Finset.mem_coe.2 hx'))) hxT) σ
      rw [← key]
      congr 1
      · exact e1.symm
      · exact e2.symm
    | succ n ih =>
      intro T hTK hT hn hO
      have hfin' : (K.vertices \ T).Finite := hfin.subset Set.sdiff_subset
      have hne : (K.vertices \ T).Nonempty := by
        rw [← Set.ncard_pos hfin', hn]
        exact Nat.succ_pos n
      obtain ⟨v, hv, hmin⟩ := Set.exists_min_image (K.vertices \ T) f hfin' hne
      have hT'K : insert v T ⊆ K.vertices := Set.insert_subset hv.1 hTK
      have hlt : ∀ y ∈ K.vertices, y ∉ T → y ≠ v → f v < f y := fun y hy hyT hyv =>
        lt_of_le_of_ne (hmin y ⟨hy, hyT⟩) fun e => hyv (hf hy hv.1 e.symm)
      have hT' : ∀ x ∈ insert v T, ∀ y ∈ K.vertices, y ∉ insert v T → f x < f y := by
        rintro x (rfl | hx) y hy hyT'
        · exact hlt y hy (fun h => hyT' (Set.mem_insert_of_mem _ h))
            (fun h => hyT' (h ▸ Set.mem_insert _ _))
        · exact hT x hx y hy fun h => hyT' (Set.mem_insert_of_mem _ h)
      have hcard : (K.vertices \ insert v T).ncard = n := by
        have e : K.vertices \ insert v T = (K.vertices \ T) \ {v} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          tauto
        rw [e, Set.ncard_sdiff_singleton_of_mem hv, hn]
        rfl
      have hO₁ : (K.map (OrderCopy.of (loweredLT f (insert v T)))).IsOrdered :=
        isOrdered_map_of (isVertexOrder_loweredLT hf hT')
      rw [ih (insert v T) hT'K hT' hcard hO₁]
      let c := OrderCopy.of (loweredLT f T)
      let c' := OrderCopy.of (loweredLT f (insert v T))
      let g : OrderCopy (loweredLT f T) → OrderCopy (loweredLT f (insert v T)) :=
        fun x => c' (OrderCopy.val x)
      have hc : Set.InjOn c K.vertices := (OrderCopy.of_injective _).injOn
      have e1 : (K.map c).map g = K.map c' := map_map K c g
      have e2 : (g ∘ ·) '' ((c ∘ ·) '' P) = (c' ∘ ·) '' P := Set.image_image _ _ _
      have hO' : ((K.map c).map g).IsOrdered := by
        rw [e1]
        exact hO₁
      have hgc : Set.InjOn g (K.map c).vertices := fun x _ y _ h => h
      have key := M.combSum_map_of_forall_lt (K := K.map c) (f := g) D
        (hK.map_of_injOn hc) (hP.map_of_injOn hc) hgc (v := c v) (by
          rintro s hs x hx y hy hxy hyv
          obtain ⟨s', hs', rfl⟩ := mem_faces_map.1 hs
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
          have hy'v := subset_vertices_of_mem hs' (Finset.mem_coe.2 hy')
          have hy'v' : y' ≠ v := fun e => hyv (congrArg c e)
          rcases hxy with ⟨hm, h⟩ | ⟨hxT, hyT, h⟩
          · exact Or.inl ⟨hm.imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _), h⟩
          · by_cases hxv : x' = v
            · subst hxv
              exact Or.inl ⟨Or.inl (Set.mem_insert _ _), hlt y' hy'v hyT hy'v'⟩
            · exact Or.inr ⟨fun h' => (Set.mem_insert_iff.1 h').elim hxv hxT,
                fun h' => (Set.mem_insert_iff.1 h').elim hy'v' hyT, h⟩)
      rw [← key]
      congr 1
      · exact e1.symm
      · exact e2.symm
  have hO₀ : (K.map (OrderCopy.of (loweredLT f ∅))).IsOrdered :=
    isOrdered_map_of (isVertexOrder_loweredLT hf fun x hx => absurd hx (Set.notMem_empty x))
  rw [step _ ∅ (Set.empty_subset _) (fun x hx => absurd hx (Set.notMem_empty x)) rfl hO₀]
  exact M.combSum_map_of_isLoweringPattern D hK hP (OrderCopy.of_injective _).injOn fun σ =>
    OrdTetrahedron.isLoweringPattern_of_forall_lt (OrderCopy.of_injective _).injOn (v := σ.1.1)
      (fun s hs x hx y hy hxy _ => Or.inr ⟨Set.notMem_empty x, Set.notMem_empty y, hxy⟩) σ

/-- **Independence of the orders of the simplices.**  The state sum of a label model with a swap
symmetry takes the same value on an oriented singular manifold whose simplices are ordered and
on its image under any map that is injective on the vertices, whatever the orders of the
simplices of the image: it does not depend on the simplicial structure. -/
theorem combSum_map [LT W] [DecidableEq W] (D : M.SwapData) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (f : V → W) [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices) :
    M.combSum (K.map f) ((f ∘ ·) '' P) = M.combSum K P := by
  have hK' := hK.map_of_injOn hf
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices hK'.1).countable
  have hgf : Set.InjOn (g ∘ f) K.vertices := by
    rw [vertices_map] at hg
    exact fun x hx y hy h => hf hx hy (hg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h)
  rw [← M.combSum_map_of_linearOrder D hK' (hP.map_of_injOn hf) g hg,
    ← M.combSum_map_of_linearOrder D hK hP (g ∘ f) hgf]
  congr 1
  · exact map_map K f g
  · exact Set.image_image _ _ _

end LabelModel

end StateSum
