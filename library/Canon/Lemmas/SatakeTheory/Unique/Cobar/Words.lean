import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Words in the interval and the powers of a pointed endofunctor

The words in the simplices of the interval, up to the letter `0`, form a simplicial set: it is the
free simplicial monoid on the interval with base point `0`, and the nerve of the category of
finite ordinals and injections.  A transformation from the identity of a simplicial set `C` to an
endofunctor `T` makes the words act on `C`: the word with `n` letters by the power `T ^ n`, and
the insertion of a letter by the transformation.  No coherence is needed.

## Main definitions

* `SatakeTheory.Words`: the simplicial set of words.
* `SatakeTheory.Words.act u`: the action of the words.
* `SatakeTheory.Words.nonempty`: the words all of whose vertices have a letter.
* `SatakeTheory.Words.cap`: the words cut down by a simplex of the interval, a cone from the empty
  word.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory

open Classical in
/-- A list of simplices of the interval without its zeros. -/
def dropZeros {d : SimplexCategoryᵒᵖ} (l : List ((Δ[1] : SSet.{u}).obj d)) :
    List ((Δ[1] : SSet.{u}).obj d) :=
  l.filter (· ≠ endSimplex d 0)

theorem mem_dropZeros {d : SimplexCategoryᵒᵖ} {l : List ((Δ[1] : SSet.{u}).obj d)}
    {t : (Δ[1] : SSet.{u}).obj d} : t ∈ dropZeros l ↔ t ∈ l ∧ t ≠ endSimplex d 0 := by
  simp [dropZeros]

theorem dropZeros_append {d : SimplexCategoryᵒᵖ} (l l' : List ((Δ[1] : SSet.{u}).obj d)) :
    dropZeros (l ++ l') = dropZeros l ++ dropZeros l' :=
  List.filter_append ..

theorem dropZeros_eq_self {d : SimplexCategoryᵒᵖ} {l : List ((Δ[1] : SSet.{u}).obj d)}
    (h : endSimplex d 0 ∉ l) : dropZeros l = l :=
  List.filter_eq_self.2 fun _ ht => decide_eq_true fun e => h (e ▸ ht)

/-- Zeros may be dropped before a map that keeps them. -/
theorem dropZeros_map_dropZeros {d d' : SimplexCategoryᵒᵖ}
    (f : (Δ[1] : SSet.{u}).obj d → (Δ[1] : SSet.{u}).obj d')
    (hf : f (endSimplex d 0) = endSimplex d' 0) (l : List ((Δ[1] : SSet.{u}).obj d)) :
    dropZeros ((dropZeros l).map f) = dropZeros (l.map f) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t = endSimplex d 0
    · subst h
      simpa [dropZeros, hf] using ih
    · by_cases h' : f t = endSimplex d' 0
      · simpa [dropZeros, h, h'] using ih
      · simpa [dropZeros, h, h'] using ih

/-- **The words in the interval**: lists of simplices of the interval other than the constant
one at `0`, which is dropped when it arises as a face. -/
def Words : SSet.{u} where
  obj d := {w : List ((Δ[1] : SSet.{u}).obj d) // endSimplex d 0 ∉ w}
  map θ := ↾fun w => ⟨dropZeros (w.1.map ((Δ[1] : SSet.{u}).map θ)), fun h =>
    (mem_dropZeros.1 h).2 rfl⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
    change dropZeros (w.1.map ((Δ[1] : SSet.{u}).map (𝟙 d))) = w.1
    rw [show ⇑(ConcreteCategory.hom ((Δ[1] : SSet.{u}).map (𝟙 d))) = id from
      funext fun t => Functor.map_id_apply .., List.map_id, dropZeros_eq_self w.2]
  map_comp θ φ := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
    change dropZeros (w.1.map _) = dropZeros ((dropZeros (w.1.map _)).map _)
    rw [dropZeros_map_dropZeros _ (map_endSimplex φ 0), List.map_map]
    exact congrArg dropZeros (List.map_congr_left fun t _ => Functor.map_comp_apply ..)

namespace Words

variable {X C : SSet.{u}}

/-- A family of lists that is natural up to zeros is a map to the words. -/
def ofLists (φ : ∀ d, X.obj d → List ((Δ[1] : SSet.{u}).obj d))
    (hφ : ∀ {d d'} (θ : d ⟶ d') x, dropZeros (φ d' (X.map θ x)) =
      dropZeros ((φ d x).map ((Δ[1] : SSet.{u}).map θ))) : X ⟶ Words where
  app d := ↾fun x => ⟨dropZeros (φ d x), fun h => (mem_dropZeros.1 h).2 rfl⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact (hφ θ x).trans (dropZeros_map_dropZeros _ (map_endSimplex θ 0) _).symm

/-- A letter added at the end of a word. -/
def snoc : Words.{u} ⊗ Δ[1] ⟶ Words :=
  ofLists (fun _ x => x.1.1 ++ [x.2]) fun θ x => by
    change dropZeros (dropZeros (x.1.1.map _) ++ [(Δ[1] : SSet.{u}).map θ x.2]) = _
    rw [dropZeros_append, dropZeros_eq_self fun h => (mem_dropZeros.1 h).2 rfl, List.map_append,
      dropZeros_append]
    rfl

/-- The smaller one of two simplices of the interval. -/
def minMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩

theorem minMap_zero_left {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    minMap.app d (endSimplex d 0, t) = endSimplex d 0 :=
  stdSimplex.ext _ _ fun _ => min_eq_left (Fin.zero_le _)

theorem map_minMap {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s t : (Δ[1] : SSet.{u}).obj d) :
    (Δ[1] : SSet.{u}).map θ (minMap.app d (s, t)) =
      minMap.app d' ((Δ[1] : SSet.{u}).map θ s, (Δ[1] : SSet.{u}).map θ t) :=
  rfl

/-- The words cut down by a simplex of the interval. -/
def cap : Words.{u} ⊗ Δ[1] ⟶ Words :=
  ofLists (fun d x => x.1.1.map fun t => minMap.app d (t, x.2)) fun {d d'} θ x => by
    change dropZeros ((dropZeros (x.1.1.map _)).map _) = _
    rw [dropZeros_map_dropZeros _ (minMap_zero_left _), List.map_map, List.map_map]
    exact congrArg dropZeros (List.map_congr_left fun t _ => (map_minMap θ t x.2).symm)

variable (u : C ⊗ Δ[1] ⟶ C)

/-- The letters of a list act one after the other, the last one first. -/
def fold {d : SimplexCategoryᵒᵖ} (l : List ((Δ[1] : SSet.{u}).obj d)) (z : C.obj d) : C.obj d :=
  l.foldr (fun t y => u.app d (y, t)) z

variable {u}

theorem fold_dropZeros (hu : ι₀ ≫ u = 𝟙 C) {d : SimplexCategoryᵒᵖ}
    (l : List ((Δ[1] : SSet.{u}).obj d)) (z : C.obj d) : fold u (dropZeros l) z = fold u l z := by
  have h0 : ∀ y : C.obj d, u.app d (y, endSimplex d 0) = y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hu d) y
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t = endSimplex d 0
    · subst h
      have e : dropZeros (endSimplex d 0 :: l) = dropZeros l := by simp [dropZeros]
      rw [e]
      exact ih.trans (h0 _).symm
    · have e : dropZeros (t :: l) = t :: dropZeros l := by simp [dropZeros, h]
      rw [e]
      exact congrArg (fun y => u.app d (y, t)) ih

variable (u) in
/-- **The action of the words** on a simplicial set with a transformation from its identity. -/
def act (hu : ι₀ ≫ u = 𝟙 C) : Words ⊗ C ⟶ C where
  app d := ↾fun x => fold u x.1.1 x.2
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨w, z⟩ => ?_
    refine (fold_dropZeros hu _ _).trans ?_
    change fold u (w.1.map _) (C.map θ z) = C.map θ (fold u w.1 z)
    generalize w.1 = l
    induction l with
    | nil => rfl
    | cons t l ih =>
      exact (congrArg (fun y => u.app d' (y, (Δ[1] : SSet.{u}).map θ t)) ih).trans
        (ConcreteCategory.congr_hom (u.naturality θ)
          ((fold u l z, t) : (C ⊗ Δ[1] : SSet.{u}).obj d))

/-! ### The ends of the operations on words -/

/-- The empty word. -/
def empty : Words.{u} _⦋0⦌ := ⟨[], List.not_mem_nil⟩

theorem ι₀_snoc : ι₀ ≫ snoc = 𝟙 Words.{u} := by
  ext d w
  refine Subtype.ext ?_
  change dropZeros (w.1 ++ [endSimplex d 0]) = w.1
  rw [dropZeros_append, dropZeros_eq_self w.2]
  simp [dropZeros]

theorem minMap_zero_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    minMap.app d (t, endSimplex d 0) = endSimplex d 0 :=
  stdSimplex.ext _ _ fun _ => min_eq_right (Fin.zero_le _)

theorem minMap_one_right {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    minMap.app d (t, endSimplex d 1) = t :=
  stdSimplex.ext _ _ fun _ => min_eq_left (Fin.le_last _)

theorem ι₀_cap : ι₀ ≫ cap = SSet.const empty.{u} := by
  ext d w
  refine Subtype.ext ?_
  change dropZeros (w.1.map fun t => minMap.app d (t, endSimplex d 0)) = []
  refine List.eq_nil_iff_forall_not_mem.2 fun t ht => (mem_dropZeros.1 ht).2 ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 (mem_dropZeros.1 ht).1
  exact minMap_zero_right s

theorem ι₁_cap : ι₁ ≫ cap = 𝟙 Words.{u} := by
  ext d w
  refine Subtype.ext ?_
  change dropZeros (w.1.map fun t => minMap.app d (t, endSimplex d 1)) = w.1
  rw [List.map_congr_left (g := id) fun t _ => minMap_one_right t, List.map_id,
    dropZeros_eq_self w.2]

/-- The words all of whose vertices have a letter: those with a letter that is constant at `1`. -/
def nonempty : Words.{u}.Subcomplex where
  obj d := {w | endSimplex d 1 ∈ w.1}
  map θ _ hw := mem_dropZeros.2 ⟨map_endSimplex θ 1 ▸ List.mem_map_of_mem hw,
    (endSimplex_zero_ne_one _).symm⟩

/-- A letter added at the end of a non-empty word. -/
def extend : (nonempty.{u} : SSet.{u}) ⊗ Δ[1] ⟶ (nonempty.{u} : SSet.{u}) :=
  Subcomplex.lift (nonempty.ι ▷ Δ[1] ≫ snoc) (by
    rintro d _ ⟨⟨w, t⟩, rfl⟩
    exact mem_dropZeros.2 ⟨List.mem_append_left _ w.2, (endSimplex_zero_ne_one d).symm⟩)

/-- A word with the letter `1` added at its end. -/
def push : Words.{u} ⟶ (nonempty.{u} : SSet.{u}) :=
  Subcomplex.lift (ι₁ ≫ snoc) (by
    rintro d _ ⟨w, rfl⟩
    exact mem_dropZeros.2 ⟨List.mem_append_right _ (List.mem_singleton.2 rfl),
      (endSimplex_zero_ne_one d).symm⟩)

theorem extend_ι : extend ≫ nonempty.ι = nonempty.ι ▷ Δ[1] ≫ snoc.{u} :=
  Subcomplex.lift_ι _ _

theorem push_ι : push ≫ nonempty.ι = ι₁ ≫ snoc.{u} :=
  Subcomplex.lift_ι _ _

theorem ι₀_extend : ι₀ ≫ extend = 𝟙 (nonempty.{u} : SSet.{u}) := by
  rw [← cancel_mono nonempty.ι, Category.assoc, extend_ι, ι₀_comp_assoc, ι₀_snoc,
    Category.comp_id, Category.id_comp]

theorem ι₁_extend : ι₁ ≫ extend = nonempty.ι ≫ push.{u} := by
  rw [← cancel_mono nonempty.ι, Category.assoc, extend_ι, ι₁_comp_assoc, Category.assoc, push_ι]

end Words

end SatakeTheory

end
