import Canon.Lemmas.LambdaLattice.Associated.RowZero

/-!
# The first two factors of an alternating product
-/

universe v u

namespace Links5

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) (conj : M ⥤ C) [conj.LeftLinear C]

/-- The module structure of each factor of the alternating product, as an isomorphism. -/
noncomputable def factorIso (n : ℕ) (c : C) (y : Side C M (altSide n)) :
    (altFactor C X conj n).obj (c ⊙ₗ y) ≅ c ⊙ₗ (altFactor C X conj n).obj y :=
  asIso (altFactorDelta C X conj n c y)

/-- The alternating product of `j + 2` factors is `X ⊗ X̄`, the object `conj.obj X` of `C`,
followed by that of `j` factors. -/
noncomputable def leftIso (j : ℕ) : altObj C X conj (j + 2) ≅
    (conj.obj X ⊙ₗ altObj C X conj j : Side C M (altSide j)) :=
  Nat.rec (motive := fun j => altObj C X conj (j + 2) ≅
      (conj.obj X ⊙ₗ altObj C X conj j : Side C M (altSide j)))
    (conj.mapIso (λₗ X) ≪≫ (ρ_ (conj.obj X)).symm)
    (fun j e => (altFactor C X conj j).mapIso e ≪≫
      factorIso C X conj j (conj.obj X) (altObj C X conj j)) j

/-- The endomorphism `1 ⊗ f` of the alternating product of `j + 2` factors, for `f` an
endomorphism of that of the last `j` factors. -/
noncomputable def leftEnd (j : ℕ) (f : End (altObj C X conj j)) : End (altObj C X conj (j + 2)) :=
  (leftIso C X conj j).hom ≫ conj.obj X ⊴ₗ (f : altObj C X conj j ⟶ altObj C X conj j) ≫
    (leftIso C X conj j).inv

/-- A module functor `T` out of the category of `X^(i)`, with an identification of its value at
an object `y` with the alternating product `X^(k)`. -/
structure Tail (i : ℕ) (y : Side C M (altSide i)) (k : ℕ) where
  /-- The functor. -/
  functor : Side C M (altSide i) ⥤ Side C M (altSide k)
  /-- Its module structure. -/
  delta : ∀ (c : C) (z : Side C M (altSide i)), functor.obj (c ⊙ₗ z) ⟶ c ⊙ₗ functor.obj z
  /-- The value at `y`. -/
  iso : functor.obj y ≅ altObj C X conj k

namespace Tail

variable {C X conj} {i k : ℕ} {y : Side C M (altSide i)}

/-- The endomorphisms of `X^(k)` that are values at `y` of module endomorphisms. -/
def endSet (T : Tail C X conj i y k) : Set (End (altObj C X conj k)) :=
  {g | ∃ η : T.functor ⟶ T.functor,
    (∀ (c : C) (z : Side C M (altSide i)), T.delta c z ≫ c ⊴ₗ η.app z =
      η.app (c ⊙ₗ z) ≫ T.delta c z) ∧
    g = T.iso.inv ≫ η.app y ≫ T.iso.hom}

/-- The functor followed by the next factor of the alternating product. -/
noncomputable def next (T : Tail C X conj i y k) : Tail C X conj i y (k + 1) where
  functor := T.functor ⋙ altFactor C X conj k
  delta c z := (altFactor C X conj k).map (T.delta c z) ≫
    altFactorDelta C X conj k c (T.functor.obj z)
  iso := (altFactor C X conj k).mapIso T.iso

/-- The functor `T` followed by the next `n` factors of the alternating product, at any name of
the index. -/
inductive Extends (T₀ : Tail C X conj i y k) : ℕ → ∀ l : ℕ, Tail C X conj i y l → Prop
  | zero : Extends T₀ 0 k T₀
  | succ {n l : ℕ} {T : Tail C X conj i y l} (h : Extends T₀ n l T) :
      Extends T₀ (n + 1) (l + 1) T.next

theorem Extends.image_endSet {𝔄 : Type*} (φ : ∀ j : ℕ, End (altObj C X conj j) → 𝔄)
    {T₀ : Tail C X conj i y k} {n l l' : ℕ} {T : Tail C X conj i y l} {T' : Tail C X conj i y l'}
    (h : Extends T₀ n l T) (h' : Extends T₀ n l' T') : φ l '' T.endSet = φ l' '' T'.endSet := by
  have key : ∀ {n l l' : ℕ} {T : Tail C X conj i y l} {T' : Tail C X conj i y l'},
      Extends T₀ n l T → Extends T₀ n l' T' → ∃ e : l = l', e ▸ T = T' := by
    intro n
    induction n with
    | zero =>
      intro l l' T T' h h'
      cases h
      cases h'
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro l l' T T' h h'
      cases h with
      | succ h =>
        cases h' with
        | succ h' =>
          obtain ⟨rfl, e⟩ := ih h h'
          cases e
          exact ⟨rfl, rfl⟩
  obtain ⟨rfl, e⟩ := key h h'
  cases e
  rfl

end Tail

/-- The alternating product of the factors in positions `i + 1, …, i + n`, with its value at
`X^(i)`. -/
noncomputable def altTail' (i n : ℕ) : Tail C X conj i (altObj C X conj i) (i + n) where
  functor := altTail C X conj i n
  delta := altTailDelta C X conj i n
  iso := altTailIso C X conj i n

theorem endSet_altTail' (i n : ℕ) : (altTail' C X conj i n).endSet = altTailEnd C X conj i n :=
  rfl

theorem extends_altTail' (i n : ℕ) :
    Tail.Extends (altTail' C X conj i 0) n (i + n) (altTail' C X conj i n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.succ

/-- The value of the alternating product of the factors in positions `i + 1, …, i + n` at
`X^(i + 2)` is `X^(i + n + 2)`. -/
noncomputable def shiftedIso (i n : ℕ) : (altTail C X conj i n).obj (altObj C X conj (i + 2)) ≅
    altObj C X conj (i + n + 2) :=
  Nat.rec (motive := fun n => ((altTail C X conj i n).obj (altObj C X conj (i + 2)) ≅
      altObj C X conj (i + n + 2))) (Iso.refl _)
    (fun n e => (altFactor C X conj (i + n)).mapIso e) n

/-- The alternating product of the factors in positions `i + 1, …, i + n`, read as that of the
factors in positions `i + 3, …, i + n + 2`. -/
noncomputable def shiftedTail (i n : ℕ) :
    Tail C X conj (i + 2) (altObj C X conj (i + 2)) (i + n + 2) where
  functor := altTail C X conj i n
  delta := altTailDelta C X conj i n
  iso := shiftedIso C X conj i n

theorem extends_shiftedTail (i n : ℕ) :
    Tail.Extends (altTail' C X conj (i + 2) 0) n (i + n + 2) (shiftedTail C X conj i n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.succ

/-- Splitting off the first two factors of `X^(i + 2)` is compatible with the module structure of
the alternating product of the following `n` factors. -/
theorem shiftedIso_hom_comp_leftIso_hom (i n : ℕ) :
    (shiftedIso C X conj i n).hom ≫ (leftIso C X conj (i + n)).hom =
      (altTail C X conj i n).map (leftIso C X conj i).hom ≫
        altTailDelta C X conj i n (conj.obj X) (altObj C X conj i) ≫
          conj.obj X ⊴ₗ (altTailIso C X conj i n).hom := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (leftIso C X conj i).hom = (leftIso C X conj i).hom ≫ 𝟙 _ ≫ conj.obj X ⊴ₗ 𝟙 _
    rw [actionHomRight_id, Category.id_comp, Category.comp_id, Category.comp_id]
  | succ n ih =>
    change (altFactor C X conj (i + n)).map (shiftedIso C X conj i n).hom ≫
        (altFactor C X conj (i + n)).map (leftIso C X conj (i + n)).hom ≫
          altFactorDelta C X conj (i + n) (conj.obj X) (altObj C X conj (i + n)) =
      (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (leftIso C X conj i).hom) ≫
        ((altFactor C X conj (i + n)).map
            (altTailDelta C X conj i n (conj.obj X) (altObj C X conj i)) ≫
          altFactorDelta C X conj (i + n) (conj.obj X)
            ((altTail C X conj i n).obj (altObj C X conj i))) ≫
          conj.obj X ⊴ₗ (altFactor C X conj (i + n)).map (altTailIso C X conj i n).hom
    rw [← Functor.map_comp_assoc, ih, Category.assoc, ← altFactorDelta_naturality_right,
      Functor.map_comp_assoc, Functor.map_comp_assoc]

/-- The endomorphisms `1 ⊗ f` of `X^(i + n + 2)`, for `f` an endomorphism of the last `n` factors,
are those of the form `1 ⊗ g` for `1` the identity of the first two factors and `g` such an
endomorphism of `X^(i + n)`. -/
theorem endSet_shiftedTail (i n : ℕ) : (shiftedTail C X conj i n).endSet =
    leftEnd C X conj (i + n) '' altTailEnd C X conj i n := by
  have key : ∀ η : altTail C X conj i n ⟶ altTail C X conj i n,
      (∀ (c : C) (z : Side C M (altSide i)), altTailDelta C X conj i n c z ≫ c ⊴ₗ η.app z =
        η.app (c ⊙ₗ z) ≫ altTailDelta C X conj i n c z) →
      (shiftedIso C X conj i n).inv ≫ η.app (altObj C X conj (i + 2)) ≫
        (shiftedIso C X conj i n).hom = leftEnd C X conj (i + n) ((altTailIso C X conj i n).inv ≫
          η.app (altObj C X conj i) ≫ (altTailIso C X conj i n).hom) := by
    intro η hη
    rw [← cancel_epi (shiftedIso C X conj i n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (leftIso C X conj (i + n)).hom]
    have hη' := hη (conj.obj X) (altObj C X conj i)
    have hn := η.naturality (leftIso C X conj i).hom
    have hs := shiftedIso_hom_comp_leftIso_hom C X conj i n
    have h1 : η.app (altObj C X conj (i + 2)) ≫ (shiftedIso C X conj i n).hom ≫
        (leftIso C X conj (i + n)).hom = (altTail C X conj i n).map (leftIso C X conj i).hom ≫
          altTailDelta C X conj i n (conj.obj X) (altObj C X conj i) ≫
            conj.obj X ⊴ₗ (η.app (altObj C X conj i) ≫ (altTailIso C X conj i n).hom) := by
      rw [hs, actionHomRight_comp, reassoc_of% hη', reassoc_of% hn]
    have h2 : (shiftedIso C X conj i n).hom ≫ (leftIso C X conj (i + n)).hom ≫
        conj.obj X ⊴ₗ ((altTailIso C X conj i n).inv ≫
          η.app (altObj C X conj i) ≫ (altTailIso C X conj i n).hom) =
        (altTail C X conj i n).map (leftIso C X conj i).hom ≫
          altTailDelta C X conj i n (conj.obj X) (altObj C X conj i) ≫
            conj.obj X ⊴ₗ (η.app (altObj C X conj i) ≫ (altTailIso C X conj i n).hom) := by
      rw [reassoc_of% hs, ← actionHomRight_comp, Iso.hom_inv_id_assoc]
    refine (Category.assoc _ _ _).trans (h1.trans (h2.symm.trans ?_))
    change _ = ((shiftedIso C X conj i n).hom ≫ (leftIso C X conj (i + n)).hom ≫ _ ≫
      (leftIso C X conj (i + n)).inv) ≫ (leftIso C X conj (i + n)).hom
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  ext g
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact ⟨_, ⟨η, hη, rfl⟩, (key η hη).symm⟩
  · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    exact ⟨η, hη, (key η hη).symm⟩

variable {C X conj} in
/-- The endomorphisms `1 ⊗ f` of `X^(i + 2 + n)`, for `f` an endomorphism of the last `n` factors,
are those of the form `1 ⊗ g` for `1` the identity of the first two factors. The two sides are
compared through maps `φ j` from the endomorphisms of `X^(j)` to a common set. -/
theorem image_altTailEnd_add_two {𝔄 : Type*} (φ : ∀ j : ℕ, End (altObj C X conj j) → 𝔄)
    (i n : ℕ) : φ (i + 2 + n) '' altTailEnd C X conj (i + 2) n =
      (fun f => φ (i + n + 2) (leftEnd C X conj (i + n) f)) '' altTailEnd C X conj i n := by
  rw [← endSet_altTail', (extends_altTail' C X conj (i + 2) n).image_endSet φ
    (extends_shiftedTail C X conj i n), endSet_shiftedTail, Set.image_image]

end Links5
