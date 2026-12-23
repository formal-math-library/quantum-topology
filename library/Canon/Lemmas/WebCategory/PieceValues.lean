/-
Monoidal functors on planar webs with given values on the pieces.
-/
import Canon.Lemmas.WebCategory.FreeSpan
import Canon.Lemmas.WebCategory.FunctorUnique
import Canon.Lemmas.WebCategory.SpiderMorphism
import Canon.Lemmas.WebCategory.WordMaps

/-!
# The category of planar webs is given by its pieces and relations

Let every colour have a value in a linear monoidal category, and every cup, cap and vertex a map
between the tensor products of the values of its ends.  These come from a linear monoidal functor on
a category of planar webs exactly when they satisfy its relations, those of planar isotopy and the
given ones.  The functor is then unique up to isomorphism.

## Main definitions

* `Skein.PlanarWebSignature.value`: the value of a combination of lists of layers.
* `Skein.PlanarWebCategory.valueFunctor`: the functor.

## Main results

* `Skein.PlanarWebCategory.wordMap_homMk`: a functor with the given values on the pieces has the
  value of every combination of webs.
* `Skein.PlanarWebCategory.exists_functor_iff`: the functor exists exactly when the relations hold.
* `Skein.PlanarWebCategory.exists_iso_of_wordMap_eq`: it is unique up to isomorphism.
-/

open CategoryTheory MonoidalCategory PresentedBicategory

noncomputable section

namespace Skein

universe u v w

namespace PlanarWebSignature

variable {S : PlanarWebSignature} {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {f : S.Colour → C} (val : ∀ p : S.Piece, tensorWord f p.dom ⟶ tensorWord f p.cod)

/-- The value of a layer: the value of its piece between the strands on the two sides. -/
def layerValue (x : S.Layer) :
    tensorWord f (x.1 ++ x.2.1.dom ++ x.2.2) ⟶ tensorWord f (x.1 ++ x.2.1.cod ++ x.2.2) :=
  wordRight f (wordLeft f x.1 (val x.2.1)) x.2.2

theorem layerValue_whisk (l r : List S.Colour) (x : S.Layer) :
    HEq (layerValue val (l ++ x.1, x.2.1, x.2.2 ++ r))
      (wordRight f (wordLeft f l (layerValue val x)) r) :=
  (wordRight_append x.2.2 r _).symm.trans (wordRight_heq (by simp) (by simp)
    ((wordRight_heq (by simp) (by simp) (wordLeft_append l x.1 _) x.2.2).trans
      (wordRight_wordLeft l x.2.2 _)) r)

variable [Preadditive C]

open Classical in
/-- The value of a list of layers from the word `x` to the word `y`: the composite of the values of
the layers, and zero if they do not fit together. -/
def listValue : ∀ (_ : List S.Layer) (x y : List S.Colour), tensorWord f x ⟶ tensorWord f y
  | [], x, y => if h : x = y then eqToHom (congrArg (tensorWord f) h) else 0
  | l :: d, x, y => if h : x = l.1 ++ l.2.1.dom ++ l.2.2 then
      eqToHom (congrArg (tensorWord f) h) ≫ layerValue val l ≫
        listValue d (l.1 ++ l.2.1.cod ++ l.2.2) y
    else 0

theorem listValue_nil (x : List S.Colour) : listValue val [] x x = 𝟙 (tensorWord f x) := by
  simp [listValue]

theorem listValue_cons (l : S.Layer) (d : List S.Layer) (y : List S.Colour) :
    listValue val (l :: d) (l.1 ++ l.2.1.dom ++ l.2.2) y =
      layerValue val l ≫ listValue val d (l.1 ++ l.2.1.cod ++ l.2.2) y := by
  simp [listValue]

theorem listValue_append {d e : List S.Layer} {x y z : List S.Colour} (hd : S.IsWeb x y d) :
    listValue val (d ++ e) x z = listValue val d x y ≫ listValue val e y z := by
  induction d generalizing x with
  | nil =>
    obtain rfl : x = y := hd
    simp [listValue_nil]
  | cons l d ih =>
    obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    rw [List.cons_append, listValue_cons, listValue_cons, ih hd', Category.assoc]

theorem listValue_whisk {d : List S.Layer} {x y : List S.Colour} (hd : S.IsWeb x y d)
    (l r : List S.Colour) :
    listValue val (whiskLayers l r d) (l ++ x ++ r) (l ++ y ++ r) =
      wordRight f (wordLeft f l (listValue val d x y)) r := by
  induction d generalizing x with
  | nil =>
    obtain rfl : x = y := hd
    rw [listValue_nil, wordLeft_id, wordRight_id]
    exact listValue_nil val _
  | cons a d ih =>
    obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    rw [listValue_cons, wordLeft_comp, wordRight_comp, ← ih hd']
    refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (listValue_cons val
      (l ++ a.1, a.2.1, a.2.2 ++ r) (whiskLayers l r d) (l ++ y ++ r))).trans
        (wordComp_heq (by simp) (by simp) rfl (layerValue_whisk val l r a) ?_)))
    · congr 1
      simp
    · congr 1
      simp

variable (K : Type u) [CommRing K] [Linear K C]

/-- The value of a combination of lists of layers, as a map between the tensor products along the
words `x` and `y`; the lists that are no webs from `x` to `y` count as zero. -/
def value (x y : List S.Colour) : S.Diagram K →ₗ[K] (tensorWord f x ⟶ tensorWord f y) :=
  (FreeAlgebra.basisFreeMonoid K S.Layer).constr K fun w => listValue val (FreeMonoid.toList w) x y

theorem value_layerProd (d : List S.Layer) (x y : List S.Colour) :
    value val K x y (layerProd K d) = listValue val d x y := by
  have h : layerProd K d = FreeAlgebra.basisFreeMonoid K S.Layer (FreeMonoid.ofList d) := by
    simp [layerProd, FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      FreeMonoid.lift_apply]
  rw [h, value, Module.Basis.constr_basis]
  rfl

theorem value_one (x : List S.Colour) : value val K x x 1 = 𝟙 (tensorWord f x) :=
  (value_layerProd val K [] x x).trans (listValue_nil val x)

/-- The value of a piece alone. -/
theorem value_piece (p : S.Piece) : value val K p.dom p.cod (layer K [] p []) = val p := by
  have h₁ : layer K [] p [] = layerProd K [(([], p, []) : S.Layer)] := by simp [layerProd, layer]
  have h₂ := listValue_cons val ([], p, []) [] ([] ++ p.cod ++ [])
  rw [listValue_nil, Category.comp_id] at h₂
  rw [h₁, value_layerProd]
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq h₂).trans ((wordRight_nil _).trans
    (heq_of_eq (wordLeft_nil _)))))
  change HEq (listValue val [([], p, [])] p.dom p.cod)
    (listValue val [([], p, [])] (p.dom ++ []) (p.cod ++ []))
  rw [List.append_nil, List.append_nil]

/-- The value of stacked webs. -/
theorem value_mul {x y z : List S.Colour} {m n : S.Diagram K} (hm : m ∈ webSpan K x y)
    (hn : n ∈ webSpan K y z) :
    value val K x z (m * n) = value val K x y m ≫ value val K y z n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨e, he, rfl⟩ := hn
      have h := listValue_append val (e := e) (z := z) hd
      rw [← value_layerProd val K, ← value_layerProd val K, ← value_layerProd val K, layerProd,
        List.map_append, List.prod_append] at h
      exact h
    | zero => simp
    | add a b _ _ h h' => rw [mul_add, map_add, h, h', map_add, Preadditive.comp_add]
    | smul c a _ h => rw [mul_smul_comm, map_smul, h, map_smul, Linear.comp_smul]
  | zero => simp
  | add a b _ _ h h' => rw [add_mul, map_add, h, h', map_add, Preadditive.add_comp]
  | smul c a _ h => rw [smul_mul_assoc, map_smul, h, map_smul, Linear.smul_comp]

/-- Exchanges of heights are relations of isotopy. -/
theorem exch_subset_isotopyRelations {x y : List S.Colour} {m : S.Diagram K}
    (hm : m ∈ exch K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod () x y) :
    m ∈ S.isotopyRelations K x y := by
  obtain ⟨p, g, q, g', c, ⟨-, -, hs, -, -, -, ht⟩, -, rfl⟩ := hm
  rw [isDiag_nil_iff] at ht
  refine ⟨[(p, g, q ++ g'.dom ++ c), (p ++ g.cod ++ q, g', c)],
    [(p ++ g.dom ++ q, g', c), (p, g, q ++ g'.cod ++ c)], ?_, by simp [layerProd]⟩
  rw [hs, ← ht]
  simpa only [List.append_assoc] using IsotopyMove.exchange (S := S) p g q g' c

variable {K} [MonoidalPreadditive C] [MonoidalLinear K C] {x y : List S.Colour} {m : S.Diagram K}

/-- The value of a web between further strands. -/
theorem value_whisk (hm : m ∈ webSpan K x y) (l r : List S.Colour) :
    value val K (l ++ x ++ r) (l ++ y ++ r) (whisk K l r m) =
      wordRight f (wordLeft f l (value val K x y m)) r := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have h := listValue_whisk val hd l r
    rw [← value_layerProd val K, ← value_layerProd val K] at h
    rw [whisk_prod]
    exact h
  | zero => simp [wordLeft, wordRight]
  | add a b _ _ h h' => rw [map_add, map_add, h, h', map_add]; simp [wordLeft, wordRight]
  | smul c a _ h => rw [map_smul, map_smul, h, map_smul]; simp [wordLeft, wordRight]

/-- The value of a web with strands on its left. -/
theorem value_whisk_left (hm : m ∈ webSpan K x y) (l : List S.Colour) :
    value val K (l ++ x) (l ++ y) (whisk K l [] m) = wordLeft f l (value val K x y m) := by
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (value_whisk val hm l [])).trans (wordRight_nil _)))
  rw [List.append_nil, List.append_nil]

/-- If the relations have the value zero, so does everything that follows from them. -/
theorem value_eq_zero {rel : S.Relations K}
    (h : ∀ x y, ∀ m ∈ PlanarWebCategory.allRelations rel () x y, m ∈ webSpan K x y →
      value val K x y m = 0)
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations rel) () x y) : value val K x y m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, r, s', t', ρ, α, β, hρ, hρ', hα, hβ, rfl⟩ := hm
    have h0 : value val K s' t' ρ = 0 :=
      h s' t' ρ (hρ.elim id fun h => .inl (exch_subset_isotopyRelations K h)) hρ'
    rw [value_mul val K (mul_mem_cells hα (whisk_mem_cells l r hρ')) hβ,
      value_mul val K hα (whisk_mem_cells l r hρ'), value_whisk val hρ', h0]
    simp [wordLeft, wordRight]
  | zero => simp
  | add a b _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c a _ h => rw [map_smul, h, smul_zero]

end PlanarWebSignature

namespace PlanarWebCategory

open PlanarWebSignature

variable {S : PlanarWebSignature} {C : Type v} [Category.{w} C] [MonoidalCategory C]
  [Preadditive C] {K : Type u} [CommRing K] [Linear K C] {rel : S.Relations K} {f : S.Colour → C}
  (val : ∀ p : S.Piece, tensorWord f p.dom ⟶ tensorWord f p.cod)

section Values

variable (F : PlanarWebCategory S rel ⥤ C) [F.Monoidal] (e : ∀ c, F.obj (ofColour rel c) ≅ f c)
  (hp : ∀ p, wordMap F e (piece rel p) = val p) {x y : List S.Colour}

include hp

omit [Linear K C] in
/-- A monoidal functor with the given values on the pieces has the value of every web. -/
theorem wordMap_homMk_layerProd {d : List S.Layer} (hd : S.IsWeb x y d) :
    wordMap F e (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) (layerProd K d) (prod_mem_cells hd)) =
      listValue val d x y := by
  induction d generalizing x with
  | nil =>
    obtain rfl : x = y := hd
    rw [listValue_nil]
    exact wordMap_id F e x
  | cons l d ih =>
    obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    let g : (⟨l.1 ++ l.2.1.dom⟩ : PlanarWebCategory S rel) ⟶ ⟨l.1 ++ l.2.1.cod⟩ :=
      (⟨l.1⟩ : PlanarWebCategory S rel) ◁ piece rel l.2.1
    have h₁ : (g ▷ ⟨l.2.2⟩ : (⟨l.1 ++ l.2.1.dom ++ l.2.2⟩ : PlanarWebCategory S rel) ⟶
        ⟨l.1 ++ l.2.1.cod ++ l.2.2⟩) = homMk (layer K l.1 l.2.1 l.2.2)
          (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) :=
      Hom₂.mk_congr (by simp [layer])
    have h₂ : wordMap F e g = wordLeft f l.1 (val l.2.1) :=
      (wordMap_whiskerLeft F e (piece rel l.2.1) l.1).trans (congrArg (wordLeft f l.1) (hp l.2.1))
    rw [listValue_cons, ← ih hd']
    refine Eq.trans ?_ ((wordMap_comp F e (g ▷ ⟨l.2.2⟩) _).trans (congrArg (· ≫ _)
      ((wordMap_whiskerRight F e g l.2.2).trans (congrArg (wordRight f · l.2.2) h₂))))
    rw [h₁]
    rfl

/-- A linear monoidal functor with the given values on the pieces has the value of every combination
of webs. -/
theorem wordMap_homMk [F.Additive] [F.Linear K] {m : S.Diagram K} (hm : m ∈ webSpan K x y) :
    wordMap F e (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) m hm) = value val K x y m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact (wordMap_homMk_layerProd val F e hp hd).trans (value_layerProd val K d x y).symm
  | zero =>
    rw [map_zero, wordMap]
    refine (congrArg (_ ≫ · ≫ _) (F.map_zero _ _)).trans ?_
    simp
  | add a b ha hb h h' =>
    rw [map_add, ← h, ← h', wordMap, wordMap, wordMap]
    refine (congrArg (_ ≫ · ≫ _) (F.map_add (f := homMk a ha) (g := homMk b hb))).trans ?_
    simp
  | smul c a ha h =>
    rw [map_smul, ← h, wordMap, wordMap]
    refine (congrArg (_ ≫ · ≫ _) (F.map_smul c (homMk a ha))).trans ?_
    simp

end Values

variable [MonoidalPreadditive C] [MonoidalLinear K C]
  (h : ∀ x y, ∀ m ∈ allRelations rel () x y, m ∈ webSpan K x y → value val K x y m = 0)

/-- The functor with the given values on the pieces. -/
def valueFunctor : PlanarWebCategory S rel ⥤ C where
  obj X := tensorWord f X.word
  map {X Y} := Submodule.liftQ _
    ((value val K X.word Y.word).comp (webSpan K X.word Y.word).subtype)
      fun _ hm => value_eq_zero val h hm
  map_id X := value_one val K X.word
  map_comp g g' := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk g
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g'
    exact value_mul val K hm hm'

/-- The functor is monoidal: it takes words side by side to the tensor product. -/
def valueFunctorCoreMonoidal : (valueFunctor val h).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := tensorWordAppend f X.word Y.word
  μIso_hom_natural_left g Z := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk g
    have e := value_whisk val hm [] Z.word
    rw [wordLeft_nil] at e
    exact ((Iso.eq_inv_comp _).1 e).symm
  μIso_hom_natural_right Z g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk g
    exact ((Iso.eq_inv_comp _).1 (value_whisk_left val hm Z.word)).symm
  associativity X Y Z := by
    have e : (valueFunctor val h).map (α_ X Y Z).hom =
        eqToHom (congrArg (tensorWord f) (List.append_assoc X.word Y.word Z.word)) :=
      eqToHom_map (valueFunctor val h) (congrArg mk (List.append_assoc X.word Y.word Z.word))
    rw [e]
    exact tensorWordAppend_append f Y.word Z.word X.word
  left_unitality X := by
    have e : (valueFunctor val h).map (λ_ X).hom = 𝟙 (tensorWord f X.word) :=
      eqToHom_map (valueFunctor val h) (congrArg mk (List.nil_append X.word))
    rw [e]
    change (λ_ (tensorWord f X.word)).hom = 𝟙 (𝟙_ C) ▷ tensorWord f X.word ≫
      (λ_ (tensorWord f X.word)).hom ≫ 𝟙 (tensorWord f X.word)
    simp
  right_unitality X := by
    have e : (valueFunctor val h).map (ρ_ X).hom =
        eqToHom (congrArg (tensorWord f) (List.append_nil X.word)) :=
      eqToHom_map (valueFunctor val h) (congrArg mk (List.append_nil X.word))
    rw [e]
    exact (tensorWordAppend_nil_right f X.word).symm.trans ((congrArg (· ≫ _)
      (whiskerLeft_id (tensorWord f X.word) (𝟙_ C))).trans (Category.id_comp _)).symm

theorem wordIso_valueFunctor : ∀ s : List S.Colour,
    letI := (valueFunctorCoreMonoidal val h).toMonoidal
    wordIso (valueFunctor val h) (fun c => ρ_ (f c)) s = Iso.refl (tensorWord f s)
  | [] => rfl
  | c :: s => by
    have h₁ : (ρ_ (f c)).hom ⊗ₘ 𝟙 (tensorWord f s) = (tensorWordAppend f [c] s).hom :=
      (tensorHom_id _ _).trans (tensorWordAppend_singleton f c s).symm
    exact Iso.ext ((congrArg (fun i : tensorWord f s ≅ tensorWord f s =>
      (tensorWordAppend f [c] s).inv ≫ ((ρ_ (f c)).hom ⊗ₘ i.hom)) (wordIso_valueFunctor s)).trans
        ((congrArg ((tensorWordAppend f [c] s).inv ≫ ·) h₁).trans (Iso.inv_hom_id _)))

/-- The functor takes a piece to its value. -/
theorem wordMap_valueFunctor (p : S.Piece) :
    letI := (valueFunctorCoreMonoidal val h).toMonoidal
    wordMap (valueFunctor val h) (fun c => ρ_ (f c)) (piece rel p) = val p :=
  (congrArg₂ (fun (i : tensorWord f p.dom ≅ tensorWord f p.dom)
    (j : tensorWord f p.cod ≅ tensorWord f p.cod) =>
      i.inv ≫ (valueFunctor val h).map (piece rel p) ≫ j.hom) (wordIso_valueFunctor val h p.dom)
        (wordIso_valueFunctor val h p.cod)).trans
          ((Category.id_comp _).trans ((Category.comp_id _).trans (value_piece val K p)))

/-- **The category of planar webs is given by its pieces and relations**: values of the cups, the
caps and the vertices in a linear monoidal category are those of a linear monoidal functor exactly
when they satisfy the relations, those of planar isotopy and the given ones. -/
theorem exists_functor_iff :
    (∃ (F : PlanarWebCategory S rel ⥤ C) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear K)
        (e : ∀ c, F.obj (ofColour rel c) ≅ f c), ∀ p, wordMap F e (piece rel p) = val p) ↔
      ∀ x y, ∀ m ∈ allRelations rel () x y, m ∈ webSpan K x y → value val K x y m = 0 := by
  refine ⟨?_, fun h => ⟨valueFunctor val h, (valueFunctorCoreMonoidal val h).toMonoidal,
    ⟨map_add _ _ _⟩, ⟨fun _ _ => map_smul _ _ _⟩, fun c => ρ_ (f c), wordMap_valueFunctor val h⟩⟩
  rintro ⟨F, _, _, _, e, hp⟩ x y m hm hm'
  have h0 : (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) m hm') = 0 :=
    Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem hm hm')
  rw [← wordMap_homMk val F e hp hm', h0, wordMap]
  refine (congrArg (_ ≫ · ≫ _) (F.map_zero _ _)).trans ?_
  simp

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- Linear monoidal functors on planar webs with the same values on the pieces are isomorphic. -/
theorem exists_iso_of_wordMap_eq {F F' : PlanarWebCategory S rel ⥤ C} [F.Monoidal] [F.Additive]
    [F.Linear K] [F'.Monoidal] [F'.Additive] [F'.Linear K]
    {e : ∀ c, F.obj (ofColour rel c) ≅ f c} {e' : ∀ c, F'.obj (ofColour rel c) ≅ f c}
    (hp : ∀ p, wordMap F e (piece rel p) = wordMap F' e' (piece rel p)) :
    ∃ θ : F ≅ F', θ.hom.IsMonoidal ∧
      ∀ c, θ.hom.app (ofColour rel c) = (e c).hom ≫ (e' c).inv :=
  exists_iso_of_pieces fun p =>
    IsNaturalAt.of_coordinates (i := wordIso F e p.dom) (i' := wordIso F' e' p.dom)
      (j := wordIso F e p.cod) (j' := wordIso F' e' p.cod) rfl rfl (hp p)

end PlanarWebCategory

end Skein

end
