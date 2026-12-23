/-
The symmetric monoidal functor on words of a knowledgeable Frobenius object.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumEval
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep
import Canon.Lemmas.OpenClosedTFT.Marked.WordComp
import Canon.Lemmas.OpenClosedTFT.Marked.WordStructural
import Canon.Lemmas.OpenClosedTFT.Marked.WordUnique

/-!
# The functor on words of a knowledgeable Frobenius object

A knowledgeable Frobenius object `K` in a symmetric monoidal category gives a strong symmetric
monoidal functor on `2Cob^ext`: a word goes to the tensor product of the copies of `K.C` and
`K.A` which it lists, a morphism to the evaluation of any of its data.

## Main definitions and results

* `OpenClosedWord.stateSumFunctor K`, with its braided monoidal structure.
* `OpenClosedWord.stateSumFunctor_map`: its value at a morphism with a given datum.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.StateSum SymmetricWord
open OpenClosedTFT.SurfaceDatum (middleSwap cylinderDatum)

universe v u

noncomputable section

namespace OpenClosedWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- The morphism of a morphism between words: the evaluation of one of its data. -/
def stateSum {l m : OpenClosedWord} (f : l ⟶ m) : wordObj K l.seq ⟶ wordObj K m.seq :=
  eval K (exists_hasData f).choose

/-- Any datum evaluates to the morphism. -/
theorem stateSum_eq {l m : OpenClosedWord} {f : l ⟶ m}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)} (h : HasData f d) :
    stateSum K f = eval K d := by
  obtain ⟨i⟩ := (exists_hasData f).choose_spec.nonempty_iso h
  exact eval_iso K _ i

/-- The identity goes to the identity. -/
theorem stateSum_id (l : OpenClosedWord) : stateSum K (𝟙 l) = 𝟙 _ := by
  rw [stateSum_eq K (hasData_id l)]
  refine eval_cylinder K _ _ ?_
  simp

/-- A composite goes to the composite. -/
theorem stateSum_comp {l m n : OpenClosedWord} (f : l ⟶ m) (g : m ⟶ n) :
    stateSum K (f ≫ g) = stateSum K f ≫ stateSum K g := by
  obtain ⟨d, hd⟩ := exists_hasData f
  obtain ⟨e, he⟩ := exists_hasData g
  obtain ⟨k, hk⟩ := SurfaceDatum.exists_isContraction (d.disjointUnion e)
    (ic := (Sum.map Sum.inl Sum.inr : HomCircles l n → _))
    (ia := (Sum.map Sum.inl Sum.inr : HomIntervals l n → _))
    SurfaceDatum.involutive_middleSwap SurfaceDatum.involutive_middleSwap
    (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inr_injective⟩)
    (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inr_injective⟩)
    (Set.ext fun x => (SurfaceDatum.middleSwap_eq_self_iff x).symm)
    (Set.ext fun x => (SurfaceDatum.middleSwap_eq_self_iff x).symm)
  rw [stateSum_eq K (hd.comp he hk), stateSum_eq K hd, stateSum_eq K he, eval_comp K hk]

/-- An identification of words goes to the identification of the products. -/
theorem stateSum_eqToHom {l m : OpenClosedWord} (h : l = m) :
    stateSum K (eqToHom h) = (SymmetricWord.cast (letterObj K) (congrArg seq h)).hom := by
  rw [stateSum_eq K (hasData_eqToHom h)]
  exact eval_cylinder K _ _ (map_cast_wordArgs K _ _ _)

/-- A tensor product goes to the tensor product. -/
theorem stateSum_tensor {l l' m m' : OpenClosedWord} (f : l ⟶ m) (g : l' ⟶ m') :
    stateSum K (f ⊗ₘ g) = (SymmetricWord.append (letterObj K) l.seq l'.seq).hom ≫
      (stateSum K f ⊗ₘ stateSum K g) ≫ (SymmetricWord.append (letterObj K) m.seq m'.seq).inv := by
  obtain ⟨d, hd⟩ := exists_hasData f
  obtain ⟨e, he⟩ := exists_hasData g
  rw [stateSum_eq K (hd.tensor he), stateSum_eq K hd, stateSum_eq K he]
  exact eval_union K d e

/-- A braiding goes to the braiding. -/
theorem stateSum_braiding (l m : OpenClosedWord) :
    stateSum K (β_ l m).hom = (SymmetricWord.append (letterObj K) l.seq m.seq).hom ≫
      (β_ (wordObj K l.seq) (wordObj K m.seq)).hom ≫
        (SymmetricWord.append (letterObj K) m.seq l.seq).inv := by
  rw [stateSum_eq K (hasData_braiding l m)]
  refine eval_cylinder K _ _ ?_
  rw [← Multi.map_map, ← Multi.map_map]
  erw [map_append_wordArgs]
  rw [Multi.tensor_comm]
  erw [wordArgs_append]
  simp

/-- The functor of a knowledgeable Frobenius object. -/
def stateSumFunctor : OpenClosedWord ⥤ V where
  obj l := wordObj K l.seq
  map f := stateSum K f
  map_id := stateSum_id K
  map_comp := stateSum_comp K

/-- The value at a morphism with a given datum. -/
theorem stateSumFunctor_map {l m : OpenClosedWord} {f : l ⟶ m}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)} (h : HasData f d) :
    (stateSumFunctor K).map f = eval K d :=
  stateSum_eq K h

/-- The comparisons which make the functor monoidal. -/
def stateSumFunctorCore : (stateSumFunctor K).CoreMonoidal where
  εIso := Iso.refl _
  μIso l m := (SymmetricWord.append (letterObj K) l.seq m.seq).symm
  μIso_hom_natural_left {l m} f n := by
    change stateSum K f ▷ _ ≫ (SymmetricWord.append (letterObj K) m.seq n.seq).inv =
      (SymmetricWord.append (letterObj K) l.seq n.seq).inv ≫ stateSum K (f ▷ n)
    rw [← MonoidalCategory.tensorHom_id f n, stateSum_tensor, stateSum_id, Iso.inv_hom_id_assoc,
      MonoidalCategory.tensorHom_id]
  μIso_hom_natural_right {l m} n f := by
    change _ ◁ stateSum K f ≫ (SymmetricWord.append (letterObj K) n.seq m.seq).inv =
      (SymmetricWord.append (letterObj K) n.seq l.seq).inv ≫ stateSum K (n ◁ f)
    rw [← MonoidalCategory.id_tensorHom n f, stateSum_tensor, stateSum_id, Iso.inv_hom_id_assoc,
      MonoidalCategory.id_tensorHom]
  associativity l m n := by
    change (SymmetricWord.append (letterObj K) l.seq m.seq).inv ▷ _ ≫
      (SymmetricWord.append (letterObj K) (l.seq ++ m.seq) n.seq).inv ≫
        stateSum K (α_ l m n).hom =
      (α_ _ _ _).hom ≫ wordObj K l.seq ◁ (SymmetricWord.append (letterObj K) m.seq n.seq).inv ≫
        (SymmetricWord.append (letterObj K) l.seq (m.seq ++ n.seq)).inv
    rw [show (α_ l m n).hom = eqToHom (OpenClosedWord.ext (List.append_assoc l.seq m.seq n.seq))
      from rfl, stateSum_eqToHom,
      ← cancel_epi ((SymmetricWord.append (letterObj K) (l.seq ++ m.seq) n.seq).hom ≫
        (SymmetricWord.append (letterObj K) l.seq m.seq).hom ▷ wordObj K n.seq)]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% SymmetricWord.append_assoc]
    simp
  left_unitality l := by
    change (λ_ (wordObj K l.seq)).hom = 𝟙 _ ▷ _ ≫
      (SymmetricWord.append (letterObj K) [] l.seq).inv ≫ stateSum K (λ_ l).hom
    rw [show (λ_ l).hom = eqToHom (OpenClosedWord.ext (List.nil_append l.seq)) from rfl,
      stateSum_eqToHom, append_nil_left_inv]
    simp
  right_unitality l := by
    change (ρ_ (wordObj K l.seq)).hom = _ ◁ 𝟙 _ ≫
      (SymmetricWord.append (letterObj K) l.seq []).inv ≫ stateSum K (ρ_ l).hom
    rw [show (ρ_ l).hom = eqToHom (OpenClosedWord.ext (List.append_nil l.seq)) from rfl,
      stateSum_eqToHom, whiskerLeft_id, Category.id_comp, Iso.eq_inv_comp, append_nil_right]
    simp

/-- The functor is monoidal. -/
instance stateSumFunctor_monoidal : (stateSumFunctor K).Monoidal :=
  (stateSumFunctorCore K).toMonoidal

/-- The functor is braided. -/
instance stateSumFunctor_braided : (stateSumFunctor K).Braided where
  braided l m := by
    change (SymmetricWord.append (letterObj K) l.seq m.seq).inv ≫ stateSum K (β_ l m).hom =
      (β_ (wordObj K l.seq) (wordObj K m.seq)).hom ≫
        (SymmetricWord.append (letterObj K) m.seq l.seq).inv
    rw [stateSum_braiding, Iso.inv_hom_id_assoc]

end OpenClosedWord
