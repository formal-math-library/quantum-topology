import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Pseudofunctor

/-!
# Squares lying over squares

Pastings, composites, tensor products and images under the inverse of evaluation of squares of a
presented bicategory lie over the same operations on the squares under them.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}

section

variable {a a' b b' c c' a₂ a₂' b₂ b₂' a'' b'' : P.Free}
  {A A' B B' C C' A₂ A₂' B₂ B₂' A'' B'' : M}
  {ea : I.evalObj a.word ⟶ A} {ea' : I.evalObj a'.word ⟶ A'} {eb : I.evalObj b.word ⟶ B}
  {eb' : I.evalObj b'.word ⟶ B'}

/-- An identity square lies over an identity square. -/
theorem LiesOver.idSquare {f : a ⟶ b} {f' : A ⟶ B}
    (sf : BicatSquare (I.evalHom f) f' ea eb) :
    LiesOver (pasteOver sf (idOver eb)) (pasteOver (idOver ea) sf) (BicatSquare.id f).hom
      (BicatSquare.id f').hom :=
  (liesOver_compId sf).comp (LiesOver.inv (p := λ_ f) (q := λ_ f') (liesOver_idComp sf))

variable {ec : I.evalObj c.word ⟶ C} {ec' : I.evalObj c'.word ⟶ C'}
  {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
  {u' : A ⟶ B} {v' : A' ⟶ B'} {f' : A ⟶ A'} {g' : B ⟶ B'}
  {su : BicatSquare (I.evalHom u) u' ea eb} {sv : BicatSquare (I.evalHom v) v' ea' eb'}
  {sf : BicatSquare (I.evalHom f) f' ea ea'} {sg : BicatSquare (I.evalHom g) g' eb eb'}
  {s : BicatSquare u v f g} {s' : BicatSquare u' v' f' g'}

/-- A pasting lies over a pasting. -/
theorem LiesOver.pasteSquare {x : b ⟶ c} {y : b' ⟶ c'} {h : c ⟶ c'} {x' : B ⟶ C} {y' : B' ⟶ C'}
    {h' : C ⟶ C'} {sx : BicatSquare (I.evalHom x) x' eb ec}
    {sy : BicatSquare (I.evalHom y) y' eb' ec'} {sh : BicatSquare (I.evalHom h) h' ec ec'}
    {r : BicatSquare x y g h} {r' : BicatSquare x' y' g' h'}
    (h₀ : LiesOver (pasteOver sf sv) (pasteOver su sg) s.hom s'.hom)
    (h₁ : LiesOver (pasteOver sg sy) (pasteOver sx sh) r.hom r'.hom) :
    LiesOver (pasteOver sf (pasteOver sv sy)) (pasteOver (pasteOver su sx) sh)
      (BicatSquare.paste s r).hom (BicatSquare.paste s' r').hom :=
  (LiesOver.inv (p := α_ f v y) (q := α_ f' v' y') (liesOver_compAssoc sf sv sy)).comp
    ((h₀.whiskerRight sy).comp ((liesOver_compAssoc su sg sy).comp
      ((h₁.whiskerLeft su).comp
        (LiesOver.inv (p := α_ u x h) (q := α_ u' x' h') (liesOver_compAssoc su sx sh)))))

/-- A composite of squares lies over a composite. -/
theorem LiesOver.compSquare {ea'' : I.evalObj a''.word ⟶ A''} {eb'' : I.evalObj b''.word ⟶ B''}
    {x : a'' ⟶ b''} {k : a' ⟶ a''} {l : b' ⟶ b''} {x' : A'' ⟶ B''} {k' : A' ⟶ A''}
    {l' : B' ⟶ B''} {sx : BicatSquare (I.evalHom x) x' ea'' eb''}
    {sk : BicatSquare (I.evalHom k) k' ea' ea''} {sl : BicatSquare (I.evalHom l) l' eb' eb''}
    {r : BicatSquare v x k l} {r' : BicatSquare v' x' k' l'}
    (h₀ : LiesOver (pasteOver sf sv) (pasteOver su sg) s.hom s'.hom)
    (h₁ : LiesOver (pasteOver sk sx) (pasteOver sv sl) r.hom r'.hom) :
    LiesOver (pasteOver (pasteOver sf sk) sx) (pasteOver su (pasteOver sg sl))
      (BicatSquare.comp s r).hom (BicatSquare.comp s' r').hom :=
  (liesOver_compAssoc sf sk sx).comp ((h₁.whiskerLeft sf).comp
    ((LiesOver.inv (p := α_ f v l) (q := α_ f' v' l') (liesOver_compAssoc sf sv sl)).comp
      ((h₀.whiskerRight sl).comp (liesOver_compAssoc su sg sl))))

/-- A tensor product of squares lies over a tensor product. -/
theorem LiesOver.tensorSquare {ea₂ : I.evalObj a₂.word ⟶ A₂} {ea₂' : I.evalObj a₂'.word ⟶ A₂'}
    {eb₂ : I.evalObj b₂.word ⟶ B₂} {eb₂' : I.evalObj b₂'.word ⟶ B₂'}
    {x : a₂ ⟶ b₂} {y : a₂' ⟶ b₂'} {k : a₂ ⟶ a₂'} {l : b₂ ⟶ b₂'}
    {x' : A₂ ⟶ B₂} {y' : A₂' ⟶ B₂'} {k' : A₂ ⟶ A₂'} {l' : B₂ ⟶ B₂'}
    {sx : BicatSquare (I.evalHom x) x' ea₂ eb₂} {sy : BicatSquare (I.evalHom y) y' ea₂' eb₂'}
    {sk : BicatSquare (I.evalHom k) k' ea₂ ea₂'} {sl : BicatSquare (I.evalHom l) l' eb₂ eb₂'}
    {r : BicatSquare x y k l} {r' : BicatSquare x' y' k' l'}
    (h₀ : LiesOver (pasteOver sf sv) (pasteOver su sg) s.hom s'.hom)
    (h₁ : LiesOver (pasteOver sk sy) (pasteOver sx sl) r.hom r'.hom) :
    LiesOver (pasteOver (tensorOver sf sk) (tensorOver sv sy))
      (pasteOver (tensorOver su sx) (tensorOver sg sl))
      (BicatSquare.tensor s r).hom (BicatSquare.tensor s' r').hom :=
  (liesOver_tensorComp sf sk sv sy).comp ((h₀.tensor h₁).comp
    (LiesOver.inv (p := tensorComp u x g l) (q := tensorComp u' x' g' l')
      (liesOver_tensorComp su sx sg sl)))

end

variable (hI : IsBiequivalence (evalPseudofunctor I))

include hI

/-- The inverse of the comparison at a composite lies over an identity. -/
theorem liesOver_inverseMapComp_inv {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    LiesOver (pasteOver (inverseSquare hI f) (inverseSquare hI g)) (inverseSquare hI (f ≫ g))
      (inverseMapComp hI f g).inv (Iso.refl (f ≫ g)).inv :=
  liesOver_liftIso_inv hI (liftBaseInverse hI c) _ _ _

/-- The image of a square lies over the square. -/
theorem liesOver_mapSquare {a a' b b' : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    LiesOver (pasteOver (inverseSquare hI f) (inverseSquare hI v))
      (pasteOver (inverseSquare hI u) (inverseSquare hI g))
      (BicatSquare.mapPseudofunctor (inversePseudofunctor hI) s).hom
      (BicatSquare.mapPseudofunctor (Pseudofunctor.id M) s).hom :=
  (liesOver_liftIso_inv hI (liftBaseInverse hI b') (inverseSquare hI (f ≫ v))
      (pasteOver (inverseSquare hI f) (inverseSquare hI v)) (Iso.refl (f ≫ v))).comp
    ((liesOver_inverseMap₂ hI s.hom).comp (liesOver_liftIso_hom hI (liftBaseInverse hI b')
      (inverseSquare hI (u ≫ g)) (pasteOver (inverseSquare hI u) (inverseSquare hI g))
      (Iso.refl (u ≫ g))))

end SymmetricMonoidalPresentation.Free

end Canon
