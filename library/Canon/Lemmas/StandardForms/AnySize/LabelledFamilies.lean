import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.HigherCat.ZeroLineSquareAdjoint
import Canon.Lemmas.HigherCat.ZeroLineSquareMonoidal
import Canon.Lemmas.StandardForms.AnySize.FamilyValues

/-!
# Families of endomorphisms of the unit over the round discs

A theory on 1-manifolds and a family of 2-morphisms over the round discs that are given by natural
transformations agree at the ends of the discs as soon as these natural transformations do.  In the
2-category of the unit and the zero object the trivial theory agrees with every family of
endomorphisms of the identity of the unit.

## Main definitions

* `StandardForms.AnySize.unitSquare f g t`: the 2-morphisms between endomorphisms of the unit.
* `StandardForms.AnySize.labelledFaces f g s`: a family of these with `t` given by a label.
* `StandardForms.AnySize.trivialTrans E`: the trivial theory on 1-manifolds.

## Main results

* `StandardForms.AnySize.ends_ofNatTrans`: strict data that agree.
* `StandardForms.AnySize.labelledFaces_height`: the values at an end.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- A strict theory on 1-manifolds and a strict family of 2-morphisms have the same values at an end
of the discs when their natural transformations have. -/
theorem ends_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
    (G : liftGamma.{w} (oneDimensional E) ⟶ C ⋙ truncation 1 1)
    (β : (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj C) (j : Fin 2)
    (h : Functor.whiskerLeft (Prod.sectR (C := Ends) (some j) UnitalArrowShape) β ≫
        Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C) =
      (Functor.whiskerRight (discFace E j) SSet.uliftFunctor.{w, 0} ≫
        Functor.whiskerLeft unitalArrowIndex (Functor.uncurry.map G) :
          (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
            unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1))) :
    (coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (oneDimensional E))) _ ≫
      coherentNat.reindex unitalArrowIndex _ _ ≫
        coherentNat.precomp (Functor.whiskerRight (discFace E j) SSet.uliftFunctor.{w, 0} :
          (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
            unitalArrowIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (oneDimensional E))) _).app _
          (symmMonoidalFun.ofNatTrans G) =
      (coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
        coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C))).app _
          (coherentNat.ofNatTrans β) := by
  refine (congrArg (fun t => (coherentNat.precomp _ _).app _
    ((coherentNat.reindex unitalArrowIndex _ _).app _ t))
      (coherentNat.precomp_ofNatTrans (symmMonoidalFun.pointCell (liftGamma.{w} (oneDimensional E)))
        (fst _ _ ≫ Functor.uncurry.map G))).trans ?_
  refine (coherentNat.precomp_ofNatTrans
    (Functor.whiskerRight (discFace E j) SSet.uliftFunctor.{w, 0})
      (Functor.whiskerLeft unitalArrowIndex (symmMonoidalFun.pointCell
        (liftGamma.{w} (oneDimensional E)) ≫ fst _ _ ≫ Functor.uncurry.map G))).trans ?_
  exact congrArg (coherentNat.ofNatTrans (F := (Functor.const UnitalArrowShape).obj
    (liftSSet.{w} (roundDiscs E : SSet.{0})))
      (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1))) h.symm

/-- The 2-morphism with truth value `t` between the endomorphisms of the unit with truth values `f`
and `g`, as a vertex of the top of the shape of a 2-morphism. -/
def unitSquare (f g t : Bool) : ((Functor.uncurry.obj zeroSquareGamma).obj cellTop) _⦋0⦌ :=
  (MonoidChain.ofList [ZeroLineSquare.twoArrow true true f g t] 1 :
    MonoidChain (ZeroLineSquare 1 1) 1)

/-- Its sides are those of the unit. -/
theorem unitSquare_side (f g t : Bool) (b : Ends) (v : Fin 2) :
    ((Functor.uncurry.obj zeroSquareGamma).map (topHom (b, ⟨(1, some v), Or.inl rfl⟩))).app
        (op ⦋0⦌) (unitSquare f g t) =
      ((Functor.uncurry.obj zeroSquareGamma).map
        (Prod.mkHom (SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ))
          (topHom (b, ⟨(1, some v), Or.inl rfl⟩)).2)).app (op ⦋0⦌) (unitSquare f g t) := by
  rcases b with _ | j
  · fin_cases v <;> exact zeroSquareNerve.ext_val (i := 0) (j := 1) (by revert f g t; decide)
  · fin_cases v <;> fin_cases j <;>
      exact zeroSquareNerve.ext_val (i := 0) (j := 0) (by revert f g t; decide)

/-- Its ends do not depend on the truth value. -/
theorem unitSquare_end (f g t t' : Bool) (j : Fin 2) (a : UnitalArrowShape) :
    ((Functor.uncurry.obj zeroSquareGamma).map (topHom (some j, a))).app (op ⦋0⦌) (unitSquare f g t) =
      ((Functor.uncurry.obj zeroSquareGamma).map (topHom (some j, a))).app (op ⦋0⦌)
        (unitSquare f g t') := by
  have hz : ∀ c c' : MonoidChain (ZeroLineSquare 0 0) 0, c = c' := fun c c' =>
    Subtype.ext (funext fun P => funext fun Q =>
      have h : Q ≤ P := ((Fin.fin_one_eq_zero Q).trans (Fin.fin_one_eq_zero P).symm).le
      (c.2.1 P Q h).trans (c'.2.1 P Q h).symm)
  obtain ⟨⟨m, a⟩, hw⟩ := a
  fin_cases m <;> rcases a with _ | v
  · exact absurd hw (by simp)
  · fin_cases j <;> fin_cases v <;> exact hz _ _
  · fin_cases j <;>
      (refine zeroSquareNerve.ext_val (i := 1) (j := 0) (fun a b u w => ?_)
       fin_cases u; fin_cases w; fin_cases a <;> fin_cases b <;> rfl)
  · fin_cases j <;> fin_cases v <;>
      (refine zeroSquareNerve.ext_val (i := 0) (j := 0) (fun a b u w => ?_)
       fin_cases u; fin_cases w; fin_cases a; fin_cases b; rfl)

/-- The family of these 2-morphisms, with `t` given by a label on the simplices of `K`. -/
def labelledFaces {K : SSet.{0}} (f g : Bool) (s : K ⟶ discrete.obj Bool) :
    (Functor.const (Ends × UnitalArrowShape)).obj K ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma where
  app u :=
    { app := fun L => ↾fun p => (((Functor.uncurry.obj zeroSquareGamma).map (topHom u)).app (op ⦋0⦌)
        (unitSquare f g (s.app L p)) :)
      naturality := fun L L' h => ConcreteCategory.hom_ext _ _ fun p => congrArg (fun t : Bool =>
        ((Functor.uncurry.obj zeroSquareGamma).map (topHom u)).app (op ⦋0⦌) (unitSquare f g t))
          (NatTrans.naturality_apply s h p) }
  naturality u u' h := by
    refine (Category.id_comp _).trans (NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _
      fun p => ?_))
    refine Eq.trans ?_ (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (unitSquare f g (s.app L p)))
        ((Functor.uncurry.obj zeroSquareGamma).map_comp (topHom u) (unitalCellIndex.map h)))
    obtain ⟨g₀, e, h⟩ := topHom_comp h
    rw [e]
    obtain ⟨b', ⟨g', a'⟩, hw'⟩ := u'
    rcases h with h | ⟨v, hv, h⟩
    · rw [h]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      obtain rfl := eq_of_heq h
      exact unitSquare_side f g _ b' v

/-- The 2-morphism over a vertex has the truth value given by the label. -/
theorem labelledFaces_top {K : SSet.{0}} (s : K ⟶ discrete.obj Bool) (k : K _⦋0⦌) :
    (zeroSquareNerve.square (i := 1) (j := 1)
      (((labelledFaces true true s).app discTop).app (op ⦋0⦌) k)).val 0 1 0 1 =
        s.app (op ⦋0⦌) k := by
  show (zeroSquareNerve.square (i := 1) (j := 1)
    (((Functor.uncurry.obj zeroSquareGamma).map (topHom discTop)).app (op ⦋0⦌)
      (unitSquare true true (s.app (op ⦋0⦌) k)))).val 0 1 0 1 = _
  generalize (s.app (op ⦋0⦌) k : Bool) = t
  cases t <;> rfl

/-- The ends of the 2-morphisms have the given truth values. -/
theorem labelledFaces_end {K : SSet.{0}} (f g : Bool) (s : K ⟶ discrete.obj Bool) (k : K _⦋0⦌)
    (j : Fin 2) :
    (zeroSquareNerve.square (i := 1) (j := 0)
      (((labelledFaces f g s).app (discEnd j)).app (op ⦋0⦌) k)).val 0 1 0 0 = ![f, g] j := by
  show (zeroSquareNerve.square (i := 1) (j := 0)
    (((Functor.uncurry.obj zeroSquareGamma).map (topHom (discEnd j))).app (op ⦋0⦌)
      (unitSquare f g (s.app (op ⦋0⦌) k)))).val 0 1 0 0 = _
  generalize (s.app (op ⦋0⦌) k : Bool) = t
  cases f <;> cases g <;> cases t <;> fin_cases j <;> rfl

/-- The trivial theory on 1-manifolds. -/
def trivialTrans : liftGamma.{0} (oneDimensional E) ⟶ zeroSquareGamma ⋙ truncation 1 1 :=
  unitTransFrom _ _ (MonoidChain.unit (ZeroLineSquare 0 0) 0 : MonoidChain (ZeroLineSquare 0 0) 0)

/-- At an end where its endomorphism is the identity, the family has the values of the trivial
theory. -/
theorem labelledFaces_height {f g : Bool}
    (s : liftSSet.{0} (roundDiscs E : SSet.{0}) ⟶ discrete.obj Bool) (j : Fin 2)
    (h : ![f, g] j = true) :
    Functor.whiskerLeft (Prod.sectR (C := Ends) (some j) UnitalArrowShape) (labelledFaces f g s) ≫
        Functor.whiskerRight (heightFace j) (Functor.uncurry.obj zeroSquareGamma) =
      (Functor.whiskerRight (discFace E j) SSet.uliftFunctor.{0, 0} ≫
        Functor.whiskerLeft unitalArrowIndex (Functor.uncurry.map (trivialTrans E)) :
          (Functor.const UnitalArrowShape).obj (liftSSet.{0} (roundDiscs E : SSet.{0})) ⟶
            unitalArrowIndex ⋙ Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)) := by
  refine NatTrans.ext (funext fun u => NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _
    fun p => ?_))
  have e : ∀ x, ((Functor.uncurry.obj zeroSquareGamma).map ((heightFace j).app u)).app L x = x :=
    fun x => congrArg (fun t => (ConcreteCategory.hom (t.app L)) x)
      ((Functor.uncurry.obj zeroSquareGamma).map_id _)
  refine (e _).trans ?_
  have hz : ∀ c c' : MonoidChain (ZeroLineSquare 0 0) 0, c = c' := fun c c' =>
    Subtype.ext (funext fun P => funext fun Q =>
      have h : Q ≤ P := ((Fin.fin_one_eq_zero Q).trans (Fin.fin_one_eq_zero P).symm).le
      (c.2.1 P Q h).trans (c'.2.1 P Q h).symm)
  obtain ⟨⟨m, a⟩, hw⟩ := u
  fin_cases m <;> rcases a with _ | v
  · exact absurd hw (by simp)
  · fin_cases j <;> fin_cases v <;> exact hz _ _
  · fin_cases j <;> obtain rfl := h <;>
      (refine zeroSquareNerve.ext_val (i := 1) (j := 0) (fun a b u w => ?_)
       fin_cases u; fin_cases w; fin_cases a <;> fin_cases b <;> rfl)
  · fin_cases j <;> obtain rfl := h <;> fin_cases v <;>
      (refine zeroSquareNerve.ext_val (i := 0) (j := 0) (fun a b u w => ?_)
       fin_cases u; fin_cases w; fin_cases a; fin_cases b; rfl)

end StandardForms.AnySize
