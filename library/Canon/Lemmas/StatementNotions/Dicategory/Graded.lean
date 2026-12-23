/-
A dicategory object in symmetric monoidal categories with weights up to a congruence.
-/
import Canon.Lemmas.StatementNotions.Dicategory.DegreeCategory
import Canon.FieldTheoryResults.Dicategory
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.Congruence.Defs

/-!
# Weights up to a congruence

A small dicategory object in symmetric monoidal categories. Its 0-cells are the elements of a
monoid `N` with a homomorphism `d` to a commutative monoid. A 1-cell is a pair of elements of the
same degree with a weight in a commutative monoid `M`, and there is a 2-cell between two of them
when their weights are congruent under `r`. Tensor products are products in `N` and `M`.

## Main definitions

* `StatementNotions.Graded.dicategory d r`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.Graded

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory DegreeCategory

variable {N Q : Type} [MulOne N] [CommMonoid Q] (d : N →* Q) {M : Type} [CommMonoid M] (r : Con M)

/-- A pair of elements of the same degree, with a weight. -/
@[ext]
structure Arrow (M : Type) where
  /-- The source. -/
  src : N
  /-- The target. -/
  tgt : N
  /-- The weight. -/
  weight : M
  deg_eq : d src = d tgt

/-- A pair of elements of the same degree, with two congruent weights. -/
@[ext]
structure Cell where
  /-- The pair with the first weight. -/
  top : Arrow d M
  /-- The second weight. -/
  weight : M
  rel : r top.weight weight

variable {d r}

/-- The pair with the second weight. -/
abbrev Cell.bottom (h : Cell d r) : Arrow d M := { h.top with weight := h.weight }

/-- The composite of two pairs. -/
abbrev Arrow.comp (D E : Arrow d M) (h : D.tgt = E.src) : Arrow d M :=
  ⟨D.src, E.tgt, D.weight * E.weight, D.deg_eq.trans (h ▸ E.deg_eq)⟩

/-- Pairs are multiplied by transformations. -/
instance : MulOne (Arrow d M) where
  one := ⟨1, 1, 1, rfl⟩
  mul D E := ⟨D.src * E.src, D.tgt * E.tgt, D.weight * E.weight, by
    rw [map_mul, map_mul, D.deg_eq, E.deg_eq]⟩

/-- Pairs with two weights are multiplied by transformations. -/
instance : MulOne (Cell d r) where
  one := ⟨1, 1, r.refl 1⟩
  mul h k := ⟨h.top * k.top, h.weight * k.weight, r.mul h.rel k.rel⟩

variable (d r)

/-- The degree and the weight of a pair. -/
def arrowDegree : Arrow d M →* Q × M where
  toFun D := (d D.src, D.weight)
  map_one' := Prod.ext (map_one d) rfl
  map_mul' _ _ := Prod.ext (map_mul d _ _) rfl

/-- The degree and the weights of a pair with two weights. -/
def cellDegree : Cell d r →* Q × M × M where
  toFun h := (d h.top.src, h.top.weight, h.weight)
  map_one' := Prod.ext (map_one d) rfl
  map_mul' _ _ := Prod.ext (map_mul d _ _) rfl

variable (Q M) in
/-- The degree and the first weight, from the degree and two weights. -/
abbrev topDegree : Q × M × M →* Q × M := (MonoidHom.id Q).prodMap (MonoidHom.fst M M)

variable (Q M) in
/-- The degree and the second weight, from the degree and two weights. -/
abbrev bottomDegree : Q × M × M →* Q × M := (MonoidHom.id Q).prodMap (MonoidHom.snd M M)

/-- Elements, pairs with a weight and pairs with congruent weights. -/
abbrev cells : Cells smc.{0, 0} where
  C₀ := obj d
  C₁ := obj (arrowDegree d (M := M))
  C₂ := obj (cellDegree d r)
  s₀ := ofFun Arrow.src (MonoidHom.fst Q M) fun _ => rfl
  t₀ := ofFun Arrow.tgt (MonoidHom.fst Q M) fun D => D.deg_eq.symm
  s₁ := ofFun Cell.top (topDegree Q M) fun _ => rfl
  t₁ := ofFun Cell.bottom (bottomDegree Q M) fun _ => rfl
  target_source := hom_ext fun _ => rfl
  target_target := hom_ext fun _ => rfl
  isIso₀ f := (iso f.down).isIso_hom
  isIso₁ f := (iso f.down).isIso_hom
  fibration₁ D a b φ ψ := ⟨⟨⟨a.val, b.val, D.val.weight,
      φ.hom.down.symm.trans (D.val.deg_eq.trans ψ.hom.down)⟩⟩,
    iso (Prod.ext φ.hom.down rfl), rfl, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h D E φ ψ hs ht := by
    have h₁ : d h.val.top.src = d D.val.src := congrArg Prod.fst φ.hom.down
    have h₂ : h.val.top.weight = D.val.weight := congrArg Prod.snd φ.hom.down
    have h₃ : h.val.weight = E.val.weight := congrArg Prod.snd ψ.hom.down
    have h₄ : E.val.src = D.val.src := congrArg DegreeCategory.val hs.choose_spec.choose
    have h₅ : E.val.tgt = D.val.tgt := congrArg DegreeCategory.val ht.choose_spec.choose
    exact ⟨⟨⟨D.val, E.val.weight, h₂ ▸ h₃ ▸ h.val.rel⟩⟩, iso (Prod.ext h₁ (Prod.ext h₂ h₃)), rfl,
      DegreeCategory.ext (Arrow.ext h₄.symm h₅.symm rfl), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩

section

variable (C : Cells smc.{0, 0})

/-- The 2-cell of a pair with a 1-cell on its right. -/
abbrev rCell : C.R ⟶ C.C₂ := fst _ _

/-- The 1-cell on the right of a 2-cell. -/
abbrev rArrow : C.R ⟶ C.C₁ := snd _ _

/-- The 1-cell on the left of a 2-cell. -/
abbrev lArrow : C.L ⟶ C.C₁ := fst _ _

/-- The 2-cell of a pair with a 1-cell on its left. -/
abbrev lCell : C.L ⟶ C.C₂ := snd _ _

end

variable (e : Q →* M) (he : ∀ q, r (e q) 1)

/-- Weights multiply along composition. The identity of an element of degree `q` has the weight
`e q`. -/
abbrev operations : Operations smc.{0, 0} where
  toCells := cells d r
  id₁ := ofFun (fun a => ⟨a, a, e (d a), rfl⟩) ((MonoidHom.id Q).prod e) fun _ => rfl
  id₁_source := hom_ext fun _ => rfl
  id₁_target := hom_ext fun _ => rfl
  hcomp := ofPair (cells d r).hLeft (cells d r).hRight (MonoidHom.id _)
    ((1 : Q →* Q).prodMap (MonoidHom.id M))
    (fun x => x.fst.val.comp x.snd.val (congrArg DegreeCategory.val x.eq))
    fun x => Prod.ext (mul_one _).symm rfl
  hcomp_source := hom_ext fun _ => rfl
  hcomp_target := hom_ext fun _ => rfl
  id₂ := ofFun (fun D => ⟨D, D.weight, r.refl _⟩)
    ((MonoidHom.id Q).prodMap ((MonoidHom.id M).prod (MonoidHom.id M))) fun _ => rfl
  id₂_source := hom_ext fun _ => rfl
  id₂_target := hom_ext fun _ => rfl
  vcomp := ofPair (cells d r).vUpper (cells d r).vLower
    ((MonoidHom.id Q).prodMap ((MonoidHom.id M).prodMap 1))
    ((1 : Q →* Q).prodMap ((1 : M →* M).prodMap (MonoidHom.id M)))
    (fun x => ⟨x.fst.val.top, x.snd.val.weight, by
      have h : x.fst.val.weight = x.snd.val.top.weight := congrArg (fun D => D.val.weight) x.eq
      exact r.trans x.fst.val.rel (h ▸ x.snd.val.rel)⟩)
    fun x => Prod.ext (mul_one _).symm (Prod.ext (mul_one _).symm (one_mul _).symm)
  vcomp_source := hom_ext fun _ => rfl
  vcomp_target := hom_ext fun x =>
    congrArg (fun D => ({ D.val with weight := x.snd.val.weight } : Arrow d M)) x.eq
  whiskerR := ofPair (rCell (cells d r)) (rArrow (cells d r)) (MonoidHom.id _)
    ((1 : Q →* Q).prodMap ((MonoidHom.id M).prod (MonoidHom.id M)))
    (fun x => ⟨x.fst.val.top.comp x.snd.val (congrArg DegreeCategory.val x.eq),
      x.fst.val.weight * x.snd.val.weight, r.mul x.fst.val.rel (r.refl _)⟩)
    fun x => Prod.ext (mul_one _).symm rfl
  whiskerR_source := hom_ext fun _ => rfl
  whiskerR_target := hom_ext fun _ => rfl
  whiskerL := ofPair (lArrow (cells d r)) (lCell (cells d r))
    ((MonoidHom.id Q).prodMap ((MonoidHom.id M).prod (MonoidHom.id M)))
    ((1 : Q →* Q).prodMap (MonoidHom.id (M × M)))
    (fun x => ⟨x.fst.val.comp x.snd.val.top (congrArg DegreeCategory.val x.eq),
      x.fst.val.weight * x.snd.val.weight, r.mul (r.refl _) x.snd.val.rel⟩)
    fun x => Prod.ext (mul_one _).symm rfl
  whiskerL_source := hom_ext fun _ => rfl
  whiskerL_target := hom_ext fun _ => rfl
  leftId := ofFun (fun D => ⟨{ D with weight := e (d D.src) * D.weight }, D.weight, by
      simpa using r.mul (he (d D.src)) (r.refl D.weight)⟩)
    ((MonoidHom.fst Q M).prod ((e.coprod (MonoidHom.id M)).prod (MonoidHom.snd Q M)))
    fun _ => rfl
  leftId_source := hom_ext fun _ => rfl
  leftId_target := hom_ext fun _ => rfl
  rightId := ofFun (fun D => ⟨{ D with weight := D.weight * e (d D.tgt) }, D.weight, by
      simpa using r.mul (r.refl D.weight) (he (d D.tgt))⟩)
    ((MonoidHom.fst Q M).prod ((e.coprod (MonoidHom.id M)).prod (MonoidHom.snd Q M)))
    fun D => Prod.ext rfl (Prod.ext ((mul_comm _ _).trans
      (congrArg (fun q => e q * D.weight) D.deg_eq.symm)) rfl)
  rightId_source := hom_ext fun _ => rfl
  rightId_target := hom_ext fun _ => rfl

/-- An isomorphism of equal objects goes to an isomorphism of equal objects. -/
theorem isEqToHom_map {X Y : smc.{0, 0}.Obj} (F : X ⟶ Y) {x y : X.carrier} (h : x = y) :
    IsEqToHom (F.toFunctor.map (eqToIso h).hom) :=
  IsEqToHom.map _ (h := ⟨h, rfl⟩)

/-- The isomorphism of equal cells. -/
abbrev cellIso {x y : (cells d r).C₂.carrier} (h : x.val = y.val) : x ≅ y :=
  eqToIso (DegreeCategory.ext h)

/-- The structure isomorphisms are equalities. -/
abbrev transformations : Transformations smc.{0, 0} where
  toOperations := operations d r e he
  topId _ := cellIso d r rfl
  bottomId _ := cellIso d r rfl
  vassoc _ _ _ _ _ := cellIso d r rfl
  expandR _ _ _ := cellIso d r rfl
  expandL _ _ _ := cellIso d r rfl
  topId_source _ := isEqToHom_map _ _
  topId_target _ := isEqToHom_map _ _
  bottomId_source _ := isEqToHom_map _ _
  bottomId_target _ := isEqToHom_map _ _
  vassoc_source _ _ _ _ _ := isEqToHom_map _ _
  vassoc_target _ _ _ _ _ := isEqToHom_map _ _
  expandR_source _ _ _ := isEqToHom_map _ _
  expandR_target _ _ _ := isEqToHom_map _ _
  expandL_source _ _ _ := isEqToHom_map _ _
  expandL_target _ _ _ := isEqToHom_map _ _
  topId_isTwoIso := isTwoIso
  bottomId_isTwoIso := isTwoIso
  vassoc_isTwoIso := isTwoIso
  expandR_isTwoIso := isTwoIso
  expandL_isTwoIso := isTwoIso
  dewhiskerR _ _ _ _ _ := cellIso d r rfl
  dewhiskerL _ _ _ _ _ := cellIso d r rfl
  switch _ _ _ := cellIso d r rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_map _ _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_map _ _
  switch_source _ _ _ := isEqToHom_map _ _
  switch_target _ _ _ := isEqToHom_map _ _
  dewhiskerR_isTwoIso := isTwoIso
  dewhiskerL_isTwoIso := isTwoIso
  switch_isTwoIso := isTwoIso
  whiskerAssocR _ _ _ _ _ :=
    cellIso d r (Cell.ext (Arrow.ext rfl rfl (mul_assoc _ _ _)) (mul_assoc _ _ _))
  whiskerAssocL _ _ _ _ _ :=
    cellIso d r (Cell.ext (Arrow.ext rfl rfl (mul_assoc _ _ _)) (mul_assoc _ _ _))
  whiskerAssocM _ _ _ _ _ :=
    cellIso d r (Cell.ext (Arrow.ext rfl rfl (mul_assoc _ _ _)) (mul_assoc _ _ _))
  hassoc _ _ _ _ _ := eqToIso (DegreeCategory.ext (Arrow.ext rfl rfl (mul_assoc _ _ _)))
  hassoc_source _ _ _ _ _ := isEqToHom_map _ _
  hassoc_target _ _ _ _ _ := isEqToHom_map _ _
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_isTwoIso := isTwoIso
  whiskerAssocL_isTwoIso := isTwoIso
  whiskerAssocM_isTwoIso := isTwoIso
  hassoc_isTwoIso := isTwoIso
  passL _ := cellIso d r rfl
  passR _ := cellIso d r rfl
  swap _ := cellIso d r rfl
  idExpandL _ _ _ := cellIso d r (Cell.ext (Arrow.ext rfl rfl (mul_assoc _ _ _)) rfl)
  idExpandR _ _ _ := cellIso d r (Cell.ext (Arrow.ext rfl rfl (mul_assoc _ _ _).symm) rfl)
  flip D E h := cellIso d r (Cell.ext (Arrow.ext rfl rfl ((mul_assoc _ _ _).trans (congrArg
    (fun a => D.val.weight * (e (d a.val) * E.val.weight)) h))) rfl)
  passL_source _ := isEqToHom_map _ _
  passL_target _ := isEqToHom_map _ _
  passR_source _ := isEqToHom_map _ _
  passR_target _ := isEqToHom_map _ _
  swap_source _ := isEqToHom_map _ _
  swap_target _ := isEqToHom_map _ _
  idExpandL_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandL_target _ _ _ := isEqToHom_map _ _
  idExpandR_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandR_target _ _ _ := isEqToHom_map _ _
  flip_source D E h := ⟨rfl, DegreeCategory.ext (Arrow.ext rfl rfl (congrArg
    (fun a => D.val.weight * (e (d a.val) * E.val.weight)) h)), Subsingleton.elim _ _⟩
  flip_target _ _ _ := isEqToHom_map _ _
  passL_isTwoIso := isTwoIso
  passR_isTwoIso := isTwoIso
  swap_isTwoIso := isTwoIso
  idExpandL_isTwoIso := isTwoIso
  idExpandR_isTwoIso := isTwoIso
  flip_isTwoIso := isTwoIso

/-- All diagrams of equalities commute. -/
theorem coherent :
    VerticalCoherence (transformations d r e he) ∧ CompositionCoherence (transformations d r e he) ∧
      AssociatorCoherence (transformations d r e he) ∧
      PentagonCoherence (transformations d r e he) ∧ PassCoherence (transformations d r e he) ∧
      SwitchIdentityCoherence (transformations d r e he) ∧
      IdentityExpansionCoherence (transformations d r e he) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- Every family of 2-cells is invertible, as congruences are symmetric. -/
theorem isInvertibleFamily (u : (cells d r).C₁ ⟶ (cells d r).C₂) :
    IsInvertibleFamily (transformations d r e he) u :=
  ⟨ofPair u u ((MonoidHom.id Q).prodMap ((MonoidHom.snd M M).prod (MonoidHom.fst M M))) 1
      (fun D => ⟨(Hom.obj u D).val.bottom, (Hom.obj u D).val.top.weight,
        r.symm (Hom.obj u D).val.rel⟩) fun _ => (mul_one _).symm,
    hom_ext fun _ => rfl, hom_ext fun _ => rfl, fun _ => cellIso d r rfl, fun _ => cellIso d r rfl,
    isTwoIso, isTwoIso, fun _ => isEqToHom_map _ _, fun _ => isEqToHom_map _ _,
    fun _ => isEqToHom_map _ _, fun _ => isEqToHom_map _ _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Weights up to a congruence as a dicategory object in symmetric monoidal categories, with the
weights `e` for identities. -/
def withIdentities : Dicategory smc.{0, 0} where
  toTransformations := transformations d r e he
  leftId_invertible := isInvertibleFamily d r e he _
  rightId_invertible := isInvertibleFamily d r e he _
  vertical := (coherent d r e he).1
  composition := (coherent d r e he).2.1
  associator := (coherent d r e he).2.2.1
  pentagon := (coherent d r e he).2.2.2.1
  pass := (coherent d r e he).2.2.2.2.1
  switchIdentity := (coherent d r e he).2.2.2.2.2.1
  identityExpansion := (coherent d r e he).2.2.2.2.2.2

/-- Weights up to a congruence as a dicategory object in symmetric monoidal categories. -/
abbrev dicategory : Dicategory smc.{0, 0} :=
  withIdentities d r 1 fun _ => r.refl 1

end StatementNotions.Graded
