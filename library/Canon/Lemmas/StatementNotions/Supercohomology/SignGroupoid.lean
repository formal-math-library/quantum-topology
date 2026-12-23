import Canon.Lemmas.HigherFusion.FusionTwo.SuperspaceLift
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces
import Canon.StatementNotions.SupercohomologySpace

/-!
# The groupoids of supercohomology cocycles

The functions of the vertices with values in `ℤ/2` translate the trivialisations of supercohomology
cocycles.  The cocycles on the simplices are so the objects of a simplicial groupoid, in which a
constant function is an automorphism of every object.  The involution by the constant function `1`
makes its nerve a superspace, which is equivalent to `Σ⁴SH`.

## Main definitions

* `StatementNotions.signGroupoid`: the simplicial groupoid of cocycles.
* `StatementNotions.signValue`: the map from its nerve to `Σ⁴SH`.

## Main results

* `StatementNotions.isEquivariantWeakEquivalence_signValue`: it is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace StatementNotions

open Supersimplex

/-- A supercohomology cocycle on a simplex, as an object of a groupoid. -/
structure SignedCocycle (n : SimplexCategoryᵒᵖ) : Type 1 where
  /-- The cocycle. -/
  base : Supersimplex (Fin (n.unop.len + 1))

variable {n : SimplexCategoryᵒᵖ}

namespace SignedCocycle

/-- The morphisms are the functions of the vertices that translate one cocycle to the other. -/
@[ext]
structure Hom (x y : SignedCocycle n) : Type 1 where
  /-- The function. -/
  sign : Fin (n.unop.len + 1) → ZMod 2
  translate_eq : translate sign x.base = y.base

instance : Category (SignedCocycle n) where
  Hom := Hom
  id x := ⟨0, translate_zero x.base⟩
  comp {x _ _} f g := ⟨g.sign + f.sign, (translate_add g.sign f.sign x.base).trans
    ((congrArg (translate g.sign) f.translate_eq).trans g.translate_eq)⟩
  id_comp f := Hom.ext (add_zero f.sign)
  comp_id f := Hom.ext (zero_add f.sign)
  assoc f g h := Hom.ext (add_assoc h.sign g.sign f.sign).symm

theorem hom_heq {x y x' y' : SignedCocycle n} (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (h : f.sign = g.sign) : f ≍ g := by
  subst hx hy
  exact heq_of_eq (Hom.ext h)

/-- A constant function translates nothing. -/
theorem translate_one (x : Supersimplex (Fin (n.unop.len + 1))) : translate 1 x = x :=
  Supersimplex.ext (funext₂ fun a b => add_zero (x.parity a b)) rfl rfl rfl

theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ SignedCocycle n}
    (h : ∀ j, (F.obj j).base = (G.obj j).base)
    (h' : ∀ {i j : J} (f : i ⟶ j), (F.map f).sign = (G.map f).sign) : F = G :=
  have e (j : J) : F.obj j = G.obj j := congrArg mk (h j)
  Functor.hext e fun i j f => hom_heq (e i) (e j) (h' f)

/-- The string of the translates of a cocycle by a string of functions. -/
def string (x : Supersimplex (Fin (n.unop.len + 1)))
    (s : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2) :
    ComposableArrows (SignedCocycle n) n.unop.len where
  obj i := ⟨translate (s i) x⟩
  map {i j} _ := ⟨s j - s i, (translate_add (s j - s i) (s i) x).symm.trans
    (congrArg (translate · x) (sub_add_cancel (s j) (s i)))⟩
  map_id i := Hom.ext (sub_self (s i))
  map_comp {i j k} _ _ := Hom.ext (sub_add_sub_cancel (s k) (s j) (s i)).symm

/-- The strings of a translate. -/
theorem string_translate (r : Fin (n.unop.len + 1) → ZMod 2)
    (x : Supersimplex (Fin (n.unop.len + 1)))
    (s : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2) :
    string (translate r x) s = string x fun i => s i + r :=
  functor_ext (fun i => (translate_add (s i) r x).symm)
    fun {i j} _ => (add_sub_add_right_eq_sub (s j) (s i) r).symm

/-- The function by which a string translates the vertices: the morphism from the first object to
the object `i`, at the vertex `j`. -/
def signs (x : ComposableArrows (SignedCocycle n) n.unop.len) (i j : Fin (n.unop.len + 1)) :
    ZMod 2 :=
  (x.map (homOfLE (Fin.zero_le i))).sign j

theorem sign_add_signs (x : ComposableArrows (SignedCocycle n) n.unop.len)
    {i j : Fin (n.unop.len + 1)} (f : i ⟶ j) : (x.map f).sign + signs x i = signs x j :=
  congrArg Hom.sign (x.map_comp (homOfLE (Fin.zero_le i)) f).symm

theorem string_signs (x : ComposableArrows (SignedCocycle n) n.unop.len) :
    string x.left.base (signs x) = x :=
  functor_ext (fun i => (x.map (homOfLE (Fin.zero_le i))).translate_eq)
    fun f => sub_eq_of_eq_add (sign_add_signs x f).symm

/-- The value of a string of cocycles: the first one, translated at every vertex by the morphism to
the object of this vertex. -/
def value (x : ComposableArrows (SignedCocycle n) n.unop.len) :
    Supersimplex (Fin (n.unop.len + 1)) :=
  translate (fun i => signs x i i) x.left.base

theorem value_string (x : Supersimplex (Fin (n.unop.len + 1)))
    (s : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2) :
    value (string x s) = translate (fun i => s i i) x :=
  (translate_add (fun i => s i i - s 0 i) (s 0) x).symm.trans
    (congrArg (translate · x) (funext fun i => sub_add_cancel (s i i) (s 0 i)))

open Classical in
/-- A string of cocycles, whose objects in a set of vertices are replaced by the value. -/
noncomputable def contract (x : ComposableArrows (SignedCocycle n) n.unop.len)
    (e : Fin (n.unop.len + 1) → Prop) : ComposableArrows (SignedCocycle n) n.unop.len :=
  string x.left.base fun i j => if e i then signs x j j else signs x i j

open Classical in
theorem contract_string (x : Supersimplex (Fin (n.unop.len + 1)))
    (s : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2) (e : Fin (n.unop.len + 1) → Prop) :
    contract (string x s) e = string x fun i j => if e i then s j j else s i j := by
  refine (string_translate (s 0) x _).trans (congrArg (string x) (funext₂ fun i j => ?_))
  change (if e i then s j j - s 0 j else s i j - s 0 j) + s 0 j = _
  split <;> exact sub_add_cancel _ _

end SignedCocycle

open SignedCocycle

/-- The simplicial groupoid of supercohomology cocycles, with the involution by the constant
function `1`. -/
def signGroupoid : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} where
  obj n :=
    { carrier := SignedCocycle n
      involution :=
        { app x := ⟨1, translate_one x.base⟩
          naturality f := Hom.ext (add_comm 1 f.sign)
          square x := Hom.ext (funext fun _ => rfl) } }
  map θ := ⟨{ obj := fun x => ⟨pullback θ.unop.toOrderHom x.base⟩
              map := fun f => ⟨f.sign ∘ θ.unop.toOrderHom,
                congrArg (pullback θ.unop.toOrderHom) f.translate_eq⟩ }, fun _ => rfl⟩

/-- The superspace of the groupoids of cocycles. -/
noncomputable abbrev signSpace : Superspace.{1} :=
  Superspace.diagonal.obj (signGroupoid ⋙ InvolutiveCat.superspace)

/-- The sign of an element of `ℤ/2` that acts on a cocycle. -/
theorem sign_pow (z : Parity.{1}) (x : SignedCocycle n) :
    ((signGroupoid.obj n).involution.pow z x).sign = fun _ => z.down.toAdd := by
  obtain ⟨z⟩ := z
  have h : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    revert z
    unfold Multiplicative
    decide
  obtain rfl | rfl := h
  · exact congrArg Hom.sign ((signGroupoid.obj n).involution.pow_one x)
  · exact congrArg Hom.sign (if_neg fun h => absurd (congrArg ULift.down h) (by decide))

/-- The map to `Σ⁴SH` that sends a string of cocycles to its value. -/
noncomputable def signValue : signSpace ⟶ Superspace.lift.obj supercohomologySpace where
  hom :=
    { app := fun n => ↾fun x => ⟨value (n := n) x⟩
      naturality := fun n m θ => by
        ext x
        refine congrArg ULift.up ?_
        obtain ⟨x, s, rfl⟩ : ∃ y s, x = string (n := n) y s := ⟨_, _, (string_signs x).symm⟩
        exact (value_string (pullback θ.unop.toOrderHom x) fun i j =>
          s (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)).trans
            (congrArg (pullback θ.unop.toOrderHom) (value_string x s).symm) }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => by
    refine congrArg ULift.up (.trans ?_
      (translate_add (potential (z ⋙ ParityCat.lower)) (fun i => signs x i i) _))
    refine congrArg (translate · _) (funext fun i => ?_)
    exact congrArg (· + signs x i i) (congrFun (sign_pow (z.map (homOfLE (Fin.zero_le i))) _) i)

/-- The constant strings. -/
noncomputable def constantSigns :
    (Superspace.lift.obj supercohomologySpace).X ⟶ signSpace.X where
  app n := ↾fun x => string x.down 0
  naturality n m θ := by
    ext x
    rfl

open Classical in
/-- The homotopy from the constant string of the value to the identity. -/
noncomputable def contractString : signSpace.X ⊗ Δ[1] ⟶ signSpace.X where
  app n := ↾fun x => contract (n := n) x.1 fun i => SSet.stdSimplex.asOrderHom x.2 i = 0
  naturality n m θ := by
    ext ⟨x, e⟩
    obtain ⟨x, s, rfl⟩ : ∃ y s, x = string (n := n) y s := ⟨_, _, (string_signs x).symm⟩
    exact (contract_string (pullback θ.unop.toOrderHom x) (fun i j =>
      s (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)) _).trans (congrArg (signSpace.X.map θ)
        (contract_string x s fun i => SSet.stdSimplex.asOrderHom e i = 0).symm)

theorem constantSigns_comp_signValue : constantSigns ≫ signValue.hom = 𝟙 _ := by
  ext n x
  exact congrArg ULift.up ((value_string x.down 0).trans (translate_zero x.down))

/-- **The superspace of the groupoids of cocycles is equivalent to `Σ⁴SH`.** -/
theorem isEquivariantWeakEquivalence_signValue : IsEquivariantWeakEquivalence signValue := by
  refine isWeakEquivalence_of_homotopyInverse _ constantSigns
    (HomotopyClass.mk_eq_of_homotopy ?_) (congrArg HomotopyClass.mk constantSigns_comp_signValue)
  exact
    { h := contractString
      h₀ := by
        ext n x
        refine Eq.trans ?_ (string_translate (fun i => signs x i i) _ 0).symm
        refine congrArg (string _) (funext₂ fun i j => ?_)
        exact (if_pos rfl).trans (zero_add _).symm
      h₁ := by
        ext n x
        refine Eq.trans ?_ (string_signs x)
        exact congrArg (string _) (funext₂ fun i j => if_neg one_ne_zero)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

theorem isWeakEquivalence_constantSigns : IsWeakEquivalence constantSigns :=
  .of_comp_right isEquivariantWeakEquivalence_signValue
    (constantSigns_comp_signValue ▸ isWeakEquivalence_id _)

end StatementNotions
