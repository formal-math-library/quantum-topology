import Canon.Lemmas.MainEquivalence.Commutators.LabelledJoins
import Canon.Lemmas.MainEquivalence.Commutators.MemberJoins
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SheafOperations
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt

/-!
# Commutators of maps of colours with sheaves

A functor `Φ` over the factorisation operad takes the colours of sheaves to other colours, of which
there are more maps.  Such a map `κ` and a sheaf `V` can be joined in two orders.  The joins of
sheaves do not see the order, so the difference of the two maps is defined.

## Main definitions

* `SatakeTheory.MainEquivalence.SheafPair`: two colours of sheaves, with their joins
  `SatakeTheory.MainEquivalence.SheafPair.join`.
* `SatakeTheory.MainEquivalence.KeepsOperations`: the functors `Φ`.
* `SatakeTheory.MainEquivalence.IsCommutator`: the difference comes from a map of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t n : ℕ}

section Labels

variable (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1))

/-- Two colours with common labels. -/
abbrev pairLabels : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := pairColours r s
  cluster (a : Fin 2) := match a with
    | 0 => fun _ _ => trivial
    | 1 => fun _ _ => trivial
  mark (a : Fin 2) := match a with
    | 0 => φ
    | 1 => ψ

/-- The first of two colours with common labels. -/
def pairFst : pairLabels.{u} φ ψ ⟶ (CommonLabels.relabel φ).obj (CommonLabels.whole r) :=
  ⟨positionMap (pairColours r s) (0 : Fin 2), fun (a : Fin 2) _ h _ => match a, h with
    | 0, _ => rfl⟩

/-- The second of two colours with common labels. -/
def pairSnd : pairLabels.{u} φ ψ ⟶ (CommonLabels.relabel ψ).obj (CommonLabels.whole s) :=
  ⟨positionMap (pairColours r s) (1 : Fin 2), fun (a : Fin 2) _ h _ => match a, h with
    | 1, _ => rfl⟩

variable {φ ψ}

/-- Two colours joined, with their labels. -/
def pairedJoin (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2)) :
    pairLabels.{u} φ ψ ⟶ CommonLabels.whole n :=
  ⟨joinPair h o, fun (a : Fin 2) _ _ _ => match a with
    | 0 => rfl
    | 1 => rfl⟩

end Labels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

/-- A tuple of the colours of two sheaves. -/
structure SheafPair (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r)))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) where
  /-- The tuple. -/
  tuple : 𝒴
  /-- Its first colour. -/
  fst : tuple ⟶ (R.colour r).obj A
  /-- Its second colour. -/
  snd : tuple ⟶ (R.colour s).obj V
  isStronglyCocartesian_fst :
    P.IsStronglyCocartesian (positionMap (pairColours r s) (0 : Fin 2)) fst
  isStronglyCocartesian_snd :
    P.IsStronglyCocartesian (positionMap (pairColours r s) (1 : Fin 2)) snd

namespace SheafPair

variable {R} {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} (E : SheafPair R A V)

/-- The colours of the tuple. -/
theorem obj_tuple : P.obj E.tuple = pairColours r s :=
  have := E.isStronglyCocartesian_fst
  IsHomLift.domain_eq P (positionMap (pairColours r s) (0 : Fin 2)) E.fst

variable (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1))

/-- The tuple with common labels. -/
abbrev labelled : BaseChange (CommonLabels.forget (Fin (n + 1))) P :=
  ⟨pairLabels φ ψ, E.tuple, E.obj_tuple⟩

/-- The first colour, at the common labels. -/
def fstHom : E.labelled φ ψ ⟶ (relabelObjects φ).obj ((R.point r).obj A) :=
  ⟨pairFst φ ψ, E.fst, E.isStronglyCocartesian_fst.toIsHomLift⟩

/-- The second colour, at the common labels. -/
def sndHom : E.labelled φ ψ ⟶ (relabelObjects ψ).obj ((R.point s).obj V) :=
  ⟨pairSnd φ ψ, E.snd, E.isStronglyCocartesian_snd.toIsHomLift⟩

/-- The first sheaf at the common labels. -/
abbrev fstOp : SheafOp R (E.labelled φ ψ) ((sheafRelabel φ).obj A) :=
  SheafOp.ofPart R φ (E.fstHom φ ψ)

/-- The second sheaf at the common labels. -/
abbrev sndOp : SheafOp R (E.labelled φ ψ) ((sheafRelabel ψ).obj V) :=
  SheafOp.ofPart R ψ (E.sndHom φ ψ)

/-- The sheaves are read at different positions. -/
theorem disjoint : Disjoint (E.sndOp φ ψ).positions (E.fstOp φ ψ).positions := by
  refine (congrArg₂ Disjoint (SheafOp.positions_ofPart R _) (SheafOp.positions_ofPart R _)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 2) => ?_) _
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl

variable {φ ψ}

/-- The exterior product of the two sheaves. -/
abbrev op (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1)) :
    SheafOp R (E.labelled φ ψ) ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) :=
  (E.sndOp φ ψ).tensor (E.fstOp φ ψ) (E.disjoint φ ψ)

/-- The exterior product uses both positions. -/
theorem positions_op (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2)) :
    (E.op φ ψ).positions = eqToHom (Functor.congr_obj (R.read_comp n) (E.labelled φ ψ)) ≫
      FactorisationOperad.toFinPtd.map (pairedJoin h o).1 := by
  refine (OpTo.positions_tensor _).trans ((congrArg₂ Operators.union (SheafOp.positions_ofPart R _)
    (SheafOp.positions_ofPart R _)).trans ?_)
  refine (comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) (funext fun (i : Fin 2) => ?_))
  match i with
  | 0 => rfl
  | 1 => rfl

variable (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))

/-- There is one map to the colour of the exterior product in each order. -/
theorem existsUnique_join : ∃! f : E.labelled φ ψ ⟶ (R.point n).obj
    ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A), f.base = pairedJoin h o ∧
      SheafOp.ofHom R f = E.op φ ψ :=
  SheafOp.existsUnique_ofHom R _ (E.positions_op h o)

/-- **The two colours joined** in a given order: the colour of the exterior product. -/
def join : E.labelled φ ψ ⟶
    (R.point n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) :=
  (E.existsUnique_join h o).choose

/-- The operation of the join. -/
theorem base_join : (E.join h o).base = pairedJoin h o :=
  (E.existsUnique_join h o).choose_spec.1.1

/-- The reading of the join. -/
theorem ofHom_join : SheafOp.ofHom R (E.join h o) = E.op φ ψ :=
  (E.existsUnique_join h o).choose_spec.1.2

/-- The exterior product is universal. -/
theorem isUniversalArrow_op : IsUniversalArrow (O n) (E.op φ ψ) :=
  OpTo.isUniversalArrow_tensor _ (SheafOp.isUniversalArrow_ofPart R E.isStronglyCocartesian_snd)
    (SheafOp.isUniversalArrow_ofPart R E.isStronglyCocartesian_fst)

/-- The join is universal. -/
theorem isStronglyCocartesian_join :
    P.IsStronglyCocartesian (joinPair h o) (E.join h o).total := by
  have := SheafOp.isStronglyCocartesian_of_ofHom R (f := E.join h o)
    ((E.ofHom_join h o).symm ▸ E.isUniversalArrow_op)
  rwa [E.base_join] at this

end SheafPair

variable {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}

variable (P Q Φ) in
/-- The functor `Φ` keeps the operations of objects over colours. -/
structure KeepsOperations : Prop where
  comp_eq : Φ ⋙ Q = P
  keepsAt ⦃Y Z : FactorisationOperad.{u + 1}⦄ (f : Y ⟶ Z) (x : 𝒴) : KeepsAt P Q Φ f x

/-- Images of lifts are lifts. -/
theorem KeepsOperations.isHomLift (hΦ : KeepsOperations P Q Φ) {Y Z : FactorisationOperad.{u + 1}}
    {f : Y ⟶ Z} {x y : 𝒴} {p : x ⟶ y} (h : P.IsHomLift f p) : Q.IsHomLift f (Φ.map p) := by
  have : (Φ ⋙ Q).IsHomLift f p := hΦ.comp_eq.symm ▸ h
  exact isHomLift_map_of_comp Φ Q f p

variable (hΦ : KeepsOperations P Q Φ)

/-- The images of the colours of sheaves. -/
@[simps]
def colourImage (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤
    Q.Fiber (wholeObj.{u} n) where
  obj A := ⟨Φ.obj ((R.colour n).obj A),
    (Functor.congr_obj hΦ.comp_eq _).trans ((R.point n).obj A).obj_total⟩
  map f := ⟨Φ.map ((R.colour n).map f), hΦ.isHomLift (R.isHomLift_colour f)⟩
  map_id A := Subtype.ext (by simp; rfl)
  map_comp f g := Subtype.ext (by simp; rfl)

variable {R} {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (s + 1) → Fin (n + 1)}

/-- The image of the join of two colours. -/
@[simps]
def SheafPair.image (E : SheafPair R A V) (h : AreJointlySurjective φ ψ)
    (o : Equiv.Perm (Fin 2)) :
    MemberJoin Q (joinPair.{u + 1} h o) (0 : Fin 2) (fun _ _ => Φ.obj ((R.colour s).obj V))
      ((colourImage R hΦ r).obj A)
      ((colourImage R hΦ n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)) where
  tuple := Φ.obj E.tuple
  member := Φ.map E.fst
  isStronglyCocartesian_member := hΦ.keepsAt _ _ _ E.isStronglyCocartesian_fst
  others _ _ := Φ.map E.snd
  isStronglyCocartesian_others (b : Fin 2) h := match b, h with
    | 0, h => absurd rfl h
    | 1, _ => hΦ.keepsAt _ _ _ E.isStronglyCocartesian_snd
  arrow := Φ.map (E.join h o).total
  isStronglyCocartesian_arrow := hΦ.keepsAt _ _ _ (E.isStronglyCocartesian_join h o)

variable (V) in
/-- **Commutators.**  A map `κ` of the images of two colours and a sheaf `V` are joined in both
orders, with given labels.  The map `d` of sheaves gives the difference: `V` first, minus `κ`
first. -/
def IsCommutator [Preadditive (Q.Fiber (wholeObj.{u} n))] (h : AreJointlySurjective φ ψ)
    (κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A')
    (d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A') : Prop :=
  ∃ (E : SheafPair R A V) (E' : SheafPair R A' V)
    (f g : (colourImage R hΦ n).obj _ ⟶ (colourImage R hΦ n).obj _),
    (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) κ f ∧
      (E.image hΦ h (Equiv.refl _)).IsMap (E'.image hΦ h (Equiv.refl _)) κ g ∧
        (colourImage R hΦ n).map d = f - g

end SatakeTheory.MainEquivalence
