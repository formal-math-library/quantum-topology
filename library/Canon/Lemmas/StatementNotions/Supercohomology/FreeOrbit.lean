import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Maps of superspaces from a free orbit

A free orbit of fermion parity is a superspace with a vertex that every simplex is carried to by
exactly one element.  A map of superspaces from a free orbit is the same, up to homotopy, as a point
of the target: the value on the vertex is a bijection from the homotopy classes of maps to the path
components of the target.  The classifying space of `{1, -1}` is a free orbit.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

/-- Every string of elements of `ℤ/2` is its own inverse. -/
theorem mulApp_self {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u}.X.obj n) :
    mulApp BZTwo.{u}.X z z = oneApp BZTwo.{u}.X n := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : ∀ w : Parity.{u}, w * w = 1 := by
    rintro ⟨w⟩
    have : ∀ w : Multiplicative (ZMod 2), w * w = 1 := by unfold Multiplicative; decide
    exact ULift.ext _ _ (this w)
  exact h (z.map f)

/-- The product of strings of elements of `ℤ/2` is commutative. -/
theorem mulApp_comm {n : SimplexCategoryᵒᵖ} (z w : BZTwo.{u}.X.obj n) :
    mulApp BZTwo.{u}.X z w = mulApp BZTwo.{u}.X w z := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact mul_comm (@id Parity.{u} (z.map f)) (@id Parity.{u} (w.map f))

/-- Simplicial operators preserve products of strings of elements of `ℤ/2`. -/
theorem map_mulApp {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z w : BZTwo.{u}.X.obj m) :
    BZTwo.{u}.X.map θ (mulApp BZTwo.X z w) =
      mulApp BZTwo.X (BZTwo.{u}.X.map θ z) (BZTwo.{u}.X.map θ w) :=
  (congrArg (fun f => f (z, w)) ((MonObj.mul (X := BZTwo.{u}.X)).naturality θ)).symm

/-- A free orbit of fermion parity: a vertex, in every dimension, and the element that takes a
simplex back to it. -/
structure FreeOrbit (X : Superspace.{u}) where
  /-- The vertex. -/
  vertex : X.X _⦋0⦌
  /-- The element that takes a simplex to the vertex. -/
  back : X.X ⟶ BZTwo.{u}.X
  /-- The element of a translate. -/
  back_smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u}.X.obj n) (x : X.X.obj n) :
    back.app n (smulApp BZTwo.X X.X z x) = mulApp BZTwo.X z (back.app n x)
  /-- The element takes the simplex to the vertex. -/
  smul_back {n : SimplexCategoryᵒᵖ} (x : X.X.obj n) :
    smulApp BZTwo.X X.X (back.app n x) x = X.X.map (n.unop.const ⦋0⦌ 0).op vertex

namespace FreeOrbit

variable {X Y : Superspace.{u}} [SSet.KanComplex Y.X] (o : FreeOrbit X)

/-- A simplex of `Y` as a simplex of equivariant maps from a free orbit. -/
noncomputable def orbitMap : Y.X ⟶ Superspace.mapSpace X Y where
  app n := ↾fun y => ⟨{
    app := fun c b => ↾fun p => smulApp BZTwo.X Y.X (o.back.app c p.2) (Y.X.map b y)
    naturality := fun {c d} θ b => by
      ext p
      refine Eq.trans ?_ (map_smulApp BZTwo.X Y.X θ (o.back.app c p.2) (Y.X.map b y)).symm
      exact congrArg₂ (smulApp BZTwo.X Y.X) (NatTrans.naturality_apply o.back θ p.2)
        (Functor.map_comp_apply Y.X b θ y) },
    fun c b z p => (congrArg (fun w => smulApp BZTwo.X Y.X w (Y.X.map b y))
      (o.back_smul z p.2)).trans (mulApp_smulApp BZTwo.X Y.X z _ _)⟩
  naturality n m θ := by
    ext y
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (smulApp BZTwo.X Y.X (o.back.app c p.2)) (Functor.map_comp_apply Y.X θ b y).symm

/-- An equivariant map from a free orbit contracted to its value on the vertex. -/
noncomputable def contraction (a : (Superspace.mapSpace X Y) _⦋0⦌) :
    (Superspace.mapSpace X Y) _⦋1⦌ :=
  ⟨{ app := fun c b => ↾fun p => smulApp BZTwo.X Y.X (o.back.app c p.2)
      (a.1.app c ((SimplexCategory.σ (0 : Fin 1)).op ≫ b)
        (fun i => if b.unop.toOrderHom i = 0 then mulApp BZTwo.X (o.back.app c p.2) (p.1 i) else
          oneApp BZTwo.X c, X.X.map (c.unop.const ⦋0⦌ 0).op o.vertex))
     naturality := fun {c d} θ b => by
      ext p
      refine Eq.trans ?_ (map_smulApp BZTwo.X Y.X θ (o.back.app c p.2) _).symm
      refine congrArg₂ (smulApp BZTwo.X Y.X) (NatTrans.naturality_apply o.back θ p.2) ?_
      refine Eq.trans ?_ (ihom_app_map a.1 ((SimplexCategory.σ (0 : Fin 1)).op ≫ b) θ _)
      refine congrArg (a.1.app d _) (Prod.ext (funext fun i => ?_) ?_)
      · change (if b.unop.toOrderHom (θ.unop.toOrderHom i) = 0 then _ else _) =
          BZTwo.X.map θ (if b.unop.toOrderHom (θ.unop.toOrderHom i) = 0 then _ else _)
        split_ifs
        · refine Eq.trans ?_ (StatementNotions.map_mulApp θ _ _).symm
          exact congrArg (fun w => mulApp BZTwo.X w _) (NatTrans.naturality_apply o.back θ p.2)
        · exact (map_oneApp BZTwo.X θ).symm
      · exact Functor.map_comp_apply X.X (c.unop.const ⦋0⦌ 0).op θ o.vertex },
    fun c b z p => by
      refine Eq.trans ?_ (mulApp_smulApp BZTwo.X Y.X z (o.back.app c p.2) _)
      refine congrArg₂ (smulApp BZTwo.X Y.X) (o.back_smul z p.2) ?_
      refine congrArg (a.1.app c _) (Prod.ext (funext fun i => ?_) rfl)
      change (if b.unop.toOrderHom i = 0 then
          mulApp BZTwo.X (o.back.app c (smulApp BZTwo.X X.X z p.2)) (mulApp BZTwo.X z (p.1 i))
        else _) =
        if b.unop.toOrderHom i = 0 then mulApp BZTwo.X (o.back.app c p.2) (p.1 i) else _
      split_ifs
      · rw [o.back_smul, mulApp_comm z, mulApp_assoc, ← mulApp_assoc BZTwo.X z, mulApp_self,
          oneApp_mulApp]
      · rfl⟩

/-- An equivariant map from a free orbit is homotopic to the orbit map of its value on a vertex. -/
theorem mapπ₀_orbitMap_mk (a : (Superspace.mapSpace X Y) _⦋0⦌) : SSet.mapπ₀ o.orbitMap
    (SSet.π₀.mk (a.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp BZTwo.X _, o.vertex))) =
      SSet.π₀.mk a := by
  refine (SSet.π₀.sound (SSet.Edge.mk (o.contraction a) ?_ ?_)).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    have hb : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ (1 : Fin 2)).op ≫ b = b :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have hi (i : Fin (c.unop.len + 1)) :
        ((SimplexCategory.δ (1 : Fin 2)).op ≫ b).unop.toOrderHom i = 0 := by
      have h : b.unop.toOrderHom i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom h
    let q : (homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X).obj c :=
      (fun i => mulApp BZTwo.X (o.back.app c p.2) (p.1 i),
        smulApp BZTwo.X X.X (o.back.app c p.2) p.2)
    refine (congrArg (smulApp BZTwo.X Y.X _) (congrArg₂ (fun b q => a.1.app c b q) hb
      (Prod.ext (funext fun i => if_pos (hi i)) (o.smul_back p.2).symm : _ = q))).trans ?_
    refine (congrArg (smulApp BZTwo.X Y.X _) (a.2 c b (o.back.app c p.2) p)).trans ?_
    rw [← mulApp_smulApp, mulApp_self, oneApp_smulApp]
    rfl
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine congrArg (smulApp BZTwo.X Y.X (o.back.app c p.2)) ?_
    refine Eq.trans ?_ (ihom_app_map_id a.1 b _)
    have hb : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ (0 : Fin 2)).op ≫ b = b :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have hi (i : Fin (c.unop.len + 1)) :
        ((SimplexCategory.δ (0 : Fin 2)).op ≫ b).unop.toOrderHom i ≠ 0 := by
      have h : b.unop.toOrderHom i = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h' : ((SimplexCategory.δ (0 : Fin 2)).op ≫ b).unop.toOrderHom i = 1 :=
        congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom h
      rw [h']
      decide
    refine congrArg₂ (fun b q => a.1.app c b q) hb (Prod.ext (funext fun i => ?_) ?_)
    · exact (if_neg (t := mulApp BZTwo.X (o.back.app c p.2) (p.1 i)) (hi i)).trans
        (map_oneApp BZTwo.X b).symm
    · exact congrArg (fun θ => X.X.map θ o.vertex)
        (Quiver.Hom.unop_inj (Subsingleton.elim (α := c.unop ⟶ ⦋0⦌) _ _))

/-- Every equivariant map from a free orbit is homotopic to an orbit map. -/
theorem mapπ₀_orbitMap_surjective : Function.Surjective (SSet.mapπ₀ (o.orbitMap (Y := Y))) := by
  intro a
  induction a with | mk a => exact ⟨_, o.mapπ₀_orbitMap_mk a⟩

/-- The element of the vertex is the unit. -/
theorem back_vertex (n : SimplexCategoryᵒᵖ) :
    o.back.app n (X.X.map (n.unop.const ⦋0⦌ 0).op o.vertex) = oneApp BZTwo.X n := by
  have h := congrArg (o.back.app n) (o.smul_back (X.X.map (n.unop.const ⦋0⦌ 0).op o.vertex))
  rw [o.back_smul, mulApp_self] at h
  exact h.symm

/-- The value of an equivariant map on the vertex. -/
noncomputable def evaluation : Superspace.mapSpace X Y ⟶ Y.X :=
  let _ := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
  (equivariantHom BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X) Y.X).ι ≫
    ihomEvalAt _ _ (fun _ => oneApp BZTwo.X _, o.vertex)

/-- The value of an orbit map on the vertex is the given simplex. -/
theorem orbitMap_evaluation : o.orbitMap ≫ o.evaluation = 𝟙 Y.X := by
  ext n y
  exact (congrArg₂ (smulApp BZTwo.X Y.X) (o.back_vertex n)
    (Functor.map_id_apply Y.X n y)).trans (oneApp_smulApp BZTwo.X Y.X y)

/-- Orbit maps of vertices in different components are not homotopic. -/
theorem mapπ₀_orbitMap_injective : Function.Injective (SSet.mapπ₀ (o.orbitMap (Y := Y))) := by
  refine Function.LeftInverse.injective (g := SSet.mapπ₀ o.evaluation) fun c => ?_
  rw [← SSet.mapπ₀_comp_apply, o.orbitMap_evaluation, SSet.mapπ₀_id_apply]

end FreeOrbit

/-- The isomorphism from `{1, -1}` to `ℤ/2`. -/
def unitsHom : ℤˣ →* Parity.{0} where
  toFun u := if u = 1 then 1 else ULift.up (Multiplicative.ofAdd 1)
  map_one' := if_pos rfl
  map_mul' := by decide

section Units

variable (θ : IdInvolution (SingleObj ℤˣ)) (hθ : θ.app (SingleObj.star ℤˣ) = (-1 : ℤˣ))

include hθ in
/-- An element of `ℤ/2` acts on `{1, -1}` as the corresponding element. -/
theorem unitsHom_pow (z : Parity.{0}) (u : ℤˣ) :
    unitsHom (@id ℤˣ (θ.pow z (SingleObj.star ℤˣ)) * u) = z * unitsHom u := by
  unfold IdInvolution.pow
  split
  next h =>
    rw [h, one_mul]
    exact congrArg unitsHom (one_mul u)
  next h =>
    have h1 : z = ULift.up (Multiplicative.ofAdd 1) := by
      obtain ⟨z⟩ := z
      have : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
        unfold Multiplicative; decide
      rcases this z with rfl | rfl
      exacts [(h rfl).elim, rfl]
    rw [h1, hθ]
    revert u
    decide

/-- The classifying space of `{1, -1}`, on which fermion parity acts by `-1`, is a free orbit. -/
noncomputable def freeOrbitUnits : FreeOrbit θ.superspace where
  vertex := ComposableArrows.mk₀ (SingleObj.star ℤˣ)
  back := nerveMap (SingleObj.mapHom ℤˣ Parity.{0} unitsHom)
  back_smul := fun {n} z x => by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact unitsHom_pow θ hθ (z.map f) (x.map f)
  smul_back := fun {n} x => by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h (u : ℤˣ) : @id ℤˣ (θ.pow (unitsHom u) (SingleObj.star ℤˣ)) * u = 1 := by
      have h1 : ∀ a, unitsHom a = 1 → a = 1 := by decide
      have h2 : ∀ a, unitsHom a * unitsHom a = 1 := by decide
      exact h1 _ ((unitsHom_pow θ hθ (unitsHom u) u).trans (h2 u))
    exact h (x.map f)

end Units

end StatementNotions
