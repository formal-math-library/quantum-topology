import Canon.Lemmas.Supergeometry.EmptyManifold
import Canon.Lemmas.Supergeometry.InternalTwist.OddOfTwist

/-!
# Empty bordisms of dimension `0|1`

The empty bordism is the unit of the disjoint union and the identity of the empty manifold.  So the
two products that a functor of internal categories has on a disjoint union of two bordisms, as their
monoidal product and as their composite, agree.

## Main definitions and results

* `Supermanifold.EuclideanBordism.empty I X S`: the empty bordism over `S`.
* `Supermanifold.OddInternalFunctor.toTwist T`: the twist of a functor of internal categories.
* `Supermanifold.OddInternalFunctor.mu_eq_union`: the two products agree.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {S' S : Supermanifold.{u}}

theorem SheafMap.eq_of_isEmpty {M : Supermanifold.{u}} (hM : IsEmpty M.space)
    (F G : SheafMap I X M) : F = G :=
  SheafMap.ext_of_cover (ι := Empty) (A := Empty.elim) (a := nofun) nofun hM.elim nofun

namespace EuclideanBordism

variable (I X S) in
/-- The empty bordism. -/
def empty : EuclideanBordism I X S :=
  union (ι := Empty) Empty.elim

variable (I X S) in
theorem isEmpty_empty : IsEmpty (empty I X S).total.space :=
  inferInstanceAs (IsEmpty (Sigma _))

variable {B₀' : EuclideanBordism I X S'} {B₀ : EuclideanBordism I X S}

/-- Over each map of the parameters there is a morphism of empty bordisms. -/
def emptyHom (f : Supermanifold.Hom S' S) (h' : IsEmpty B₀'.total.space)
    (h : IsEmpty B₀.total.space) : Hom f B₀' B₀ where
  map := default
  proj_comp := Subsingleton.elim _ _
  isometricAt _ _ _ _ x := h'.elim x
  existsUnique _ y := h.elim y
  toTarget_comp := SheafMap.eq_of_isEmpty h' _ _

/-- A bordism as its disjoint union with an empty one. -/
def unionEmpty (B : EuclideanBordism I X S) (h : IsEmpty B₀.total.space) : Union B B₀ B where
  left := .id _
  right := ⟨default, Subsingleton.elim _ _, fun _ _ _ _ x => h.elim x⟩
  isUnion := by
    refine ⟨⟨?_, fun x => ⟨.inl x, rfl⟩⟩, rfl, SheafMap.eq_of_isEmpty h _ _⟩
    rintro (x | x) (y | y) e
    exacts [congrArg Sum.inl e, h.elim y, h.elim x, h.elim x]

end EuclideanBordism

open EuclideanBordism (empty isEmpty_empty unionEmpty)

namespace OddInternalFunctor

variable (T : OddInternalFunctor I X) {B₂ B₁ B₀ B : EuclideanBordism I X S}

/-- The twist of a functor of internal categories in dimension `0|1`. -/
def toTwist : EuclideanTwist I X where
  obj B := (T.onBordisms.obj B).obj
  map h := (T.onBordisms.map h).toCohomomorphism
  isPullback_map h := (T.onBordisms.map h).isPullback
  map_id := T.onBordisms.map_id
  map_comp := T.onBordisms.map_comp
  map_flip := T.onBordisms.map_flip
  union := T.onBordisms.union
  isTensor_union w := (T.onBordisms.isTensor_union w).isTensor
  union_comm := T.onBordisms.union_comm
  union_assoc := T.onBordisms.union_assoc
  map_union := T.onBordisms.map_union
  one := T.onBordisms.one
  isFreeOn_one := T.onBordisms.isFreeOn_one
  map_one := T.onBordisms.map_one
  one_union := T.onBordisms.one_union

/-- The algebra of the empty manifold acts from the left by products with empty bordisms. -/
theorem mu_unionEmpty_symm (hB : IsEmpty B₀.total.space) (U a x) :
    (T.mu (unionEmpty B hB).symm).app U ((T.eps B₀ hB).app U a) x =
      (T.onBordisms.obj B).left.app U a x :=
  (T.onBordisms.map_id (𝟙 B : B ⟶ B) rfl U _).symm.trans
    (T.mu_eps_left (unionEmpty B hB).symm hB (𝟙 B : B ⟶ B) rfl U a x)

/-- The algebra of the empty manifold acts from the right by products with empty bordisms. -/
theorem mu_unionEmpty (hB : IsEmpty B₀.total.space) (U x a) :
    (T.mu (unionEmpty B hB)).app U x ((T.eps B₀ hB).app U a) =
      (T.onBordisms.obj B).right.app U x a :=
  (T.onBordisms.map_id (𝟙 B : B ⟶ B) rfl U _).symm.trans
    (T.mu_eps_right (unionEmpty B hB) hB (𝟙 B : B ⟶ B) rfl U x a)

theorem restrict_one (hB : IsEmpty B₀.total.space) (U : Opens S.space) :
    (T.onBordisms.obj B₀).obj.restrict le_top (T.onBordisms.one B₀ hB) =
      (T.eps B₀ hB).app U ((T.onObjects.obj S).obj.restrict le_top (T.onObjects.obj S).one) := by
  rw [← T.eps_one B₀ hB]
  exact ((T.eps B₀ hB).natural le_top _).symm

/-- **The composite of two bordisms is their monoidal product**, also for the sections. -/
theorem mu_eq_union (w : EuclideanBordism.Union B₂ B₁ B) (U x y) :
    (T.mu w).app U x y = (T.onBordisms.union w).app U x y := by
  have h₀ := isEmpty_empty I X S
  let e := (T.onBordisms.obj (empty I X S)).obj.restrict (le_top : U ≤ ⊤)
    (T.onBordisms.one (empty I X S) h₀)
  have he : (T.onBordisms.obj (empty I X S)).obj.HasDegree e 0 :=
    (T.toTwist.parity_restrict_one (empty I X S) h₀ U).trans (one_smul ℤ _).symm
  have h := T.mu_union (unionEmpty B₂ h₀) (unionEmpty B₁ h₀).symm w (unionEmpty B₂ h₀)
    (unionEmpty B₁ h₀).symm w rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl U x e e y 0 0
      he he
  have h₁ : (T.onBordisms.union (unionEmpty B₂ h₀)).app U x e = x :=
    (T.onBordisms.map_id (𝟙 B₂ : B₂ ⟶ B₂) rfl U _).symm.trans
      (T.toTwist.union_one (unionEmpty B₂ h₀) h₀ (𝟙 B₂ : B₂ ⟶ B₂) rfl U x)
  have h₂ : (T.onBordisms.union (unionEmpty B₁ h₀).symm).app U e y = y :=
    (T.onBordisms.map_id (𝟙 B₁ : B₁ ⟶ B₁) rfl U _).symm.trans
      (T.onBordisms.one_union (unionEmpty B₁ h₀).symm h₀ (𝟙 B₁ : B₁ ⟶ B₁) rfl U y)
  have h₃ : (T.mu (unionEmpty B₂ h₀)).app U x e = x :=
    (congrArg ((T.mu (unionEmpty B₂ h₀)).app U x) (T.restrict_one h₀ U)).trans
      ((T.mu_unionEmpty h₀ U x _).trans ((T.onBordisms.obj B₂).right_one U x))
  have h₄ : (T.mu (unionEmpty B₁ h₀).symm).app U e y = y :=
    (congrArg ((T.mu (unionEmpty B₁ h₀).symm).app U · y) (T.restrict_one h₀ U)).trans
      ((T.mu_unionEmpty_symm h₀ U _ y).trans ((T.onBordisms.obj B₁).one_left U y))
  rwa [h₁, h₂, h₃, h₄, mul_zero, pow_zero, one_smul] at h

end OddInternalFunctor

end Supermanifold

end
