/-
Principal bundles with the group acting on the left and on the right.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.Topology.PrincipalBundle

/-!
# Two forms of principal bundles

`PrincipalBundleB` writes the right action of the structure group on the total space as the left
action of the inverses, `PrincipalBundle` as an action of the opposite group. For a topological
group the two are the same bundles, with the same total space and the same projection. The bundle
maps are the continuous maps of total spaces and of bases that commute with the projections and
with the left actions.

## Main definitions

* `SharedLemmasB.PrincipalBundles.toRight`, `SharedLemmasB.PrincipalBundles.toLeft`: the two passages.
* `SharedLemmasB.PrincipalBundles.equiv`: they are inverse to each other.
* `SharedLemmasB.PrincipalBundles.bundleMapEquiv`: the bundle maps.
-/

open MulOpposite

universe u u' v w w'

noncomputable section

namespace SharedLemmasB.PrincipalBundles

/-! ### The two actions -/

section Actions

variable {G : Type v} [Group G] {E : Type u}

/-- The right action of a group that belongs to a left action. -/
@[reducible] def rightAction [MulAction G E] : MulAction Gᵐᵒᵖ E where
  smul g p := g.unop⁻¹ • p
  one_smul p := by
    show (1 : G)⁻¹ • p = p
    rw [inv_one, one_smul]
  mul_smul g h p := by
    show (h.unop * g.unop)⁻¹ • p = g.unop⁻¹ • h.unop⁻¹ • p
    rw [mul_inv_rev, mul_smul]

/-- The left action of a group that belongs to a right action. -/
@[reducible] def leftAction [MulAction Gᵐᵒᵖ E] : MulAction G E where
  smul g p := op g⁻¹ • p
  one_smul p := by
    show op (1 : G)⁻¹ • p = p
    rw [inv_one, op_one, one_smul]
  mul_smul g h p := by
    show op (g * h)⁻¹ • p = op g⁻¹ • op h⁻¹ • p
    rw [mul_inv_rev, op_mul, mul_smul]

/-- Going to the right action and back gives the same left action. -/
theorem leftAction_rightAction (a : MulAction G E) :
    @leftAction G _ E (@rightAction G _ E a) = a :=
  MulAction.ext <| funext fun g => funext fun p => by
    show (g⁻¹)⁻¹ • p = g • p
    rw [inv_inv]

/-- Going to the left action and back gives the same right action. -/
theorem rightAction_leftAction (a : MulAction Gᵐᵒᵖ E) :
    @rightAction G _ E (@leftAction G _ E a) = a :=
  MulAction.ext <| funext fun g => funext fun p => by
    show op (g.unop⁻¹)⁻¹ • p = g • p
    rw [inv_inv, op_unop]

end Actions

/-! ### The two forms of bundles -/

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type w}
  [TopologicalSpace X]

/-- A principal bundle with the group acting on the right. -/
def toRight (P : PrincipalBundleB.{v, w, u} G X) : PrincipalBundle.{u} G X :=
  letI : MulAction Gᵐᵒᵖ P.TotalSpace := rightAction
  { E := P.TotalSpace
    continuousSMul := ⟨(continuous_smul (M := G) (X := P.TotalSpace)).comp
      ((continuous_inv.comp continuous_unop).prodMap continuous_id)⟩
    proj := P.proj
    proj_smul := fun g p => by
      obtain ⟨e, hx, he⟩ := P.isPrincipalBundle (P.proj p)
      have hp := e.mem_source.2 hx
      obtain ⟨h₁, h₂⟩ := he p hp g.unop⁻¹
      have h₃ := congrArg Prod.fst h₂
      rwa [e.coe_fst h₁, e.coe_fst hp] at h₃
    exists_trivialization := fun x => by
      obtain ⟨e, hx, he⟩ := P.isPrincipalBundle x
      refine ⟨e, hx, fun p hp g => ?_⟩
      have h := congrArg Prod.snd (he p hp g⁻¹).2
      rwa [inv_inv] at h }

omit [IsTopologicalGroup G] in
/-- A principal bundle with the group acting on the left, by the inverses. -/
def toLeft (P : PrincipalBundle.{u} G X) : PrincipalBundleB.{v, w, u} G X :=
  letI : MulAction G P.E := leftAction
  { TotalSpace := P.E
    proj := P.proj
    isPrincipalBundle := fun x => by
      obtain ⟨e, hx, he⟩ := P.exists_trivialization x
      refine ⟨e, hx, fun p hp g => ?_⟩
      have h : P.proj (op g⁻¹ • p) = P.proj p := P.proj_smul _ p
      have h' : op g⁻¹ • p ∈ e.source := by
        rw [e.mem_source, h]
        exact e.mem_source.1 hp
      exact ⟨h', Prod.ext (by rw [e.coe_fst hp, ← h]; exact e.coe_fst h') (he p hp g⁻¹)⟩ }

omit [IsTopologicalGroup G] in
/-- Bundles with equal left actions are equal. -/
theorem mk_eq_of_action_eq {E : Type u} [TopologicalSpace E] {a a' : MulAction G E} (h : a = a')
    {p : E → X} (hp : @IsPrincipalBundle G _ _ E X _ _ a p)
    (hp' : @IsPrincipalBundle G _ _ E X _ _ a' p) :
    @PrincipalBundleB.mk G _ _ X _ E _ a p hp = @PrincipalBundleB.mk G _ _ X _ E _ a' p hp' := by
  subst h
  rfl

omit [IsTopologicalGroup G] in
/-- Bundles with equal right actions are equal. -/
theorem mk_eq_of_rightAction_eq {E : Type u} [TopologicalSpace E] {a a' : MulAction Gᵐᵒᵖ E}
    (h : a = a') {c c'} {p : E → X} {h₁ h₁' h₂ h₂'} :
    @PrincipalBundle.mk G _ _ X _ E _ a c p h₁ h₂ =
      @PrincipalBundle.mk G _ _ X _ E _ a' c' p h₁' h₂' := by
  subst h
  rfl

/-- The two forms are the same bundles. -/
def equiv : PrincipalBundleB.{v, w, u} G X ≃ PrincipalBundle.{u} G X where
  toFun := toRight
  invFun := toLeft
  left_inv P := mk_eq_of_action_eq (leftAction_rightAction P.mulAction) _ P.isPrincipalBundle
  right_inv P := mk_eq_of_rightAction_eq (rightAction_leftAction P.mulAction)

/-! ### The bundle maps -/

variable {Y : Type w'} [TopologicalSpace Y]

/-- A bundle map is a continuous map of total spaces that commutes with the left actions and covers
a continuous map of bases. -/
def bundleMapEquiv (P : PrincipalBundleB.{v, w, u} G X) (Q : PrincipalBundleB.{v, w', u'} G Y) :
    (toRight P).BundleMap (toRight Q) ≃
      {f : C(P.TotalSpace, Q.TotalSpace) × C(X, Y) //
        (∀ p, Q.proj (f.1 p) = f.2 (P.proj p)) ∧ ∀ (g : G) p, f.1 (g • p) = g • f.1 p} where
  toFun F := ⟨(F.toFun, F.baseMap), F.proj_comp, fun g p => by
    let f : P.TotalSpace → Q.TotalSpace := F.toFun
    have h : f ((g⁻¹)⁻¹ • p) = (g⁻¹)⁻¹ • f p := F.map_smul (op g⁻¹) p
    rwa [inv_inv] at h⟩
  invFun f := ⟨f.1.1, f.1.2, f.2.1, fun g p => f.2.2 g.unop⁻¹ p⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SharedLemmasB.PrincipalBundles
