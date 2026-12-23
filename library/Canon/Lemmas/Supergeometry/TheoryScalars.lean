import Canon.Lemmas.Supergeometry.OddCopies
import Canon.Supergeometry.EuclideanFieldTheory

/-!
# The scalars of a field theory of dimension `0|1`

The sections of the twist on a bordism act on the unit of a field theory, and so on everything, by
functions on the parameters.  In a frame of the bordism this function is the coefficient of the
section times the product of the values on the components.

## Main definitions

* `Supermanifold.EuclideanFieldTheory.scalar`: the function by which a section acts.

## Main results

* `Supermanifold.EuclideanFieldTheory.act_smul_unitOn`: the action is multiplication by it.
* `Supermanifold.EuclideanFieldTheory.pullTo_scalar`: its value in a frame.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ X] {S' S T : Supermanifold.{u}} {n : ℤ} {U V : Opens S.space}

namespace EuclideanFieldTheory

open EuclideanBordism

variable (Φ : EuclideanFieldTheory n I X)

/-- The unit over an open set. -/
def unitOn (U : Opens S.space) : (Φ.space S).sections U :=
  (Φ.space S).restrict le_top (Φ.unit S)

theorem unitOn_top : Φ.unitOn (⊤ : Opens S.space) = Φ.unit S :=
  (Φ.space S).restrict_refl ⊤ _

theorem restrict_unitOn (h : U ≤ V) : (Φ.space S).restrict h (Φ.unitOn V) = Φ.unitOn U :=
  (Φ.space S).restrict_restrict _ _ _

theorem map_unitOn (f : Supermanifold.Hom S' S) (U : Opens S.space) :
    (Φ.map f).app U (Φ.unitOn U) = Φ.unitOn (Opens.comap f.toContinuousMap U) :=
  ((Φ.map f).natural _ _).trans (congrArg _ (Φ.map_unit f))

theorem parity_unitOn (U : Opens S.space) : (Φ.space S).parity U (Φ.unitOn U) = Φ.unitOn U :=
  (Φ.map_flip U _).symm.trans (Φ.map_unitOn (parityHom S) U)

theorem parity_unit (S : Supermanifold.{u}) : (Φ.space S).parity ⊤ (Φ.unit S) = Φ.unit S :=
  (Φ.map_flip ⊤ _).symm.trans (Φ.map_unit _)

theorem smul_unitOn_injective (U : Opens S.space) :
    Function.Injective fun a : S.functions U => a • Φ.unitOn U :=
  ((Φ.isFreeOn_unit S).bijective U).1

variable {B : EuclideanBordism I X S} {B' : EuclideanBordism I X S'}

/-- The function by which a section of the twist on a bordism acts. -/
def scalar (B : EuclideanBordism I X S) (U : Opens S.space)
    (x : ((twist.power n).obj B).sections U) : S.functions U :=
  (Φ.isFreeOn_unit S).coordinate.app U ((Φ.act B).app U x (Φ.unitOn U))

theorem scalar_smul_unitOn (x : ((twist.power n).obj B).sections U) :
    Φ.scalar B U x • Φ.unitOn U = (Φ.act B).app U x (Φ.unitOn U) :=
  (Φ.isFreeOn_unit S).coordinate_smul _

/-- The action of a section of the twist is multiplication by a function. -/
theorem act_smul_unitOn (x : ((twist.power n).obj B).sections U) (a : S.functions U) :
    (Φ.act B).app U x (a • Φ.unitOn U) = (Φ.scalar B U x * a) • Φ.unitOn U := by
  have h : (Φ.act B).app U (((twist.power n).obj B).parity U x) (Φ.unitOn U) =
      (S.functions U).parity (Φ.scalar B U x) • Φ.unitOn U := by
    refine (congrArg _ (Φ.parity_unitOn U).symm).trans (((Φ.act B).app_parity U x _).symm.trans ?_)
    rw [← scalar_smul_unitOn, (Φ.space S).parity_smul, parity_unitOn]
  rw [(Φ.act B).app_smul_right, h, ← scalar_smul_unitOn, smul_smul, smul_smul, ← add_smul,
    mul_eq_evenPart_mul_add (Φ.scalar B U x) a]

theorem scalar_smul (a : S.functions U) (x : ((twist.power n).obj B).sections U) :
    Φ.scalar B U (a • x) = a * Φ.scalar B U x :=
  Φ.smul_unitOn_injective U (by
    change _ • _ = _ • _
    rw [scalar_smul_unitOn, (Φ.act B).app_smul_left, ← scalar_smul_unitOn, smul_smul])

theorem scalar_restrict (h : U ≤ V) (x : ((twist.power n).obj B).sections V) :
    Φ.scalar B U (((twist.power n).obj B).restrict h x) = S.restrict h (Φ.scalar B V x) :=
  Φ.smul_unitOn_injective U (by
    change _ • _ = _ • _
    rw [scalar_smul_unitOn, ← Φ.restrict_unitOn h, (Φ.act B).natural, ← scalar_smul_unitOn,
      (Φ.space S).restrict_smul])

theorem scalar_map {f : Supermanifold.Hom S' S} (h : EuclideanBordism.Hom f B' B)
    (x : ((twist.power n).obj B).sections U) :
    Φ.scalar B' _ (((twist.power n).map h).app U x) = f.pullback U (Φ.scalar B U x) :=
  Φ.smul_unitOn_injective _ (by
    change _ • _ = _ • _
    rw [scalar_smul_unitOn, ← map_unitOn, ← Φ.map_act h, ← scalar_smul_unitOn, (Φ.map f).app_smul,
      map_unitOn])

theorem scalar_union {B₁ B₂ B : EuclideanBordism I X S} (w : Union B₁ B₂ B)
    (x : ((twist.power n).obj B₁).sections U) (y : ((twist.power n).obj B₂).sections U) :
    Φ.scalar B U (((twist.power n).union w).app U x y) = Φ.scalar B₁ U x * Φ.scalar B₂ U y :=
  Φ.smul_unitOn_injective U (by
    change _ • _ = _ • _
    rw [scalar_smul_unitOn, Φ.union_act, ← scalar_smul_unitOn, act_smul_unitOn])

theorem scalar_one (hB : IsEmpty B.total.space) (U : Opens S.space) :
    Φ.scalar B U (((twist.power n).obj B).restrict le_top ((twist.power n).one B hB)) = 1 :=
  Φ.smul_unitOn_injective U (by
    change _ • _ = _ • _
    rw [scalar_smul_unitOn, Φ.one_act, one_smul])

theorem scalar_single (P : OddPath I X S) : Φ.scalar (single P) ⊤
    (OddFamily.frameSection (single P).isProperMap n (singleFrame P) rfl) = Φ.onPath P :=
  congrArg (fun u => (Φ.isFreeOn_unit S).coordinate.app ⊤ ((Φ.act (single P)).app ⊤ _ u))
    Φ.unitOn_top

/-- The section with coefficient one in the standard frame of a union of components acts by the
product of the values on the components. -/
theorem scalar_copies {k : ℕ} (P : Fin k → OddPath I X S)
    (x : ((twist.power n).obj (copies P)).sections ⊤)
    (hx : (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤ x).coeff (copiesFrame P) = 1) :
    Φ.scalar (copies P) ⊤ x = (List.ofFn fun i => Φ.onPath (P i)).prod := by
  have he {k : ℕ} {P : Fin k → OddPath I X S} {x y : ((twist.power n).obj (copies P)).sections ⊤}
      (hx : (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤ x).coeff (copiesFrame P) = 1)
      (hy : (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤ y).coeff (copiesFrame P) = 1) :
      x = y := (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤).injective
    ((OddFamily.TwistSection.bijective_coeff n (copiesFrame P) rfl).1 (hx.trans hy.symm))
  induction k with
  | zero =>
    have h : IsEmpty (copies P).total.space := ⟨fun ⟨i, _⟩ => i.elim0⟩
    refine (congrArg (Φ.scalar (copies P) ⊤) ((he hx (OddFamily.coeff_twistOne _ n h _)).trans
      (((twist.power n).obj (copies P)).restrict_refl ⊤ _).symm)).trans ?_
    exact (Φ.scalar_one h ⊤).trans List.prod_nil.symm
  | succ k ih =>
    let i₁ : OddFamily.Isometry (.id S) (copies fun i => P i.castSucc).toOddFamily
        (copies P).toOddFamily :=
      OddFamily.disjointUnionDesc (Y := fun _ => .line S) fun i => copiesIncl P i.castSucc
    let w : Union (copies fun i => P i.castSucc) (single (P (Fin.last k))) (copies P) :=
      ⟨i₁, copiesIncl P (Fin.last k), bijective_castSucc_last S.space,
        SheafMap.disjointUnion_ext (M := fun _ => oddLine S) (hp := fun _ => rfl)
          (hq := fun _ => rfl) fun i => rfl, rfl⟩
    let y : ((twist.power n).obj (copies fun i => P i.castSucc)).sections ⊤ :=
      OddFamily.frameSection (copies fun i => P i.castSucc).isProperMap n (copiesFrame _) rfl
    let z : ((twist.power n).obj (single (P (Fin.last k)))).sections ⊤ :=
      OddFamily.frameSection (single (P (Fin.last k))).isProperMap n (singleFrame _) rfl
    have e : x = ((twist.power n).union w).app ⊤ y z := by
      refine he hx ((OddFamily.isProduct_twistMul (copies P).isProperMap
        (copies fun i => P i.castSucc).isProperMap (single (P (Fin.last k))).isProperMap n
          w.isUnion.1 y z (copiesFrame _) (singleFrame _) (copiesFrame P) le_rfl le_rfl le_rfl
            ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun j => ?_⟩).trans ?_)
      · obtain rfl := Subsingleton.elim 0 j
        rfl
      · refine (congrArg₂ (fun a b => a * (S.functions ⊤).parity^[n.natAbs * k] b)
          (OddFamily.coeff_frameSection _ _ _ _) (OddFamily.coeff_frameSection _ _ _ _)).trans ?_
        exact (one_mul _).trans (Function.iterate_fixed (map_one _) _)
    rw [e, scalar_union, ih _ y (OddFamily.coeff_frameSection _ _ _ _), List.ofFn_succ',
      List.prod_concat]
    exact congrArg (_ * ·) (Φ.scalar_single _)

/-- In a frame of a bordism a section of the twist acts by its coefficient times the product of the
values on the components. -/
theorem pullTo_scalar {k : ℕ} {P : Fin k → OddPath I X T} (φ : B.Frame T k)
    (h : ∀ i, B.toTarget.comp (φ.map i).map = .ofOddPath (P i)) (hφ : φ.IsOver U)
    (x : ((twist.power n).obj B).sections U) : φ.base.pullTo hφ (Φ.scalar B U x) =
      (OddFamily.twistEquiv n _ B.isProperMap U x).coeff φ hφ *
        (List.ofFn fun i => Φ.onPath (P i)).prod := by
  let m : EuclideanBordism.Hom φ.base (copies P) B := ofFrame φ h
  let e : ((twist.power n).obj (copies P)).sections ⊤ :=
    OddFamily.frameSection (copies P).isProperMap n (copiesFrame P) rfl
  have he := OddFamily.coeff_frameSection (copies P).isProperMap n (copiesFrame P) rfl
  let c : T.functions ⊤ := (OddFamily.twistEquiv n _ B.isProperMap U x).coeff φ hφ
  have key : ((twist.power n).obj (copies P)).restrict hφ (((twist.power n).map m).app U x) =
      c • e := by
    refine (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤).injective
      ((OddFamily.TwistSection.bijective_coeff n (copiesFrame P) rfl).1 ?_)
    refine (congrArg (fun s => OddFamily.TwistSection.coeff s (copiesFrame P))
      (OddFamily.twistEquiv_restrict (copies P).isProperMap n hφ _)).trans ?_
    refine (OddFamily.twistEquiv_twistMap (copies P).isProperMap B.isProperMap n m.toIsometry
      m.existsUnique U x (copiesFrame P) φ (isImage_ofFrame φ h) hφ hφ).trans ?_
    refine Eq.trans ?_ (congrArg (fun s => OddFamily.TwistSection.coeff s (copiesFrame P))
      (map_smul (OddFamily.twistEquiv n _ (copies P).isProperMap ⊤) c e)).symm
    exact ((congrArg₂ (· * ·) (Supermanifold.Hom.onGlobal_id_apply c) he).trans (mul_one c)).symm
  refine (congrArg (T.restrict hφ) (Φ.scalar_map m x).symm).trans
    ((Φ.scalar_restrict hφ _).symm.trans ((congrArg _ key).trans ((Φ.scalar_smul c e).trans ?_)))
  exact congrArg (c * ·) (Φ.scalar_copies P e he)

end EuclideanFieldTheory

end Supermanifold

end
