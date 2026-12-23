/-
The point as a supermanifold, and the forms on it.
-/
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Lemmas.Supergeometry.TangentPath
import Canon.Manifold.DeRham

/-!
# The point

The supermanifold `ℝ^{0|0}` is terminal, its functions are the real numbers, and the forms on the
manifold `ℝ^0` are the constants.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supermanifold

/-- The point `ℝ^0`. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin 0)

instance : Subsingleton Pt := ⟨fun _ _ => WithLp.ofLp_injective 2 (funext isEmptyElim)⟩

/-- A smooth function on an open subset of the point is a constant. -/
theorem eq_algebraMap_of_point {V : Opens Pt} (f : C^∞⟮𝓘(ℝ, Pt), V; 𝓘(ℝ), ℝ⟯) :
    f = algebraMap ℝ _ (valueAt f 0) := by
  refine ContMDiffMap.ext fun y => ?_
  have hy : (⟨0, Subsingleton.elim y.1 0 ▸ y.2⟩ : V) = y := Subtype.ext (Subsingleton.elim _ _)
  rw [show valueAt f 0 = f y from (dif_pos _).trans (congrArg f hy)]
  rfl

/-- Two maps into the point are equal. -/
theorem oddPath_point_eq {S : Supermanifold.{0}} (P Q : OddPath 𝓘(ℝ, Pt) Pt S) : P = Q := by
  obtain ⟨c, p, hp, hr⟩ := P
  obtain ⟨c', p', hp', hr'⟩ := Q
  obtain rfl : c = c' := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  congr 1
  funext V
  refine AlgHom.ext fun f => ?_
  rw [eq_algebraMap_of_point f, AlgHom.commutes, AlgHom.commutes]

/-- The point as a supermanifold. -/
def pointSupermanifold : Supermanifold.{0} := superDomain 0 0 ⊤

instance : Subsingleton pointSupermanifold.space :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := Pt) _ _)⟩

/-- The one point. -/
def basePoint : pointSupermanifold.space := ⟨0, trivial⟩

open Classical in
/-- The value of a function on the point, and zero on the empty set. -/
def pointValue {U : Opens pointSupermanifold.space} (a : pointSupermanifold.functions U) : ℝ :=
  if h : basePoint ∈ U then ExteriorAlgebra.algebraMapInv (a.1 ⟨0, ⟨basePoint, h, rfl⟩⟩) else 0

/-- A function on an open set of the point is a constant. -/
theorem eq_algebraMap_pointValue {U : Opens pointSupermanifold.space}
    (a : pointSupermanifold.functions U) : a = algebraMap ℝ _ (pointValue a) := by
  refine Subtype.ext (funext fun w => ?_)
  obtain ⟨u, hu, hw⟩ := w.2
  have hb : basePoint ∈ U := Subsingleton.elim u basePoint ▸ hu
  have hy : (⟨0, ⟨basePoint, hb, rfl⟩⟩ : openImage U) = w := Subtype.ext (Subsingleton.elim _ _)
  have hs : ∀ z : ExteriorAlgebra ℝ (Fin 0 → ℝ),
      z = algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv z) := fun z => by
    induction z using ExteriorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; rfl
    | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]
    | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
    | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  simp only [pointValue, dif_pos hb]
  rw [hy]
  exact hs _

theorem eq_bot_of_not_mem {U : Opens pointSupermanifold.space} (h : basePoint ∉ U) : U = ⊥ :=
  eq_bot_iff.mpr fun u hu => (h (Subsingleton.elim u basePoint ▸ hu)).elim

/-- The value at the point, as a map of functions into those on any supermanifold. -/
def toPointAlgHom (S : Supermanifold.{0}) (U : Opens pointSupermanifold.space) :
    pointSupermanifold.functions U →ₐ[ℝ]
      S.functions (Opens.comap (ContinuousMap.const S.space basePoint) U) where
  toFun a := algebraMap ℝ _ (pointValue a)
  map_one' := by
    by_cases h : basePoint ∈ U
    · simp only [pointValue, dif_pos h]
      change algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv 1) = 1
      simp
    · exact eq_of_eq_bot S (by rw [eq_bot_of_not_mem h, map_bot]) _ _
  map_mul' a b := by
    by_cases h : basePoint ∈ U
    · simp only [pointValue, dif_pos h]
      rw [← map_mul, ← map_mul]
      rfl
    · exact eq_of_eq_bot S (by rw [eq_bot_of_not_mem h, map_bot]) _ _
  map_zero' := by
    by_cases h : basePoint ∈ U
    · simp only [pointValue, dif_pos h]
      change algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv 0) = 0
      simp
    · exact eq_of_eq_bot S (by rw [eq_bot_of_not_mem h, map_bot]) _ _
  map_add' a b := by
    by_cases h : basePoint ∈ U
    · simp only [pointValue, dif_pos h]
      rw [← map_add, ← map_add]
      rfl
    · exact eq_of_eq_bot S (by rw [eq_bot_of_not_mem h, map_bot]) _ _
  commutes' r := by
    by_cases h : basePoint ∈ U
    · simp only [pointValue, dif_pos h]
      change algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv (algebraMap ℝ _ r)) = algebraMap ℝ _ r
      rw [AlgHom.commutes]
      rfl
    · exact eq_of_eq_bot S (by rw [eq_bot_of_not_mem h, map_bot]) _ _

/-- The morphism of a supermanifold to the point. -/
def toPoint (S : Supermanifold.{0}) : Hom S pointSupermanifold where
  toContinuousMap := ContinuousMap.const S.space basePoint
  pullback U :=
    { toAlgHom := toPointAlgHom S U
      map_parity := fun a => by
        rw [eq_algebraMap_pointValue a, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes] }
  pullback_restrict {U V} h a := by
    rw [eq_algebraMap_pointValue a, AlgHom.commutes]
    exact (AlgHom.commutes (toPointAlgHom S U) _).trans
      ((congrArg (S.restrict _).toAlgHom (AlgHom.commutes (toPointAlgHom S V) _)).trans
        (AlgHom.commutes _ _)).symm

/-- A morphism to the point is unique. -/
theorem eq_toPoint {S : Supermanifold.{0}} (f : Hom S pointSupermanifold) : f = toPoint S := by
  obtain ⟨c, p, hr⟩ := f
  obtain rfl : c = ContinuousMap.const S.space basePoint :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  unfold toPoint
  congr 1
  funext U
  refine SuperCommAlgebra.Hom.ext (funext fun a => ?_)
  change (p U).toAlgHom a = toPointAlgHom S U a
  rw [eq_algebraMap_pointValue a, AlgHom.commutes, AlgHom.commutes]

/-- A positive degree form on the point is zero. -/
theorem point_form_succ_eq_zero {q : ℕ}
    (η : (x : Pt) → TangentSpace 𝓘(ℝ, Pt) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : η = 0 := by
  funext x
  ext v
  exact (η x).map_coord_zero 0 (Subsingleton.elim (α := Pt) _ _)

/-- A constant as a form on the point. -/
def pointForm (r : ℝ) : ∀ q : ℕ, (x : Pt) → TangentSpace 𝓘(ℝ, Pt) x [⋀^Fin q]→L[ℝ] ℝ
  | 0 => fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, Pt) x) (Fin 0) r
  | _ + 1 => 0

/-- Every form on the point is a constant. -/
theorem eq_pointForm (η : ∀ q : ℕ, (x : Pt) → TangentSpace 𝓘(ℝ, Pt) x [⋀^Fin q]→L[ℝ] ℝ) :
    η = pointForm (η 0 0 ![]) := by
  funext q
  cases q with
  | zero =>
    funext x
    ext v
    rw [Subsingleton.elim v ![], Subsingleton.elim x 0]
    rfl
  | succ q => exact point_form_succ_eq_zero _

/-- The functions on the point are the real numbers. -/
def pointFunctionsEquiv : pointSupermanifold.functions ⊤ ≃ₐ[ℝ] ℝ where
  toFun a := ExteriorAlgebra.algebraMapInv (a.1 ⟨0, ⟨basePoint, trivial, rfl⟩⟩)
  invFun r := algebraMap ℝ _ r
  left_inv a := by
    conv_rhs => rw [eq_algebraMap_pointValue a]
    have hb : basePoint ∈ (⊤ : Opens pointSupermanifold.space) := trivial
    simp only [pointValue]
    rw [dif_pos hb]
  right_inv r := AlgHom.commutes _ r
  map_mul' _ _ := map_mul ExteriorAlgebra.algebraMapInv _ _
  map_add' _ _ := map_add ExteriorAlgebra.algebraMapInv _ _
  commutes' r := AlgHom.commutes _ r

/-- The parity involution as an automorphism of the odd point. -/
def oddPointFlip : Hom oddPoint oddPoint where
  toContinuousMap := ContinuousMap.id oddPoint.space
  pullback V :=
    { toAlgHom := (oddPoint.functions V).parity.toAlgHom
      map_parity := fun _ => rfl }
  pullback_restrict h a := ((oddPoint.restrict h).map_parity a).symm

theorem oddPointFlip_ne_id : oddPointFlip ≠ Hom.id oddPoint := by
  intro h
  have e : (oddPoint.functions ⊤).parity (oddCoord ⊤) = oddCoord ⊤ :=
    congrArg (fun f : Hom oddPoint oddPoint => f.onGlobal (oddCoord ⊤)) h
  rw [parity_oddCoord] at e
  have h2 : (2 : ℝ) • oddCoord ⊤ = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e.symm
  have h1 := congrFun (congrArg Subtype.val ((smul_eq_zero.mp h2).resolve_left two_ne_zero))
    ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  exact one_ne_zero (congrFun ((ExteriorAlgebra.ι_eq_zero_iff _).mp h1) 0)

end Supermanifold
