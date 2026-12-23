import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Blocks
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.ConnectionAction
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The derivative of a value of a multilinear map

Let `f : Y ⟶ X` be a map of schemes over a field with `X` smooth, and let
`u` send tuples of sections of complexes of D-modules on `X` to sections of a complex of modules
on `Y`. For a tuple `x` and a vector field `v` on `Y` the sums `∑ v (f^♯ c) • u (x with m in place
of x a)`, over expressions `∑ dc ⊗ m` of the covariant derivatives of the entries of `x`, do not
depend on the expressions: in coordinates each of them is `∑ v (f^♯ xᵢ) • u (x with ∂ᵢ x a)`.
They are the derivative of `u x` along `v` that the Leibniz rule prescribes.

## Main definitions

* `DerivedGeometry.multilinearDeriv`: the derivative.

## Main results

* `DerivedGeometry.multilinearDeriv_eq_leibnizSum`: it is given by every expression of the
  covariant derivatives.
* `DerivedGeometry.multilinearDeriv_map_smul`: the Leibniz rule in each variable.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra
attribute [local instance] nonAssocSemiringSectionwiseEnd nonAssocRingSectionwiseEnd

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- A map over the base fixes the constants. -/
theorem appLE_algebraMap (f : Y ⟶ X) {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) (q : k) :
    f.left.appLE U W h (algebraMap k Γ(X.left, U) q) = algebraMap k Γ(Y.left, W) q := by
  change ((((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U _) ≫
    f.left.appLE U W h)).hom q =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ W _).hom q
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  simp [Over.w f]

section Representations

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

variable {M} in
/-- An expression of a covariant derivative restricts to one. -/
theorem RepresentsDerivative.restrict {U U₂ : X.left.Opens} {m : DSections M U} {r : ℕ}
    {a : Fin r → Γ(X.left, U)} {n : Fin r → DSections M U}
    (hm : RepresentsDerivative M U m a n) (h : U₂ ≤ U) :
    RepresentsDerivative M U₂ (restrictDSection M h m) (fun i => restrictSections X h (a i))
      fun i => restrictDSection M h (n i) := fun U' h' v hv => by
  simp only [restrictDSection_restrictDSection, restrictSections_restrictSections]
  exact hm U' (h'.trans h) v hv

/-- A vector field moves past a function by differentiating it. -/
theorem IsVectorField.operatorSMul_functionSMul {U : X.left.Opens}
    {P : differentialOperatorsOn X U} (hP : IsVectorField P) (q : Γ(X.left, U))
    (s : DSections M U) :
    operatorSMul M P (functionSMul M q s) =
      functionSMul M (P.1 ⟨U, le_rfl⟩ q) s + functionSMul M q (operatorSMul M P s) := by
  have e : P * mulOn X U q = mulOn X U (P.1 ⟨U, le_rfl⟩ q) + mulOn X U q * P :=
    Subtype.ext (funext fun V => LinearMap.ext fun r => by
      change P.1 V (restrictSections X V.2 q * r) =
        restrictSections X V.2 (P.1 ⟨U, le_rfl⟩ q) * r + restrictSections X V.2 q * P.1 V r
      rw [P.2.1 ⟨U, le_rfl⟩ V V.2, hP]
      ring)
  exact (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) P (mulOn X U q) s).symm.trans
    ((congrArg (fun Q => operatorSMul M Q s) e).trans
      ((add_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) _ _ _).trans
        (congrArg _ (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) _ _ _))))

/-- In coordinates the covariant derivative of a section is `∑ dxᵢ ⊗ ∂ᵢ m`. -/
theorem representsDerivative_coordinate {T : X.left.Opens} (hT : IsAffineOpen T) {N : ℕ}
    (x : CoordinateSystem k Γ(X.left, T) (Fin N)) (s : DSections M T) :
    RepresentsDerivative M T s x.coord fun i => operatorSMul M (coordinateField hT x i) s := by
  intro U' h v hv
  let act : differentialOperatorsOn X U' →+ DSections M U' :=
    AddMonoidHom.mk' (fun P => operatorSMul M P (restrictDSection M h s)) fun P Q =>
      add_smul (R := (differentialOperatorSheaf X).obj.obj (op U')) _ _ _
  refine ((congrArg act (hv.eq_sum hT x h)).trans (map_sum act _ _)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [restrictDSection_operatorSMul]
  exact mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U')) _ _ _

end Representations

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {T : CochainComplex Y.left.Modules ℤ}

variable (K) in
/-- Tuples of homogeneous sections of the complexes. -/
abbrev SectionTuple (U : X.left.Opens) : Type u :=
  ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U

variable (u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a)) T)

/-- An operator applied to a homogeneous section. -/
def operateSection {A : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (z : GradedSection ((forgetActionComplex X).obj A) U) :
    GradedSection ((forgetActionComplex X).obj A) U :=
  ⟨z.1, operatorSMul (A.X z.1) P z.2⟩

/-- The Leibniz sum of expressions `∑ dc ⊗ m` of the derivatives of the entries of a tuple. -/
def leibnizSum {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (v : differentialOperatorsOn Y W) (x : SectionTuple K U) (n : ℤ) {r : ι → ℕ}
    (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U)) : Γ(T.X n, W) :=
  ∑ a, ∑ i, v.1 ⟨W, le_rfl⟩ (f.left.appLE U W h (c a i)) •
    (T.X n).res h (u.app U (Function.update x a ⟨(x a).1, m a i⟩) n)

/-- The Leibniz sum in coordinates: `∑ v (f^♯ xᵢ) • u (x with ∂ᵢ (x a) in place of x a)`. -/
abbrev coordinateSum {U : X.left.Opens} (hU : IsAffineOpen U) {N : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin N)) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (v : differentialOperatorsOn Y W) (x : SectionTuple K U) (n : ℤ) : Γ(T.X n, W) :=
  leibnizSum u h v x n (fun _ => c.coord) fun a i =>
    operatorSMul ((K a).X (x a).1) (coordinateField hU c i) (x a).2

/-- Leibniz sums restrict. -/
theorem res_leibnizSum {U : X.left.Opens} {W W' : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (hW : W' ≤ W) (v : differentialOperatorsOn Y W) (x : SectionTuple K U) (n : ℤ) {r : ι → ℕ}
    (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U)) :
    (T.X n).res hW (leibnizSum u h v x n c m) =
      leibnizSum u (hW.trans h) (restrictOperators Y hW v) x n c m := by
  refine (map_sum ((T.X n).presheaf.map (homOfLE hW).op).hom _ _).trans
    (Finset.sum_congr rfl fun a _ =>
      (map_sum ((T.X n).presheaf.map (homOfLE hW).op).hom _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_))
  change (T.X n).res hW (_ • _) = _
  rw [FlatConnection.res_smul', res_res, v.2.1 ⟨W, le_rfl⟩ ⟨W', hW⟩ hW]
  congr 1
  refine congrArg _ ?_
  change (f.left.appLE U W h ≫ Y.left.presheaf.map (homOfLE hW).op).hom (c a i) = _
  rw [Scheme.Hom.appLE_map]

/-- Coordinate sums restrict. -/
theorem res_coordinateSum {U : X.left.Opens} (hU : IsAffineOpen U) {N : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin N)) {W W' : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    (hW : W' ≤ W) (v : differentialOperatorsOn Y W) (x : SectionTuple K U) (n : ℤ) :
    (T.X n).res hW (coordinateSum u hU c h v x n) =
      coordinateSum u hU c (hW.trans h) (restrictOperators Y hW v) x n :=
  res_leibnizSum u h hW v x n _ _

/-- The Leibniz sum of restricted expressions is the Leibniz sum of the expressions. -/
theorem leibnizSum_restrict {U U₂ : X.left.Opens} (hU : U₂ ≤ U) {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U₂) (v : differentialOperatorsOn Y W) (x : SectionTuple K U) (n : ℤ)
    {r : ι → ℕ} (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U)) :
    leibnizSum u h v (fun a => (x a).restrict (homOfLE hU)) n
        (fun a i => restrictSections X hU (c a i))
        (fun a i => restrictDSection ((K a).X (x a).1) hU (m a i)) =
      leibnizSum u (h.trans (f.left.preimage_mono hU)) v x n c m := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine congrArg _ ?_
    change (X.left.presheaf.map (homOfLE hU).op ≫ f.left.appLE U₂ W h).hom (c a i) = _
    rw [Scheme.Hom.map_appLE]
  · rw [← res_res (f.left.preimage_mono hU) h]
    refine congrArg _ (Eq.trans (congrArg (u.app U₂ · n) (funext fun b => ?_))
      (u.naturality (homOfLE hU) _ n).symm)
    exact (Function.apply_update (fun b (s : GradedSection ((forgetActionComplex X).obj (K b)) U) =>
      s.restrict (homOfLE hU)) x a ⟨(x a).1, m a i⟩ b).symm

section Smooth

/-- The chain rule in coordinates. -/
theorem vectorField_appLE_eq_sum {U : X.left.Opens} {N : ℕ}
    (cs : CoordinateSystem k Γ(X.left, U) (Fin N)) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Y W} (hv : IsVectorField v) (a : Γ(X.left, U)) :
    v.1 ⟨W, le_rfl⟩ (f.left.appLE U W h a) = ∑ j, v.1 ⟨W, le_rfl⟩
      (f.left.appLE U W h (cs.coord j)) * f.left.appLE U W h (cs.deriv j a) := by
  let φ : Γ(X.left, U) →ₐ[k] Γ(Y.left, W) :=
    { (f.left.appLE U W h).hom with commutes' := appLE_algebraMap f h }
  let : Algebra Γ(X.left, U) Γ(Y.left, W) := φ.toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(Y.left, W) :=
    IsScalarTower.of_algebraMap_eq fun q => (φ.commutes q).symm
  suffices chain : ∀ a, v.1 ⟨W, le_rfl⟩ (φ a) =
      ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) * φ (cs.deriv j a) from chain a
  let D₁ : Derivation k Γ(X.left, U) Γ(Y.left, W) :=
    (hv.derivation ⟨W, le_rfl⟩).compAlgebraMap Γ(X.left, U)
  let D₂ : Derivation k Γ(X.left, U) Γ(Y.left, W) :=
    ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) •
      (Algebra.linearMap Γ(X.left, U) Γ(Y.left, W)).compDer (cs.deriv j)
  have hD₂ : ∀ a, D₂ a = ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) * φ (cs.deriv j a) := fun a => by
    simp only [D₂, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have e : D₁ = D₂ := cs.derivation_ext fun l => by
    rw [hD₂, Finset.sum_eq_single l (fun j _ hj => by rw [cs.deriv_coord, if_neg hj]; simp)
      (by simp)]
    rw [cs.deriv_coord, if_pos rfl, map_one, mul_one]
    rfl
  exact fun a => (DFunLike.congr_fun e a).trans (hD₂ a)

/-- In coordinates every Leibniz sum is the coordinate one. -/
theorem leibnizSum_eq_coordinateSum {U : X.left.Opens} (hU : IsAffineOpen U) {N : ℕ}
    (cs : CoordinateSystem k Γ(X.left, U) (Fin N)) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Y W} (hv : IsVectorField v) (x : SectionTuple K U) (n : ℤ)
    {r : ι → ℕ} (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U))
    (hm : ∀ a, RepresentsDerivative ((K a).X (x a).1) U (x a).2 (c a) (m a)) :
    leibnizSum u h v x n c m = coordinateSum u hU cs h v x n := by
  let φ : Γ(X.left, U) →ₐ[k] Γ(Y.left, W) :=
    { (f.left.appLE U W h).hom with commutes' := appLE_algebraMap f h }
  have chain : ∀ a, v.1 ⟨W, le_rfl⟩ (φ a) =
      ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) * φ (cs.deriv j a) :=
    vectorField_appLE_eq_sum cs h hv
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsmul : ∀ (j : Fin N) (i : Fin (r a)),
      φ (cs.deriv j (c a i)) • (T.X n).res h (u.app U (Function.update x a ⟨(x a).1, m a i⟩) n) =
        (T.X n).res h (u.applyAt U x a (x a).1 n (cs.deriv j (c a i) • m a i)) := fun j i => by
    rw [ComplexMultilinearMap.applyAt_apply, u.map_smul, res_smul]
    rfl
  calc
    _ = ∑ i, ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) •
          (T.X n).res h (u.applyAt U x a (x a).1 n (cs.deriv j (c a i) • m a i)) :=
      Finset.sum_congr rfl fun i _ => by
        change v.1 ⟨W, le_rfl⟩ (φ (c a i)) • _ = _
        rw [chain, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_smul, hsmul]
    _ = ∑ j, v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) •
          (T.X n).res h (u.applyAt U x a (x a).1 n (∑ i, cs.deriv j (c a i) • m a i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum, map_sum]
      exact congrArg _ (map_sum ((T.X n).presheaf.map (homOfLE h).op).hom _ _).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      refine congrArg (fun z => v.1 ⟨W, le_rfl⟩ (φ (cs.coord j)) •
        (T.X n).res h (u.applyAt U x a (x a).1 n z)) ?_
      refine Eq.trans ?_ (congrArg (operatorSMul _ (coordinateField hU cs j))
        (res_self (M := ((forgetActionComplex X).obj (K a)).X (x a).1) _))
      refine Eq.trans ?_ (hm a U le_rfl _ (isVectorField_coordinateField hU cs j)).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [restrictSections_self, coordinateField_apply]
      exact congrArg (functionSMul _ _)
        (res_self (M := ((forgetActionComplex X).obj (K a)).X (x a).1) _).symm

/-- Coordinate sums agree on smaller coordinate opens. -/
theorem coordinateSum_restrict {U U₂ : X.left.Opens} (hU : IsAffineOpen U)
    (hU₂ : IsAffineOpen U₂) (hle : U₂ ≤ U) {N N₂ : ℕ}
    (cs : CoordinateSystem k Γ(X.left, U) (Fin N))
    (cs₂ : CoordinateSystem k Γ(X.left, U₂) (Fin N₂)) {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U₂) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) :
    coordinateSum u hU cs (h.trans (f.left.preimage_mono hle)) v x n =
      coordinateSum u hU₂ cs₂ h v (fun a => (x a).restrict (homOfLE hle)) n :=
  (leibnizSum_restrict u hle h v x n _ _).symm.trans
    (leibnizSum_eq_coordinateSum u hU₂ cs₂ h hv _ n _ _ fun _ =>
      (representsDerivative_coordinate _ hU cs _).restrict hle)

variable [Smooth X.hom]

/-- Sections over an open inside a preimage agree when they do over coordinate opens. -/
theorem ext_preimage_coordinates (f : Y ⟶ X) {N : Y.left.Modules} {U : X.left.Opens}
    {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U) {s t : Γ(N, W)}
    (H : ∀ (U₂ : X.left.Opens) (_ : U₂ ≤ U) (_ : IsAffineOpen U₂) (d : ℕ)
      (_ : CoordinateSystem k Γ(X.left, U₂) (Fin d)) (W' : Y.left.Opens) (hW : W' ≤ W),
        W' ≤ f.left ⁻¹ᵁ U₂ → N.res hW s = N.res hW t) : s = t :=
  FlatConnection.sections_ext fun p hp => by
    obtain ⟨U₂, hle, hpU₂, hU₂, d, ⟨cs⟩⟩ := exists_coordinates_le X (h hp)
    exact ⟨W ⊓ f.left ⁻¹ᵁ U₂, inf_le_left, ⟨hp, hpU₂⟩,
      H U₂ hle hU₂ d cs _ inf_le_left inf_le_right⟩

/-- The sections that may be the derivative of the value on a tuple along a field. -/
def IsMultilinearDeriv {U : X.left.Opens} {W : Y.left.Opens} (v : differentialOperatorsOn Y W)
    (x : SectionTuple K U) (n : ℤ) (t : Γ(T.X n, W)) : Prop :=
  ∀ (U₂ : X.left.Opens) (hle : U₂ ≤ U) (hU₂ : IsAffineOpen U₂) (d : ℕ)
    (cs : CoordinateSystem k Γ(X.left, U₂) (Fin d)) (W' : Y.left.Opens) (hW : W' ≤ W)
    (h' : W' ≤ f.left ⁻¹ᵁ U₂),
      (T.X n).res hW t = coordinateSum u hU₂ cs h' (restrictOperators Y hW v)
        (fun a => (x a).restrict (homOfLE hle)) n

/-- Coordinate sums on two coordinate opens agree on their common part. -/
theorem coordinateSum_agree {U U₁ U₂ : X.left.Opens} (h₁ : IsAffineOpen U₁) (hle₁ : U₁ ≤ U)
    (h₂ : IsAffineOpen U₂) (hle₂ : U₂ ≤ U) {d₁ d₂ : ℕ}
    (c₁ : CoordinateSystem k Γ(X.left, U₁) (Fin d₁))
    (c₂ : CoordinateSystem k Γ(X.left, U₂) (Fin d₂)) {W : Y.left.Opens}
    (hW₁ : W ≤ f.left ⁻¹ᵁ U₁) (hW₂ : W ≤ f.left ⁻¹ᵁ U₂) {v : differentialOperatorsOn Y W}
    (hv : IsVectorField v) (x : SectionTuple K U) (n : ℤ) :
    coordinateSum u h₁ c₁ hW₁ v (fun a => (x a).restrict (homOfLE hle₁)) n =
      coordinateSum u h₂ c₂ hW₂ v (fun a => (x a).restrict (homOfLE hle₂)) n := by
  refine ext_preimage_coordinates f (U := U₁ ⊓ U₂) (fun p hp => ⟨hW₁ hp, hW₂ hp⟩)
    fun U₃ hle₃ hU₃ d₃ c₃ W' hW h' => ?_
  have hr : ∀ {U' : X.left.Opens} (h' : U' ≤ U) (h₃' : U₃ ≤ U') (a : ι),
      ((x a).restrict (homOfLE h')).restrict (homOfLE h₃') =
        (x a).restrict (homOfLE (h₃'.trans h')) :=
    fun h' h₃' a => Scheme.GradedSection.restrict_restrict h₃' h' (x a)
  rw [res_coordinateSum, res_coordinateSum]
  refine (coordinateSum_restrict u h₁ hU₃ (hle₃.trans inf_le_left) c₁ c₃ h'
    (hv.restrict hW) _ n).trans (Eq.trans ?_
      (coordinateSum_restrict u h₂ hU₃ (hle₃.trans inf_le_right) c₂ c₃ h'
        (hv.restrict hW) _ n).symm)
  exact congrArg (coordinateSum u hU₃ c₃ h' _ · n)
    (funext fun a => (hr hle₁ _ a).trans (hr hle₂ _ a).symm)

/-- There is exactly one derivative. -/
theorem existsUnique_isMultilinearDeriv {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) : ∃! t, IsMultilinearDeriv u v x n t := by
  choose C hC hpC hCa d cs using fun p : W => exists_coordinates_le X (h p.2)
  let F : TopCat.Sheaf Ab.{u} Y.left := ⟨(T.X n).presheaf, (T.X n).isSheaf⟩
  let V (p : W) : Y.left.Opens := W ⊓ f.left ⁻¹ᵁ C p
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' V W (fun p => homOfLE inf_le_left)
    (fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hp, hpC ⟨p, hp⟩⟩)
    (fun p => coordinateSum u (hCa p) (cs p).some (inf_le_right : V p ≤ _)
      (restrictOperators Y inf_le_left v) (fun a => (x a).restrict (homOfLE (hC p))) n)
    fun p q => by
      change (T.X n).res (inf_le_left : V p ⊓ V q ≤ V p) _ =
        (T.X n).res (inf_le_right : V p ⊓ V q ≤ V q) _
      rw [res_coordinateSum, res_coordinateSum]
      exact coordinateSum_agree u (hCa p) (hC p) (hCa q) (hC q) _ _
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
        (hv.restrict (inf_le_left.trans inf_le_left)) x n
  refine ⟨t, fun U₂ hle hU₂ e c₂ W' hW h' => ?_, fun t' ht' => ?_⟩
  · refine FlatConnection.sections_ext fun p hp => ⟨W' ⊓ V ⟨p, hW hp⟩, inf_le_left,
      ⟨hp, hW hp, hpC ⟨p, hW hp⟩⟩, ?_⟩
    have e₁ : (T.X n).res (inf_le_left : V ⟨p, hW hp⟩ ≤ W) t = _ := ht ⟨p, hW hp⟩
    rw [res_res, ← res_res (inf_le_left : V ⟨p, hW hp⟩ ≤ W)
      (inf_le_right : W' ⊓ V ⟨p, hW hp⟩ ≤ _), e₁, res_coordinateSum, res_coordinateSum]
    exact coordinateSum_agree u (hCa _) (hC _) hU₂ hle _ _ _ _
      (hv.restrict (inf_le_left.trans hW)) x n
  · refine FlatConnection.sections_ext fun p hp => ⟨V ⟨p, hp⟩, inf_le_left,
      ⟨hp, hpC ⟨p, hp⟩⟩, ?_⟩
    have e₁ : (T.X n).res (inf_le_left : V ⟨p, hp⟩ ≤ W) t = _ := ht ⟨p, hp⟩
    rw [e₁, ht' _ (hC _) (hCa _) _ (cs ⟨p, hp⟩).some _ inf_le_left inf_le_right]

/-- The derivative along a vector field of the value on a tuple. -/
def multilinearDeriv {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Y W} (hv : IsVectorField v) (x : SectionTuple K U) (n : ℤ) :
    Γ(T.X n, W) :=
  (existsUnique_isMultilinearDeriv u h hv x n).choose

theorem res_multilinearDeriv_eq_coordinateSum {U U₂ : X.left.Opens} {W W' : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) (hle : U₂ ≤ U) (hU₂ : IsAffineOpen U₂) {d : ℕ}
    (cs : CoordinateSystem k Γ(X.left, U₂) (Fin d)) (hW : W' ≤ W)
    (h' : W' ≤ f.left ⁻¹ᵁ U₂) :
    (T.X n).res hW (multilinearDeriv u h hv x n) =
      coordinateSum u hU₂ cs h' (restrictOperators Y hW v)
        (fun a => (x a).restrict (homOfLE hle)) n :=
  (existsUnique_isMultilinearDeriv u h hv x n).choose_spec.1 U₂ hle hU₂ d cs W' hW h'

/-- The derivative is given by every expression of the covariant derivatives. -/
theorem multilinearDeriv_eq_leibnizSum {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) {r : ι → ℕ} (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U))
    (hm : ∀ a, RepresentsDerivative ((K a).X (x a).1) U (x a).2 (c a) (m a)) :
    multilinearDeriv u h hv x n = leibnizSum u h v x n c m :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    rw [res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs hW h', res_leibnizSum]
    exact ((leibnizSum_restrict u hle h' _ x n c m).symm.trans
      (leibnizSum_eq_coordinateSum u hU₂ cs h' (hv.restrict hW) _ n _ _ fun a =>
        (hm a).restrict hle)).symm

/-- The derivative restricts. -/
theorem res_multilinearDeriv {U : X.left.Opens} {W W' : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) (hW : W' ≤ W) :
    (T.X n).res hW (multilinearDeriv u h hv x n) =
      multilinearDeriv u (hW.trans h) (hv.restrict hW) x n :=
  ext_preimage_coordinates f (hW.trans h) fun U₂ hle hU₂ d cs W'' hW' h' => by
    rw [res_res, res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs _ h',
      res_multilinearDeriv_eq_coordinateSum u _ (hv.restrict hW) x n hle hU₂ cs hW' h']
    rfl

/-- The derivative depends only on the restriction of the tuple. -/
theorem multilinearDeriv_restrict {U U₁ : X.left.Opens} (hU : U₁ ≤ U) {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U₁) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) :
    multilinearDeriv u h hv (fun a => (x a).restrict (homOfLE hU)) n =
      multilinearDeriv u (h.trans (f.left.preimage_mono hU)) hv x n :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    rw [res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u _ hv x n (hle.trans hU) hU₂ cs hW h']
    exact congrArg (coordinateSum u hU₂ cs h' _ · n)
      (funext fun a => Scheme.GradedSection.restrict_restrict hle hU (x a))

/-- The derivative is in the degree of the tuple. -/
theorem multilinearDeriv_eq_zero {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (n : ℤ) (hn : ∑ a, (x a).1 ≠ n) :
    multilinearDeriv u h hv x n = 0 :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    rw [res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs hW h']
    refine Eq.trans ?_ (map_zero ((T.X n).presheaf.map (homOfLE hW).op).hom).symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    rw [u.app_eq_zero, show (T.X n).res h' 0 = 0 from
      map_zero ((T.X n).presheaf.map (homOfLE h').op).hom, smul_zero]
    rwa [Finset.sum_congr rfl fun b _ => ?_]
    rcases eq_or_ne b a with rfl | hb
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hb]; rfl

/-- The derivative is additive in the field. -/
theorem multilinearDeriv_add_field {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v w : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (hw : IsVectorField w) (x : SectionTuple K U) (n : ℤ) :
    multilinearDeriv u h (hv.add hw) x n =
      multilinearDeriv u h hv x n + multilinearDeriv u h hw x n :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    refine Eq.trans ?_ (map_add ((T.X n).presheaf.map (homOfLE hW).op).hom _ _).symm
    change _ = (T.X n).res hW _ + (T.X n).res hW _
    rw [res_multilinearDeriv_eq_coordinateSum u h (hv.add hw) x n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u h hw x n hle hU₂ cs hW h']
    simp only [coordinateSum, leibnizSum, ← Finset.sum_add_distrib, ← add_smul]
    rfl

/-- The derivative is linear over functions in the field. -/
theorem multilinearDeriv_mulOn_field {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) (a : Γ(Y.left, W)) {v : differentialOperatorsOn Y W}
    (hv : IsVectorField v) (x : SectionTuple K U) (n : ℤ) :
    multilinearDeriv u h (hv.mulOn_mul a) x n = a • multilinearDeriv u h hv x n :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    rw [FlatConnection.res_smul',
      res_multilinearDeriv_eq_coordinateSum u h (hv.mulOn_mul a) x n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs hW h']
    simp only [coordinateSum, leibnizSum, Finset.smul_sum, smul_smul]
    rfl

/-- The derivative is additive in each variable. -/
theorem multilinearDeriv_map_add {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (a : ι) (m : ℤ)
    (s t : Γ(((forgetActionComplex X).obj (K a)).X m, U)) (n : ℤ) :
    multilinearDeriv u h hv (Function.update x a ⟨m, s + t⟩) n =
      multilinearDeriv u h hv (Function.update x a ⟨m, s⟩) n +
        multilinearDeriv u h hv (Function.update x a ⟨m, t⟩) n :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    refine Eq.trans ?_ (map_add ((T.X n).presheaf.map (homOfLE hW).op).hom _ _).symm
    change _ = (T.X n).res hW _ + (T.X n).res hW _
    rw [res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h',
      res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h']
    simp only [coordinateSum, leibnizSum, ← Finset.sum_add_distrib, ← smul_add]
    have e : ∀ z : Γ(((forgetActionComplex X).obj (K a)).X m, U),
        (fun b => (Function.update x a ⟨m, z⟩ b).restrict (homOfLE hle)) =
          Function.update (fun b => (x b).restrict (homOfLE hle)) a
            ⟨m, (((forgetActionComplex X).obj (K a)).X m).res hle z⟩ := fun z =>
      funext fun b => Function.apply_update
        (fun b (s : GradedSection ((forgetActionComplex X).obj (K b)) U) =>
          s.restrict (homOfLE hle)) x a ⟨m, z⟩ b
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => congrArg _ ?_
    refine Eq.trans ?_ (map_add ((T.X n).presheaf.map (homOfLE h').op).hom _ _)
    refine congrArg _ ?_
    let P := coordinateField hU₂ cs i
    let upd : SectionTuple K U₂ → SectionTuple K U₂ := fun y =>
      Function.update y b (operateSection P (y b))
    change u.app U₂ (upd _) n = u.app U₂ (upd _) n + u.app U₂ (upd _) n
    rw [e, e, e, show (((forgetActionComplex X).obj (K a)).X m).res hle (s + t) = _ from
      map_add ((((forgetActionComplex X).obj (K a)).X m).presheaf.map (homOfLE hle).op).hom s t]
    rcases eq_or_ne b a with rfl | hb
    · simp only [upd, Function.update_self, Function.update_idem]
      refine Eq.trans ?_ (u.map_add U₂ _ b m _ _ n)
      exact congrArg (fun z => u.app U₂ (Function.update _ b ⟨m, z⟩) n) (smul_add
        (A := DSections ((K b).X m) U₂)
        (show (differentialOperatorSheaf X).obj.obj (op U₂) from P) _ _)
    · simp only [upd, Function.update_of_ne hb, Function.update_comm hb.symm]
      exact u.map_add U₂ _ a m _ _ n

/-- The Leibniz rule in each variable. -/
theorem multilinearDeriv_map_smul {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) (a : ι) (m : ℤ) (q : Γ(X.left, U))
    (s : Γ(((forgetActionComplex X).obj (K a)).X m, U)) (n : ℤ) :
    multilinearDeriv u h hv (Function.update x a ⟨m, q • s⟩) n =
      v.1 ⟨W, le_rfl⟩ (f.left.appLE U W h q) •
          (T.X n).res h (u.app U (Function.update x a ⟨m, s⟩) n) +
        f.left.appLE U W h q • multilinearDeriv u h hv (Function.update x a ⟨m, s⟩) n :=
  ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => by
    refine Eq.trans ?_ (map_add ((T.X n).presheaf.map (homOfLE hW).op).hom _ _).symm
    change _ = (T.X n).res hW _ + (T.X n).res hW _
    rw [res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h',
      FlatConnection.res_smul', FlatConnection.res_smul',
      res_multilinearDeriv_eq_coordinateSum u h hv _ n hle hU₂ cs hW h', res_res]
    let x' : SectionTuple K U₂ := fun b => (x b).restrict (homOfLE hle)
    let q' := restrictSections X hle q
    let s' := (((forgetActionComplex X).obj (K a)).X m).res hle s
    let w := restrictOperators Y hW v
    have hw : IsVectorField w := hv.restrict hW
    have e : ∀ z : Γ(((forgetActionComplex X).obj (K a)).X m, U),
        (fun b => (Function.update x a ⟨m, z⟩ b).restrict (homOfLE hle)) =
          Function.update x' a ⟨m, (((forgetActionComplex X).obj (K a)).X m).res hle z⟩ := fun z =>
      funext fun b => Function.apply_update
        (fun b (s : GradedSection ((forgetActionComplex X).obj (K b)) U) =>
          s.restrict (homOfLE hle)) x a ⟨m, z⟩ b
    have hq : restrictSections Y hW (f.left.appLE U W h q) = f.left.appLE U₂ W' h' q' := by
      change (f.left.appLE U W h ≫ Y.left.presheaf.map (homOfLE hW).op).hom q =
        (X.left.presheaf.map (homOfLE hle).op ≫ f.left.appLE U₂ W' h').hom q
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hu : (T.X n).res (hW.trans h) (u.app U (Function.update x a ⟨m, s⟩) n) =
        (T.X n).res h' (u.app U₂ (Function.update x' a ⟨m, s'⟩) n) := by
      rw [← e s, ← res_res (f.left.preimage_mono hle) h']
      exact congrArg _ (u.naturality (homOfLE hle) _ n)
    let c (b : ι) (i : Fin d) : Γ(Y.left, W') :=
      w.1 ⟨W', le_rfl⟩ (f.left.appLE U₂ W' h' (cs.coord i))
    let P (i : Fin d) := coordinateField hU₂ cs i
    let val (y : SectionTuple K U₂) (b : ι) (i : Fin d) : Γ(T.X n, W') :=
      (T.X n).res h' (u.app U₂ (Function.update y b (operateSection (P i) (y b))) n)
    have key : ∀ (b : ι) (i : Fin d), val (Function.update x' a ⟨m, q' • s'⟩) b i =
        (if b = a then f.left.appLE U₂ W' h' (cs.deriv i q') •
            (T.X n).res h' (u.app U₂ (Function.update x' a ⟨m, s'⟩) n) else 0) +
          f.left.appLE U₂ W' h' q' • val (Function.update x' a ⟨m, s'⟩) b i := by
      intro b i
      have hsm : ∀ (r : Γ(X.left, U₂)) (y : SectionTuple K U₂)
          (z : Γ(((forgetActionComplex X).obj (K a)).X m, U₂)),
          (T.X n).res h' (u.app U₂ (Function.update y a ⟨m, r • z⟩) n) =
            f.left.appLE U₂ W' h' r • (T.X n).res h' (u.app U₂ (Function.update y a ⟨m, z⟩) n) :=
        fun r y z => by rw [u.map_smul, res_smul]; rfl
      rcases eq_or_ne b a with rfl | hb
      · simp only [val, if_true, Function.update_self, Function.update_idem]
        rw [show operateSection (P i) (⟨m, q' • s'⟩ :
            GradedSection ((forgetActionComplex X).obj (K b)) U₂) =
              ⟨m, (P i).1 ⟨U₂, le_rfl⟩ q' • s' + q' •
                (show Γ(((forgetActionComplex X).obj (K b)).X m, U₂) from
                  operatorSMul ((K b).X m) (P i) s')⟩ from
          Sigma.ext rfl
            (heq_of_eq ((isVectorField_coordinateField hU₂ cs i).operatorSMul_functionSMul
              ((K b).X m) q' s')), u.map_add, coordinateField_apply]
        refine (map_add ((T.X n).presheaf.map (homOfLE h').op).hom _ _).trans ?_
        exact congrArg₂ (· + ·) (hsm _ _ _) (hsm _ _ _)
      · simp only [val, if_neg hb, zero_add, Function.update_of_ne hb,
          Function.update_comm hb.symm]
        exact hsm q' _ _
    calc
      _ = ∑ b, ∑ i, c b i • val (Function.update x' a ⟨m, q' • s'⟩) b i := by
        rw [e, show (((forgetActionComplex X).obj (K a)).X m).res hle (q • s) = q' • s' from
          FlatConnection.res_smul' hle q s]
        rfl
      _ = (∑ i, c a i * f.left.appLE U₂ W' h' (cs.deriv i q')) •
            (T.X n).res h' (u.app U₂ (Function.update x' a ⟨m, s'⟩) n) +
          f.left.appLE U₂ W' h' q' •
            ∑ b, ∑ i, c b i • val (Function.update x' a ⟨m, s'⟩) b i := by
        simp only [key, smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul,
          mul_smul]
        congr 1
        · rw [Finset.sum_eq_single a (fun b _ hb => by simp [if_neg hb]) (by simp)]
          simp
        · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = _ := by
        rw [← vectorField_appLE_eq_sum cs h' hw q', hu, e, hq,
          v.2.1 ⟨W, le_rfl⟩ ⟨W', hW⟩ hW (f.left.appLE U W h q), hq]
        rfl

end Smooth

end SatakeTheory.RankOne.DerivedGeometry
