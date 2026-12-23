/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkLocalizationCriterion
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.OperatorSections
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.SchemeChart

/-!
# The derived tensor product of two holonomic modules

On a smooth scheme of finite type over a field of characteristic zero the cohomology of the derived
tensor product over `O` of two holonomic D-modules is holonomic and bounded.  On a chart with
coordinates it is the cohomology of the Koszul complex of the differences of the coordinates on the
tensors of sections.

## Main statements

* `SatakeTheory.SixOperations.homology_sheafTensor`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct HomologicalComplex
open AlgebraicGeometry DerivedGeometry ClassicalLanglands
open ClassicalLanglands.DerivedTensor (ringGerm stalkObj moduleGerm moduleStalk)

namespace SatakeTheory.SixOperations

/-- The tensor square of a subalgebra. -/
def pairRing {k E : Type u} [CommRing k] [Ring E] [Algebra k E] (S : Subalgebra k E) :
    RingCat.{u} :=
  @RingCat.of (S ⊗[k] S) (Algebra.TensorProduct.instRing (R := k) (A := S) (B := S))

/-- The tensor square of a subalgebra over a field, mapping to a copy of it. -/
def subalgebraPairs {k E : Type u} [Field k] [Ring E] [Algebra k E] {S : Subalgebra k E}
    {B : RingCat.{u}} (h : pairRing S = B) : PairsHom k S B :=
  (eqToHom h).hom.comp (RingHom.id (S ⊗[k] S))

/-- The map from the tensor square is bijective. -/
theorem bijective_subalgebraPairs {k E : Type u} [Field k] [Ring E] [Algebra k E]
    {S : Subalgebra k E} {B : RingCat.{u}} (h : pairRing S = B) :
    Function.Bijective (subalgebraPairs h) := by
  subst h
  exact Function.bijective_id

attribute [local instance] sectionsAlgebra

section Pairs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U V : Opens X.left}

variable (X U) in
/-- Pairs of operators, as sections of the presheaf of pairs. -/
def pairsHom : PairsHom k (differentialOperatorsOn X U) ((biOperatorPresheaf X).obj (op U)) :=
  subalgebraPairs (S := differentialOperatorsOn X U) rfl

/-- Pairs of operators restrict factor by factor. -/
theorem map_pairsHom (h : V ≤ U) (P Q : differentialOperatorsOn X U) :
    (biOperatorPresheaf X).map (homOfLE h).op (pairsHom X U (P ⊗ₜ Q)) =
      pairsHom X V (restrictOperators X h P ⊗ₜ restrictOperators X h Q) :=
  restrictBiOperators_tmul X h P Q

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

variable (U) in
/-- Sections of the tensor product, as sections of the presheaf. -/
def externalEquiv : (externalSections K L U).X 0 ≃+ (externalObj K L 0).obj (op U) :=
  AddEquiv.refl ((externalSections K L U).X 0)

variable (U) in
/-- Tensors of sections, as sections of the presheaf. -/
def externalPairs : SectionsPair K L U →+ (externalObj K L 0).obj (op U) :=
  (externalEquiv U K L).toAddMonoidHom.comp (pairSections K L U).toAddMonoidHom

/-- Pairs of operators act on both. -/
theorem externalEquiv_action (P Q : differentialOperatorsOn X U)
    (z : (externalSections K L U).X 0) :
    externalEquiv U K L (externalAction K L U 0 (P ⊗ₜ[k] Q) z) =
      pairsHom X U (P ⊗ₜ Q) • externalEquiv U K L z :=
  rfl

/-- Both restrict in the same way. -/
theorem externalEquiv_restrict (h : V ≤ U) (z : (externalSections K L U).X 0) :
    (externalObj K L 0).map (homOfLE h).op (externalEquiv U K L z) =
      externalEquiv V K L ((externalRestrict K L h).f 0 z) :=
  rfl

/-- Tensors of sections restrict in the same way, up to a pair of operators. -/
theorem map_externalPairs (h : V ≤ U) {P Q : differentialOperatorsOn X U}
    {v : SectionsPair K L U} {p : (externalSections K L V).X 0}
    (hv : (externalRestrict K L h).f 0 (pairSections K L U v) =
      externalAction K L V 0 (restrictOperators X h P ⊗ₜ[k] restrictOperators X h Q) p) :
    (externalObj K L 0).map (homOfLE h).op (externalPairs U K L v) =
      (biOperatorPresheaf X).map (homOfLE h).op (pairsHom X U (P ⊗ₜ Q)) •
        externalEquiv V K L p := by
  rw [map_pairsHom]
  exact (externalEquiv_restrict K L h (pairSections K L U v)).trans
    ((congrArg (externalEquiv V K L) hv).trans (externalEquiv_action K L _ _ p))

end Pairs

section Bidifferential

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- Pairs of operators act on the sections of the bimodule from the right. -/
theorem act_bidifferential (E : BiOperators X U) (Ψ : Bidifferential X U) :
    (bidifferentialBimodule X).act (U := U) (V := U) le_rfl
      (MulOpposite.op ((toBiOperatorSheaf X).app (op U) E)) (bimoduleSection Ψ) =
      bimoduleSection (bidifferentialPrecomp U E Ψ) := by
  have e : rightOperator X (le_refl U) (MulOpposite.op ((toBiOperatorSheaf X).app (op U) E)) =
      (toBiOperatorOppositeSheaf X).app (op U) (MulOpposite.op E) :=
    MulOpposite.unop_injective
      (ConcreteCategory.congr_hom ((biOperatorSheaf X).obj.map_id (op U)) _)
  exact (congrArg (· • (show (bidifferentialRightModule X).val.obj (op U) from bimoduleSection Ψ))
    e).trans (((PresheafOfModules.toSheafify (R := biOperatorOppositeSheaf X)
      (toBiOperatorOppositeSheaf X) (toBidifferentialSheafRight X)).app (op U)).hom.map_smul
        (show (biOperatorPresheaf X ⋙ RingCat.oppositeRing).obj (op U) from MulOpposite.op E)
        (show (bidifferentialRightObj X).obj (op U) from Ψ)).symm

/-- An operator after multiplication acts as a pair of operators before it. -/
theorem act_mul_of_eq {E : BiOperators X U} {P : differentialOperatorsOn X U}
    (h : mulPrecomp U E = bidifferentialPostcomp P (bidifferentialMul X U)) :
    (bidifferentialBimodule X).act (U := U) (V := U) le_rfl
      (MulOpposite.op ((toBiOperatorSheaf X).app (op U) E))
        (bimoduleSection (bidifferentialMul X U)) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) •
        bimoduleSection (bidifferentialMul X U) :=
  (act_bidifferential E _).trans
    ((congrArg bimoduleSection h).trans (smul_bimoduleSection P _).symm)

/-- A function on the first factor multiplies the product. -/
theorem mulPrecomp_mulOn_tmul_one (f : Γ(X.left, U)) :
    mulPrecomp U (mulOn X U f ⊗ₜ 1) =
      bidifferentialPostcomp (mulOn X U f) (bidifferentialMul X U) :=
  Bidifferential.ext fun V a b =>
    (mulPrecomp_tmul_apply (mulOn X U f) 1 V a b).trans (mul_assoc (restrictSections X V.2 f) a b)

/-- A function on the second factor multiplies the product. -/
theorem mulPrecomp_one_tmul_mulOn (f : Γ(X.left, U)) :
    mulPrecomp U (1 ⊗ₜ mulOn X U f) =
      bidifferentialPostcomp (mulOn X U f) (bidifferentialMul X U) :=
  Bidifferential.ext fun V a b => (mulPrecomp_tmul_apply 1 (mulOn X U f) V a b).trans
    (mul_left_comm a (restrictSections X V.2 f) b)

end Bidifferential

section Stalks

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  {x : X.left} {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A function is a unit in the stalk of the operators at a point where it is invertible. -/
theorem isUnit_ringGerm_mulOn (hx : x ∈ U) {f : Γ(X.left, U)} (hf : x ∈ X.left.basicOpen f) :
    IsUnit (ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U f)) := by
  have e := (DerivedTensor.ringGerm_res (R := (differentialOperatorSheaf X).obj)
    (X.left.basicOpen_le f) hf (mulOn X U f)).symm.trans
      (congrArg (ringGerm (differentialOperatorSheaf X).obj x _ hf)
        (restrictOperators_mulOn (X.left.basicOpen_le f) f))
  have h := (X.left.toRingedSpace.isUnit_res_basicOpen f).map (mulOn X (X.left.basicOpen f))
  exact (congrArg IsUnit e).mpr (h.map (ringGerm (differentialOperatorSheaf X).obj x _ hf))

/-- A map to the sections that gives the stalks up to functions invertible at the points. -/
theorem exists_isStalkLocalization {W : Type u} [AddCommGroup W]
    [Module (differentialOperatorsOn X U) W] (Λ : W →+ N.val.obj (op U))
    (hΛ : ∀ (P : differentialOperatorsOn X U) w, Λ (P • w) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) • Λ w)
    (h : ∀ (x : X.left) (hx : x ∈ U),
      (∀ y, ∃ w, ∃ f ∈ invertibleAt U x, moduleGerm N.val U x hx (Λ w) =
        ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U f) • y) ∧
      ∀ w, moduleGerm N.val U x hx (Λ w) = 0 → ∃ f ∈ invertibleAt U x, mulOn X U f • w = 0) :
    (∃ Λ' : W →ₗ[differentialOperatorsOn X U] sectionsModule X N U, IsStalkLocalization Λ') ∧
      (Subsingleton W → ∀ x ∈ U, Subsingleton (stalkObj N.val x)) := by
  refine ⟨⟨{ toFun := Λ, map_add' := map_add Λ, map_smul' := hΛ }, fun x hx y => ?_,
    fun x hx w hw => ?_⟩, fun _ x hx => subsingleton_of_forall_eq 0 fun y => ?_⟩
  · obtain ⟨w, f, hf, e⟩ := (h x hx).1 y
    exact ⟨w, f, hf hx, e⟩
  · obtain ⟨f, hf, e⟩ := (h x hx).2 w hw
    exact ⟨f, hf hx, e⟩
  · obtain ⟨w, f, hf, e⟩ := (h x hx).1 y
    rw [Subsingleton.elim w 0, map_zero, map_zero] at e
    exact (isUnit_ringGerm_mulOn hx (hf hx)).smul_eq_zero.1 e.symm

end Stalks

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Chart

variable {U : Opens X.left} (hU : IsAffineOpen (X := X.left) U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The coordinate derivations satisfy the product rule. -/
theorem mulPrecomp_biOp (i : Fin n) :
    mulPrecomp U ((differentialFrameOn X hU c).biOp (k := k) i) =
      bidifferentialPostcomp ((differentialFrameOn X hU c).op i) (bidifferentialMul X U) := by
  refine bidifferential_ext hU fun a b => ?_
  rw [DifferentialFrame.biOp, map_add]
  change (mulPrecomp U ((differentialFrameOn X hU c).op i ⊗ₜ[k] 1)).1 ⟨U, le_rfl⟩ a b +
      (mulPrecomp U (1 ⊗ₜ[k] (differentialFrameOn X hU c).op i)).1 ⟨U, le_rfl⟩ a b =
    ((differentialFrameOn X hU c).op i).1 ⟨U, le_rfl⟩ (a * b)
  rw [mulPrecomp_tmul_apply, mulPrecomp_tmul_apply, differentialFrameOn_op_apply,
    differentialFrameOn_op_apply, differentialFrameOn_op_apply, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul]
  change c.deriv i a * b + a * c.deriv i b = _
  ring

/-- Functions restrict as operators. -/
theorem restrictOperators_coeff (g f : Γ(X.left, U)) :
    restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).coeff f) =
      (differentialFrameOn X (hU.basicOpen g) (basicOpenCoordinates X hU g c)).coeff
        (restrictSections X (X.left.basicOpen_le g) f) :=
  (congrArg (restrictOperators X (X.left.basicOpen_le g))
    (coe_differentialFrameOn_coeff X hU c f)).trans
    ((restrictOperators_mulOn (X.left.basicOpen_le g) f).trans (coe_differentialFrameOn_coeff X
      (hU.basicOpen g) (basicOpenCoordinates X hU g c) _).symm)

/-- Functions on both factors restrict as pairs of operators. -/
theorem map_pairsHom_coeff (g f f' : Γ(X.left, U)) :
    (biOperatorPresheaf X).map (homOfLE (X := Opens X.left) (X.left.basicOpen_le g)).op
      (pairsHom X U
        ((differentialFrameOn X hU c).coeff f ⊗ₜ (differentialFrameOn X hU c).coeff f')) =
      pairsHom X (X.left.basicOpen g)
        ((differentialFrameOn X (hU.basicOpen g) (basicOpenCoordinates X hU g c)).coeff
          (restrictSections X (X.left.basicOpen_le g) f) ⊗ₜ
        (differentialFrameOn X (hU.basicOpen g) (basicOpenCoordinates X hU g c)).coeff
          (restrictSections X (X.left.basicOpen_le g) f')) :=
  (map_pairsHom (X.left.basicOpen_le g) _ _).trans (congrArg₂
    (fun P Q : differentialOperatorsOn X (X.left.basicOpen g) =>
      pairsHom X (X.left.basicOpen g) (P ⊗ₜ Q))
    (restrictOperators_coeff hU c g f) (restrictOperators_coeff hU c g f'))

variable [Smooth X.hom]

/-- On small open sets the differences of the coordinates are regular. -/
theorem exists_areRegularDifferences {V : Opens X.left} {x : X.left} (hV : V ≤ U) (hxV : x ∈ V) :
    ∃ (W : Opens X.left) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      AreRegularDifferences (differentialFrameOn_coeff_algebraMap hU c) c (pairsHom X U)
        ((biOperatorPresheaf X).map (homOfLE hW).op) := by
  obtain ⟨g, hgV, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ (hV hxV)
  have : Algebra.FiniteType k Γ(X.left, X.left.basicOpen g) := finiteType_sections (hU.basicOpen g)
  exact ⟨X.left.basicOpen g, X.left.basicOpen_le g, hgV, hxg, areRegularDifferences
    (differentialFrameOn_coeff_algebraMap hU c)
    (differentialFrameOn_coeff_algebraMap (hU.basicOpen g) (basicOpenCoordinates X hU g c)) c
    (basicOpenCoordinates X hU g c) (restrictSections X (X.left.basicOpen_le g)) (fun _ => rfl)
    ((biOperatorPresheaf X).map (homOfLE (X := Opens X.left) (X.left.basicOpen_le g)).op)
    (pairsHom X U) (pairsHom X (X.left.basicOpen g)) (bijective_subalgebraPairs _)
    (map_pairsHom_coeff hU c g)⟩

attribute [local instance] operatorsLinearSections isScalarTower_operatorsLinearSections

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

omit [Smooth X.hom] in
/-- Near a point the sections of the tensor product come from tensors of sections over `U`, up to
the functions invertible at the point. -/
theorem exists_basicOpen_externalObj (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))
    (hM : isQuasicoherentDModule X (K.X 0)) (hN : isQuasicoherentDModule X (L.X 0))
    {V : Opens X.left} {x : X.left} (hV : V ≤ U) (hxV : x ∈ V) :
    ∃ (W : Opens X.left) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧ IsPairLocalisation
      (differentialFrameOn X hU c) (pairsHom X U) (externalPairs U K L) (invertibleAt U x) hW := by
  obtain ⟨W, hW, hWV, hxW, h, h'⟩ := exists_basicOpen_pairSections K L hK hM hN hU hV hxV
  have hΦ := coe_differentialFrameOn_coeff X hU c
  refine ⟨W, hW, hWV, hxW, ⟨fun p => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨s, v, hv⟩ := h ((externalEquiv W K L).symm p)
    refine ⟨s.1, s.2, v, ?_⟩
    rw [restrictBiOperators_tmul, ← hΦ] at hv
    exact (map_externalPairs K L hW hv).trans
      (congrArg _ ((externalEquiv W K L).apply_symm_apply p))
  · obtain ⟨s, hs⟩ := h' v ((externalEquiv W K L).map_eq_zero_iff.1
      ((externalEquiv_restrict K L hW (pairSections K L U v)).symm.trans hv))
    exact ⟨s.1, s.2, (congrArg (fun P : differentialOperatorsOn X U =>
      DifferentialFrame.externalEnd k _ _ ((linearSections X U).obj (K.X 0))
        ((linearSections X U).obj (L.X 0)) (P ⊗ₜ P) v) (hΦ s.1)).trans hs⟩

end Chart

attribute [local instance] operatorsLinearSections isScalarTower_operatorsLinearSections

variable [Smooth X.hom]
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p)) (hM : IsHolonomicDModule (K.X 0))
  (hN : IsHolonomicDModule (L.X 0))
  {Q : CochainComplex (PresheafOfModules.{u} (biOperatorSheaf X).obj) ℤ}
  (ε : Q ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    ((PresheafOfModules.sheafification (toBiOperatorSheaf X)).obj (externalObj K L 0)).val)
  [QuasiIso ε] (hQ : ∀ p x, Projective ((moduleStalk (biOperatorSheaf X).obj x).obj (Q.X p)))

variable (Q) in
/-- The cohomology of the tensor product with the bidifferential operators. -/
abbrev tensorHomology (i : ℤ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (((bidifferentialBimodule X).sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    Q).homology i

include hK hM hN hQ ε in
/-- The cohomology on a chart is given by a holonomic module, which is zero in low degrees. -/
theorem exists_chart_tensorHomology (U : X.left.affineOpens) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U.1) (Fin n)) (i : ℤ) :
    (∃ (W : ModuleCat.{u} (differentialOperatorsOn X U.1))
      (Λ : W →ₗ[differentialOperatorsOn X U.1] sectionsModule X (tensorHomology Q i) U.1),
      (differentialFrameOn X U.2 c).HasCharDimLE W n ∧ IsStalkLocalization Λ) ∧
      (i < -(n : ℤ) → ∀ x ∈ U.1, Subsingleton (stalkObj (tensorHomology Q i).val x)) := by
  have : Algebra.FiniteType k Γ(X.left, U.1) := finiteType_sections U.2
  have hΦ := coe_differentialFrameOn_coeff X U.2 c
  have h₁ : ∀ f, mulPrecomp U.1 ((differentialFrameOn X U.2 c).coeff f ⊗ₜ 1) =
      bidifferentialPostcomp ((differentialFrameOn X U.2 c).coeff f) (bidifferentialMul X U.1) :=
    fun f => by rw [hΦ]; exact mulPrecomp_mulOn_tmul_one f
  have h₂ : ∀ f, mulPrecomp U.1 (1 ⊗ₜ (differentialFrameOn X U.2 c).coeff f) =
      bidifferentialPostcomp ((differentialFrameOn X U.2 c).coeff f) (bidifferentialMul X U.1) :=
    fun f => by rw [hΦ]; exact mulPrecomp_one_tmul_mulOn f
  have hM' : (differentialFrameOn X U.2 c).HasCharDimLE ((linearSections X U.1).obj (K.X 0)) n :=
    (isHolonomicDModule_iff.1 hM).2 U n c
  have hN' : (differentialFrameOn X U.2 c).HasCharDimLE ((linearSections X U.1).obj (L.X 0)) n :=
    (isHolonomicDModule_iff.1 hN).2 U n c
  obtain ⟨W, Λ, hW, hδ, hi, h⟩ := exists_module_of_chart (differentialFrameOn X U.2 c)
    (differentialFrameOn_coeff_algebraMap U.2 c) c (fun i j => c.deriv_coord i j)
    (bidifferentialBimodule X) (bimoduleSection (bidifferentialMul X U.1)) (toBiOperatorSheaf X)
    (pairsHom X U.1) (RingHom.id (differentialOperatorsOn X U.1))
    ((linearSections X U.1).obj (K.X 0)) ((linearSections X U.1).obj (L.X 0))
    (fun f => act_mul_of_eq (h₁ f)) (fun f => act_mul_of_eq (h₂ f))
    (fun i => act_mul_of_eq (mulPrecomp_biOp U.2 c i)) hM' hN' (externalObj K L 0)
    (externalPairs U.1 K L)
    (fun E z => (externalAction_pairSections K L E z).symm) ε hQ (invertibleAt U.1)
    (fun x hx => exists_eq_smul_mulGerm U.2 c hx) (fun x hx r hr => by
      simp only [hΦ]
      exact mem_of_smul_mulGerm_eq_zero U.2 c hx r hr)
    (fun x hx V hV hxV => exists_areRegularDifferences U.2 c hV hxV)
    (fun x hx V hV hxV => exists_basicOpen_externalObj U.2 c K L hK hM.1.1 hN.1.1 hV hxV) i
  simp only [hΦ] at h
  obtain ⟨⟨Λ', hΛ⟩, h0⟩ := exists_isStalkLocalization Λ hδ h
  exact ⟨⟨W, Λ', hW, hΛ⟩, fun hlt => h0 (hi hlt)⟩

variable [QuasiCompact X.hom]

include hK hM hN hQ ε in
/-- **The cohomology of the derived tensor product of two holonomic modules is holonomic**, and
bounded below. -/
theorem homology_sheafTensor :
    (∃ b : ℤ, ∀ i < b, IsZero (tensorHomology Q i)) ∧
      ∀ i, IsHolonomicDModule (tensorHomology Q i) := by
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 inferInstance
  have h' : ∀ x : X.left, ∃ (U : X.left.affineOpens) (n : ℕ)
      (_ : CoordinateSystem k Γ(X.left, U.1) (Fin n)), x ∈ U.1 := fun x => by
    obtain ⟨m, V, -, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    exact ⟨⟨V, hV⟩, m, c, hxV⟩
  choose U m c hx using h'
  have h := fun x i => exists_chart_tensorHomology K L hK hM hN ε hQ (U x) (c x) i
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => ((U x).1 : Set X.left))
    fun x => (U x).1.isOpen.mem_nhds (hx x)
  refine ⟨⟨-(s.sup m : ℕ), fun i hi => SheafOfModules.isZero_of_stalkAb _ fun y => ?_⟩,
    fun i => isHolonomicDModule_of_forall_stalk_localization fun x =>
      ⟨U x, m x, c x, hx x, (h x i).1⟩⟩
  obtain ⟨x, hxs, hy⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ y))
  have := Finset.le_sup (f := m) hxs
  have := (h x i).2 (by omega) y hy
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

end SatakeTheory.SixOperations
