import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.FunctionsQuotient

/-!
# Extensions of the functions of the affine line by themselves

Over a field of characteristic zero the de Rham cohomology of the affine line is the ground field:
the functions have only scalar endomorphisms as a D-module and no higher extensions by themselves.

## Main results

* `ClassicalLanglands.SixOperations.AffineLineExt.bijective_smul_id`
* `ClassicalLanglands.SixOperations.AffineLineExt.subsingleton_ext`
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian Limits AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite MvPolynomial

namespace SatakePackage.ClassicalLanglands.SixOperations.AffineLineExt

open _root_.ClassicalLanglands _root_.ClassicalLanglands.SixOperations

open RightQuotient SheafRightQuotient RelativeDeRham FunctionsQuotient

attribute [local instance] sectionsAlgebra

/-- Past one regular endomorphism which is surjective on maps there are no higher extensions. -/
theorem ext_obj_one_eq_zero {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    (T : RegularTower C 1) (M : C) (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0)
    (hsurj : ∀ f : T.obj 0 ⟶ M, ∃ g, T.endo 0 0 ≫ g = f) (q : ℕ)
    (x : Ext (T.obj 1) M (q + 1)) : x = 0 := by
  have hS := T.shortExact 0
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x (hM (q + 1) q.succ_ne_zero _)
    (add_comm 1 q)
  rcases q with _ | q
  · obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    obtain ⟨g, rfl⟩ := hsurj f
    change hS.extClass.comp (Ext.mk₀ (T.endo 0 0 ≫ g)) _ = 0
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _
  · rw [hM (q + 1) q.succ_ne_zero y, Ext.comp_zero]

variable (k : Type u) [Field k]

/-- The functions of the affine line are the polynomials. -/
def polynomialEquiv : MvPolynomial (Fin 1) k ≃+* Γ((affineLineOver k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).symm.commRingCatIsoToRingEquiv

theorem algebraMap_eq_polynomialEquiv_C (r : k) :
    algebraMap k Γ((affineLineOver k).left, ⊤) r = polynomialEquiv k (C r) :=
  DifferentialOperatorSheafTests.germ_injective fun x =>
    DifferentialOperatorSheafTests.germ_algebraMap r x

/-- The coordinate derivation is the partial derivative. -/
theorem deriv_polynomialEquiv (p : MvPolynomial (Fin 1) k) :
    (affineLineCoordinate k).deriv 0 (polynomialEquiv k p) = polynomialEquiv k (pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [← algebraMap_eq_polynomialEquiv_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hX : (affineLineCoordinate k).deriv 0 (polynomialEquiv k (X i)) = 1 := by
      rw [Subsingleton.elim i 0]
      exact ((affineLineCoordinate k).deriv_coord 0 0).trans (if_pos rfl)
    rw [map_mul, Derivation.leibniz, hX, hp, Derivation.leibniz, Subsingleton.elim i 0,
      pderiv_X_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_one]

variable [CharZero k]

/-- In characteristic zero the derivation of the coordinate is surjective. -/
theorem surjective_deriv : Function.Surjective ((affineLineCoordinate k).deriv 0) := fun a => by
  obtain ⟨p, rfl⟩ := (polynomialEquiv k).surjective a
  suffices h : ∃ q, pderiv 0 q = p by
    obtain ⟨q, hq⟩ := h
    exact ⟨polynomialEquiv k q, (deriv_polynomialEquiv k q).trans (congrArg _ hq)⟩
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    refine ⟨monomial (m + Finsupp.single 0 1) (r / (m 0 + 1)), ?_⟩
    rw [pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    rw [div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero (R := k) (m 0))]
  | add p q hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    exact ⟨p' + q', by rw [map_add, hp, hq]⟩

/-- In characteristic zero only the constants are killed by the derivation. -/
theorem exists_algebraMap_eq_of_deriv_eq_zero {a : Γ((affineLineOver k).left, ⊤)}
    (ha : (affineLineCoordinate k).deriv 0 a = 0) :
    ∃ r : k, algebraMap k Γ((affineLineOver k).left, ⊤) r = a := by
  obtain ⟨p, rfl⟩ := (polynomialEquiv k).surjective a
  rw [deriv_polynomialEquiv] at ha
  have hp : pderiv 0 p = 0 := (polynomialEquiv k).injective (ha.trans (map_zero _).symm)
  refine ⟨coeff 0 p, (algebraMap_eq_polynomialEquiv_C k _).trans (congrArg _ ?_)⟩
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have h₀ : m 0 ≠ 0 := fun h => hm (Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0, h]; rfl)
    have hm' : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h₀))
    have h := congrArg (coeff (m - Finsupp.single 0 1)) hp
    rw [coeff_pderiv, hm', coeff_zero] at h
    exact ((mul_eq_zero.1 h).resolve_right (Nat.cast_add_one_ne_zero _)).symm

omit [CharZero k] in
theorem isAffineOpen_line : IsAffineOpen (⊤ : (affineLineOver k).left.Opens) :=
  haveI : IsAffine (affineLineOver k).left := inferInstanceAs (IsAffine (Spec _))
  isAffineOpen_top _

/-- The derivation of the coordinate as an operator. -/
abbrev derivation : Fin 1 → (differentialOperatorSheaf (affineLineOver k)).obj.obj (op ⊤) :=
  chartOps (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) id

theorem derivation_smul (a : Γ((affineLineOver k).left, ⊤)) :
    derivation k 0 • (show (structureModule (affineLineOver k)).val.obj (op ⊤) from a) =
      ((affineLineCoordinate k).deriv 0 a : Γ((affineLineOver k).left, ⊤)) :=
  differentialFrameOn_op_apply (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) 0 a

/-- The resolution of the functions by the derivation. -/
abbrev resolution :
    RegularTower (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k))) 1 :=
  tower _ (commute_chartOps (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) id)
    (isLocallyRightRegular_op (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) id
      Function.injective_id)

theorem injective_apply_one :
    Function.Injective fun f : structureModule (affineLineOver k) ⟶
        structureModule (affineLineOver k) =>
      (f.val.app (op ⊤)).hom (one ⊤) :=
  (nonempty_quotStructureIso (isAffineOpen_line k) (affineLineCoordinate k)).2 _

omit [CharZero k] in
theorem smul_id_apply_one (r : k) :
    ((r • 𝟙 (structureModule (affineLineOver k)) : structureModule (affineLineOver k) ⟶
      structureModule (affineLineOver k)).val.app (op ⊤)).hom
      (one ⊤) = (algebraMap k Γ((affineLineOver k).left, ⊤) r : Γ((affineLineOver k).left, ⊤)) :=
  (Algebra.algebraMap_eq_smul_one (A := Γ((affineLineOver k).left, ⊤)) r).symm

/-- **The endomorphisms of the functions are the constants.** -/
theorem bijective_smul_id :
    Function.Bijective fun r : k =>
      (r • 𝟙 (structureModule (affineLineOver k)) : structureModule (affineLineOver k) ⟶
        structureModule (affineLineOver k)) := by
  refine ⟨fun r s h => ?_, fun f => ?_⟩
  · have h' := congrArg (fun φ : structureModule (affineLineOver k) ⟶
        structureModule (affineLineOver k) => (φ.val.app (op ⊤)).hom (one ⊤)) h
    refine MvPolynomial.C_injective (Fin 1) k ((polynomialEquiv k).injective ?_)
    rw [← algebraMap_eq_polynomialEquiv_C, ← algebraMap_eq_polynomialEquiv_C]
    exact (smul_id_apply_one k r).symm.trans (h'.trans (smul_id_apply_one k s))
  · have hf : derivation k 0 • (f.val.app (op ⊤)).hom (one ⊤) = 0 :=
      ((f.val.app (op ⊤)).hom.map_smul (derivation k 0) (one ⊤)).symm.trans
        ((congrArg (f.val.app (op ⊤)).hom (chartOps_smul_one (isAffineOpen_line k)
          (affineLineCoordinate k) 0)).trans (map_zero _))
    obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_deriv_eq_zero k
      ((derivation_smul k _).symm.trans hf)
    exact ⟨r, injective_apply_one k ((smul_id_apply_one k r).trans hr)⟩

/-- The derivation is surjective on maps out of the free module into the functions. -/
theorem exists_endo_comp (f : (resolution k).obj 0 ⟶ structureModule (affineLineOver k)) :
    ∃ g, (resolution k).endo 0 0 ≫ g = f := by
  let σ := towerSections _
    (commute_chartOps (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) id)
    (isLocallyRightRegular_op (affineLineOver k) (isAffineOpen_line k)
      (affineLineCoordinate k) id Function.injective_id) (structureModule (affineLineOver k))
  obtain ⟨b, hb⟩ := surjective_deriv k (σ f)
  refine ⟨σ.symm b, σ.injective ?_⟩
  exact (towerSections_endo _ _ _ _ 0 _).trans
    ((congrArg (derivation k 0 • ·) (σ.apply_symm_apply b)).trans
      ((derivation_smul k b).trans hb))

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))]

/-- **The functions of the affine line have no higher extensions by themselves.** -/
theorem subsingleton_ext (q : ℕ) :
    Subsingleton (Ext.{w} (structureModule (affineLineOver k))
      (structureModule (affineLineOver k)) (q + 1)) := by
  let e := quotStructureIso (isAffineOpen_line k) (affineLineCoordinate k)
  have key := ext_obj_one_eq_zero (resolution k) (structureModule (affineLineOver k))
    (ext_quot_zero_eq_zero _ _ (subsingleton_ext_free (affineLineOver k)
      (isAffineOpen_line k) _ (DModule.structureSheaf (affineLineOver k)).property))
    (exists_endo_comp k) q
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : Ext (structureModule (affineLineOver k)) (structureModule (affineLineOver k))
      (q + 1), (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp z (zero_add (q + 1)))
        (zero_add (q + 1)) = z := fun z => by
    rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  exact (h x).symm.trans ((congrArg (fun z => (Ext.mk₀ e.inv).comp z
    (zero_add (q + 1))) ((key _).trans (key _).symm)).trans (h y))

end SatakePackage.ClassicalLanglands.SixOperations.AffineLineExt

end
