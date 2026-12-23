import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.DModule.FunctionsCyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamChart
import Canon.Lemmas.SatakeTheory.IndProper.Light.QuotientBySection

/-!
# The functions of the affine line against themselves

Over a field of characteristic zero the functions of the affine line have, as a D-module, the
scalars as endomorphisms and no higher extensions by themselves. The functions are presented as
the operators modulo the derivation through `SatakeTheory.QuotientBySection`, with the sheaf of
operators substituted at the end, so that the kernel never unfolds that sheaf.

## Main results

* `SatakeTheory.AffineLine.bijective_smul_id`
* `SatakeTheory.AffineLine.subsingleton_ext`
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian Limits AlgebraicGeometry DerivedGeometry
  TopologicalSpace Opposite MvPolynomial

namespace SatakeTheory.AffineLine

open ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.RightQuotient
  ClassicalLanglands.SixOperations.SheafRightQuotient
  ClassicalLanglands.SixOperations.RelativeDeRham

attribute [local instance] sectionsAlgebra

section Chart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (hU : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n))

/-- The function `1` on an open, as a section of the structure module. -/
abbrev one (V : X.left.Opens) : (structureModule X).val.obj (op V) := (1 : Γ(X.left, V))

theorem chartOps_smul_one (l : Fin n) : chartOps X hU c id l • one (⊤ : X.left.Opens) = 0 :=
  (differentialFrameOn_op_apply X hU c l 1).trans (c.deriv l).map_one_eq_zero

/-- The operators modulo the derivations map bijectively to the functions near every point. -/
theorem exists_bijective_applyAt (V : X.left.Opens) (x : X.left) (hx : x ∈ V) :
    ∃ W : X.left.Opens, W ≤ V ∧ x ∈ W ∧ Function.Bijective
      (QuotientBySection.applyAt (R := differentialOperatorSheaf X) (structureModule X)
        (one ⊤) (chartOps_smul_one hU c) (le_top : W ≤ ⊤)) := by
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ trivial
  refine ⟨X.left.basicOpen g, hg, hxg, ?_⟩
  let W := X.left.basicOpen g
  let Φ : DifferentialFrame Γ(X.left, W) ((differentialOperatorSheaf X).obj.obj (op W)) n :=
    differentialFrameBasicOpen X hU g c
  have hone : QuotientBySection.restrict (R := differentialOperatorSheaf X) (structureModule X)
      (one ⊤) W = one W := map_one (restrictSections X le_top)
  have hfun : ∀ a : Γ(X.left, W), Φ.coeff a • one W = (a : Γ(X.left, W)) := fun a => by
    rw [show Φ.coeff a = mulOn X W a from coe_differentialFrameOn_coeff X _ _ a]
    change restrictSections X le_rfl a * 1 = a
    rw [mul_one, restrictSections_self]
  have hres : resElts (differentialOperatorSheaf X) (chartOps X hU c id) (X.left.basicOpen_le g) =
      Φ.op := funext fun l => restrictOperators_op X hU g c l
  have hop : ∀ l, Φ.op l • one W = 0 := fun l =>
    (congrFun hres l).symm ▸ hone ▸ QuotientBySection.resElts_smul_restrict
      (structureModule X) (one ⊤) (chartOps_smul_one hU c) (X.left.basicOpen_le g) l
  have hker := Φ.ker_toSpanSingleton hop
    fun a b h => (hfun a).symm.trans (h.trans (hfun b))
  refine QuotientBySection.bijective_applyAt _ _ _ _ ?_ fun a =>
    ⟨Φ.coeff a, (congrArg (Φ.coeff a • ·) hone).trans (hfun a)⟩
  rw [hone, hker, hres]

/-- **The functions are the operators modulo the derivations.** -/
def quotFunctionsIso : quot (differentialOperatorSheaf X) (chartOps X hU c id) n ≅
    structureModule X :=
  @asIso _ _ _ _
    (QuotientBySection.quotTo (structureModule X) (one ⊤) (chartOps_smul_one hU c))
    (QuotientBySection.isIso_quotTo _ _ _ (exists_bijective_applyAt hU c))

end Chart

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

/-- The quotient by the derivation is the functions. -/
abbrev toFunctions : (resolution k).obj 1 ≅ structureModule (affineLineOver k) :=
  quotFunctionsIso (isAffineOpen_line k) (affineLineCoordinate k)

/-- The value at `1` of an endomorphism of the functions, read in the resolution. -/
theorem quotSection_toFunctions_comp
    (f : structureModule (affineLineOver k) ⟶ structureModule (affineLineOver k)) :
    quotSection _ (commute_chartOps (affineLineOver k) (isAffineOpen_line k)
      (affineLineCoordinate k) id)
      (isLocallyRightRegular_op (affineLineOver k) (isAffineOpen_line k) (affineLineCoordinate k) id
        Function.injective_id) (structureModule (affineLineOver k)) ((toFunctions k).hom ≫ f) =
      (f.val.app (op ⊤)).hom (one ⊤) :=
  QuotientBySection.quotSection_quotTo_comp _ _ _ _ _ f

theorem quotSection_injective :
    Function.Injective fun f : structureModule (affineLineOver k) ⟶
        structureModule (affineLineOver k) =>
      (f.val.app (op ⊤)).hom (one ⊤) := fun f g h => by
  refine (cancel_epi (toFunctions k).hom).1 (injective_quotSection _ _ _ _ ?_)
  exact (quotSection_toFunctions_comp k f).trans (h.trans (quotSection_toFunctions_comp k g).symm)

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
  · have hf := (exists_quotSection_eq_iff _ _ _ _ _).1
      ⟨(toFunctions k).hom ≫ f, quotSection_toFunctions_comp k f⟩ 0
    obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_deriv_eq_zero k
      ((derivation_smul k _).symm.trans hf)
    exact ⟨r, quotSection_injective k ((smul_id_apply_one k r).trans hr)⟩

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
  have key := ext_obj_one_eq_zero (resolution k) (structureModule (affineLineOver k))
    (ext_quot_zero_eq_zero _ _ (subsingleton_ext_free (affineLineOver k)
      (isAffineOpen_line k) _ (DModule.structureSheaf (affineLineOver k)).property))
    (exists_endo_comp k) q
  refine ⟨fun x y => ?_⟩
  have h : ∀ z, (Ext.mk₀ (toFunctions k).inv).comp ((Ext.mk₀ (toFunctions k).hom).comp z
      (zero_add (q + 1))) (zero_add (q + 1)) =
      (z : Ext (structureModule (affineLineOver k)) (structureModule (affineLineOver k)) (q + 1)) :=
    fun z => by
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  exact (h x).symm.trans ((congrArg (fun z => (Ext.mk₀ (toFunctions k).inv).comp z
    (zero_add (q + 1))) ((key _).trans (key _).symm)).trans (h y))

end SatakeTheory.AffineLine

end
