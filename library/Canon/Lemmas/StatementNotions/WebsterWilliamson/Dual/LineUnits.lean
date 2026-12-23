import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RootPresheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionPresheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Frames

/-!
# Presheaves of units on algebras with a line bundle

Over an algebra with a coordinate of a line bundle, the units times the powers of the coordinate are
an extension of the integers by the units.  They lie in the degree zero of a resolution of the units
on the line bundle without its zero section, and the systems of roots of unity are the Tate twist.

## Main definitions

* `WebsterWilliamson.LineChart`: the algebras with a line bundle.
* `WebsterWilliamson.LineChart.homogeneousUnits`: the units times the powers of the coordinate.
* `WebsterWilliamson.LineChart.augmentation`: their map to a resolution.
* `WebsterWilliamson.LineChart.fieldRoots`: the systems of roots of unity in the field.
* `WebsterWilliamson.LineChart.tateTwistι`: the systems of roots of one.
* `WebsterWilliamson.QuotientStack.Character.lineCharts`: the charts of a quotient stack with the
  line bundle of a character.
-/

open CategoryTheory LaurentPolynomial StatementNotions.EtaleCohomology Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- An algebra over the field `F`, on which a line bundle has a coordinate. -/
structure LineChart where
  /-- The algebra. -/
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra k ring]
  [algebraField : Algebra F ring]
  [isScalarTower : IsScalarTower k F ring]

namespace LineChart

variable {k F}

instance (p : LineChart k F) : CommRing p.ring := p.commRing

instance (p : LineChart k F) : Algebra k p.ring := p.algebra

instance (p : LineChart k F) : Algebra F p.ring := p.algebraField

instance (p : LineChart k F) : IsScalarTower k F p.ring := p.isScalarTower

/-- A map of algebras that on the field `F` is the inverse of a power of the Frobenius
automorphism, and the unit that relates the coordinates of the line bundle. -/
@[ext]
structure Hom (p q : LineChart k F) where
  /-- The map of algebras. -/
  algHom : q.ring →ₐ[k] p.ring
  /-- The power of the Frobenius automorphism. -/
  power : ℤ
  algHom_frobenius (c : F) :
    algHom (algebraMap F _ ((Chart.frobenius k F ^ power) c)) = algebraMap F _ c
  /-- The quotient of the coordinates. -/
  unit : p.ringˣ

instance : Category (LineChart k F) where
  Hom := Hom
  id p := ⟨AlgHom.id k _, 0, fun _ ↦ rfl, 1⟩
  comp {p q r} f g := ⟨f.algHom.comp g.algHom, f.power + g.power, fun c ↦ by
    rw [add_comm, zpow_add, AlgEquiv.mul_apply, AlgHom.comp_apply, g.algHom_frobenius,
      f.algHom_frobenius], Units.map (f.algHom : q.ring →* p.ring) g.unit * f.unit⟩
  id_comp f := Hom.ext rfl (zero_add _) (mul_one _)
  comp_id {p q} f := Hom.ext rfl (add_zero _) ((congrArg (· * f.unit)
    (map_one (Units.map (f.algHom : q.ring →* p.ring)))).trans (one_mul _))
  assoc {p q r s} f g h := Hom.ext rfl (add_assoc ..) ((mul_assoc ..).symm.trans
    (congrArg (· * f.unit) (map_mul (Units.map (f.algHom : q.ring →* p.ring))
      (Units.map (g.algHom : r.ring →* q.ring) h.unit) g.unit).symm))

variable {p q r : LineChart k F}

/-- The map of the units of the algebras. -/
def unitsMap (f : p ⟶ q) : Additive q.ringˣ →+ Additive p.ringˣ :=
  (Units.map (Hom.algHom f : q.ring →* p.ring)).toAdditive

/-- The map of Laurent polynomials. -/
def laurentMap (f : p ⟶ q) : q.ring[T;T⁻¹] →ₐ[k] p.ring[T;T⁻¹] :=
  laurentLift ((IsScalarTower.toAlgHom k p.ring p.ring[T;T⁻¹]).comp (Hom.algHom f))
    (Units.map (IsScalarTower.toAlgHom k p.ring p.ring[T;T⁻¹] : p.ring →* _) (Hom.unit f) *
      laurentUnit p.ring)

theorem laurentMap_C (f : p ⟶ q) (a : q.ring) :
    laurentMap f (LaurentPolynomial.C a) = LaurentPolynomial.C (Hom.algHom f a) :=
  laurentLift_C _ _ a

theorem map_laurentMap (f : p ⟶ q) :
    Units.map (laurentMap f : q.ring[T;T⁻¹] →* p.ring[T;T⁻¹]) (laurentUnit q.ring) =
      Units.map (IsScalarTower.toAlgHom k p.ring p.ring[T;T⁻¹] : p.ring →* _) (Hom.unit f) *
        laurentUnit p.ring :=
  map_laurentLift _ _

theorem laurentMap_id (p : LineChart k F) : laurentMap (𝟙 p) = .id k _ :=
  laurent_hom_ext (laurentMap_C _) ((map_laurentMap _).trans
    ((congrArg (· * _) (map_one _)).trans (one_mul _)))

theorem laurentMap_comp (f : p ⟶ q) (g : q ⟶ r) :
    laurentMap (f ≫ g) = (laurentMap f).comp (laurentMap g) := by
  refine laurent_hom_ext (fun a ↦ ?_) ?_
  · rw [laurentMap_C, AlgHom.comp_apply, laurentMap_C, laurentMap_C]
    rfl
  · have h : Units.map (laurentMap f : q.ring[T;T⁻¹] →* p.ring[T;T⁻¹])
        (Units.map (IsScalarTower.toAlgHom k q.ring q.ring[T;T⁻¹] : q.ring →* _) (Hom.unit g)) =
          Units.map (IsScalarTower.toAlgHom k p.ring p.ring[T;T⁻¹] : p.ring →* _)
            (Units.map (Hom.algHom f : q.ring →* p.ring) (Hom.unit g)) :=
      Units.ext (laurentMap_C f _)
    refine (map_laurentMap (f ≫ g)).trans (Eq.trans ?_ (congrArg
      (Units.map (laurentMap f : q.ring[T;T⁻¹] →* p.ring[T;T⁻¹])) (map_laurentMap g)).symm)
    rw [map_mul, h, map_laurentMap f, ← mul_assoc]
    exact congrArg (· * _) (map_mul _ _ _)

variable (k F) in
/-- The units of an algebra. -/
def units : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj q := .of ℤ (Additive q.unop.ringˣ)
  map f := ModuleCat.ofHom (unitsMap f.unop).toIntLinearMap

variable (k F) in
/-- The products of units with powers of the coordinate of the line bundle. -/
def homogeneousUnits : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj q := .of ℤ (Additive q.unop.ringˣ × ℤ)
  map f := ModuleCat.ofHom (((unitsMap f.unop).coprod
    (zmultiplesHom _ (.ofMul (Hom.unit f.unop)))).prod (.snd _ ℤ)).toIntLinearMap
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun (a, j) ↦ Prod.ext
    ((congrArg (a + ·) (smul_zero j)).trans (add_zero a)) rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun (a, j) ↦ Prod.ext (by
    change unitsMap (g.unop ≫ f.unop) a + j • Additive.ofMul (Hom.unit (g.unop ≫ f.unop)) =
      unitsMap g.unop (unitsMap f.unop a + j • .ofMul (Hom.unit f.unop)) +
        j • .ofMul (Hom.unit g.unop)
    rw [map_add, map_zsmul, add_assoc]
    exact congrArg (unitsMap g.unop (unitsMap f.unop a) + ·) (zsmul_add _ _ j)) rfl

/-- The units among the homogeneous units. -/
def unitsι : units k F ⟶ homogeneousUnits k F where
  app _ := ModuleCat.ofHom (AddMonoidHom.inl _ ℤ).toIntLinearMap
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Prod.ext
    ((congrArg _ (zero_smul ℤ _)).trans (add_zero _)).symm rfl

/-- The power of the coordinate. -/
def degree : homogeneousUnits k F ⟶ (Functor.const _).obj (.of ℤ ℤ) where
  app q := ModuleCat.ofHom (AddMonoidHom.snd _ ℤ).toIntLinearMap

section Resolution

variable (J : UnitsResolution.{0, 0} k)

variable (F) in
/-- The resolution of the units in degree zero, on the line bundle without its zero section. -/
def resolution : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj q := .of ℤ (J.obj 0 q.unop.ring[T;T⁻¹])
  map f := ModuleCat.ofHom (J.map 0 (laurentMap f.unop)).toIntLinearMap
  map_id q := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (J.map 0 · x) (laurentMap_id q.unop)).trans (J.map_id 0 x)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (J.map 0 · x) (laurentMap_comp g.unop f.unop)).trans (J.map_comp 0 _ _ x)

/-- The homogeneous units in the resolution. -/
def augmentation : homogeneousUnits k F ⟶ resolution F J where
  app q := ModuleCat.ofHom (((J.ε _).comp (Units.map (IsScalarTower.toAlgHom k q.unop.ring
    q.unop.ring[T;T⁻¹] : q.unop.ring →* _)).toAdditive).coprod
      (zmultiplesHom _ (J.ε _ (.ofMul (laurentUnit q.unop.ring))))).toIntLinearMap
  naturality q p f := ModuleCat.hom_ext <| LinearMap.ext fun (a, j) ↦ by
    have h (a : q.unop.ringˣ) : J.map 0 (laurentMap f.unop) (J.ε _ (.ofMul
        (Units.map (IsScalarTower.toAlgHom k q.unop.ring q.unop.ring[T;T⁻¹] : q.unop.ring →* _)
          a))) = J.ε _ (.ofMul (Units.map (IsScalarTower.toAlgHom k p.unop.ring
            p.unop.ring[T;T⁻¹] : p.unop.ring →* _) (unitsMap f.unop (.ofMul a)).toMul)) :=
      (J.map_ε _ _).trans (congrArg (fun u ↦ J.ε _ (.ofMul u)) (Units.ext (laurentMap_C f.unop _)))
    have h' := (J.map_ε (laurentMap f.unop) (laurentUnit q.unop.ring)).trans
      (congrArg (fun u ↦ J.ε _ (.ofMul u)) (map_laurentMap f.unop))
    let c := (Units.map (IsScalarTower.toAlgHom k p.unop.ring p.unop.ring[T;T⁻¹] :
      p.unop.ring →* p.unop.ring[T;T⁻¹])).toAdditive
    refine Eq.trans ?_ ((map_add (J.map 0 (laurentMap f.unop)) _ _).trans (congrArg₂ (· + ·)
      (h a.toMul) ((map_zsmul (J.map 0 (laurentMap f.unop)) j _).trans (congrArg (j • ·) h')))).symm
    change J.ε _ (c (unitsMap f.unop a + j • .ofMul (Hom.unit f.unop))) + j • J.ε _ _ =
      J.ε _ (c (unitsMap f.unop a)) + j • J.ε _ (c (.ofMul (Hom.unit f.unop)) +
        .ofMul (laurentUnit p.unop.ring))
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, smul_add, add_assoc]

end Resolution

section Constants

variable (k F) in
/-- The units of the field of constants. -/
def fieldUnits : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj _ := .of ℤ (Additive Fˣ)
  map f := ModuleCat.ofHom (Units.map ((Chart.frobenius k F ^ (-Hom.power f.unop) : F ≃ₐ[k] F) :
    F →* F)).toAdditive.toIntLinearMap
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Units.ext rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Units.ext <| by
    change (Chart.frobenius k F ^ (-(Hom.power g.unop + Hom.power f.unop))) _ = _
    rw [neg_add, zpow_add]
    rfl

/-- The constants among the units. -/
def fieldUnitsι : fieldUnits k F ⟶ units k F where
  app q := ModuleCat.ofHom
    (Units.map (algebraMap F q.unop.ring : F →* q.unop.ring)).toAdditive.toIntLinearMap
  naturality _ p f := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Units.ext <| by
    refine (f.unop.algHom_frobenius _).symm.trans
      (congrArg (fun x ↦ Hom.algHom f.unop (algebraMap F _ x)) (?_ : _ = c.toMul.val))
    change (Chart.frobenius k F ^ Hom.power f.unop * Chart.frobenius k F ^ (-Hom.power f.unop))
      c.toMul.val = _
    rw [← zpow_add, add_neg_cancel, zpow_zero]
    rfl

variable (k F) (ℓ : ℕ)

/-- The systems of roots of the units of the field whose order is a power of `ℓ`. -/
def fieldRoots : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  rootPresheaf ℓ (torsionPresheafι ℓ (fieldUnits k F))

variable {k F}

/-- The roots of unity in the field, as units of an algebra. -/
def fieldRootsπ : fieldRoots k F ℓ ⟶ torsionPresheaf ℓ (units k F) where
  app q := ModuleCat.ofHom (((fieldUnitsι.app q).hom.restrict (powerTorsion_le_comap ℓ _)) ∘ₗ
    ((rootPresheafπ ℓ (torsionPresheafι ℓ (fieldUnits k F))).app q).hom)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext
    (ConcreteCategory.congr_hom (fieldUnitsι.naturality f) x.1.2.1)

variable [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (k F) in
/-- The twist of the `ℓ`-adic integers by the roots of unity. -/
def tateTwist : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj _ := .of ℤ ℤ_[ℓ]
  map f := ModuleCat.ofHom (AddMonoidHom.mulLeft
    (((isUnit_natCard k ℓ).unit ^ (-Hom.power f.unop) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).toIntLinearMap
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext one_mul
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
    change (((isUnit_natCard k ℓ).unit ^ (-(Hom.power g.unop + Hom.power f.unop)) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) * r = _
    rw [neg_add, zpow_add, Units.val_mul, mul_assoc]
    rfl

variable [IsAlgClosed F]

omit [Fintype k] [Algebra.IsAlgebraic k F] in
variable (k F) in
theorem nsmul_val_smul_rootOfUnity (r : ℤ_[ℓ]) (n : ℕ) :
    ℓ • (r • rootOfUnity k F ℓ (n + 1)).val = (r • rootOfUnity k F ℓ n).val := by
  refine Eq.trans ?_ (congrArg PowerTorsion.val ((map_smul (PowerTorsion.map n.le_succ (.id _)) r
    _).trans (congrArg (r • ·) (map_rootOfUnity k F ℓ n.le_succ))))
  rw [PowerTorsion.val_map, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one]
  rfl

/-- The systems of roots of one in the field. -/
def tateTwistι : tateTwist k F ℓ ⟶ fieldRoots k F ℓ where
  app _ := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun r := ⟨(fun n ↦ (r • rootOfUnity k F ℓ n).val, 0), nsmul_val_smul_rootOfUnity k F ℓ r,
        (one_smul ℕ _).symm.trans (PowerTorsion.pow_smul_val (r • rootOfUnity k F ℓ 0))⟩
      map_zero' := Subtype.ext (Prod.ext (funext fun n ↦
        congrArg PowerTorsion.val (zero_smul ℤ_[ℓ] (rootOfUnity k F ℓ n))) rfl)
      map_add' r r' := Subtype.ext (Prod.ext (funext fun n ↦
        congrArg PowerTorsion.val (add_smul r r' (rootOfUnity k F ℓ n))) (add_zero _).symm) })
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun (r : ℤ_[ℓ]) ↦ Subtype.ext (Prod.ext
    (funext fun n ↦ (congrArg PowerTorsion.val (mul_smul _ r (rootOfUnity k F ℓ n))).trans
      ((congrArg PowerTorsion.val (map_frobenius_zpow (-Hom.power f.unop)
        (r • rootOfUnity k F ℓ n))).symm.trans (PowerTorsion.val_map_rfl _ _)))
    (map_zero ((torsionPresheaf ℓ (fieldUnits k F)).map f).hom).symm)

end Constants

end LineChart

variable {k F} {S : QuotientStack k} (χ : Character S)

variable (F) in
/-- The charts of a stack as algebras with a line bundle. -/
def QuotientStack.Character.lineCharts : Chart S F ⥤ LineChart k F where
  obj p := ⟨p.ring⟩
  map f := LineChart.Hom.mk f.algHom f.power f.algHom_frobenius (χ.value _ f.translation)
  map_id _ := LineChart.Hom.ext rfl rfl (map_one _)
  map_comp _ _ := LineChart.Hom.ext rfl rfl
    ((map_mul (χ.value _) _ _).trans (congrArg (· * _) (χ.map_value _ _).symm))

end WebsterWilliamson
