import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinDirect
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# The Kummer sequence of a line bundle

On the line bundle of a character without its zero section, the coordinate is a unit. Its Kummer
class is a section of the torsion cocycles modulo the boundaries of torsion elements over the base.

## Main definitions

* `WebsterWilliamson.QuotientStack.Character.kummerQuotient`: the torsion cocycles of degree one
  modulo the boundaries of torsion elements.
* `WebsterWilliamson.QuotientStack.Character.kummerClass`: the class of a root of a unit.
* `WebsterWilliamson.QuotientStack.Character.coordinateClass`: the multiples of the class of the
  coordinate.
-/

open CategoryTheory Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Kummer

variable {k : Type} [CommRing k] (J : UnitsResolution.{0, 0} k) (ℓ m : ℕ) (R : Type)
  [CommRing R] [Algebra k R]

/-- The elements of degree zero whose product with `ℓ ^ m` is a unit. -/
def rootGroup : AddSubgroup (J.obj 0 R) := ((J.d 0 R).comp (nsmulAddMonoidHom (ℓ ^ m))).ker

variable {J ℓ m R}

theorem mem_rootGroup {v : J.obj 0 R} : v ∈ rootGroup J ℓ m R ↔ ∃ a, J.ε R a = ℓ ^ m • v :=
  J.d_eq_zero_iff _

theorem pow_smul_d {v : J.obj 0 R} (hv : v ∈ rootGroup J ℓ m R) : ℓ ^ m • J.d 0 R v = 0 :=
  (map_nsmul _ _ _).symm.trans hv

variable (J ℓ m R) in
/-- The Kummer cocycle of a root of a unit. -/
def kummerCocycle [Fact ℓ.Prime] :
    rootGroup J ℓ m R →+ LinearMap.ker (PowerTorsion.map (ℓ := ℓ) (le_refl m) (J.d 1 R)) where
  toFun v := ⟨.mk (J.d 0 R v) (pow_smul_d v.2), PowerTorsion.ext
    ((PowerTorsion.val_map_rfl _ _).trans (J.d_d _ _))⟩
  map_zero' := Subtype.ext (PowerTorsion.ext (map_zero (J.d 0 R)))
  map_add' v w := Subtype.ext (PowerTorsion.ext (map_add (J.d 0 R) v.1 w.1))

end Kummer

namespace QuotientStack.Character

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (χ : Character S) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)
  (J : UnitsResolution.{0, 0} k)

/-- The functions on a chart as functions on the chart over it. -/
def constantsHom : ChartAlgHom (𝟭 (Chart S F)) χ.charts where
  algHom q := χ.constants q
  level_eq _ := rfl
  power_eq _ := rfl
  algHom_comp f := (χ.laurentMap_constants f).symm

/-- The functions on a chart as functions on the chart over it, without equations. -/
def locusConstants (q : Chart S F) : q.locusRing ∅ →ₐ[k] (χ.chart q).locusRing ∅ :=
  χ.constantsHom.locusAlgHom q

variable (F) in
/-- The boundaries of torsion elements on the line bundle without its zero section. -/
def kummerDifferential :
    (adjointSections ℤ_[ℓ] χ.adjunction).obj (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u) ⟶
      (adjointSections ℤ_[ℓ] χ.adjunction).obj
        (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1) :=
  (adjointSections ℤ_[ℓ] χ.adjunction).map
    (kernelSheafLift (torsionDifferential_comp ∅ u J.toFlasqueComplex 0))

variable (F) in
/-- The torsion cocycles of degree one modulo the boundaries of torsion elements, on the line bundle
without its zero section. -/
def kummerQuotient : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  cokernel (χ.kummerDifferential F u J)

variable (F) in
/-- The class of a torsion cocycle. -/
def kummerProjection : (adjointSections ℤ_[ℓ] χ.adjunction).obj
    (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1) ⟶ χ.kummerQuotient F u J :=
  cokernel.π _

instance : Epi (χ.kummerProjection F u J) := coequalizer.π_epi

variable (F) in
theorem kummerDifferential_projection :
    χ.kummerDifferential F u J ≫ χ.kummerProjection F u J = 0 :=
  cokernel.condition _

variable {J} (q : Chart S F)

/-- The class of a torsion cocycle on the chart over a chart. -/
def cocycleClass : LinearMap.ker (PowerTorsion.map (ℓ := ℓ) (le_refl q.level)
    (J.d 1 ((χ.chart q).locusRing ∅))) →ₗ[ℤ_[ℓ]] (χ.kummerQuotient F u J).obj.obj (.op q) :=
  ((χ.kummerProjection F u J).hom.app (.op q)).hom

/-- The class of a root of a unit on the line bundle without its zero section. -/
def kummerClass : rootGroup J ℓ q.level ((χ.chart q).locusRing ∅) →+
    (χ.kummerQuotient F u J).obj.obj (.op q) :=
  (χ.cocycleClass u q).toAddMonoidHom.comp (kummerCocycle J ℓ q.level _)

variable {q}

theorem kummerClass_eq_zero_of_torsion {v : J.obj 0 ((χ.chart q).locusRing ∅)}
    (hv : ℓ ^ q.level • v = 0) :
    χ.kummerClass u q ⟨v, (congrArg (J.d 0 _) hv).trans (map_zero _)⟩ = 0 := by
  refine Eq.trans (congrArg (χ.cocycleClass u q) ?_)
    congr(($(χ.kummerDifferential_projection F u J)).hom.app (.op q) (PowerTorsion.mk v hv))
  exact Subtype.ext (PowerTorsion.ext
    (PowerTorsion.val_map_rfl (J.d 0 ((χ.chart q).locusRing ∅)) (PowerTorsion.mk v hv)).symm)

variable [NeZero (ℓ : k)]

/-- The torsion elements and cocycles of the base give the class zero. -/
theorem cyclesMap_kummerProjection : (⟨χ.constantsHom.cyclesMap J.toFlasqueComplex 1 u⟩ :
    torsionCycles S F ∅ u J.toFlasqueComplex 1 ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1)) ≫ χ.kummerProjection F u J = 0 := by
  have := (shortExact_torsionCycles S F ∅ u J 0).epi_g
  let d : torsionSheaf S F ∅ J.toFlasqueComplex 0 u ⟶ torsionCycles S F ∅ u J.toFlasqueComplex 1 :=
    kernelSheafLift (torsionDifferential_comp ∅ u J.toFlasqueComplex 0)
  let i : torsionSheaf S F ∅ J.toFlasqueComplex 0 u ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
    (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u) :=
      ⟨χ.constantsHom.torsionMap J.toFlasqueComplex 0 u⟩
  have : Epi d := this
  rw [← cancel_epi d, comp_zero, ← Category.assoc]
  have h : d ≫ (⟨χ.constantsHom.cyclesMap J.toFlasqueComplex 1 u⟩ :
    torsionCycles S F ∅ u J.toFlasqueComplex 1 ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1)) = i ≫ χ.kummerDifferential F u J := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ Subtype.ext ?_)))
    exact (χ.constantsHom.d_torsionApp J.toFlasqueComplex 0 p.unop x).symm
  rw [h, Category.assoc, kummerDifferential_projection, comp_zero]

theorem kummerClass_map {v : J.obj 0 (q.locusRing ∅)} (hv : v ∈ rootGroup J ℓ q.level _)
    (hv' : J.map 0 (χ.locusConstants q) v ∈ rootGroup J ℓ q.level _) :
    χ.kummerClass u q ⟨_, hv'⟩ = 0 := by
  refine Eq.trans (congrArg (χ.cocycleClass u q) ?_)
    congr(($(χ.cyclesMap_kummerProjection (F := F) (J := J) u)).hom.app (.op q)
      (kummerCocycle J ℓ q.level _ ⟨v, hv⟩))
  refine Subtype.ext (PowerTorsion.ext ?_)
  exact (J.d_map 0 _ _).trans (PowerTorsion.val_map_rfl
    (J.map 1 (χ.locusConstants q)) (PowerTorsion.mk (J.d 0 _ v) (pow_smul_d hv))).symm

/-- The class of the root of a unit of the base is zero. -/
theorem kummerClass_eq_zero {a : (q.locusRing ∅)ˣ}
    {v : rootGroup J ℓ q.level ((χ.chart q).locusRing ∅)} (hv : ℓ ^ q.level • v.1 =
      J.ε _ (.ofMul (Units.map (χ.locusConstants q : q.locusRing ∅ →* _) a))) :
    χ.kummerClass u q v = 0 := by
  obtain ⟨y, hy⟩ := J.exists_nsmul_eq (pow_ne_zero q.level (Fact.out : ℓ.Prime).ne_zero)
    (J.ε _ (.ofMul a))
  have hy₀ : y ∈ rootGroup J ℓ q.level _ := mem_rootGroup.2 ⟨_, hy.symm⟩
  have hy' : ℓ ^ q.level • J.map 0 (χ.locusConstants q) y = ℓ ^ q.level • v.1 := by
    rw [← map_nsmul, hy, hv, J.map_ε]
  have hy₁ : J.map 0 (χ.locusConstants q) y ∈ rootGroup J ℓ q.level _ :=
    mem_rootGroup.2 ⟨_, (hy'.trans hv).symm⟩
  have h₁ := χ.kummerClass_map u hy₀ hy₁
  have h₂ := χ.kummerClass_eq_zero_of_torsion u (q := q)
    (v := v.1 - J.map 0 (χ.locusConstants q) y) (by rw [smul_sub, hy', sub_self])
  have h₃ := map_add (χ.kummerClass u q) ⟨_, hy₁⟩ ⟨v.1 - J.map 0 (χ.locusConstants q) y,
    sub_mem v.2 hy₁⟩
  rw [h₁, h₂, add_zero] at h₃
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) h₃
  exact (add_sub_cancel _ _).symm

variable (q) in
/-- The coordinate of the line bundle on the chart over a chart. -/
def locusCoordinate : ((χ.chart q).locusRing ∅)ˣ :=
  Units.map (Ideal.Quotient.mk ((χ.chart q).locusIdeal ∅)).toMonoidHom (χ.coordinate q)

omit [Fintype k] [Algebra.IsAlgebraic k F] [NeZero (ℓ : k)] in
variable (J) (ℓ) (q) in
theorem exists_coordinateRoot : ∃ v : J.obj 0 ((χ.chart q).locusRing ∅),
    ℓ ^ q.level • v = J.ε _ (.ofMul (χ.locusCoordinate q)) :=
  J.exists_nsmul_eq (pow_ne_zero q.level (Fact.out : ℓ.Prime).ne_zero) _

variable (J) (ℓ) (q) in
/-- A root of the coordinate of the line bundle. -/
def coordinateRoot : rootGroup J ℓ q.level ((χ.chart q).locusRing ∅) :=
  ⟨(χ.exists_coordinateRoot ℓ J q).choose,
    mem_rootGroup.2 ⟨_, (χ.exists_coordinateRoot ℓ J q).choose_spec.symm⟩⟩

omit [Fintype k] [Algebra.IsAlgebraic k F] [NeZero (ℓ : k)] in
theorem pow_smul_coordinateRoot : ℓ ^ q.level • (χ.coordinateRoot ℓ J q).1 =
    J.ε _ (.ofMul (χ.locusCoordinate q)) :=
  (χ.exists_coordinateRoot ℓ J q).choose_spec

/-- The class of the root of a unit is given by the exponent of the coordinate. -/
theorem kummerClass_eq_zsmul {a : (q.locusRing ∅)ˣ} {n : ℤ}
    {v : rootGroup J ℓ q.level ((χ.chart q).locusRing ∅)} (hv : ℓ ^ q.level • v.1 =
      J.ε _ (.ofMul
        (Units.map (χ.locusConstants q : q.locusRing ∅ →* _) a * χ.locusCoordinate q ^ n))) :
    χ.kummerClass u q v = n • χ.kummerClass u q (χ.coordinateRoot ℓ J q) := by
  rw [← sub_eq_zero, ← map_zsmul, ← map_sub]
  refine χ.kummerClass_eq_zero u (a := a) ?_
  have h : (v - n • χ.coordinateRoot ℓ J q).1 = v.1 - n • (χ.coordinateRoot ℓ J q).1 := rfl
  rw [h, smul_sub, hv, smul_comm, pow_smul_coordinateRoot, ofMul_mul, ofMul_zpow, map_add,
    map_zsmul, add_sub_cancel_right]

variable {p : Chart S F} (f : p ⟶ q)

omit [Fact ℓ.Prime] [NeZero (ℓ : k)] in
theorem restrict_mem_rootGroup {v : J.obj 0 ((χ.chart q).locusRing ∅)}
    (hv : v ∈ rootGroup J ℓ q.level _) : ℓ ^ (q.level - p.level) •
      J.map 0 (Chart.locusAlgHom ∅ (χ.chartHom f)) v ∈ rootGroup J ℓ p.level _ := by
  obtain ⟨a, ha⟩ := mem_rootGroup.1 hv
  refine mem_rootGroup.2
    ⟨.ofMul (Units.map (Chart.locusAlgHom ∅ (χ.chartHom f) : _ →* _) a.toMul), ?_⟩
  rw [← J.map_ε, ofMul_toMul, ha, smul_smul, ← pow_add, Nat.add_sub_cancel' f.level_le, map_nsmul]

omit [NeZero (ℓ : k)] in
theorem map_kummerClass (v : rootGroup J ℓ q.level ((χ.chart q).locusRing ∅)) :
    (χ.kummerQuotient F u J).obj.map f.op (χ.kummerClass u q v) =
      ((u ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • χ.kummerClass u p ⟨_, χ.restrict_mem_rootGroup f v.2⟩ := by
  refine (NatTrans.naturality_apply (χ.kummerProjection F u J).hom f.op
    (kummerCocycle J ℓ q.level _ v)).symm.trans ?_
  refine Eq.trans (congrArg (χ.cocycleClass u p) ?_) (map_smul (χ.cocycleClass u p) _ _)
  have key : PowerTorsion.map f.level_le (J.map 1 (Chart.locusAlgHom ∅ (χ.chartHom f)))
      (kummerCocycle J ℓ q.level _ v).1 =
        (kummerCocycle J ℓ p.level _ ⟨_, χ.restrict_mem_rootGroup f v.2⟩).1 :=
    PowerTorsion.ext ((PowerTorsion.val_map _ _ _).trans
      ((congrArg (ℓ ^ (q.level - p.level) • ·) (J.d_map 0 _ _).symm).trans
        (map_nsmul (J.d 0 _) _ _).symm))
  exact Subtype.ext (congrArg (((u ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ·) key)

theorem map_locusCoordinate : Units.map (Chart.locusAlgHom ∅ (χ.chartHom f)).toRingHom.toMonoidHom
    (χ.locusCoordinate q) = Units.map (χ.locusConstants p).toRingHom.toMonoidHom
      (Units.map (Ideal.Quotient.mk (p.locusIdeal ∅)).toMonoidHom (χ.value _ f.translation)) *
        χ.locusCoordinate p := by
  have h := congrArg (Units.map (Ideal.Quotient.mk ((χ.chart p).locusIdeal ∅)).toMonoidHom)
    (χ.map_laurentMap_coordinate f)
  rw [map_mul, ← χ.map_value] at h
  exact h

/-- The class of the coordinate is compatible with restrictions. -/
theorem map_kummerClass_coordinateRoot :
    (χ.kummerQuotient F u J).obj.map f.op (χ.kummerClass u q (χ.coordinateRoot ℓ J q)) =
      ((u ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • χ.kummerClass u p (χ.coordinateRoot ℓ J p) := by
  rw [map_kummerClass, χ.kummerClass_eq_zsmul u (n := 1)
    (a := Units.map (Ideal.Quotient.mk (p.locusIdeal ∅)).toMonoidHom (χ.value _ f.translation)),
    one_zsmul]
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' f.level_le, ← map_nsmul, pow_smul_coordinateRoot,
    J.map_ε, zpow_one]
  exact congrArg (fun a ↦ J.ε _ (.ofMul a)) (χ.map_locusCoordinate f)

variable (J) in
/-- The multiples of the class of the coordinate. -/
def multiplesClass (q : Chart S F) : (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level) →ₗ[ℤ_[ℓ]]
    (χ.kummerQuotient F u J).obj.obj (.op q) :=
  Submodule.liftQ _ (.toSpanSingleton ℤ_[ℓ] _ (χ.kummerClass u q (χ.coordinateRoot ℓ J q)))
    fun r hr ↦ by
      rw [Ideal.span_singleton_pow] at hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, ← map_nsmul]
      have h : kummerCocycle J ℓ q.level _ (ℓ ^ q.level • χ.coordinateRoot ℓ J q) = 0 :=
        Subtype.ext (PowerTorsion.ext (χ.coordinateRoot ℓ J q).2)
      exact (congrArg (c • ·) ((congrArg (χ.cocycleClass u q) h).trans (map_zero _))).trans
        (smul_zero c)

variable (J) in
/-- The multiples of the class of the coordinate, as a map from the constant functions. -/
def coordinateClass : constantPresheaf S F (localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])}))) (scalarAut _ u) ⟶
      (χ.kummerQuotient F u J).obj where
  app q := ModuleCat.ofHom (χ.multiplesClass u J q.unop)
  naturality q p f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (congrArg (χ.multiplesClass u J p.unop) (valueMap_scalarAut_mk f.unop u r)).trans ?_
    refine (map_smul (χ.multiplesClass u J p.unop) _ _).trans ?_
    refine Eq.trans ?_ (map_smul ((χ.kummerQuotient F u J).obj.map f).hom r _).symm
    refine Eq.trans ?_ (congrArg (r • ·) (χ.map_kummerClass_coordinateRoot u f.unop).symm)
    exact smul_comm _ r _

end QuotientStack.Character

end WebsterWilliamson
