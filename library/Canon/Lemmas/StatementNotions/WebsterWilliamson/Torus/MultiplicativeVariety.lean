import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseScheme
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Algebraic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Residue

/-!
# The cohomology of the multiplicative group

A line bundle over a point, without its zero section, has cohomology in the degrees zero and one.
The Frobenius automorphism acts on the degree `n` as `q ^ n`. An example is the multiplicative
group, as a variety.

## Main definitions

* `WebsterWilliamson.multiplicativeVariety`: the multiplicative group, as a variety.

## Main results

* `WebsterWilliamson.QuotientStack.IsPoint.exists_hypercohomology_puncture_equiv`: the degrees zero
  and one.
* `WebsterWilliamson.QuotientStack.IsPoint.subsingleton_hypercohomology_puncture`:
  the other degrees.
-/

universe w

open CategoryTheory Abelian LaurentPolynomial StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The restriction of torsion elements of a divisible group is surjective, if the functions
extend. -/
theorem surjective_torsionRestriction (J : UnitsResolution.{0, 0} k) (n : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]
    (u : ℤ_[ℓ]ˣ) {Z : Set (SemiInvariant S)} {p q : Chart S F} {f : p ⟶ q} (hf : f.power = 0)
    {g : p.locusRing Z →ₐ[k] q.locusRing Z} (hg : (Chart.locusAlgHom Z f).comp g = AlgHom.id k _) :
    Function.Surjective (torsionRestriction Z J.toFlasqueComplex n u f) := fun x ↦ by
  obtain ⟨y, hy⟩ := J.exists_nsmul_eq
    (pow_ne_zero (q.level - p.level) (Fact.out : ℓ.Prime).ne_zero) x.val
  refine ⟨.mk (J.map n g y) ?_, PowerTorsion.ext ?_⟩
  · have h := x.pow_smul_val
    rw [← hy, smul_smul, ← pow_add, Nat.add_sub_cancel' f.level_le] at h
    rw [← map_nsmul, h, map_zero]
  · rw [torsionRestriction, hf, zpow_zero, Units.val_one, one_smul, PowerTorsion.val_map,
      PowerTorsion.val_mk, ← J.map_comp, hg, J.map_id, hy]

namespace IsPoint

open Charts

variable (hS : S.IsPoint) (χ : Character S)

theorem algHom_toChart (m : ℕ) :
    (hS.toChart (hS.chart F m) 0 m.le_succ).algHom = AlgHom.id k F :=
  AlgHom.ext fun _ ↦ rfl

theorem translation_toChart (m : ℕ) :
    (hS.toChart (hS.chart F m) 0 m.le_succ).translation = 1 := by
  refine hS.group_ext (x := (hS.chart F m).point)
    ((hS.toChart (hS.chart F m) 0 m.le_succ).translation_smul.trans ?_)
  rw [one_smul]
  exact (congrArg (mapPoint · _) (hS.algHom_toChart m)).trans (mapPoint_id _)

theorem laurentMap_toChart (m : ℕ) :
    χ.laurentMap (hS.toChart (hS.chart F m) 0 m.le_succ) =
      AlgHom.id k (χ.chart (hS.chart F m)).ring := by
  refine χ.chart_hom_ext ((χ.laurentMap_constants _).trans (congrArg _ (hS.algHom_toChart m)))
    ((χ.map_laurentMap_coordinate _).trans ?_)
  rw [hS.translation_toChart, map_one, map_one, one_mul]
  exact congr($(Units.map_id _) _).symm

theorem locusAlgHom_toChart (m : ℕ) :
    Chart.locusAlgHom ∅ (χ.chartHom (hS.toChart (hS.chart F m) 0 m.le_succ)) =
      AlgHom.id k ((χ.chart (hS.chart F m)).locusRing ∅) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦
    congrArg (Ideal.Quotient.mk _) congr($(hS.laurentMap_toChart χ m) x))

variable (J : UnitsResolution.{0, 0} k) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

theorem surjective_transition_torsionSheaf (m : ℕ) : Function.Surjective (hS.transition
    ((adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u)) m.le_succ) :=
  surjective_torsionRestriction J 0 u (f := χ.chartHom (hS.toChart (hS.chart F m) 0 m.le_succ)) rfl
    (g := AlgHom.id k ((χ.chart (hS.chart F m)).locusRing ∅))
    ((AlgHom.comp_id _).trans (hS.locusAlgHom_toChart χ m))

variable [IsAlgClosed F]

include hS

section Ext

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The torsion sheaves have no cohomology on the line bundle without its zero section. -/
theorem ext_adjointSections_torsionSheaf_eq_zero (n : ℕ)
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      ((adjointSections ℤ_[ℓ] χ.adjunction).obj
        (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u)) (n + 1)) : x = 0 :=
  hS.ext_eq_zero (hS.surjective_transition_torsionSheaf χ J u) n x

theorem ext_inverseImage_torsionSheaf_eq_zero
    (x : Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
      ((inverseImage χ.isSmooth_projection ℤ_[ℓ]).obj (regularSheaf S F ℓ))
        (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u) 1) : x = 0 := by
  let adj := adjointSectionsAdjunction (F := F) ℤ_[ℓ] χ.adjunction
  obtain ⟨y, rfl⟩ := (bijective_pullExt (adj := adj) isSeparating_freeYoneda (.of_eq_zero (by
    rintro _ ⟨q⟩ n x
    exact QuotientStack.ext_inverseImage_torsionSheaf_eq_zero χ.adjunction x)) _ 1).2 x
  exact (congrArg _ (hS.ext_adjointSections_torsionSheaf_eq_zero χ J u 0 y)).trans (map_zero _)

variable [NeZero (ℓ : k)]

theorem ext_adjointSections_torsionCycles_eq_zero (b : ℤ) (n : ℕ)
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      ((adjointSections ℤ_[ℓ] χ.adjunction).obj (torsionCycles χ.puncture F ∅
        ((isUnit_natCard k ℓ).unit ^ (1 - b)) J.toFlasqueComplex 0)) (n + 1)) : x = 0 := by
  let e := asIso (χ.constantRoots (F := F) J ℓ b)
  have hx := hS.ext_eq_zero (hS.surjective_transition_constantSheaf b) n
    (x.comp (Ext.mk₀ e.inv) (add_zero _))
  simpa using congrArg (fun y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (regularSheaf S F ℓ) _ (n + 1) ↦ y.comp (Ext.mk₀ e.hom) (add_zero _)) hx

/-- In degree one the cohomology of a line bundle over a point, without its zero section, is a
line. -/
theorem nonempty_ext_puncture_equiv {b b' : ℤ} (h : b + 1 = b') :
    Nonempty (Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
      (regularSheaf χ.puncture F ℓ) (constantSheaf F ℓ ∅ b') 1 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) ∧
    ∀ x : Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
        (regularSheaf χ.puncture F ℓ) (constantSheaf F ℓ ∅ b') 1,
      (Ext.mk₀ (regularEnd F ℓ χ.puncture)).comp x (zero_add 1) = (twistUnit k ℓ b).1 • x := by
  obtain ⟨J⟩ := exists_unitsResolution k
  let u := (isUnit_natCard k ℓ).unit ^ (1 - b')
  have hX := shortExact_torsionCycles χ.puncture F ∅ u J 0
  let E := TwoExtension.direct (adjointSectionsAdjunction (F := F) ℤ_[ℓ] χ.adjunction) hX
  have h₀ (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      E.Q 1) : x = 0 := by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ E.shortExact_left x rfl
      (hS.ext_adjointSections_torsionCycles_eq_zero χ J b' 1 _)
    exact (congrArg (Ext.comp · _ _) (hS.ext_adjointSections_torsionSheaf_eq_zero χ J u 0 y)).trans
      (Ext.zero_comp ..)
  obtain ⟨e, he⟩ := exists_residue ℤ_[ℓ] hX
    (hS.ext_inverseImage_torsionSheaf_eq_zero χ J u)
    (hS.ext_adjointSections_torsionCycles_eq_zero χ J b' 0) h₀
  let e₁ := extCongr (A := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ]
    (regularIso F χ.isSmooth_projection ℓ).symm
      (asIso (cocycleFunction (S := χ.puncture) F ℓ ∅ J b')).symm 1
  let e₂ := Linear.homCongr (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ]
    (Iso.refl (regularSheaf S F ℓ)) (χ.kummerIso (F := F) J ℓ h).symm
  have h₁ := extCongr_mk₀_comp (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
    ℤ_[ℓ] (e := (regularIso F χ.isSmooth_projection ℓ).symm)
    (asIso (cocycleFunction (S := χ.puncture) F ℓ ∅ J b')).symm (n := 1)
    (u := regularEnd F ℓ χ.puncture)
    (u' := (inverseImage χ.isSmooth_projection ℤ_[ℓ]).map (regularEnd F ℓ S)) rfl
  have h₂ (y) : e₂ (regularEnd F ℓ S ≫ y) = (twistUnit k ℓ b).1 • e₂ y := by
    refine Eq.trans ?_ (hS.valueEnd_comp b (e₂ y))
    simp only [e₂, Linear.homCongr_apply, Category.assoc, Iso.refl_inv, Category.id_comp]
    rfl
  let e' := e₁ ≪≫ₗ e ≪≫ₗ e₂
  exact ⟨⟨e' ≪≫ₗ (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[ℓ] _ (unitSection ℓ S F b))
    (hS.bijective_smul_unitSection b)).symm⟩, fun x ↦ e'.injective <|
      (congrArg (fun y ↦ e₂ (e y)) (h₁ x)).trans ((congrArg e₂ (he _ _)).trans
        ((h₂ _).trans (map_smul e' _ _).symm))⟩

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The maps from the regular sheaf to a constant sheaf are the multiples of the unit section. -/
theorem bijective_smul_unitSection_puncture (b : ℤ) :
    Function.Bijective fun c : ℤ_[ℓ] ↦ c • unitSection ℓ χ.puncture F b := by
  have (S : QuotientStack k) :=
    hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  let e := Iso.homCongr (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
    (regularIso F χ.isSmooth_projection ℓ) (constantIso F χ.isSmooth_projection ℓ b)
  exact e.bijective.comp ((c.bijective_map χ b _).comp (hS.bijective_smul_unitSection b))

/-- The cohomology of a line bundle over a point, without its zero section, vanishes from degree two
on. -/
theorem ext_puncture_eq_zero (b : ℤ) (n : ℕ)
    (x : Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
      (regularSheaf χ.puncture F ℓ) (constantSheaf F ℓ ∅ b) (n + 2)) : x = 0 := by
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  let e := extCongr (A := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ]
    (regularIso F χ.isSmooth_projection ℓ) (constantIso F χ.isSmooth_projection ℓ b) (n + 2)
  have h := (c.surjective_map_iff χ (sub_add_cancel b 1) (regularSheaf S F ℓ) (n + 1)).2
    fun y _ ↦ hS.ext_eq_zero (hS.surjective_transition_constantSheaf _) n y
  obtain ⟨y, hy⟩ := h (e.symm x)
  obtain rfl : y = 0 := hS.ext_eq_zero (hS.surjective_transition_constantSheaf _) (n + 1) y
  exact e.symm.map_eq_zero_iff.1 (hy.symm.trans (Ext.mapExactFunctor_zero ..))

/-- The cohomology of a line bundle over a point, without its zero section, in the degrees zero and
one. -/
theorem ext_puncture (b : ℤ) {n : ℕ} (hn : n < 2) :
    Nonempty (Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
      (regularSheaf χ.puncture F ℓ) (constantSheaf F ℓ ∅ b) n ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) ∧
    ∀ x : Ext (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
        (regularSheaf χ.puncture F ℓ) (constantSheaf F ℓ ∅ b) n,
      (Ext.mk₀ (regularEnd F ℓ χ.puncture)).comp x (zero_add n) =
        (twistUnit k ℓ (b - n)).1 • x := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [Nat.cast_zero, sub_zero]
    exact ext_zero_of_bijective (C := Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))
      (hS.bijective_smul_unitSection_puncture χ b) (valueEnd_comp_unitSection ℓ F b)
  · have h := hS.nonempty_ext_puncture_equiv χ (F := F) (ℓ := ℓ) (sub_add_cancel b 1)
    exact_mod_cast h

end Ext

variable [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The hypercohomology of a line bundle over a point, without its zero section, is a line in the
degrees `0` and `1`. The Frobenius automorphism acts on the degree `n` as `q ^ n`. -/
theorem exists_hypercohomology_puncture_equiv (b : ℤ) {n : ℕ} (hn : n < 2) :
    ∃ e : RegularCohomology K (S := χ.puncture)
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) n ≃ₗ[K] K,
      ∀ x, e (cohomologyFrobenius K _ n x) = (Nat.card k : K) ^ (n - b) * e x := by
  have (S : QuotientStack k) :=
    hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨⟨e⟩, he⟩ := hS.ext_puncture χ (ℓ := ℓ) (F := F) b hn
  obtain ⟨e, he⟩ := exists_hypercohomology_equiv_of_ext K e he
  refine ⟨e, fun x ↦ (he x).trans ?_⟩
  rw [algebraMap_twistUnit, neg_sub]

/-- The hypercohomology vanishes in the other degrees. -/
theorem subsingleton_hypercohomology_puncture (b : ℤ) {j : ℤ} (hj : j < 0 ∨ 1 < j) :
    Subsingleton (RegularCohomology K (S := χ.puncture)
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) j) := by
  obtain hj | hj := hj
  · exact subsingleton_hypercohomology_of_neg K hj
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n + 2 : ℕ) := ⟨(j - 2).toNat, by omega⟩
    have (S : QuotientStack k) :=
      hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    have := subsingleton_of_forall_eq _ (hS.ext_puncture_eq_zero χ (F := F) (ℓ := ℓ) b n)
    exact subsingleton_hypercohomology_of_ext K

end IsPoint

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson

open QuotientStack

variable (k : Type) [Field k]

/-- The multiplicative group as a variety, with the action of the trivial group: the trivial line
bundle on the point, without its zero section. -/
def multiplicativeVariety : QuotientStack k :=
  Character.puncture (S := basePoint k) ⟨fun _ _ _ ↦ 1, fun {_ _} _ _ _ _ _ _ ↦ map_one _⟩

instance : (multiplicativeVariety k).IsAlgebraic := by
  obtain ⟨h⟩ := nonempty_corepresentableBy_of_unique k
    (P := (multiplicativeVariety k).group ⋙ forget GrpCat) (fun _ ↦ ⟨PUnit.unit⟩)
      fun _ ↦ inferInstanceAs (Subsingleton PUnit)
  refine .of_corepresentableBy h (A := .of k k[T;T⁻¹])
    (corepresentableByOfExistsUnique (PUnit.unit, laurentUnit k) fun B (y : PUnit × Bˣ) ↦ ?_)
  let f : k[T;T⁻¹] →ₐ[k] B := laurentLift (Algebra.ofId k B) y.2
  have hf : Units.map (f : _ →* B) (laurentUnit k) = y.2 := map_laurentLift _ _
  refine ⟨CommAlgCat.ofHom f, Prod.ext rfl hf, fun g hg ↦ CommAlgCat.hom_ext ?_⟩
  exact laurent_hom_ext (fun a ↦ (g.hom.commutes a).trans (f.commutes a).symm)
    ((congrArg Prod.snd hg).trans hf.symm)

end WebsterWilliamson
