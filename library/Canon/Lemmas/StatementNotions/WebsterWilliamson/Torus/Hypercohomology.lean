import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExistence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ClassifyingStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Cohomology

/-!
# The hypercohomology of the classifying stack of the multiplicative group

## Main results

* `WebsterWilliamson.multiplicativeStack.exists_hypercohomology_equiv`: the hypercohomology is a
  line in every even degree, on which the Frobenius automorphism acts with a power of `q`.
* `WebsterWilliamson.multiplicativeStack.subsingleton_hypercohomology`: the other degrees.
-/

universe w w' v u

open CategoryTheory Abelian TensorProduct DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [HasDerivedCategory.{w'} A]
  {R : Type} [CommRing R] [Linear R A] {X Y : A} {n : ℕ}

theorem subsingleton_maps_of_ext (K : Type) [CommRing K] [Algebra R K] [Subsingleton (Ext X Y n)] :
    Subsingleton (Maps R K X ((singleFunctor A 0).obj Y) n) :=
  have : Subsingleton (ShiftedHom ((singleFunctor A 0).obj X) ((singleFunctor A 0).obj Y)
      (n : ℤ)) := Ext.homEquiv.symm.subsingleton
  inferInstance

/-- If a map acts on the extensions by a scalar, then it acts so on the maps. -/
theorem map_eq_smul_of_ext (K : Type) [CommRing K] [Algebra R K] {f : X ⟶ X} {r : R}
    (h : ∀ x : Ext X Y n, (Ext.mk₀ f).comp x (zero_add n) = r • x)
    (x : Maps R K X ((singleFunctor A 0).obj Y) n) :
    Maps.map f (𝟙 _) n x = algebraMap R K r • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul a x =>
    obtain ⟨x, rfl⟩ := (Ext.homLinearEquiv (R := R)).surjective x
    simp [Maps.map, Ext.singleFunctor_map_comp_hom, h]

/-- The maps of a degree in which the extensions are a line on which a map acts by a scalar. -/
theorem exists_maps_equiv_of_ext (K : Type) [CommRing K] [Algebra R K] {f : X ⟶ X} {r : R}
    (e : Ext X Y n ≃ₗ[R] R) (h : ∀ x : Ext X Y n, (Ext.mk₀ f).comp x (zero_add n) = r • x) :
    ∃ e : Maps R K X (Plus.ι.obj ((Plus.singleFunctor A 0).obj Y)) n ≃ₗ[K] K,
      ∀ x, e (LinearMap.baseChange K (Linear.leftComp R _ ((singleFunctor A 0).map f)) x) =
        algebraMap R K r * e x := by
  let e' : Maps R K X ((singleFunctor A 0).obj Y) n ≃ₗ[K] K :=
    ((Ext.homLinearEquiv.symm.trans e).baseChange R K _ _).trans (AlgebraTensorModule.rid R K K)
  refine ⟨e', fun x ↦ (congrArg e' (Eq.trans ?_ (map_eq_smul_of_ext K h x))).trans
    (map_smul e' _ x)⟩
  have h' : (LinearMap.baseChange K (Linear.leftComp R
      (((singleFunctor A 0).obj Y)⟦(n : ℤ)⟧) ((singleFunctor A 0).map f))) =
        Maps.map f (𝟙 ((singleFunctor A 0).obj Y)) (n : ℤ) := by
    ext g
    simp [Maps.map]
  exact LinearMap.congr_fun h' x

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

section Sheaf

variable {S : QuotientStack k}

variable (S F ℓ) in
/-- The Frobenius automorphism of the regular sheaf. -/
def regularEnd : regularSheaf S F ℓ ⟶ regularSheaf S F ℓ := valueEnd F (regularAut ℓ) ∅

/-- The Frobenius automorphism as a map of groups of maps. -/
theorem frobenius_eq_map (E : WeilComplex S F ℓ) (j : ℤ) (x : RegularCohomology K E j) :
    cohomologyFrobenius K E j x = Maps.map (regularEnd F ℓ S) (𝟙 _) j x := by
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c f =>
    change c ⊗ₜ[ℤ_[ℓ]] ((singleFunctor _ 0).map (regularEnd F ℓ S) ≫ f) = _
    simp [Maps.map]

variable {X : WeilSheaf S F ℤ_[ℓ]}
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {n : ℕ}

omit [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The hypercohomology of a sheaf vanishes in negative degrees. -/
theorem subsingleton_hypercohomology_of_neg {j : ℤ} (hj : j < 0) :
    Subsingleton (RegularCohomology K ((Plus.singleFunctor _ 0).obj X) j) :=
  have := subsingleton_shiftedHom (regularSheaf S F ℓ) X hj
  inferInstanceAs (Subsingleton (Maps ℤ_[ℓ] K (regularSheaf S F ℓ) ((singleFunctor _ 0).obj X) j))

theorem subsingleton_hypercohomology_of_ext [h : Subsingleton
    (Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) X n)] :
    Subsingleton (RegularCohomology K ((Plus.singleFunctor _ 0).obj X) n) :=
  subsingleton_maps_of_ext K

/-- The hypercohomology of a sheaf in a degree in which the extensions are a line. -/
theorem exists_hypercohomology_equiv_of_ext {u : ℤ_[ℓ]}
    (e : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) X n
      ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
    (h : ∀ x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) X n,
      (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularEnd F ℓ S)).comp x
        (zero_add n) = u • x) :
    ∃ e : RegularCohomology K ((Plus.singleFunctor _ 0).obj X) n ≃ₗ[K] K,
      ∀ x, e (cohomologyFrobenius K _ n x) = algebraMap ℤ_[ℓ] K u * e x :=
  exists_maps_equiv_of_ext (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) K e h

end Sheaf

theorem algebraMap_twistUnit [NeZero (ℓ : k)] (b : ℤ) :
    algebraMap ℤ_[ℓ] K (twistUnit k ℓ b) = (Nat.card k : K) ^ (-b) := by
  have := congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom)
    (isUnit_natCard k ℓ).unit (-b))
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this.trans (by simp)

namespace multiplicativeStack

/-- The homogeneous polynomials in one variable are the multiples of a monomial. -/
theorem bijective_coeff (R : Type*) [CommRing R] (n : ℕ) : Function.Bijective
    (MvPolynomial.lcoeff R (Finsupp.single () n) ∘ₗ
      (MvPolynomial.homogeneousSubmodule Unit R n).subtype) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ Subtype.ext (MvPolynomial.ext _ _ fun d ↦ ?_),
    fun r ↦ ⟨⟨MvPolynomial.monomial (Finsupp.single () n) r,
      MvPolynomial.isHomogeneous_monomial r (by simp)⟩, by simp⟩⟩
  by_cases hd : d.degree = n
  · obtain rfl : d = Finsupp.single () n := by
      ext
      simpa [Finsupp.degree_eq_sum] using hd
    exact hp
  · exact p.2.coeff_eq_zero hd

variable [IsAlgClosed F] [NeZero (ℓ : k)]

variable (k F) in
/-- The hypercohomology in an even degree is a line, on which the Frobenius automorphism acts with a
power of `q`. -/
theorem exists_hypercohomology_equiv (b : ℤ) (n : ℕ) :
    ∃ e : RegularCohomology K (S := multiplicativeStack k)
        ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) (2 * n : ℕ) ≃ₗ[K] K,
      ∀ x, e (cohomologyFrobenius K _ (2 * n : ℕ) x) = (Nat.card k : K) ^ (n - b) * e x := by
  have (S : QuotientStack k) :=
    hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + n := ⟨b - n, by ring⟩
  obtain ⟨v, hv, -⟩ := c.exists_values (isFrame k) (linearStack.origin _ k) b
  obtain ⟨e, he⟩ := exists_hypercohomology_equiv_of_ext K
    (((hv n).equiv one_ne_zero).trans (.ofBijective _ (bijective_coeff ℤ_[ℓ] n)))
    (c.valueEnd_comp (isFrame k) (linearStack.origin _ k))
  refine ⟨e, fun x ↦ (he x).trans ?_⟩
  rw [algebraMap_twistUnit, sub_add_cancel_right]

/-- The hypercohomology vanishes in odd and in negative degrees. -/
theorem subsingleton_hypercohomology (b : ℤ) {j : ℤ} (hj : j < 0 ∨ Odd j) :
    Subsingleton (RegularCohomology K (S := multiplicativeStack k)
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) j) := by
  obtain hj' | hj' := lt_or_ge j 0
  · exact subsingleton_hypercohomology_of_neg K hj'
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (2 * n + 1 : ℕ) := by
      obtain ⟨m, rfl⟩ := hj.resolve_left hj'.not_gt
      exact ⟨m.toNat, by omega⟩
    have (S : QuotientStack k) :=
      hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
    have := subsingleton_of_forall_eq _
      (c.eq_zero_of_odd (isFrame k) (linearStack.origin _ k) (b := b) (n := n))
    exact subsingleton_hypercohomology_of_ext K

end multiplicativeStack

end WebsterWilliamson
