import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicPrimes
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Derivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.OperatorTensor
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers

/-!
# Products of modules over the operators along a map of algebras

Let a smooth algebra map to another one.  A module over the differential operators of the second
algebra has a tensor product with one over those of the first, on which derivations act by the
Leibniz rule and the chain rule.  Along a smooth map generators of the second factor give generators
of the product.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.fieldOperator_smul_inverseImageUnit`: the chain rule.
* `SatakeTheory.IsRelativeProduct`: such products.
* `SatakeTheory.exists_relativeProducts`: products with inverse images.
* `SatakeTheory.IsRelativeProduct.span_eq_top`: generators.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace DerivedGeometry

/-- Derivations as differential operators. -/
def fieldOperator {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (d : Derivation k A A) :
    differentialOperators k A :=
  ⟨(d : A →ₗ[k] A), 1, Derivation.isDifferentialOperatorLE_one d⟩

/-- The operator of a combination of derivations. -/
theorem fieldOperator_sum_smul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (a : Fin n → A) (d : Fin n → Derivation k A A) : fieldOperator (∑ l, a l • d l) =
      ∑ l, (mulOperator (a l) : differentialOperators k A) * fieldOperator (d l) := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  exact (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := A) (M := A)) _ _) x).trans
    (Finset.sum_apply _ _ _)

namespace SmoothCrystals

attribute [local instance] functionsModule

/-- The differential operators are a projective module over the functions. -/
theorem projective_free (k R : Type u) [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R] :
    @Module.Projective R _ (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) _
      (functionsModule _) :=
  let P := ModuleCat.of (differentialOperators k R) (differentialOperators k R)
  letI : Module R P := functionsModule P
  let e : operators k R R ≃ₗ[R] P :=
    { toFun := fun P => ⟨P.1, (mem_operators k R R).1 P.2⟩
      invFun := fun P => ⟨P.1, (mem_operators k R R).2 P.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  .of_equiv e

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

/-- **The chain rule on inverse images.** -/
theorem fieldOperator_smul_inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R))
    {ι : Type*} [Fintype ι] {d : Derivation k S S} {b : ι → S} {D : ι → Derivation k R R}
    (h : ∀ r, d (algebraMap R S r) = ∑ i, b i * algebraMap R S (D i r)) (x : M) :
    fieldOperator d • inverseImageUnit S M x =
      ∑ i, b i • inverseImageUnit S M (fieldOperator (D i) • x) := by
  let E (i : ι) : operators k R R :=
    ⟨(D i : R →ₗ[k] R), (mem_operators k R R).2 (fieldOperator (D i)).2⟩
  have h' : postcompose k R S (fieldOperator d) ((1 : S) ⊗ₜ[R] oneOperator k R) =
      ∑ i, b i ⊗ₜ[R] E i := transfer_ext fun r => by
    rw [contract_postcompose, map_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ ((h r).trans (Finset.sum_congr rfl fun i _ =>
      (mul_comm _ _).trans (Algebra.smul_def (D i r) (b i)).symm))
    exact congrArg d (Algebra.algebraMap_eq_smul_one r).symm
  refine (inducedAction_tmul M (mulOperator_smul M) (fieldOperator d) 1 x).trans ?_
  rw [h', map_sum]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (inducedAction_mulOperator M
    (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] (fieldOperator (D i) • x))).symm
  rw [smul_tmul', smul_eq_mul, mul_one]
  rfl

end SmoothCrystals

end DerivedGeometry

open DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory

attribute [local instance] functionsModule

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- **Products of a module with one over the operators of another algebra** `A`, along a map from
`A`: the tensor product over `A`, on which derivations act by the Leibniz rule. -/
structure IsRelativeProduct (φ : A →ₐ[k] B) {M T : ModuleCat.{u} (differentialOperators k B)}
    {N : ModuleCat.{u} (differentialOperators k A)} (ℓ : M →+ N →+ T) : Prop where
  map_smul_left (b : B) (x : M) (y : N) : ℓ (b • x) y = b • ℓ x y
  map_smul_right (a : A) (x : M) (y : N) : ℓ x (a • y) = φ a • ℓ x y
  leibniz {n : ℕ} {d : Derivation k B B} {b : Fin n → B} {D : Fin n → Derivation k A A}
    (h : ∀ a, d (φ a) = ∑ i, b i * φ (D i a)) (x : M) (y : N) :
      fieldOperator d • ℓ x y =
        ℓ (fieldOperator d • x) y + ∑ i, b i • ℓ x (fieldOperator (D i) • y)
  exists_equiv : letI : Module A M := Module.compHom M φ.toRingHom
    ∃ e : M ⊗[A] N ≃+ T, ∀ x y, e (x ⊗ₜ y) = ℓ x y

section InverseImage

variable [Algebra.Smooth k A] [Algebra A B] [IsScalarTower k A B]
  {M T : ModuleCat.{u} (differentialOperators k B)} {N : ModuleCat.{u} (differentialOperators k A)}

theorem inverseImageUnit_smul (a : A) (y : N) :
    inverseImageUnit B N (a • y) = algebraMap A B a • inverseImageUnit B N y := by
  refine (inverseImageFunctions N).injective (Eq.trans ?_ (map_smul _ _ _).symm)
  exact (tmul_smul a (1 : B) y).trans (algebraMap_smul B a ((1 : B) ⊗ₜ[A] y)).symm

/-- Products with inverse images are products along the map of algebras. -/
theorem IsOperatorProduct.isRelativeProduct {π : M →+ (inverseImage k A B).obj N →+ T}
    (hπ : IsOperatorProduct π) :
    IsRelativeProduct (IsScalarTower.toAlgHom k A B) (π.compl₂ (inverseImageUnit B N)) where
  map_smul_left b x y := hπ.map_smul_left b x _
  map_smul_right a x y :=
    (congrArg (π x) (inverseImageUnit_smul a y)).trans (hπ.map_smul_right _ x _)
  leibniz {_ d b D} h x y := by
    refine (hπ.leibniz (P := fieldOperator d) (fun a b => d.leibniz a b) x _).trans
      (congrArg (π (fieldOperator d • x) (inverseImageUnit B N y) + ·) ?_)
    refine (congrArg (π x) (fieldOperator_smul_inverseImageUnit N h y)).trans
      ((map_sum (π x) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact hπ.map_smul_right (b i) x _
  exists_equiv := by
    let _ : Module A M := Module.compHom M (algebraMap A B)
    have : IsScalarTower A B M := ⟨fun a b x => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
    obtain ⟨f, hf⟩ := hπ.exists_equiv
    refine ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M N).symm.toAddEquiv.trans
      ((TensorProduct.congr (LinearEquiv.refl B M)
        (inverseImageFunctions N).symm).toAddEquiv.trans f), fun x y => ?_⟩
    exact hf x _

/-- The inverse image of a module that is projective over the functions. -/
theorem projective_inverseImage (h : Module.Projective A N) :
    Module.Projective B ((inverseImage k A B).obj N) :=
  .of_equiv (inverseImageFunctions N).symm

/-- Natural products with inverse images are natural products along the map of algebras. -/
theorem exists_relativeProducts {J 𝒜 : Type*} [Category* J] [Category* 𝒜]
    {μ : J ⥤ ModuleCat.{u} (differentialOperators k A)}
    {H : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k B)}
    {P : J × 𝒜 ⥤ ModuleCat.{u} (differentialOperators k B)}
    (h : ∃ τ : ∀ (j : J) (F : 𝒜), H.obj F →+ (μ ⋙ inverseImage k A B).obj j →+ P.obj (j, F),
      (∀ {j j' : J} (a : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x y,
        P.map ((a, g) : (j, F) ⟶ (j', F')) (τ j F x y) =
          τ j' F' (H.map g x) ((μ ⋙ inverseImage k A B).map a y)) ∧
      ∀ j F, IsOperatorProduct (τ j F)) :
    ∃ ℓ : ∀ (j : J) (F : 𝒜), H.obj F →+ μ.obj j →+ P.obj (j, F),
      (∀ {j j' : J} (a : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x (y : μ.obj j),
        P.map ((a, g) : (j, F) ⟶ (j', F')) (ℓ j F x y) = ℓ j' F' (H.map g x) (μ.map a y)) ∧
      ∀ j F, IsRelativeProduct (IsScalarTower.toAlgHom k A B) (ℓ j F) := by
  obtain ⟨τ, hτ, hτ'⟩ := h
  exact ⟨fun j F => (τ j F).compl₂ (inverseImageUnit B (μ.obj j)), fun a _ _ g x y => hτ a g x _,
    fun j F => (hτ' j F).isRelativeProduct⟩

end InverseImage

namespace IsRelativeProduct

variable {φ : A →ₐ[k] B} {M T : ModuleCat.{u} (differentialOperators k B)}
  {N : ModuleCat.{u} (differentialOperators k A)} {ℓ : M →+ N →+ T}

/-- The product is generated by the products of elements. -/
theorem closure_eq_top (h : IsRelativeProduct φ ℓ) :
    AddSubgroup.closure (⋃ x, Set.range (ℓ x)) = ⊤ := by
  let _ : Module A M := Module.compHom M φ.toRingHom
  obtain ⟨e, he⟩ := h.exists_equiv
  refine top_unique fun t _ => ?_
  obtain ⟨z, rfl⟩ := e.surjective t
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add z w hz hw => rw [map_add]; exact add_mem (hz trivial) (hw trivial)
  | tmul x y => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨x, y, (he x y).symm⟩)

/-- Derivations that vanish on the first algebra act on the other factor alone. -/
theorem fieldOperator_smul (h : IsRelativeProduct φ ℓ) {d : Derivation k B B}
    (hd : ∀ a, d (φ a) = 0) (x : M) (y : N) :
    fieldOperator d • ℓ x y = ℓ (fieldOperator d • x) y := by
  refine (h.leibniz (n := 0) (b := Fin.elim0) (D := Fin.elim0) (fun a => ?_) x y).trans ?_
  · rw [hd, Finset.univ_eq_empty, Finset.sum_empty]
  · rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- **Generators of products along a smooth map.** -/
theorem span_eq_top [CharZero k] [Algebra.Smooth k A] (hφ : φ.toRingHom.Smooth)
    (h : IsRelativeProduct φ ℓ) {Y : Set N}
    (hY : Submodule.span (differentialOperators k A) Y = ⊤) :
    Submodule.span (differentialOperators k B) (⋃ y ∈ Y, Set.range fun x => ℓ x y) = ⊤ := by
  let V := Submodule.span (differentialOperators k B) (⋃ y ∈ Y, Set.range fun x => ℓ x y)
  let Q : AddSubgroup N := ⨅ x, V.toAddSubgroup.comap (ℓ x)
  have hQ {y : N} : y ∈ Q ↔ ∀ x, ℓ x y ∈ V := AddSubgroup.mem_iInf
  have hmul (a : A) {y : N} (hy : y ∈ Q) : a • y ∈ Q := hQ.2 fun x => by
    rw [h.map_smul_right]
    exact V.smul_mem (mulOperator (φ a)) (hQ.1 hy x)
  have hD (D : Derivation k A A) {y : N} (hy : y ∈ Q) : fieldOperator D • y ∈ Q := by
    let _ := φ.toRingHom.toAlgebra
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
    have : Algebra.Smooth A B := hφ
    obtain ⟨D', hD'⟩ := exists_derivation_algebraMap (B := B) D
    refine hQ.2 fun x => ?_
    have h1 := h.leibniz (n := 1) (b := fun _ => 1) (D := fun _ => D)
      (fun a => (hD' a).trans (by rw [Fin.sum_univ_one, one_mul]; rfl)) x y
    rw [Fin.sum_univ_one, one_smul] at h1
    rw [eq_sub_of_add_eq' h1.symm]
    exact sub_mem (V.smul_mem _ (hQ.1 hy x)) (hQ.1 hy _)
  have : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hadj : derivationSubalgebra k A = differentialOperators k A :=
    adjoin_derivations_eq_of_smooth
  have key (P : Module.End k A) (hP : P ∈ derivationSubalgebra k A) :
      ∀ (hP' : P ∈ differentialOperators k A), ∀ y ∈ Q,
        (⟨P, hP'⟩ : differentialOperators k A) • y ∈ Q := by
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      rcases hP with ⟨a, rfl⟩ | ⟨D, rfl⟩
      · exact fun _ y hy => hmul a hy
      · exact fun _ y hy => hD D hy
    | algebraMap c =>
      intro hP' y hy
      have h1 : (⟨algebraMap k _ c, hP'⟩ : differentialOperators k A) =
          mulOperator (algebraMap k A c) :=
        Subtype.ext (LinearMap.ext fun a => Algebra.smul_def c a)
      rw [h1]
      exact hmul _ hy
    | add P P' hP hP' ih ih' =>
      intro _ y hy
      exact Set.mem_of_eq_of_mem (add_smul (⟨P, hadj.le hP⟩ : differentialOperators k A)
        ⟨P', hadj.le hP'⟩ y) (add_mem (ih _ y hy) (ih' _ y hy))
    | mul P P' hP hP' ih ih' =>
      intro _ y hy
      exact Set.mem_of_eq_of_mem (mul_smul (⟨P, hadj.le hP⟩ : differentialOperators k A)
        ⟨P', hadj.le hP'⟩ y) (ih _ _ (ih' _ y hy))
  have htop (y : N) : y ∈ Q := by
    let Q' : Submodule (differentialOperators k A) N :=
      { Q with smul_mem' := fun P y hy => key P.1 (hadj.ge P.2) P.2 y hy }
    have : Submodule.span (differentialOperators k A) Y ≤ Q' := Submodule.span_le.2 fun y hy =>
      hQ.2 fun x => Submodule.subset_span (Set.mem_biUnion hy ⟨x, rfl⟩)
    exact this (hY.ge trivial)
  refine Submodule.toAddSubgroup_injective (top_unique (h.closure_eq_top.ge.trans ?_))
  refine (AddSubgroup.closure_le _).2 (Set.iUnion_subset fun x => ?_)
  rintro _ ⟨y, rfl⟩
  exact hQ.1 (htop y) x

variable [CharZero k] {n : ℕ} (e : CoordinateSystem k B (Fin n))

/-- Fields along the fibres act on the other factor alone, in coordinates. -/
theorem sum_smul (h : IsRelativeProduct φ ℓ) {a : Fin n → B}
    (ha : ∀ s, ∑ l, a l * e.deriv l (φ s) = 0) (x : M) (y : N) :
    ℓ (∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • x) y =
      ∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • ℓ x y := by
  let d := ∑ l, a l • e.deriv l
  have hd {N : ModuleCat.{u} (differentialOperators k B)} (z : N) :
      ∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • z =
        fieldOperator d • z := by
    rw [fieldOperator_sum_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ z).symm
  rw [hd, hd]
  refine (h.fieldOperator_smul (fun s => Eq.trans ?_ (ha s)) x y).symm
  exact (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := B) (M := B)) _ _)
    (φ s)).trans (Finset.sum_apply _ _ _)

end IsRelativeProduct

end SatakeTheory

end
