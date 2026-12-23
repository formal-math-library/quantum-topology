/-
The quotient of a category of representations of the restricted quantum group by its negligible
morphisms: recognition as a fusion category.
-/
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.QuotientBiproduct
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.SphericalClass
import Canon.Lemmas.Tilting.TiltingIso

/-!
# The semisimple quotient of the tilting modules

Let `P` be a class of finite-dimensional representations of the restricted quantum group of a
Cartan datum of finite type, at a unit `ζ` of an algebraically closed field `k` of
characteristic zero, that is closed under tensor products, duals, direct sums and direct
summands and whose pivotal structure is spherical, such as the class of tilting modules.  In
the quotient `Q` of `P` by the negligible morphisms a morphism between the classes of two
indecomposable members of `P` is zero or an isomorphism, and every object is a finite direct
sum of such classes.

* `Hopf.FDRep.isIso_of_not_isNilpotent_comp`: a morphism `f` between indecomposable
  representations with a composite `f ≫ g` that is not nilpotent is an isomorphism.
* `QuantumGroup.RestrictedUq.isIso_of_isIndecomposableClass`: the classes of the indecomposable
  members of `P` form a Schur class of `Q`.
* `QuantumGroup.RestrictedUq.isFusion_quotient_negligible_of_finite`: if up to isomorphism
  finitely many indecomposable members of `P` have a nonzero dimension, `Q` is a fusion
  category.
* `QuantumGroup.RestrictedUq.simple_quotientFunctor_obj`,
  `QuantumGroup.RestrictedUq.exists_iso_quotientFunctor_obj_of_simple`: the simple objects of
  `Q` are the classes of the indecomposable members of `P` of nonzero dimension.
* `Tilting.isFusion_quotient_negligible_of_finite`, `Tilting.simple_quotient_obj`,
  `Tilting.nonempty_iso_of_nonempty_iso_quotient_obj`,
  `Tilting.exists_iso_quotient_obj_of_simple`: the same for the tilting modules, which have
  direct sums and direct summands, once they are closed under tensor products and duals and
  spherical (`Tilting.isSpherical_isTilting` over the complex numbers).
-/

universe u v

namespace Hopf.FDRep

open CategoryTheory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- Let `M` and `N` be representations whose only idempotent endomorphisms are `0` and the
identity, with `M` not zero.  A morphism `f : M ⟶ N` with a composite `f ≫ g : M ⟶ M` that is
not nilpotent is an isomorphism: the composite is invertible, and the idempotent endomorphism
`g ≫ (f ≫ g)⁻¹ ≫ f` of `N` is not zero, so it is the identity. -/
theorem isIso_of_not_isNilpotent_comp {M N : FDRep k A} [Nontrivial M.V]
    (hM : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M)
    (hN : ∀ e : N ⟶ N, e ≫ e = e → e = 0 ∨ e = 𝟙 N) (f : M ⟶ N) (g : N ⟶ M)
    (h : ¬ IsNilpotent (f ≫ g).1) : IsIso f := by
  have hiso : IsIso (f ≫ g) := (isNilpotent_or_isIso_of_indecomposable hM (f ≫ g)).resolve_left h
  have h1 : f ≫ g ≫ inv (f ≫ g) = 𝟙 M := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hee : ((g ≫ inv (f ≫ g)) ≫ f) ≫ (g ≫ inv (f ≫ g)) ≫ f = (g ≫ inv (f ≫ g)) ≫ f := by
    simp only [Category.assoc]
    rw [reassoc_of% h1]
  rcases hN _ hee with h0 | h2
  · exfalso
    apply id_ne_zero M
    have h3 : f ≫ ((g ≫ inv (f ≫ g)) ≫ f) ≫ g ≫ inv (f ≫ g) = 𝟙 M := by
      simp only [Category.assoc]
      rw [reassoc_of% h1, h1]
    rw [← h3, h0, Limits.zero_comp, Limits.comp_zero]
  · exact ⟨⟨g ≫ inv (f ≫ g), h1, h2⟩⟩

/-- An object of a full subcategory of representations with nonzero identity and no idempotent
endomorphisms other than `0` and the identity is a nonzero representation with no idempotent
endomorphisms other than `0` and the identity. -/
theorem nontrivial_and_forall_idempotent_of_fullSubcategory (P : ObjectProperty (FDRep k A))
    {X : P.FullSubcategory} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    Nontrivial X.obj.V ∧ ∀ e : X.obj ⟶ X.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 X.obj := by
  refine ⟨not_subsingleton_iff_nontrivial.1 fun hs => hX₀ ?_, fun e he => ?_⟩
  · ext
    exact hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _)
  · rcases hX (ObjectProperty.homMk e) (by ext; exact he) with h | h
    · exact Or.inl (congrArg InducedCategory.Hom.hom h)
    · exact Or.inr (congrArg InducedCategory.Hom.hom h)

end Hopf.FDRep

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory Limits ZeroObject

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

variable [IsSpherical P.FullSubcategory]

/-- The objects of the quotient by the negligible morphisms that are classes of indecomposable
members of `P`: of nonzero representations with no idempotent endomorphisms other than `0` and
the identity. -/
def IsIndecomposableClass (S : (TensorIdeal.negligible k P.FullSubcategory).Quotient) : Prop :=
  ∃ T : P.FullSubcategory, Nontrivial T.obj.V ∧
    (∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) ∧
    (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T = S

/-- The classes of the indecomposable members of `P` form a Schur class of the quotient by the
negligible morphisms: a nonzero morphism between two of them is an isomorphism.  A morphism of
`P` that is not negligible has a composite with a morphism in the opposite direction that is
not nilpotent, and is then an isomorphism. -/
theorem isIso_of_isIndecomposableClass
    {S T : (TensorIdeal.negligible k P.FullSubcategory).Quotient}
    (hS : IsIndecomposableClass C ζ P S) (hT : IsIndecomposableClass C ζ P T) (t : S ⟶ T)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨X, hnt, hX, rfl⟩ := hS
  obtain ⟨Y, _, hY, rfl⟩ := hT
  obtain ⟨f, rfl⟩ :=
    (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_map_surjective X Y t
  obtain ⟨g, hg⟩ : ∃ g : Y ⟶ X, ¬ IsNilpotent (f ≫ g).hom.1 := by
    by_contra hcon
    push Not at hcon
    exact ht (((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_map_eq_zero_iff f).2
      (mem_negligible_of_forall_isNilpotent_comp C ζ P f hcon))
  have hiso : IsIso f.hom := Hopf.FDRep.isIso_of_not_isNilpotent_comp hX hY f.hom g.hom hg
  have : IsIso f := ⟨⟨ObjectProperty.homMk (inv f.hom), by ext; exact IsIso.hom_inv_id f.hom,
    by ext; exact IsIso.inv_hom_id f.hom⟩⟩
  infer_instance

omit [IsSpherical P.FullSubcategory] in
/-- Every object of the quotient by the negligible morphisms is a direct sum of finitely many
classes of indecomposable members of `P`, when idempotent endomorphisms of members of `P`
split in `P`. -/
theorem exists_bicone_isIndecomposableClass [IsIdempotentComplete P.FullSubcategory]
    (X : (TensorIdeal.negligible k P.FullSubcategory).Quotient) :
    ∃ (m : ℕ) (S : Fin m → (TensorIdeal.negligible k P.FullSubcategory).Quotient)
      (b : Bicone S),
      (∀ a, IsIndecomposableClass C ζ P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨X', rfl⟩ := (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_obj_surjective X
  obtain ⟨α, _, S, ι, π, hS, h1, h2, h3⟩ :=
    SemisimpleAbelian.exists_decomposition_of_finrank_le k _ X'
      (SemisimpleAbelian.finite_hom_fullSubcategory k P X' X' inferInstance) le_rfl
  obtain ⟨m, c, b, hb, hpt⟩ := SemisimpleAbelian.exists_bicone_of_decomposition
    (fun a => (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj (S a))
    (fun a => (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.map (ι a))
    (fun a => (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.map (π a))
    (fun a => by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id])
    (fun a a' h => by rw [← Functor.map_comp, h2 a a' h, Functor.map_zero])
    (by
      simp only [← Functor.map_comp]
      rw [← Functor.map_sum, h3, CategoryTheory.Functor.map_id])
  refine ⟨m, fun j => (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj (S (c j)),
    b, fun j => ?_, hb, ⟨eqToIso hpt.symm⟩⟩
  obtain ⟨hnt, hT⟩ := Hopf.FDRep.nontrivial_and_forall_idempotent_of_fullSubcategory P
    (hS (c j)).1 (hS (c j)).2
  exact ⟨S (c j), hnt, hT, rfl⟩

/-- The class of an indecomposable member of `P` is a zero object of the quotient by the
negligible morphisms exactly when its dimension is zero. -/
theorem isZero_quotientFunctor_obj_iff [IsAlgClosed k] {T : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) :
    IsZero ((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T) ↔
      PivotalCategoryB.dim T = 0 := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    TensorIdeal.quotientFunctor_map_eq_zero_iff]
  exact id_mem_negligible_iff_dim_eq_zero C ζ P hnt hT

section Recognition

variable [IsAlgClosed k] [IsIdempotentComplete P.FullSubcategory]

/-- **Recognition of the semisimple quotient.**  Let `P` be a class of finite-dimensional
representations of the restricted quantum group, over an algebraically closed field, that is
closed under tensor products, duals, direct sums and direct summands, with spherical pivotal
structure.  If up to isomorphism only finitely many indecomposable members of `P` have a
nonzero dimension, the quotient of `P` by the negligible morphisms is a fusion category. -/
theorem isFusion_quotient_negligible_of_finite [HasZeroObject P.FullSubcategory]
    [HasBinaryBiproducts P.FullSubcategory]
    (hfin : ∃ S : Set P.FullSubcategory, S.Finite ∧
      ∀ T : P.FullSubcategory,
        (Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) →
        PivotalCategoryB.dim T ≠ 0 → ∃ T' ∈ S, Nonempty (T ≅ T')) :
    TensorCat.IsFusion k (TensorIdeal.negligible k P.FullSubcategory).Quotient := by
  obtain ⟨S, hS, hcov⟩ := hfin
  obtain ⟨m, R, hR⟩ := hS.fin_embedding
  have hsph : IsAdditiveSpherical k P.FullSubcategory := isAdditiveSpherical_fullSubcategory C ζ P
  have hbin : HasBinaryBiproducts (TensorIdeal.negligible k P.FullSubcategory).Quotient :=
    TensorIdeal.Quotient.hasBinaryBiproducts _
  have hzero : HasZeroObject (TensorIdeal.negligible k P.FullSubcategory).Quotient :=
    ⟨⟨(TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj 0,
      (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.map_isZero (isZero_zero _)⟩⟩
  have hprod : HasFiniteProducts (TensorIdeal.negligible k P.FullSubcategory).Quotient :=
    hasFiniteProducts_of_has_binary_and_terminal
  have hbip : HasFiniteBiproducts (TensorIdeal.negligible k P.FullSubcategory).Quotient :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have hfinP := fun X Y : P.FullSubcategory => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hfinQ := (TensorIdeal.negligible k P.FullSubcategory).quotient_finite_hom
  refine SemisimpleAbelian.isFusion_of_schur k (IsIndecomposableClass C ζ P)
    (fun hS hT t ht => isIso_of_isIndecomposableClass C ζ P hS hT t ht)
    (fun S T _ _ => hfinQ S T) (exists_bicone_isIndecomposableClass C ζ P)
    (fun j => (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj (R j)) ?_
    ⟨inferInstance⟩ (TensorIdeal.Quotient.monoidalPreadditiveB _)
    (TensorIdeal.Quotient.monoidalLinear _)
    (IsAdditiveSpherical.negligible_quotient_algebraMap_bijective k P.FullSubcategory)
  rintro A ⟨T, hnt, hT, rfl⟩
  by_cases hd : PivotalCategoryB.dim T = 0
  · exact Or.inl ((isZero_quotientFunctor_obj_iff C ζ P hnt hT).2 hd)
  · obtain ⟨T', hT', ⟨e⟩⟩ := hcov T ⟨hnt, hT⟩ hd
    rw [← hR] at hT'
    obtain ⟨j, rfl⟩ := hT'
    exact Or.inr ⟨j, ⟨(TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.mapIso e⟩⟩

/-- The class of an indecomposable member of `P` of nonzero dimension is a simple object of the
quotient by the negligible morphisms. -/
theorem simple_quotientFunctor_obj {T : P.FullSubcategory} (hnt : Nontrivial T.obj.V)
    (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (hdim : PivotalCategoryB.dim T ≠ 0) :
    Simple ((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T) :=
  SemisimpleAbelian.simple_of_schur (IsIndecomposableClass C ζ P)
    (fun hS hT t ht => isIso_of_isIndecomposableClass C ζ P hS hT t ht)
    (SemisimpleAbelian.exists_cover_of_forall_bicone _ (exists_bicone_isIndecomposableClass C ζ P))
    ⟨T, hnt, hT, rfl⟩ fun h0 => hdim ((isZero_quotientFunctor_obj_iff C ζ P hnt hT).1 h0)

/-- Every simple object of the quotient by the negligible morphisms is the class of an
indecomposable member of `P` of nonzero dimension. -/
theorem exists_iso_quotientFunctor_obj_of_simple
    (X : (TensorIdeal.negligible k P.FullSubcategory).Quotient) [Simple X] :
    ∃ T : P.FullSubcategory,
      (Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) ∧
      PivotalCategoryB.dim T ≠ 0 ∧
      Nonempty (X ≅ (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T) := by
  obtain ⟨A, ⟨T, hnt, hT, rfl⟩, ⟨φ⟩⟩ := SemisimpleAbelian.exists_iso_of_simple
    (IsIndecomposableClass C ζ P)
    (fun hS hT t ht => isIso_of_isIndecomposableClass C ζ P hS hT t ht)
    (SemisimpleAbelian.exists_cover_of_forall_bicone _ (exists_bicone_isIndecomposableClass C ζ P))
    X
  refine ⟨T, ⟨hnt, hT⟩, fun h0 => ?_, ⟨φ.symm⟩⟩
  exact Simple.not_isZero X (((isZero_quotientFunctor_obj_iff C ζ P hnt hT).2 h0).of_iso φ.symm)

end Recognition

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory Limits

section Structure

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The zero representation is a tilting module. -/
theorem isTilting_zeroRep :
    isTilting C ζ (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V :=
    Module.compHom _ (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).ρ.toRingHom
  have : Subsingleton (Hopf.FDRep.zeroRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V :=
    inferInstanceAs (Subsingleton PUnit)
  exact ⟨Subsingleton.elim _ _, hasFiltration_of_subsingleton _, hasFiltration_of_subsingleton _⟩

/-- The category of tilting modules has a zero object. -/
instance hasZeroObject_isTilting : HasZeroObject (isTilting C ζ).FullSubcategory :=
  ⟨⟨⟨Hopf.FDRep.zeroRep k _, isTilting_zeroRep C ζ⟩, by
    rw [IsZero.iff_id_eq_zero]
    ext
    exact (IsZero.iff_id_eq_zero _).1 Hopf.FDRep.isZero_zeroRep⟩⟩

end Structure

section FiniteType

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType]

/-- For a Cartan datum of finite type the category of tilting modules has binary biproducts:
the direct sum of two tilting modules is a tilting module. -/
instance hasBinaryBiproducts_isTilting : HasBinaryBiproducts (isTilting C ζ).FullSubcategory :=
  ⟨fun X Y => HasBinaryBiproduct.mk
    ⟨{ pt := ⟨Hopf.FDRep.prod X.obj Y.obj,
          (isTilting_prod_iff_of_isFiniteType C ζ Fact.out X.obj Y.obj).2
            ⟨X.property, Y.property⟩⟩
       fst := ObjectProperty.homMk (Hopf.FDRep.prodBicone X.obj Y.obj).fst
       snd := ObjectProperty.homMk (Hopf.FDRep.prodBicone X.obj Y.obj).snd
       inl := ObjectProperty.homMk (Hopf.FDRep.prodBicone X.obj Y.obj).inl
       inr := ObjectProperty.homMk (Hopf.FDRep.prodBicone X.obj Y.obj).inr
       inl_fst := by ext; exact (Hopf.FDRep.prodBicone X.obj Y.obj).inl_fst
       inl_snd := by ext; exact (Hopf.FDRep.prodBicone X.obj Y.obj).inl_snd
       inr_fst := by ext; exact (Hopf.FDRep.prodBicone X.obj Y.obj).inr_fst
       inr_snd := by ext; exact (Hopf.FDRep.prodBicone X.obj Y.obj).inr_snd },
      isBinaryBilimitOfTotal _ (by
        ext
        exact IsBilimit.binary_total (Hopf.FDRep.prodBiconeIsBilimit X.obj Y.obj))⟩⟩

/-- For a Cartan datum of finite type idempotent endomorphisms of tilting modules split: the
image of an idempotent is a direct summand of a tilting module, hence a tilting module. -/
instance isIdempotentComplete_isTilting :
    IsIdempotentComplete (isTilting C ζ).FullSubcategory where
  idempotents_split X e he := by
    have he' : e.hom ≫ e.hom = e.hom := congrArg InducedCategory.Hom.hom he
    have hE : IsIdempotentElem e.hom.1 := congrArg Subtype.val he'
    have hEv : ∀ v, e.hom.1 (e.hom.1 v) = e.hom.1 v := fun v => LinearMap.congr_fun hE v
    have hc := LinearMap.IsIdempotentElem.isCompl hE
    let iso : Hopf.FDRep.prod
        (Hopf.FDRep.sub X.obj (LinearMap.range e.hom.1) (Hopf.FDRep.isStable_range e.hom))
        (Hopf.FDRep.sub X.obj (LinearMap.ker e.hom.1) (Hopf.FDRep.isStable_ker e.hom)) ≅ X.obj :=
      Hopf.FDRep.isoOfLinearEquiv (Submodule.prodEquivOfIsCompl _ _ hc)
        (fun a => LinearMap.ext fun p => (map_add (X.obj.ρ a) p.1.1 p.2.1).symm)
    have hT := (isTilting_of_prod C ζ Fact.out (isTilting_of_iso C ζ iso.symm X.property)).1
    refine ⟨⟨Hopf.FDRep.sub X.obj (LinearMap.range e.hom.1)
        (Hopf.FDRep.isStable_range e.hom), hT⟩,
      ObjectProperty.homMk (Hopf.FDRep.subInclusion _ _ _),
      ObjectProperty.homMk (Hopf.FDRep.subLift e.hom _ _ (fun n => ⟨n, rfl⟩)), ?_, ?_⟩
    · ext
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
      obtain ⟨v, hv⟩ := w.2
      change e.hom.1 w.1 = w.1
      rw [← hv, hEv]
    · ext
      exact Hopf.FDRep.hom_ext (LinearMap.ext fun v => rfl)

end FiniteType

section Quotient

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  [IsAlgClosed k] (ζ : kˣ) [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
  [IsSpherical (isTilting C ζ).FullSubcategory]

/-- **Recognition.**  If, up to isomorphism, only finitely many indecomposable tilting modules
have a nonzero dimension, the quotient of the tilting modules by the negligible morphisms is a
fusion category. -/
theorem isFusion_quotient_negligible_of_finite
    (hfin : ∃ S : Set (isTilting C ζ).FullSubcategory, S.Finite ∧
      ∀ T : (isTilting C ζ).FullSubcategory,
        (Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) →
        PivotalCategoryB.dim T ≠ 0 → ∃ T' ∈ S, Nonempty (T ≅ T')) :
    TensorCat.IsFusion k (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient :=
  RestrictedUq.isFusion_quotient_negligible_of_finite C ζ (isTilting C ζ) hfin

/-- The class of an indecomposable tilting module of nonzero dimension is a simple object of
the quotient by the negligible morphisms. -/
theorem simple_quotient_obj (T : (isTilting C ζ).FullSubcategory)
    (hT : Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (hdim : PivotalCategoryB.dim T ≠ 0) :
    Simple ((TensorIdeal.negligible k
      (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) :=
  RestrictedUq.simple_quotientFunctor_obj C ζ (isTilting C ζ) hT.1 hT.2 hdim

/-- Two indecomposable tilting modules of nonzero dimension with isomorphic classes in the
quotient by the negligible morphisms are isomorphic. -/
theorem nonempty_iso_of_nonempty_iso_quotient_obj (T T' : (isTilting C ζ).FullSubcategory)
    (hT : Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (hT' : Nontrivial T'.obj.V ∧ ∀ e : T'.obj ⟶ T'.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T'.obj)
    (hdim : PivotalCategoryB.dim T ≠ 0)
    (h : Nonempty ((TensorIdeal.negligible k
        (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
      (TensorIdeal.negligible k
        (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T')) :
    Nonempty (T ≅ T') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := RestrictedUq.nonempty_iso_of_nonempty_iso_quotientFunctor_obj C ζ
    (isTilting C ζ) hT.1 hT.2 hT'.2
    (fun hmem => hdim ((RestrictedUq.id_mem_negligible_iff_dim_eq_zero C ζ (isTilting C ζ)
      hT.1 hT.2).1 hmem)) e
  exact ⟨(isTilting C ζ).isoMk e'⟩

/-- Every simple object of the quotient by the negligible morphisms is the class of an
indecomposable tilting module of nonzero dimension. -/
theorem exists_iso_quotient_obj_of_simple
    (X : (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient) (hX : Simple X) :
    ∃ T : (isTilting C ζ).FullSubcategory,
      (Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) ∧
      PivotalCategoryB.dim T ≠ 0 ∧ Nonempty (X ≅ (TensorIdeal.negligible k
        (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) :=
  RestrictedUq.exists_iso_quotientFunctor_obj_of_simple C ζ (isTilting C ζ) X

end Quotient

end Tilting
