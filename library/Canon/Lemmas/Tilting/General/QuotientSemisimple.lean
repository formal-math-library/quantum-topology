/-
The quotient of the tilting modules by the negligible morphisms is a semisimple category.
-/
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.TensorCat.SplittingSum
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.HighestWeightIso
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.TiltingIso

/-!
# The simple objects of the quotient of the tilting modules by the negligible morphisms

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `ζ` a unit of
`k` such that the tilting modules of the restricted quantum group at `ζ` are closed under
duals and tensor products.  In the quotient of the category of tilting modules by the tensor
ideal of negligible morphisms, the image of an indecomposable tilting module is zero when its
identity is negligible; the highest weights of the others are the *surviving weights*.

* `Tilting.exists_sum_comp_eq_id_of_additive`: Krull–Schmidt for an additive functor `F` on the
  tilting modules: if the identities of the images of the indecomposable tilting modules are
  finite sums of composites through a family of objects, so are the identities of all images.
* `Tilting.survivingWeights C ζ`: the surviving weights; `Tilting.quotientSimple C ζ x`: the
  image in the quotient of an indecomposable tilting module of surviving highest weight `x`.
* `Tilting.exists_sum_comp_eq_id_quotient`: the identity of every object of the quotient is a
  finite sum of composites through the objects `quotientSimple C ζ x`.
* `Tilting.finite_survivingWeights_of`: the surviving weights are finitely many as soon as the
  indecomposable tilting modules whose highest weight has a coordinate `≥ ℓ - 1` have
  negligible identities.
* `Tilting.isSplittingFamily_quotientSimple`: when the tilting modules form a spherical
  category and `k` is algebraically closed, the objects `quotientSimple C ζ x` split the
  quotient: they are simple, pairwise non-isomorphic, and every morphism space is the direct
  sum of the spaces of the composites through them.
* `Tilting.isFiniteSemisimpleSpherical_quotient`: if the surviving weights are finitely many,
  the quotient is a finite semisimple spherical category.
* `Tilting.categoryDim_quotient_eq_finsum`: the dimension of the quotient category, computed
  from the surviving weights: each `quotientSimple C ζ x` contributes its squared dimension.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType]

/-- **Krull–Schmidt for an additive functor on the tilting modules.**  Let `F` be an additive
functor from the tilting modules to a preadditive category and `S` a family of objects of the
target.  If the identity of the image of every indecomposable tilting module is a finite sum
of composites through members of `S`, then so is the identity of the image of every tilting
module: a tilting module is a direct sum of indecomposable tilting modules. -/
theorem exists_sum_comp_eq_id_of_additive {D : Type*} [Category D] [Preadditive D]
    (F : (isTilting C ζ).FullSubcategory ⥤ D) [F.Additive] {J : Type*} (S : J → D)
    (h : ∀ (T : (isTilting C ζ).FullSubcategory) (x : I → ℤ),
      IsIndecomposableTilting C ζ x T.obj →
        ∃ (n : ℕ) (a : Fin n → Σ j, (F.obj T ⟶ S j) × (S j ⟶ F.obj T)),
          ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 (F.obj T))
    (T : (isTilting C ζ).FullSubcategory) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (F.obj T ⟶ S j) × (S j ⟶ F.obj T)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 (F.obj T) := by
  have hC : C.IsFiniteType := Fact.out
  obtain ⟨M, hM⟩ := T
  refine isTilting_induction_of_isFiniteType C ζ hC (fun M => ∀ hM : isTilting C ζ M,
    ∃ (n : ℕ) (a : Fin n → Σ j, (F.obj ⟨M, hM⟩ ⟶ S j) × (S j ⟶ F.obj ⟨M, hM⟩)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 (F.obj ⟨M, hM⟩)) ?_ (fun x M hx hM => h ⟨M, hM⟩ x hx)
    ?_ ?_ M hM hM
  · -- the zero modules
    intro M hsub hM
    have h0 : 𝟙 (F.obj ⟨M, hM⟩) = 0 := by
      rw [← F.map_id, ← F.map_zero]
      congr 1
      ext
      exact Hopf.FDRep.hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _)
    rw [h0]
    exact Splitting.exists_sum_comp_eq_zero _ _ _
  · -- direct sums
    intro M N hPM hPN hMN
    obtain ⟨hM, hN⟩ := isTilting_of_prod C ζ hC hMN
    let p₁ : (⟨Hopf.FDRep.prod M N, hMN⟩ : (isTilting C ζ).FullSubcategory) ⟶ ⟨M, hM⟩ :=
      ObjectProperty.homMk (Hopf.FDRep.prodBicone M N).fst
    let i₁ : (⟨M, hM⟩ : (isTilting C ζ).FullSubcategory) ⟶ ⟨Hopf.FDRep.prod M N, hMN⟩ :=
      ObjectProperty.homMk (Hopf.FDRep.prodBicone M N).inl
    let p₂ : (⟨Hopf.FDRep.prod M N, hMN⟩ : (isTilting C ζ).FullSubcategory) ⟶ ⟨N, hN⟩ :=
      ObjectProperty.homMk (Hopf.FDRep.prodBicone M N).snd
    let i₂ : (⟨N, hN⟩ : (isTilting C ζ).FullSubcategory) ⟶ ⟨Hopf.FDRep.prod M N, hMN⟩ :=
      ObjectProperty.homMk (Hopf.FDRep.prodBicone M N).inr
    have htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
      ext
      exact Hopf.FDRep.hom_ext (LinearMap.ext fun x => by
        change (x.1, (0 : N.V)) + ((0 : M.V), x.2) = x
        ext <;> simp)
    have h1 : 𝟙 (F.obj ⟨Hopf.FDRep.prod M N, hMN⟩) =
        F.map p₁ ≫ 𝟙 _ ≫ F.map i₁ + F.map p₂ ≫ 𝟙 _ ≫ F.map i₂ := by
      rw [Category.id_comp, Category.id_comp, ← F.map_comp, ← F.map_comp, ← F.map_add, htot,
        F.map_id]
    rw [h1]
    exact Splitting.exists_sum_comp_eq_add
      (Splitting.exists_sum_comp_eq_comp_comp _ _ (hPM hM))
      (Splitting.exists_sum_comp_eq_comp_comp _ _ (hPN hN))
  · -- isomorphic representations
    rintro M N ⟨e⟩ hPM hN
    have hM : isTilting C ζ M := isTilting_of_iso C ζ e.symm hN
    have e' : F.obj ⟨M, hM⟩ ≅ F.obj ⟨N, hN⟩ := F.mapIso ((isTilting C ζ).ι.preimageIso e)
    have h1 : 𝟙 (F.obj ⟨N, hN⟩) = e'.inv ≫ 𝟙 _ ≫ e'.hom := by
      rw [Category.id_comp, e'.inv_hom_id]
    rw [h1]
    exact Splitting.exists_sum_comp_eq_comp_comp _ _ (hPM hM)

variable [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]

/-- The highest weights of the indecomposable tilting modules that survive in the quotient by
the negligible morphisms: those of the indecomposable tilting modules whose identity is not
negligible. -/
def survivingWeights : Set (I → ℤ) :=
  {x | ∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj ∧
    𝟙 T ∉ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T}

/-- The image in the quotient by the negligible morphisms of an indecomposable tilting module
of highest weight `x`, for `x` a surviving weight. -/
noncomputable def quotientSimple (x : survivingWeights C ζ) :
    (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient :=
  (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).quotientFunctor.obj x.2.choose

/-- Every object of the quotient of the tilting modules by the negligible morphisms is a finite
direct sum of the images of the surviving indecomposable tilting modules: its identity is a
finite sum of composites through them.  The image of an indecomposable tilting module with
negligible identity is zero, and the other indecomposable tilting modules are isomorphic to
the chosen module of their highest weight. -/
theorem exists_sum_comp_eq_id_quotient
    (X : (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient) :
    ∃ (n : ℕ) (a : Fin n → Σ x : survivingWeights C ζ,
        (X ⟶ quotientSimple C ζ x) × (quotientSimple C ζ x ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  obtain ⟨T, rfl⟩ := TensorIdeal.quotientFunctor_obj_surjective _ X
  refine exists_sum_comp_eq_id_of_additive C ζ _ (quotientSimple C ζ) (fun T x hx => ?_) T
  by_cases hneg : 𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T
  · have h0 := (TensorIdeal.quotientFunctor_map_eq_zero_iff _ (𝟙 T)).2 hneg
    rw [CategoryTheory.Functor.map_id] at h0
    rw [h0]
    exact Splitting.exists_sum_comp_eq_zero _ _ _
  · have hx' : x ∈ survivingWeights C ζ := ⟨T, hx, hneg⟩
    obtain ⟨e⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ Fact.out hx
      (Exists.choose_spec hx').1
    have e' : (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).quotientFunctor.obj T ≅
        quotientSimple C ζ ⟨x, hx'⟩ :=
      (TensorIdeal.negligible k _).quotientFunctor.mapIso ((isTilting C ζ).ι.preimageIso e)
    have h := Splitting.exists_sum_comp_eq_comp (S := quotientSimple C ζ) ⟨x, hx'⟩ e'.hom e'.inv
    rwa [e'.hom_inv_id] at h

/-- The surviving weights are finitely many as soon as, for some `ℓ`, every indecomposable
tilting module whose highest weight `x` has `ℓ - 1 ≤ x i` for some `i` has a negligible
identity: the surviving weights are dominant, so they lie in the box `0 ≤ x i ≤ ℓ - 2`. -/
theorem finite_survivingWeights_of (ℓ : ℕ)
    (hbox : ∀ (T : (isTilting C ζ).FullSubcategory) (x : I → ℤ) (i : I),
      IsIndecomposableTilting C ζ x T.obj → (ℓ : ℤ) - 1 ≤ x i →
        𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T) :
    (survivingWeights C ζ).Finite := by
  refine (Set.Finite.pi' fun _ : I => Set.finite_Icc (0 : ℤ) ℓ).subset fun x hx i => ?_
  obtain ⟨T, hT, hneg⟩ := hx
  have h0 := isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ Fact.out hT i
  have h1 : x i < ℓ - 1 := lt_of_not_ge fun h => hneg (hbox T x i hT h)
  exact ⟨h0, by omega⟩

variable [IsSpherical (isTilting C ζ).FullSubcategory]

/-- Over an algebraically closed field, the images of the surviving indecomposable tilting
modules split the quotient of the tilting modules by the negligible morphisms: their
endomorphisms are the scalars, there is no non-zero morphism between two of them, and the
identity of every object is a finite sum of composites through them. -/
theorem isSplittingFamily_quotientSimple [IsAlgClosed k] :
    IsSplittingFamily k (quotientSimple C ζ) := by
  refine isSplittingFamily_iff.2 ⟨fun x => ?_, fun x y hxy g => ?_,
    exists_sum_comp_eq_id_quotient C ζ⟩
  · exact isSimpleObject_quotientFunctor_obj C ζ x.2.choose_spec.1 x.2.choose_spec.2
  · obtain ⟨f, rfl⟩ := TensorIdeal.quotientFunctor_map_surjective _ _ _ g
    refine (TensorIdeal.quotientFunctor_map_eq_zero_iff _ f).2
      (mem_negligible_of_not_nonempty_iso C ζ x.2.choose_spec.1 y.2.choose_spec.1 ?_ f)
    rintro ⟨e⟩
    exact hxy (Subtype.ext (eq_of_isIndecomposableTilting_of_iso C ζ x.2.choose_spec.1
      y.2.choose_spec.1 ((isTilting C ζ).ι.mapIso e)))

/-- Over an algebraically closed field, if the surviving weights are finitely many, the
quotient of the tilting modules by the negligible morphisms is a finite semisimple spherical
category. -/
theorem isFiniteSemisimpleSpherical_quotient [IsAlgClosed k]
    (hfin : (survivingWeights C ζ).Finite) :
    ∃ _ : IsAdditiveSpherical k
        (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient,
      IsFiniteSemisimpleSpherical k
        (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient := by
  have : IsAdditiveSpherical k (isTilting C ζ).FullSubcategory :=
    RestrictedUq.isAdditiveSpherical_fullSubcategory C ζ (isTilting C ζ)
  have hS := isSplittingFamily_quotientSimple C ζ
  refine ⟨IsAdditiveSpherical.negligible_quotient k _,
    ⟨IsAdditiveSpherical.negligible_quotient k _,
      IsAdditiveSpherical.negligible_quotient_isNonDegenerate k _,
      Set.range (quotientSimple C ζ), ?_⟩, ?_⟩
  · refine hS.of_complete (fun a => ?_) (fun a b ⟨e⟩ => ?_) (fun X hX => ?_)
    · obtain ⟨x, hx⟩ := a.2
      rw [← hx]
      exact hS.isSimpleObject x
    · obtain ⟨x, hx⟩ := a.2
      obtain ⟨y, hy⟩ := b.2
      refine Subtype.ext ?_
      rw [← hx, ← hy] at e ⊢
      rw [hS.2.1 x y ⟨e⟩]
    · obtain ⟨x, ⟨e⟩⟩ := hS.exists_iso hX
      exact ⟨⟨quotientSimple C ζ x, x, rfl⟩, ⟨e⟩⟩
  · exact (finite_image_quotient_iff (P := IsSimpleObject k) (S := quotientSimple C ζ)
      hS.isSimpleObject hS.2.1 fun X hX => hS.exists_iso hX).2 hfin.to_subtype

/-- Over an algebraically closed field, the dimension of the quotient of the tilting modules by
the negligible morphisms is computed from the surviving weights: every surviving
indecomposable tilting module contributes the square of the dimension of its image. -/
theorem categoryDim_quotient_eq_finsum [IsAlgClosed k]
    [IsAdditiveSpherical k (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient] :
    IsAdditiveSpherical.categoryDim k
        (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).Quotient =
      ∑ᶠ x : survivingWeights C ζ, PivotalCategoryB.scalarDim k (quotientSimple C ζ x) ^ 2 := by
  have hS := isSplittingFamily_quotientSimple C ζ
  exact IsAdditiveSpherical.categoryDim_eq_finsum hS.isSimpleObject hS.2.1
    fun X hX => hS.exists_iso hX

end Tilting
