import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SubgroupFunctions
import Canon.Lemmas.MainEquivalence.Groups.KernelWeights
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RegularRepresentation
import Canon.Lemmas.MainEquivalence.Isogeny.RegularSplitting
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviUnit

/-!
# The regular representation of the kernel of an isogeny

Let `K` be the kernel of an isogeny of reductive groups with source `G`.  The direct image of the
structure sheaf from a point to the classifying stack of `K` is the sum of the structure sheaf and
of direct summands of the restrictions of irreducible representations of `G` on which `K` acts by
characters that are not trivial.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversal_regular`: the regular representation.
* `SatakeTheory.MainEquivalence.exists_regular_summands`: its summands.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet Simplicial DerivedGeometry DerivedGeometry.Prestack HopfAlgebra
  LanglandsSpectral SatakeTheory.CoarseFunctor TensorProduct _root_.MainEquivalence
open _root_.MainEquivalence.IsIsogeny (kernelHom)

/-- The counit of an adjunction, at an object isomorphic to a value of the right adjoint. -/
theorem CategoryTheory.Adjunction.exists_couniversal {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) {N : C} {W : D} (m : N ≅ G.obj W) :
    ∃ θ : F.obj N ⟶ W, ∀ M, Function.Bijective fun b : M ⟶ N => F.map b ≫ θ :=
  ⟨(a.homEquiv _ W).symm m.hom, fun M => by
    simp_rw [← a.homEquiv_naturality_left_symm]
    exact (a.homEquiv _ _).symm.bijective.comp m.homToEquiv.bijective⟩

/-- A splitting of an object, along an additive functor. -/
theorem CategoryTheory.Functor.exists_splitting {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] {J J' : Type*} [Fintype J] [Fintype J']
    (ε : J' ≃ J) {O R : C} {V : J → C} {i : O ⟶ R} {p : R ⟶ O} {α : ∀ c, R ⟶ V c}
    {β : ∀ c, V c ⟶ R} (h : i ≫ p = 𝟙 O) (h' : p ≫ i + ∑ c, α c ≫ β c = 𝟙 R) {O' R' : D}
    {V' : J' → D} (e₀ : F.obj O ≅ O') (e : F.obj R ≅ R') (e' : ∀ c, F.obj (V (ε c)) ≅ V' c) :
    ∃ (i : O' ⟶ R') (p : R' ⟶ O') (α : ∀ c, R' ⟶ V' c) (β : ∀ c, V' c ⟶ R'),
      i ≫ p = 𝟙 O' ∧ p ≫ i + ∑ c, α c ≫ β c = 𝟙 R' := by
  refine ⟨e₀.inv ≫ F.map i ≫ e.hom, e.inv ≫ F.map p ≫ e₀.hom,
    fun c => e.inv ≫ F.map (α (ε c)) ≫ (e' c).hom, fun c => (e' c).inv ≫ F.map (β (ε c)) ≫ e.hom,
    ?_, ?_⟩
  · have := congrArg (fun z => e₀.inv ≫ F.map z ≫ e₀.hom) h
    simpa using this
  · have := congrArg (fun z => e.inv ≫ F.map z ≫ e.hom) h'
    rw [← ε.sum_comp] at this
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this

namespace SatakeTheory.MainEquivalence

/-- **The regular representation is the direct image** of the structure sheaf from a point. -/
theorem exists_couniversal_regular {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (u : point k ⟶ Z)
      (w : (inverseImage u).obj (hoObj x) ⟶ unitObject (point k)),
      IsRepresentationClass η (inDegreeZero ((Comod.cofree k H).obj (ModuleCat.of k k)))
        (sheafClass x) ∧ ∀ N, Function.Bijective fun a : N ⟶ hoObj x =>
          (inverseImage u).map a ≫ w := by
  obtain ⟨x, ⟨G, a, ⟨m⟩⟩, hx⟩ := exists_isPointSheaf_regular hη
  obtain ⟨u, hu⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  obtain ⟨j, hj, hj'⟩ := exists_isPointwiseEquivalence_trivialTorsor hη hu
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have : (inverseImage j).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_underlying_pullback_of_fibrewise j hj')
  obtain ⟨w, hw⟩ := (exists_couniversal_iff (UC := 𝟭 _)
    (hoPullComp hj ≪≫ (Functor.leftUnitor _).symm) (Iso.refl _)
      (eqToIso (hoPull_obj_unitObject j))).1 (a.exists_couniversal m)
  exact ⟨x, u, w, hx, hw⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ X₁ X₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁}
  {f : X₂ →+ X₁} {BG BK : Prestack k} {η : classifyingPoints k H₁ ⟶ BG.obj}
  {ηK : classifyingPoints k (AddMonoidAlgebra k (X₁ ⧸ f.range)) ⟶ BK.obj} {ι : BK ⟶ BG}

/-- **The regular representation of the kernel of an isogeny**, the direct image `R` of the
structure sheaf from a point, is the sum of the structure sheaf and of direct summands of
irreducible representations of the first group none of whose weights come from the second one. -/
theorem exists_regular_summands (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f)
    (hη : IsClassifyingStack k H₁ η)
    (hηK : IsClassifyingStack k (AddMonoidAlgebra k (X₁ ⧸ f.range)) ηK)
    (hι : IsInducedClassifyingMap (kernelHom P₁ f) ηK η ι) :
    ∃ (u : point k ⟶ BK) (R : StableHomotopy (isStableCategory_qcoh BK))
      (w : (inverseImage u).obj R ⟶ unitObject (point k)) (i : unitObject BK ⟶ R)
      (p : R ⟶ unitObject BK) (m : ℕ) (V : Fin m → FDComod.{u, u} k H₁)
      (E : Fin m → (QCoh BG : SSet.{u + 1}) _⦋0⦌)
      (α : ∀ l, R ⟶ (inverseImage ι).obj (hoObj (E l)))
      (β : ∀ l, (inverseImage ι).obj (hoObj (E l)) ⟶ R),
      (∀ N, Function.Bijective fun a : N ⟶ R => (inverseImage u).map a ≫ w) ∧
      (∀ l, Simple (V l) ∧ IsRepresentationClass η (degreeZero (V l)) (sheafClass (E l)) ∧
        ∀ μ : X₂, FDComod.weightSpace P₁.torus (V l) (f μ) = ⊥) ∧
      i ≫ p = 𝟙 _ ∧ p ≫ i + ∑ l, α l ≫ β l = 𝟙 _ := by
  classical
  have := h.finite_quotient
  let := Fintype.ofFinite (X₁ ⧸ f.range)
  let π := kernelHom P₁ f
  obtain ⟨x, u, w, hx, hw⟩ := exists_couniversal_regular hηK
  -- the characters of the kernel
  have key (c : {c : X₁ ⧸ f.range // c ≠ 0}) : ∃ (V : FDComod.{u, u} k H₁) (y : V), Simple V ∧
      (∀ μ, FDComod.weightSpace P₁.torus V (f μ) = ⊥) ∧ y ≠ 0 ∧
        (restrictRep π V).coact y = y ⊗ₜ AddMonoidAlgebra.single c.1 1 := by
    obtain ⟨⟨μ⟩, hc⟩ := c
    obtain ⟨V, hV, y, hy₀, hy, hV'⟩ := h.exists_simple_weightSpace h₁ (μ := μ)
      fun hμ => hc ((QuotientAddGroup.eq_zero_iff μ).2 hμ)
    refine ⟨V, y, hV, hV', hy₀, (LinearMap.lTensor_comp_apply V
      (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)).toCoalgHom.toLinearMap
        P₁.torus.toCoalgHom.toLinearMap (V.coact y)).trans ?_⟩
    rw [FDComod.mem_weightSpace.1 hy, LinearMap.lTensor_tmul]
    exact congrArg (y ⊗ₜ[k] ·) AddMonoidAlgebra.mapDomain_single
  choose V y hV hV' hy₀ hy using key
  obtain ⟨i, p, α, β, hip, hαβ⟩ := exists_regular_splitting hy₀ hy
  -- their sheaves
  obtain ⟨v, hv, -⟩ := exists_isRepresentationClass hη
  choose E hE using fun c => exists_sheafClass_eq (v (degreeZero (V c)))
  have hE' (c) : IsRepresentationClass η (degreeZero (V c)) (sheafClass (E c)) := hE c ▸ hv _
  obtain ⟨Ψ, -, -, -, hcop, hΨ⟩ := _root_.MainEquivalence.exists_representationSheaves hηK
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨e⟩ := hΨ _ x hx
  obtain ⟨e₀⟩ : Nonempty (Ψ.obj _ ≅ unitObject BK) :=
    hΨ _ _ (isRepresentationClass_structureSheaf hηK)
  have e' (c) : Nonempty (Ψ.obj (restrictRep π (V c)).toComod ≅
      (inverseImage ι).obj (hoObj (E c))) :=
    hΨ _ _ (pullbackClass_sheafClass ι (E c) ▸ isRepresentationClass_restrictRep hι (hE' c))
  let ε := (Fintype.equivFin {c : X₁ ⧸ f.range // c ≠ 0}).symm
  obtain ⟨i, p, α, β, h₂⟩ := Ψ.exists_splitting ε hip hαβ e₀ e fun l => (e' (ε l)).some
  exact ⟨u, _, w, i, p, _, _, _, α, β, hw, fun l => ⟨hV _, hE' _, hV' _⟩, h₂⟩

end SatakeTheory.MainEquivalence
