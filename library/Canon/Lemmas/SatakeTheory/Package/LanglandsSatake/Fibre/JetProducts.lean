import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetGroup
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetPairs

/-!
# The jets acting on a product

The ambient over an algebra is the product of its spectrum and the ambient, so the action of the
jets is a map `J × A → A`, and the pairs of jets give a smooth product `μ : J × J → J` with the
law of an action.  The shear `(g, x) ↦ (g, g • x)` is an isomorphism over `J`, and the trivial jets
give sections of the projections which the maps of the law send to each other.

## Main definitions

* `LanglandsSatake.familyProductIso`: the ambient over an algebra as a product.
* `LanglandsSatake.jetAction`: the action `J × A → A`.

## Main results

* `LanglandsSatake.smooth_jetAction`
* `LanglandsSatake.exists_jetShear`: the shear and its inverse.
* `LanglandsSatake.exists_jetProduct`: the product, its law and the sections.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k]

/-- The pairs of points of two spectra are those of the tensor product. -/
theorem isIso_lift_baseMap_include (A B : Type u) [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] :
    IsIso (prod.lift (baseMap k (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
      (baseMap k (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))) := by
  let f := prod.lift (baseMap k (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
    (baseMap k (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))
  suffices IsIso f.left by
    have : IsIso ((Over.forget _).map f) := this
    exact isIso_of_reflects_iso f (Over.forget _)
  have : f.left = (pullbackSpecIso k A B).inv ≫
      (Over.prodLeftIsoPullback (baseOver k A) (baseOver k B)).inv := by
    rw [← cancel_mono (Over.prodLeftIsoPullback (baseOver k A) (baseOver k B)).hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, Over.prodLeftIsoPullback_hom_fst, ← Over.comp_left, prod.lift_fst]
      exact (pullbackSpecIso_inv_fst k A B).symm
    · rw [Category.assoc, Over.prodLeftIsoPullback_hom_snd, ← Over.comp_left, prod.lift_snd]
      exact (pullbackSpecIso_inv_snd k A B).symm
  rw [this]
  infer_instance

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N : ℕ)

/-- **The ambient over an algebra as the product of the spectrum and the ambient.** -/
def familyProductIso (K : Type u) [CommRing K] [Algebra k K] :
    familySource ρ K N ≅ parameterSpace (k := k) K ⨯ ρ.latticeAmbient N k :=
  @asIso _ _ _ _ (prod.lift (ρ.ambientProjection N K) (familyParameter ρ K N))
    (isIso_familySource_lift ρ K N) ≪≫ prod.braiding _ _

theorem familyProductIso_hom_fst (K : Type u) [CommRing K] [Algebra k K] :
    (familyProductIso ρ N K).hom ≫ prod.fst = familyParameter ρ K N := by
  simp only [familyProductIso, Iso.trans_hom, asIso_hom, prod.braiding_hom, Category.assoc]
  erw [prod.lift_fst, prod.lift_snd]

theorem familyProductIso_hom_snd (K : Type u) [CommRing K] [Algebra k K] :
    (familyProductIso ρ N K).hom ≫ prod.snd = ρ.ambientProjection N K := by
  simp only [familyProductIso, Iso.trans_hom, asIso_hom, prod.braiding_hom, Category.assoc]
  erw [prod.lift_snd, prod.lift_fst]

theorem familyProductIso_inv_projection (K : Type u) [CommRing K] [Algebra k K] :
    (familyProductIso ρ N K).inv ≫ ρ.ambientProjection N K = prod.snd := by
  rw [← familyProductIso_hom_snd, Iso.inv_hom_id_assoc]

theorem familyProductIso_inv_parameter (K : Type u) [CommRing K] [Algebra k K] :
    (familyProductIso ρ N K).inv ≫ familyParameter ρ K N = prod.fst := by
  rw [← familyProductIso_hom_fst, Iso.inv_hom_id_assoc]

/-- The parameter of the map of a family of jets and matrices. -/
theorem familyJetMap_parameter {C : Type u} [CommRing C] [Algebra k C]
    (ψ : JetAlgebra k H (2 * N) →ₐ[k] C) (D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) C)
    (hD : ∀ j, ∃ E, D j * E = 1) :
    familyJetMap ρ N ψ D hD ≫ familyParameter ρ (JetAlgebra k H (2 * N)) N =
      familyParameter ρ C N ≫ baseMap k ψ :=
  Over.OverMorphism.ext (ρ.ambientMap_hom N ψ.toRingHom D hD)

/-- **The action of the jets on the ambient**, on the product. -/
def jetAction : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯ ρ.latticeAmbient N k ⟶
    ρ.latticeAmbient N k :=
  (familyProductIso ρ N (JetAlgebra k H (2 * N))).inv ≫ ρ.ambientAction N

/-- The action is smooth. -/
theorem smooth_jetAction [Algebra.Smooth k H] : Smooth (jetAction ρ N).left := by
  have := ρ.smooth_ambientAction N
  have : IsIso (familyProductIso ρ N (JetAlgebra k H (2 * N))).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (familyProductIso ρ N _).inv))
  exact inferInstanceAs (Smooth ((familyProductIso ρ N (JetAlgebra k H (2 * N))).inv.left ≫
    (ρ.ambientAction N).left))

/-- Inverse families of matrices give inverse maps of the ambient over the jets. -/
theorem familyJetMap_id_comp
    {A B : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N))}
    (hA : ∀ j, ∃ E, A j * E = 1) (hB : ∀ j, ∃ E, B j * E = 1) (h : ∀ j, A j * B j = 1) :
    familyJetMap ρ N (AlgHom.id k _) A hA ≫ familyJetMap ρ N (AlgHom.id k _) B hB = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  change ρ.ambientMap N (RingHom.id (JetAlgebra k H (2 * N))) A hA ≫
    ρ.ambientMap N (RingHom.id (JetAlgebra k H (2 * N))) B hB = 𝟙 _
  have e : ∀ j, A j * (B j).map (RingHom.id (JetAlgebra k H (2 * N))) = 1 := fun j => by
    rw [RingHom.coe_id, Matrix.map_id, h j]
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
  exact (ρ.ambientMap_congr N rfl (funext e) _ fun j => ⟨1, mul_one 1⟩).trans
    (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)

/-- The identity of an algebra gives the identity of its spectrum. -/
theorem baseMap_id (A : Type u) [CommRing A] [Algebra k A] :
    baseMap k (AlgHom.id k A) = 𝟙 (baseOver k A) :=
  Over.OverMorphism.ext (Spec.map_id (CommRingCat.of A))

/-- **The shear** `(g, x) ↦ (g, g • x)` and its inverse. -/
theorem exists_jetShear :
    ∃ sh : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯ ρ.latticeAmbient N k ≅
        parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯ ρ.latticeAmbient N k,
      sh.hom ≫ prod.fst = prod.fst ∧ sh.hom ≫ prod.snd = jetAction ρ N ∧
      sh.inv ≫ jetAction ρ N = prod.snd := by
  choose D hD using fun j => ρ.jetMatrix_rightInverse j N
  have hC : ∀ j, ∃ E, ρ.jetMatrix j N * E = 1 := fun j => ⟨D j, hD j⟩
  have hD' : ∀ j, D j * ρ.jetMatrix j N = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨ρ.jetMatrix j N, hD' j⟩
  refine ⟨(familyProductIso ρ N _).symm ≪≫
    ⟨familyJetMap ρ N (AlgHom.id k _) _ hC, familyJetMap ρ N (AlgHom.id k _) D hDi,
      familyJetMap_id_comp ρ N hC hDi hD, familyJetMap_id_comp ρ N hDi hC hD'⟩ ≪≫
    familyProductIso ρ N _, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      familyProductIso_hom_fst, familyJetMap_parameter, baseMap_id, Category.comp_id,
      familyProductIso_inv_parameter]
  · rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      familyProductIso_hom_snd, familyJetMap_ambientProjection]
    rfl
  · rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc, Category.assoc, jetAction,
      Iso.hom_inv_id_assoc,
      familyJetMap_ambientAction ρ N hDi (E := fun _ => 1) (fun j => ⟨1, one_mul 1⟩)
      (fun j => (congrArg (D j * ·) (Matrix.map_id _)).trans (hD' j)), familyAction_one,
      familyProductIso_inv_projection]

/-- A family of jets gives invertible matrices. -/
theorem exists_jetMatrix_map_inverse {C : Type u} [CommRing C] [Algebra k C]
    (φ : JetAlgebra k H (2 * N) →ₐ[k] C) (j : Fin ρ.count) :
    ∃ E, (ρ.jetMatrix j N).map φ * E = 1 := by
  obtain ⟨E, hE⟩ := ρ.jetMatrix_rightInverse j N
  exact ⟨E.map φ, by rw [← Matrix.map_mul, hE, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The product, the law and the sections, for any algebra parametrising the pairs of jets. -/
theorem exists_jetProduct_of {C : Type u} [CommRing C] [Algebra k C]
    (ι₁ ι₂ : JetAlgebra k H (2 * N) →ₐ[k] C) (ε : C →ₐ[k] k)
    (hε₁ : ε.comp ι₁ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
    (hε₂ : ε.comp ι₂ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
    (π : baseOver k C ≅ baseOver k (JetAlgebra k H (2 * N)) ⨯ baseOver k (JetAlgebra k H (2 * N)))
    (hπ₁ : π.hom ≫ prod.fst = baseMap k ι₁) (hπ₂ : π.hom ≫ prod.snd = baseMap k ι₂)
    (hsm : ∀ Δ : JetAlgebra k H (2 * N) →ₐ[k] C, (∀ a, ∀ n < 2 * N,
      Δ (JetAlgebra.coordinate a n) = PowerSeries.coeff n
        (jetSeriesProduct ι₁ ι₂ (Coalgebra.comul (R := k) a))) → Smooth (baseMap k Δ).left) :
    ∃ (μ : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯
          parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⟶
        parameterSpace (k := k) (JetAlgebra k H (2 * N)))
      (s : ρ.latticeAmbient N k ⟶
        parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯ ρ.latticeAmbient N k)
      (s₂ : ρ.latticeAmbient N k ⟶ (parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯
          parameterSpace (k := k) (JetAlgebra k H (2 * N))) ⨯ ρ.latticeAmbient N k),
      Smooth μ.left ∧
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (jetAction ρ N) ≫ jetAction ρ N =
        prod.map μ (𝟙 _) ≫ jetAction ρ N ∧
      s ≫ jetAction ρ N = 𝟙 _ ∧ s ≫ prod.snd = 𝟙 _ ∧
      s₂ ≫ prod.map μ (𝟙 _) = s ∧
      s₂ ≫ (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (jetAction ρ N) = s ∧
      s₂ ≫ (Limits.prod.associator _ _ _).hom ≫ prod.snd = s := by
  obtain ⟨Δ, hΔ⟩ := exists_jet_product ι₁ ι₂
  have hΔε : ε.comp Δ = ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N) :=
    eq_jetPoint_one_of_product N _ fun a n hn => by
      rw [AlgHom.comp_apply, hΔ a n hn, map_coeff_jetSeriesProduct, hε₁, hε₂]
  let e := familyProductIso ρ N (JetAlgebra k H (2 * N))
  let e₂ := familyProductIso ρ N C ≪≫ prod.mapIso π (Iso.refl (ρ.latticeAmbient N k))
  let μ := π.inv ≫ baseMap k Δ
  have h1 : ∀ j, ∃ E, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) C) * E = 1 :=
    fun j => ⟨1, one_mul 1⟩
  have h1ε : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) C).map ε = 1 :=
    fun j => Matrix.map_one _ (map_zero _) (map_one _)
  -- the three maps, in products
  have hfst : e₂.hom ≫ prod.fst = familyParameter ρ C N ≫ π.hom := by
    simp [e₂, ← familyProductIso_hom_fst]
  have hsnd : e₂.hom ≫ prod.snd = ρ.ambientProjection N C := by
    simp [e₂, familyProductIso_hom_snd]
  have hm : familyJetMap ρ N Δ (fun _ => 1) h1 ≫ e.hom = e₂.hom ≫ prod.map μ (𝟙 _) := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, familyProductIso_hom_fst, familyJetMap_parameter, Category.assoc,
        prod.map_fst, reassoc_of% hfst]
      simp [μ]
    · rw [Category.assoc, familyProductIso_hom_snd, familyJetMap_ambientProjection,
        familyAction_one, Category.assoc, prod.map_snd, Category.comp_id, hsnd]
  have hq : familyJetMap ρ N ι₂ (fun _ => 1) h1 ≫ e.hom =
      e₂.hom ≫ (Limits.prod.associator _ _ _).hom ≫ prod.snd := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, familyProductIso_hom_fst, familyJetMap_parameter]
      simp only [Limits.prod.associator_hom, Category.assoc, prod.lift_snd, prod.lift_fst]
      rw [reassoc_of% hfst, hπ₂]
    · rw [Category.assoc, familyProductIso_hom_snd, familyJetMap_ambientProjection,
        familyAction_one]
      simp only [Limits.prod.associator_hom, Category.assoc]
      erw [prod.lift_snd_assoc, prod.lift_snd, hsnd]
  have hn : familyJetMap ρ N ι₁ _ (exists_jetMatrix_map_inverse ρ N ι₂) ≫ e.hom =
      e₂.hom ≫ (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (jetAction ρ N) := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, familyProductIso_hom_fst, familyJetMap_parameter]
      simp only [Limits.prod.associator_hom, Category.assoc, prod.map_fst, Category.comp_id,
        prod.lift_fst]
      rw [reassoc_of% hfst, hπ₁]
    · simp only [Category.assoc, prod.map_snd, familyProductIso_hom_snd, e]
      rw [familyJetMap_ambientProjection, ← reassoc_of% hq]
      simp only [jetAction, e, Iso.hom_inv_id_assoc]
      rw [familyJetMap_ambientAction ρ N h1 (exists_jetMatrix_map_inverse ρ N ι₂) fun j =>
        one_mul _]
  refine ⟨μ, ρ.jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) ≫ e.hom,
    ρ.familySlice N ε ≫ e₂.hom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hsm Δ hΔ
    have : IsIso π.inv.left := inferInstanceAs (IsIso ((Over.forget _).map π.inv))
    exact inferInstanceAs (Smooth (π.inv.left ≫ (baseMap k Δ).left))
  · rw [← cancel_epi e₂.hom, ← reassoc_of% hn, ← reassoc_of% hm]
    simp only [jetAction, e, Iso.hom_inv_id_assoc]
    rw [familyJetMap_ambientAction ρ N h1 (exists_jetMatrix_map_inverse ρ N Δ) fun j => one_mul _,
      familyJetMap_ambientAction ρ N (exists_jetMatrix_map_inverse ρ N ι₂)
        (exists_jetMatrix_map_inverse ρ N Δ) fun j =>
          (jetMatrix_map_product ρ N ι₁ ι₂ Δ hΔ j).symm]
  · simp only [jetAction, Category.assoc, e, Iso.hom_inv_id_assoc]
    exact jetSlice_unitArc_action ρ N
  · simp only [Category.assoc, e, familyProductIso_hom_snd]
    exact ρ.jetSlice_projection N _
  · rw [Category.assoc, ← hm, ← Category.assoc, familySlice_familyJetMap ρ N h1 hΔε h1ε]
  · have hunit (j) : ((ρ.jetMatrix j N).map ι₂).map ε = 1 := by
      rw [Matrix.map_map, ← AlgHom.coe_comp, hε₂]
      exact jetValue_unitArc ρ N j
    rw [Category.assoc, ← hn, ← Category.assoc,
      familySlice_familyJetMap ρ N (exists_jetMatrix_map_inverse ρ N ι₂) hε₁ hunit]
  · rw [Category.assoc, ← hq, ← Category.assoc, familySlice_familyJetMap ρ N h1 hε₂ h1ε]

/-- A map of algebras which is an automorphism after a smooth inclusion gives a smooth map. -/
theorem smooth_baseMap_of_algEquiv {A C : Type u} [CommRing A] [Algebra k A] [CommRing C]
    [Algebra k C] (Δ ι : A →ₐ[k] C) (σ : C ≃ₐ[k] C) (h : σ.toAlgHom.comp ι = Δ)
    (hι : ι.toRingHom.Smooth) : Smooth (baseMap k Δ).left := by
  have : Smooth (Spec.map (CommRingCat.ofHom ι.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact hι
  have : IsIso (CommRingCat.ofHom σ.toRingEquiv.toRingHom) :=
    σ.toRingEquiv.toCommRingCatIso.isIso_hom
  have e : (baseMap k Δ).left = Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ι.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h]
    rfl
  rw [e]
  infer_instance

/-- A map to a tensor product which is an automorphism after the inclusion of the first factor
gives a smooth map of spectra, when the second factor is smooth. -/
theorem smooth_baseMap_tensor {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] (Δ : A →ₐ[k] A ⊗[k] B) (σ : (A ⊗[k] B) ≃ₐ[k] A ⊗[k] B)
    (hσ : σ.toAlgHom.comp Algebra.TensorProduct.includeLeft = Δ) :
    Smooth (baseMap k (R' := A ⊗[k] B) Δ).left :=
  smooth_baseMap_of_algEquiv (C := A ⊗[k] B) Δ Algebra.TensorProduct.includeLeft σ hσ
    (RingHom.smooth_algebraMap.2 inferInstance)

/-- The product of the two jets of a pair is a smooth map of spectra. -/
theorem smooth_baseMap_product [Algebra.Smooth k H]
    (Δ : JetAlgebra k H (2 * N) →ₐ[k] JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))
    (hΔ : ∀ a, ∀ n < 2 * N, Δ (JetAlgebra.coordinate a n) = PowerSeries.coeff n
      (jetSeriesProduct Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (Coalgebra.comul (R := k) a))) :
    Smooth (baseMap k (R' := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) Δ).left := by
  have := JetAlgebra.smooth k H (2 * N)
  obtain ⟨σ, hσ⟩ := exists_pairShear N Δ hΔ
  exact smooth_baseMap_tensor Δ σ hσ

/-- **The product of the jets, the law of the action and the sections at the trivial jets.** -/
theorem exists_jetProduct [Algebra.Smooth k H] :
    ∃ (μ : parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯
          parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⟶
        parameterSpace (k := k) (JetAlgebra k H (2 * N)))
      (s : ρ.latticeAmbient N k ⟶
        parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯ ρ.latticeAmbient N k)
      (s₂ : ρ.latticeAmbient N k ⟶ (parameterSpace (k := k) (JetAlgebra k H (2 * N)) ⨯
          parameterSpace (k := k) (JetAlgebra k H (2 * N))) ⨯ ρ.latticeAmbient N k),
      Smooth μ.left ∧
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (jetAction ρ N) ≫ jetAction ρ N =
        prod.map μ (𝟙 _) ≫ jetAction ρ N ∧
      s ≫ jetAction ρ N = 𝟙 _ ∧ s ≫ prod.snd = 𝟙 _ ∧
      s₂ ≫ prod.map μ (𝟙 _) = s ∧
      s₂ ≫ (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (jetAction ρ N) = s ∧
      s₂ ≫ (Limits.prod.associator _ _ _).hom ≫ prod.snd = s := by
  have key := fun h₁ h₂ h₃ h₄ h₅ => exists_jetProduct_of ρ N
    (C := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.productMap (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) h₁ h₂
    (@asIso _ _ _ _ _ (isIso_lift_baseMap_include _ _)) h₃ h₄ h₅
  exact key (AlgHom.ext fun x => by simp) (AlgHom.ext fun x => by simp) (prod.lift_fst _ _)
    (prod.lift_snd _ _) (smooth_baseMap_product N)

end SatakePackage.LanglandsSatake

end
