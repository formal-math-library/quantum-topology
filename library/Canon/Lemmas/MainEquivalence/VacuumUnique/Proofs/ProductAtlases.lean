import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.Chart.RootCocycles
import Canon.Lemmas.MainEquivalence.VacuumUnique.FactorCocycles
import Canon.Lemmas.MainEquivalence.VacuumUnique.FactorGluings

/-!
# Matched atlases for a product of pinned groups

Maps from the torus bundle of a product of pinned groups to torus bundles of the factors map the
bundles with this torus bundle to those for the factors.  The product of free atlases for the
factors is a free atlas for the product, and the root character is the sum of those of the
factors.

## Main definitions

* `MainEquivalence.VacuumUnique.ProductAtlas`: matched atlases for a product.

## Main results

* `MainEquivalence.VacuumUnique.nonempty_productAtlas`: their existence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard
open SatakeTheory.MainEquivalence (isFreeAtlas isogenyHom)
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

/-- Polynomial coordinates of two algebras are coordinates of their tensor product. -/
theorem bijective_aeval_append {k A₁ A₂ : Type*} [CommRing k] [CommRing A₁] [Algebra k A₁]
    [CommRing A₂] [Algebra k A₂] {m n : ℕ} {x : Fin m → A₁} {y : Fin n → A₂}
    (hx : Function.Bijective (MvPolynomial.aeval (R := k) x))
    (hy : Function.Bijective (MvPolynomial.aeval (R := k) y)) :
    Function.Bijective (MvPolynomial.aeval (R := k)
      (Fin.append (fun t => x t ⊗ₜ[k] (1 : A₂)) fun t => (1 : A₁) ⊗ₜ[k] y t)) := by
  let e := (MvPolynomial.renameEquiv k finSumFinEquiv.symm).trans
    ((MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ hx) (AlgEquiv.ofBijective _ hy)))
  have h₁ (t) : (MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm (.X (.inl t)) =
      .X t ⊗ₜ 1 := (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.tensorEquivSum_X_tmul_one t).symm
  have h₂ (t) : (MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm (.X (.inr t)) =
      1 ⊗ₜ .X t := (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.tensorEquivSum_one_tmul_X t).symm
  have : MvPolynomial.aeval (R := k) (Fin.append (fun t => x t ⊗ₜ[k] (1 : A₂)) fun t =>
      (1 : A₁) ⊗ₜ[k] y t) = e.toAlgHom := MvPolynomial.algHom_ext fun t => by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · simp [e, h₁]
    · simp [e, h₂]
  rw [this]
  exact e.bijective

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ X : Type u}
  [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup C}
  {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup C}
  {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {χ₁ : (bunUnipotentStack P₁.toBorelTorus C F₁).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {χ₂ : (bunUnipotentStack P₂.toBorelTorus C F₂).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

variable (χ χ₁ χ₂) in
/-- **Matched atlases for a product**: free atlases of the stacks for the factors whose product is a
free atlas of the stack for the product, such that the bundles of the product induce those of the
factors and the character is the sum of the two characters. -/
structure ProductAtlas where
  /-- The bundle for the product. -/
  point : BunUnipotentPoint P.toBorelTorus C F
  /-- The bundle for the first factor. -/
  left : BunUnipotentPoint P₁.toBorelTorus C F₁
  /-- The bundle for the second factor. -/
  right : BunUnipotentPoint P₂.toBorelTorus C F₂
  /-- The functions on the atlas of the product. -/
  equiv : left.borel.algebra ⊗[k] right.borel.algebra ≃ₐ[k] point.borel.algebra
  /-- The bundle for the first factor is induced. -/
  toLeft : left.groupPoint ⟶
    (inducedFunctor C (isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂))).obj point.groupPoint
  /-- The bundle for the second factor is induced. -/
  toRight : right.groupPoint ⟶
    (inducedFunctor C (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂))).obj point.groupPoint
  exists_polynomial_left : ∃ n, Nonempty (MvPolynomial (Fin n) k ≃ₐ[k] left.borel.algebra)
  exists_polynomial_right : ∃ n, Nonempty (MvPolynomial (Fin n) k ≃ₐ[k] right.borel.algebra)
  isFreeAtlas : IsFreeAtlas (bunUnipotentStack P.toBorelTorus C F).p point
  isFreeAtlas_left : IsFreeAtlas (bunUnipotentStack P₁.toBorelTorus C F₁).p left
  isFreeAtlas_right : IsFreeAtlas (bunUnipotentStack P₂.toBorelTorus C F₂).p right
  toLeft_map : toLeft.map =
    CommAlgCat.ofHom (equiv.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  toRight_map : toRight.map =
    CommAlgCat.ofHom (equiv.toAlgHom.comp Algebra.TensorProduct.includeRight)
  lineValue_eq : equiv (lineValue χ₁ left ⊗ₜ 1) + equiv (1 ⊗ₜ lineValue χ₂ right) =
    lineValue χ point

/-- **Matched atlases for a product** exist. -/
theorem nonempty_productAtlas (hP : IsProduct P₁ P₂ P j₁ j₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (q₁ : TorusBundleMap j₁ F F₁) (q₂ : TorusBundleMap j₂ F F₂)
    (hχ : IsRootCharacter P F χ) (hχ₁ : IsRootCharacter P₁ F₁ χ₁)
    (hχ₂ : IsRootCharacter P₂ F₂ χ₂) : Nonempty (ProductAtlas χ χ₁ χ₂) := by
  classical
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  obtain ⟨h, _⟩ := isReductive_tensorProduct h₁ h₂
  have : Algebra.FinitePresentation k H₁ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k H₂ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (H₁ ⊗[k] H₂) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨ι, _, D, b, -, hD, -⟩ := P.toBorelTorus.exists_cellDatum h
  obtain ⟨ι₁, _, D₁, b₁, -, hD₁, -⟩ := P₁.toBorelTorus.exists_cellDatum h₁
  obtain ⟨ι₂, _, D₂, b₂, -, hD₂, -⟩ := P₂.toBorelTorus.exists_cellDatum h₂
  obtain ⟨w⟩ := nonempty_torusFrame F
  obtain ⟨c₁⟩ := (q₁.frame w).nonempty_rootCocycles D₁
  obtain ⟨c₂⟩ := (q₂.frame w).nonempty_rootCocycles D₂
  obtain ⟨l, hl, hs, hv⟩ := TorusFrame.exists_lineValue_eq hχ h hD w
  obtain ⟨l₁, hl₁, hs₁, hv₁⟩ := TorusFrame.exists_lineValue_eq hχ₁ h₁ hD₁ (q₁.frame w)
  obtain ⟨l₂, hl₂, hs₂, hv₂⟩ := TorusFrame.exists_lineValue_eq hχ₂ h₂ hD₂ (q₂.frame w)
  obtain ⟨i₁, v₁, z₁, hi₁, hc₁, hp₁, hx₁⟩ := exists_matched_cocycles hP.isFactor_left h₁ hD hD₁ w
    q₁ c₁ hl hs hl₁ hs₁ hχ₁
  obtain ⟨i₂, v₂, z₂, hi₂, hc₂, hp₂, hx₂⟩ := exists_matched_cocycles hP.isFactor_right h₂ hD hD₂ w
    q₂ c₂ hl hs hl₂ hs₂ hχ₂
  -- the atlases of the factors
  obtain ⟨N₁, a₁, x₁, hb₁, ha₁, hN₁⟩ := c₁.exists_atlasPoint h₁ hD₁
  obtain ⟨N₂, a₂, x₂, hb₂, ha₂, hN₂⟩ := c₂.exists_atlasPoint h₂ hD₂
  -- the atlas of the product
  have hi (t) : D.P.root (Fin.append i₁ i₂ t) ∈ P.positiveRoots := by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [Fin.append_left, hi₁]
      exact hP.mem_positiveRoots_left (c₁.root_mem t)
    · rw [Fin.append_right, hi₂]
      exact hP.mem_positiveRoots_right (c₂.root_mem t)
  let y : Fin (c₁.number + c₂.number) → a₁.borel.algebra ⊗[k] a₂.borel.algebra :=
    Fin.append (fun t => x₁ t ⊗ₜ 1) fun t => 1 ⊗ₜ x₂ t
  obtain ⟨a, e, ha⟩ := TorusFrame.exists_isGluedBy_gluing (w := w) h hD hi (Fin.append v₁ v₂)
    (.of k (a₁.borel.algebra ⊗[k] a₂.borel.algebra)) y
  obtain ⟨N, hN⟩ := TorusFrame.exists_coproduct_gluing (w := w) h hD hi (f := Fin.append v₁ v₂)
    fun s hs => by
      obtain hs' | hs' := hP.exists_eq_of_mem_roots (P.positiveRoots_subset hs)
      · refine top_unique ((hp₁ s hs hs').ge.trans (sup_le_sup_right (Submodule.span_mono ?_) _))
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨Fin.castAdd _ t, (Fin.append_left ..).trans ht, Fin.append_left ..⟩
      · refine top_unique ((hp₂ s hs hs').ge.trans (sup_le_sup_right (Submodule.span_mono ?_) _))
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨Fin.natAdd _ t, (Fin.append_right ..).trans ht, Fin.append_right ..⟩
  have hb : Function.Bijective (MvPolynomial.aeval (R := k) fun t => e (y t)) := by
    have : MvPolynomial.aeval (R := k) (fun t => e (y t)) =
        (e : _ →ₐ[k] _).comp (MvPolynomial.aeval y) := MvPolynomial.algHom_ext fun t => by simp
    rw [this]
    exact e.bijective.comp (bijective_aeval_append hb₁ hb₂)
  have he : (fun t => e (y t)) = Fin.append (fun t => e (x₁ t ⊗ₜ 1)) fun t => e (1 ⊗ₜ x₂ t) := by
    refine funext fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t
    · simp only [y, Fin.append_left]
    · simp only [y, Fin.append_right]
  rw [he] at ha hb
  -- the bundles of the factors
  have hr₁ (t) : D.P.root (i₁ t) ∉ Set.range j₂ := by
    rintro ⟨y, hy⟩
    have := hP.bijective.1 (a₁ := (D₁.P.root (c₁.index t), 0)) (a₂ := (0, y)) (by simp [← hi₁, hy])
    exact (c₁.root_mem t).1 (congrArg Prod.fst this)
  have hr₂ (t) : D.P.root (i₂ t) ∉ Set.range j₁ := by
    rintro ⟨y, hy⟩
    have := hP.bijective.1 (a₁ := (0, D₂.P.root (c₂.index t))) (a₂ := (y, 0)) (by simp [← hi₂, hy])
    exact (c₂.root_mem t).1 (congrArg Prod.snd this)
  obtain ⟨μ₁, hμ₁⟩ := q₁.exists_hom_induced (φ := FDComod.includeLeftBialgHom k H₁ H₂) ha ha₁
    (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) (by
      rw [q₁.comap_gluing_left hP.isFactor_left hD hD₁ (j := c₁.index) (fun t => hx₁ t _) hr₂]
      refine (congrArg (w.curve.GluesSame · _) ((q₁.frame w).pointsMap_gluing D₁ _ _ x₁ _)).mpr ?_
      exact (q₁.frame w).gluesSame_smul D₁ c₁.index c₁.value _ z₁)
  obtain ⟨μ₂, hμ₂⟩ := q₂.exists_hom_induced (φ := FDComod.includeRightBialgHom k H₁ H₂) ha ha₂
    (e.toAlgHom.comp Algebra.TensorProduct.includeRight) (by
      rw [q₂.comap_gluing_right hP.isFactor_right hD hD₂ (j := c₂.index) hr₁ fun t => hx₂ t _]
      refine (congrArg (w.curve.GluesSame · _) ((q₂.frame w).pointsMap_gluing D₂ _ _ x₂ _)).mpr ?_
      exact (q₂.frame w).gluesSame_smul D₂ c₂.index c₂.value _ z₂)
  refine ⟨⟨a, a₁, a₂, e, μ₁, μ₂, ⟨_, ⟨AlgEquiv.ofBijective _ hb₁⟩⟩,
    ⟨_, ⟨AlgEquiv.ofBijective _ hb₂⟩⟩, isFreeAtlas (hN hb ha), isFreeAtlas hN₁, isFreeAtlas hN₂,
    hμ₁, hμ₂, ?_⟩⟩
  rw [hv₁ a₁ _ _ _ c₁.root_mem ha₁, hv₂ a₂ _ _ _ c₂.root_mem ha₂, hv a _ _ _ hi ha,
    Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hc₁, hc₂, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]

end MainEquivalence.VacuumUnique

end
