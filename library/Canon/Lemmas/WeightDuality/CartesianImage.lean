import Canon.Lemmas.EtaleDuality.Scalars.SmoothImage
import Canon.Lemmas.WeightDuality.InverseImage
import Canon.Lemmas.WeightDuality.LocalComparison
import Canon.Lemmas.WeightDuality.OpenPreimage
import Canon.Lemmas.WeightDuality.SmoothCartesian

/-!
# Direct images from open substacks are compatible with inverse images

Let `j` be the inclusion of an open substack of an algebraic quotient stack. The higher direct
images of the restriction of a constructible Weil sheaf to the open substack are compatible with
inverse images, by smooth base change.

## Main results

* `WeightDuality.isCartesian_homology_extension`
-/

open CategoryTheory Limits AlgebraicGeometry DerivedCategory WebsterWilliamson QuotientStack
  EtaleDuality Charts ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} (f : p ⟶ q) (U : OpenPart S)

/-- Every point of an open subscheme has an affine étale neighbourhood in it. -/
theorem exists_affineEtale_range_subset {X : Scheme.{0}} (O : X.Opens) {x : X} (hx : x ∈ O) :
    ∃ W : X.AffineEtale, Set.range W.hom ⊆ (O : Set X) ∧ x ∈ Set.range W.hom := by
  obtain ⟨W, a, y, hy⟩ := exists_affineEtale (Scheme.Etale.mk O.ι) ⟨x, hx⟩
  have h : a.left ≫ O.ι = W.hom := MorphismProperty.Over.w a
  refine ⟨W, ?_, y, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [← h]
    exact (a.left z).2
  · rw [← h]
    exact congrArg O.ι hy

/-- The preimages of an open substack in schemes over the stack are compatible. -/
theorem openPreimage_eq : openPreimage U p = schemeMap f ⁻¹ᵁ openPreimage U q := by
  have h (W : p.spectrum.AffineEtale) : Set.range W.hom ⊆ (openPreimage U p : Set p.spectrum) ↔
      Set.range W.hom ⊆ (schemeMap f ⁻¹ᵁ openPreimage U q : Set p.spectrum) := by
    refine (openSubstack_smallCharts_iff (m := 0) W).symm.trans ((openSubstack_iff (smallMap p 0 W ≫
      (LisseEtale.charts S F 0).map f)).trans (Set.range_subset_iff.trans ?_).symm)
    rw [← QuotientStack.specMap_algebraMap W]
    rfl
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨W, hW, hx⟩ := exists_affineEtale_range_subset _ hx
    exact (h W).1 hW hx
  · obtain ⟨W, hW, hx⟩ := exists_affineEtale_range_subset _ hx
    exact (h W).2 hW hx

variable {f U} {R : Type} [CommRing R]

/-- A power of `ℓ` kills the members of a constructible `ℓ`-adic sheaf. -/
theorem pow_smul_id_levelSheaf {ℓ : ℕ} {V : WeilSheaf S F R}
    (hV : Charts.IsConstructible ℓ V) (m : ℕ) : ℓ ^ m • 𝟙 (levelSheaf V m) = 0 := by
  obtain ⟨-, -, h, ⟨hc⟩⟩ := hV m
  have : Epi ((levelSystem V).map (homOfLE m.le_succ).op) := epi_of_isColimit_cofork hc
  have h₀ : ℓ ^ m • 𝟙 ((levelSystem V).obj (.op m)) = 0 := by
    rw [← cancel_epi ((levelSystem V).map (homOfLE m.le_succ).op), Preadditive.comp_nsmul,
      Category.comp_id, comp_zero, ← h, Preadditive.nsmul_comp, Category.id_comp]
  exact h₀

/-- A complex on a quotient stack has a map to its direct image from an open substack, which is an
isomorphism on the open substack. -/
theorem exists_isIso_map_extension (M : Plus (WeilSheaf S F R)) :
    ∃ η : M ⟶ (extension F R U true).obj M,
      ∀ n, IsIso ((restriction F R U).map ((Plus.homologyFunctor _ n).map η)) := by
  have : PreservesFiniteLimits (restriction F R U) :=
    have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have : PreservesFiniteColimits (restriction F R U) :=
    have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  have h := (restrictionAdjunction F R U).fullyFaithfulROfIsIsoCounit
  have := h.full
  have := h.faithful
  have := preservesFiniteLimits_extension (extensionByZeroAdjunction F R U)
    (restrictionAdjunction F R U)
  have : (restriction F R U).PreservesInjectiveObjects :=
    ⟨fun {X} _ ↦ Injective.injective_of_adjoint (extensionByZeroAdjunction F R U) X⟩
  let : HasDerivedCategory (Sheaf (openTopology F U) (ModuleCat.{0} R)) := .standard _
  obtain ⟨η, hη⟩ := exists_isIso_map_localisation (restrictionAdjunction F R U) M
  exact ⟨η, isIso_mapDerivedPlus_map_iff.1 hη⟩

variable {m : ℕ}

/-- A map of Weil sheaves that is an isomorphism on an open substack is one on its preimages. -/
theorem isIso_pull_toSmall_map {W W' : WeilSheaf S F R} {φ : W ⟶ W'}
    (h : IsIso ((restriction F R U).map φ)) :
    IsIso ((EtaleSheaf.pull R (openPreimage U p).ι).map ((toSmall p m R).map φ)) := by
  have : PreservesFiniteLimits (restriction F R U) :=
    have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have : PreservesFiniteColimits (restriction F R U) :=
    have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  exact isIso_map_of_kernel_le (kernel_restriction_le U) φ

/-- The preimages of an open substack form a cartesian square. -/
theorem exists_isPullback_openPreimage :
    ∃ g', IsPullback g' (openPreimage U p).ι (openPreimage U q).ι (schemeMap f) := by
  rw [openPreimage_eq f U]
  exact ⟨_, isPullback_morphismRestrict _ _⟩

/-- A power of `ℓ` kills the restriction of a member of a sheaf to the preimage of an open
substack, if it kills this member. -/
theorem pow_smul_id_pull_toSmall {ℓ : ℕ} {V : WeilSheaf S F R}
    (hV : ℓ ^ m • 𝟙 (levelSheaf V m) = 0) :
    (ℓ : R) ^ m • 𝟙 ((EtaleSheaf.pull R (openPreimage U p).ι).obj ((toSmall p m R).obj V)) = 0 := by
  let G := lisseToSmall p R ⋙ EtaleSheaf.pull R (openPreimage U p).ι
  let i : (EtaleSheaf.pull R (openPreimage U p).ι).obj ((toSmall p m R).obj V) ≅
      G.obj (levelSheaf V m) :=
    (EtaleSheaf.pull R (openPreimage U p).ι).mapIso ((toSmallIso p R m).app V)
  have h : ℓ ^ m • 𝟙 (G.obj (levelSheaf V m)) = 0 := by
    rw [← G.map_id, ← G.map_nsmul, hV, G.map_zero]
  have e := i.hom_inv_id.symm.trans (congrArg (i.hom ≫ ·) (Category.id_comp _).symm)
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, e, ← Preadditive.comp_nsmul,
    ← Preadditive.nsmul_comp, h, zero_comp, comp_zero]

variable [IsAlgClosure k F]

/-- On a scheme over the stack, the direct image of a complex from an open substack is the direct
image from the preimage of the substack. -/
theorem isIso_unit_toSmall_extension (M : Plus (WeilSheaf S F R)) :
    IsIso ((EtaleComplex.pullPushAdj R (openPreimage U p).ι).unit.app
      ((toSmall p m R).mapDerivedPlus.obj ((extension F R U true).obj M))) := by
  obtain ⟨e⟩ := nonempty_toSmall_extension_iso p m R U M
  exact (NatTrans.isIso_app_iff_of_iso _ e).2 inferInstance

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The inverse image along a smooth map of the direct image of a sheaf from an open substack is a
direct image from the preimage of the substack. -/
theorem isIso_unit_pull_toSmall_extension [Smooth (schemeMap f)] {V : WeilSheaf S F R}
    (hV : ℓ ^ m • 𝟙 (levelSheaf V m) = 0) :
    IsIso ((EtaleComplex.pullPushAdj R (openPreimage U p).ι).unit.app
      ((toSmall q m R ⋙ EtaleSheaf.pull R (schemeMap f)).mapDerivedPlus.obj
        ((extension F R U true).obj ((Plus.singleFunctor _ 0).obj V)))) := by
  let M := (Plus.singleFunctor _ 0).obj V
  obtain ⟨e⟩ := nonempty_toSmall_extension_iso q m R U M
  let X := (toSmall q m R).obj V
  let L := (EtaleSheaf.pull R (openPreimage U q).ι).obj X
  let e₁ : (toSmall q m R).mapDerivedPlus.obj M ≅ (Plus.singleFunctor _ 0).obj X :=
    (mapDerivedPlusSingleIso (toSmall q m R) 0).app V
  let e₂ : (EtaleComplex.pull R (openPreimage U q).ι).obj ((Plus.singleFunctor _ 0).obj X) ≅
      (Plus.singleFunctor _ 0).obj L := (EtaleComplex.pullSingleIso R _ 0).app X
  let e₃ := ((toSmall q m R).mapDerivedPlusComp (EtaleSheaf.pull R (schemeMap f))).app
    ((extension F R U true).obj M) ≪≫ (EtaleComplex.pull R (schemeMap f)).mapIso (e ≪≫
      (EtaleComplex.push R _).mapIso ((EtaleComplex.pull R _).mapIso e₁ ≪≫ e₂))
  refine (NatTrans.isIso_app_iff_of_iso _ e₃).2 ?_
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hF : (ℓ : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (map_ne_zero _).2 (NeZero.ne _)
  obtain ⟨g', sq⟩ := exists_isPullback_openPreimage (f := f) (U := U)
  have (p : LisseEtale S F) : IsNoetherianRing p.ring := by
    let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F p.ring := p.finiteType
    exact Algebra.FiniteType.isNoetherianRing F p.ring
  exact EtaleComplex.isIso_unit_pull_push hF
    (Spec.map (CommRingCat.ofHom q.structureMap.toRingHom)) sq (pow_smul_id_pull_toSmall hV) 0

/-- The higher direct images from an open substack are compatible with inverse images. -/
theorem isCartesian_homology_extension [S.IsAlgebraic] {V : WeilSheaf S F R}
    (hV : Charts.IsConstructible ℓ V) (U : OpenPart S) (n : ℤ) (m : ℕ) :
    IsCartesian S F R (levelSheaf ((Plus.homologyFunctor _ n).obj
      ((extension F _ U true).obj ((Plus.singleFunctor _ 0).obj V))) m) := by
  refine isCartesian_of_smooth fun {p q} f hf ↦
    isInverseImageOnSections_of_isIso_toSmallPull ?_
  have : Smooth (schemeMap f) := HasRingHomProperty.Spec_iff.2 hf
  obtain ⟨η, hη⟩ := exists_isIso_map_extension (U := U) ((Plus.singleFunctor _ 0).obj V)
  refine isIso_app_homology_of_isIso_unit (L := EtaleSheaf.pull R (openPreimage U p).ι)
    (EtaleComplex.pullPushAdj R _) (toSmallPull f R m) η ?_ (fun i ↦ ?_) (fun i ↦ ?_)
      (isIso_unit_pull_toSmall_extension (pow_smul_id_levelSheaf hV m))
        (isIso_unit_toSmall_extension _) n
  · exact isIso_app_homology_single _ (isIso_toSmallPull_app fun _ _ f ↦ (hV m).2.1 f)
  · obtain ⟨g', sq⟩ := exists_isPullback_openPreimage (f := f) (U := U)
    have := isIso_pull_toSmall_map (p := q) (m := m) (hη i)
    let e : EtaleSheaf.pull R (openPreimage U q).ι ⋙ EtaleSheaf.pull R g' ≅
        EtaleSheaf.pull R (schemeMap f) ⋙ EtaleSheaf.pull R (openPreimage U p).ι :=
      (EtaleSheaf.pullComp sq.w).symm ≪≫ EtaleSheaf.pullComp rfl
    exact (NatIso.isIso_map_iff e ((toSmall q m R).map
      ((Plus.homologyFunctor _ i).map η))).1 (Functor.map_isIso (EtaleSheaf.pull R g') _)
  · exact isIso_pull_toSmall_map (hη i)

end WeightDuality
