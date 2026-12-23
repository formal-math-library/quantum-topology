import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceRetraction

/-!
# The multiplication of a family is a translation followed by that of graphs

Reading the second lattice in the coordinate of the root is translating the graph on the right, as
composition of graphs is associative.  So the multiplication of the family with root `s`, on
`graphs × parameters` and the graphs of a lower window, is the translation by `-s` followed by the
composition of graphs, and it commutes with the retraction of the translation onto any slice.

## Main definitions

* `LanglandsSatake.familyShiftIso`: the translation as an automorphism over the parameters.
* `LanglandsSatake.familyMult`: the multiplication of the family.

## Main results

* `LanglandsSatake.familyMult_fst`: it is the translation followed by the composition.
* `LanglandsSatake.familyMult_sliceRetraction`: the square with the retraction.
* `LanglandsSatake.smooth_familyMult`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ) (s : R)

/-- The translation of graphs on the right by the substitution of the root. -/
def familyShiftIso : graphAmbient ρ b c ⨯ baseOver k R ≅ graphAmbient ρ b c ⨯ baseOver k R :=
  haveI := isIso_graphRightTranslation ρ (a := b) (b := c) (slotTranslation ρ b (-s))
    (slotTranslation_rightInverse ρ b (-s))
  asIso (graphRightTranslation ρ b c (slotTranslation ρ b (-s))
    (slotTranslation_rightInverse ρ b (-s)))

theorem familyShiftIso_snd : (familyShiftIso ρ b c s).hom ≫ prod.snd = prod.snd :=
  graphRightTranslation_snd ρ b c _ _

/-- **The multiplication of the family**: `((Γ, s), Γ') ↦ (Γ ∘ T(-s) ∘ Γ' ∘ Λ₀, s)`. -/
def familyMult :
    (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶
      ρ.latticeAmbient c k ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.snd ≫ graphLattice ρ 0 b) (prod.fst ≫ prod.snd) ≫ rootShift ρ b s ≫
        prod.fst) ≫ graphAct ρ b c) (prod.fst ≫ prod.snd)

/-- The lattice of a product. -/
@[reassoc]
theorem familyMult_lattice :
    familyMult ρ b c s ≫ prod.fst = prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.snd ≫ graphLattice ρ 0 b) (prod.fst ≫ prod.snd) ≫ rootShift ρ b s ≫
        prod.fst) ≫ graphAct ρ b c :=
  prod.lift_fst _ _

/-- The parameter is kept. -/
theorem familyMult_snd : familyMult ρ b c s ≫ prod.snd = prod.fst ≫ prod.snd :=
  prod.lift_snd _ _

/-- It is the map to pairs of the family followed by the second lattice. -/
theorem familyMult_eq (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = b) :
    familyMult ρ b c s = prod.lift (prod.lift (prod.fst ≫ prod.fst)
      (prod.snd ≫ graphLattice ρ 0 b)) (prod.fst ≫ prod.snd) ≫
        familyRootPair ρ s c f hf hfa ≫ prod.map prod.snd (𝟙 _) := by
  have h₁ : familyPair ρ c f hf hfa ≫ prod.fst ≫ prod.snd = prod.fst ≫ graphAct ρ b c :=
    (prod.lift_fst_assoc _ _ _).trans (prod.lift_snd _ _)
  have h₂ : familyPair ρ c f hf hfa ≫ prod.snd = prod.snd := prod.lift_snd _ _
  refine Limits.prod.hom_ext ?_ ?_
  · rw [familyMult_lattice, Category.assoc, Category.assoc, prod.map_fst, familyRootPair_eq,
      Category.assoc, h₁, reassoc_of% pairShift_fst ρ s c, prod.comp_lift_assoc,
      prod.lift_fst_assoc, prod.lift_fst, prod.lift_map_assoc, prod.lift_snd, Category.comp_id]
  · rw [familyMult_snd, Category.assoc, Category.assoc, prod.map_snd, Category.comp_id,
      familyRootPair_eq, Category.assoc, h₂, pairShift_snd, prod.lift_snd]

/-- **It is the translation followed by the composition of graphs.** -/
theorem familyMult_fst :
    familyMult ρ b c s ≫ prod.fst =
      prod.map ((familyShiftIso ρ b c s).hom ≫ prod.fst) (𝟙 _) ≫ graphComp ρ 0 b c ≫
        graphLattice ρ 0 c := by
  have h := congrArg (prod.lift (prod.lift (prod.fst ≫ prod.fst)
      (prod.fst ≫ prod.snd ≫ translationGraph ρ (slotTranslation ρ b (-s))
        (slotTranslation_rightInverse ρ b (-s)))) (prod.snd ≫ graphLattice ρ 0 b) ≫ ·)
    (graphComp_act ρ b b c)
  rw [graphComp_lattice, prod.map_map_assoc, Category.comp_id, Category.id_comp]
  rw [familyMult_lattice]
  simp only [familyShiftIso, graphRightTranslation, asIso_hom, prod.lift_fst]
  simp only [prod.lift_map_assoc, Category.comp_id] at h
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · rw [rootShift, familyActHom_comp_fst, prod.comp_lift_assoc]
    simp [Limits.prod.associator_hom, prod.comp_lift_assoc, prod.lift_map_assoc,
      translationGraph]
    rfl
  · congr 1
    refine Limits.prod.hom_ext ?_ ?_
    · simp [← Category.assoc, prod.comp_lift]
    · simp

/-- **The square with the retraction of the translation.** -/
theorem familyMult_sliceRetraction (φ : R →ₐ[k] k) :
    prod.map (sliceRetraction (familyShiftIso ρ b c s) φ) (𝟙 _) ≫
        prod.map (rationalSlice φ _) (𝟙 _) ≫ familyMult ρ b c s ≫ prod.fst =
      familyMult ρ b c s ≫ prod.fst :=
  prod_map_sliceRetraction (familyShiftIso ρ b c s) φ (familyShiftIso_snd ρ b c s) _
    (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) (familyMult_fst ρ b c s)

/-- **At a point where the root is the origin** it is the composition of graphs. -/
theorem rationalSlice_familyMult (φ : R →ₐ[k] k) (h0 : φ s = 0) :
    prod.map (rationalSlice φ _) (𝟙 _) ≫ familyMult ρ b c s ≫ prod.fst =
      graphComp ρ 0 b c ≫ graphLattice ρ 0 c := by
  have e : prod.lift (prod.snd ≫ graphLattice ρ 0 b)
        (prod.fst ≫ toBaseOver (graphAmbient ρ b c) ≫ baseMap k φ) =
      ((prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶ _) ≫ graphLattice ρ 0 b) ≫
        rationalSlice φ _ := by
    rw [rationalSlice, prod.comp_lift, Category.comp_id, ← Category.assoc prod.fst,
      comp_toBaseOver, ← Category.assoc (_ ≫ graphLattice ρ 0 b), comp_toBaseOver]
  rw [graphComp_lattice]
  rw [familyMult_lattice]
  simp only [prod.comp_lift_assoc, prod.map_fst_assoc, prod.map_snd_assoc, Category.id_comp]
  rw [rationalSlice_comp_fst, rationalSlice_comp_snd, e, Category.assoc,
    reassoc_of% rationalSlice_rootShift ρ b s φ h0]
  congr 1
  refine Limits.prod.hom_ext ?_ ?_
  · simp [rationalSlice]
  · simp [rationalSlice]

/-- **It is smooth.** -/
theorem smooth_familyMult : Smooth (familyMult ρ b c s).left := by
  let σ : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ≅
      (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R :=
    { hom := prod.lift
        (prod.lift (prod.fst ≫ (prod.fst : graphAmbient ρ b c ⨯ baseOver k R ⟶ _))
          (prod.snd : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶ _))
        (prod.fst ≫ prod.snd)
      inv := prod.lift
        (prod.lift (prod.fst ≫ (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶ _))
          (prod.snd : (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R ⟶ _))
        (prod.fst ≫ prod.snd)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  have e : familyMult ρ b c s = prod.map (familyShiftIso ρ b c s).hom (𝟙 _) ≫ σ.hom ≫
      prod.map (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) (𝟙 _) := by
    refine Limits.prod.hom_ext ?_ ?_
    · have hk : prod.map (familyShiftIso ρ b c s).hom (𝟙 (graphAmbient ρ 0 b)) ≫
          prod.lift (prod.fst ≫ prod.fst) prod.snd =
            prod.map ((familyShiftIso ρ b c s).hom ≫ prod.fst) (𝟙 _) := by
        ext <;> simp
      rw [familyMult_fst]
      simp only [σ, Category.assoc, prod.map_fst, prod.lift_fst_assoc]
      rw [reassoc_of% hk]
    · simp [familyMult, σ, familyShiftIso_snd]
  have := smooth_graphComp ρ 0 b c
  have := smooth_graphLattice ρ 0 c
  have : Smooth (graphComp ρ 0 b c ≫ graphLattice ρ 0 c).left :=
    MorphismProperty.comp_mem @Smooth.{u} _ _ ‹Smooth (graphComp ρ 0 b c).left› this
  have h : Smooth (prod.map (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) (𝟙 (baseOver k R))).left :=
    MorphismProperty.of_isPullback (P := @Smooth) ((isPullback_prod_map_left
      (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) (baseOver k R)).map (Over.forget _)) this
  have : IsIso (prod.map (familyShiftIso ρ b c s).hom (𝟙 (graphAmbient ρ 0 b))) := inferInstance
  have hσ : IsIso σ.hom := σ.isIso_hom
  rw [e, Over.comp_left, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _)
    (MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso σ.hom) h)

end SatakePackage.LanglandsSatake

end
