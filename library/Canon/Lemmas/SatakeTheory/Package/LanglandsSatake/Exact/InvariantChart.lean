import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# An invariant module on the chart of a section

Maps which differ by an action have one inverse image of a module invariant along it.  On the chart
of slice data over an open `U = Spec R` times the parameters `K` the lattice of the graph with the
factor of level `a` is the unmoved map to `U × Amb a`, while the map to pairs is the shear followed
by the graft.  So for a module on pairs of lattices invariant in the second factor along the family
the inverse image by the first map is that by the shear of its restriction to `U × Amb a`.

## Main definitions

* `LanglandsSatake.pairInclusion`: the pairs with first lattice in the open.
* `LanglandsSatake.unmovedMap`: the shear by unit matrices.

## Main results

* `LanglandsSatake.nonempty_transferPullback_iso_of_isInvariantAlong`
* `LanglandsSatake.nonempty_transferPullback_comp_iso_of_isInvariantAlong`
* `LanglandsSatake.isOpenImmersion_pairInclusion`
* `LanglandsSatake.lift_point_map_graphLattice`
* `LanglandsSatake.nonempty_transferPullback_unmoved_iso`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry

open scoped TensorProduct

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Invariant

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom]

/-- An invariant module has one inverse image along the two maps. -/
theorem nonempty_transferPullback_iso_of_isInvariantAlong (a p : Z ⟶ X)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (h : IsInvariantAlong a p M) : Nonempty (transferPullback a M ≅ transferPullback p M) := by
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := h
  obtain ⟨ea⟩ := nonempty_iso_of_isUniversal hφ (isUniversal_transferUnit a hM)
  obtain ⟨ep⟩ := nonempty_iso_of_isUniversal hφ' (isUniversal_transferUnit p hM)
  exact ⟨ea.symm ≪≫ ep⟩

/-- Composites with two maps along which a module is invariant have one inverse image of it. -/
theorem nonempty_transferPullback_comp_iso_of_isInvariantAlong (ψ : Y ⟶ Z) (a p : Z ⟶ X)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (h : IsInvariantAlong a p M) :
    Nonempty ((transferBimodule (ψ ≫ a)).sheafTensorOnSheaves.obj M ≅
      (transferBimodule (ψ ≫ p)).sheafTensorOnSheaves.obj M) := by
  obtain ⟨e⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a p hM h
  exact ⟨((transferPullbackCompIso ψ a).app M).symm ≪≫
    (transferBimodule ψ).sheafTensorOnSheaves.mapIso e ≪≫
      (transferPullbackCompIso ψ p).app M⟩

end Invariant

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R]

/-- The ambient over the ring of an open as pairs with first lattice in the open. -/
abbrev pairInclusion (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k) :
    familySource ρ R a ⟶ ρ.latticeAmbient b k ⨯ ρ.latticeAmbient a k :=
  prod.lift (familyParameter ρ R a ≫ u) (ρ.ambientProjection a R)

/-- The pairs with first lattice in an open form an open subscheme. -/
theorem isOpenImmersion_pairInclusion (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k)
    [IsOpenImmersion u.left] : IsOpenImmersion (pairInclusion ρ (a := a) u).left := zeta% clean% by
  let A := ρ.latticeAmbient a k
  let l := prod.lift (ρ.ambientProjection a R) (familyParameter ρ R a)
  have : IsIso l := isIso_familySource_lift ρ R a
  have : IsIso l.left := inferInstanceAs (IsIso ((Over.forget _).map l))
  have : IsIso (prod.braiding (ρ.latticeAmbient b k) A).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map _))
  have : IsOpenImmersion (prod.map (𝟙 A) u).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((isPullback_prod_map_id A u).map (Over.forget _)).flip ‹IsOpenImmersion u.left›
  have e : pairInclusion ρ (a := a) u =
      l ≫ prod.map (𝟙 A) u ≫ (prod.braiding (ρ.latticeAmbient b k) A).inv := by
    refine Limits.prod.hom_ext ((prod.lift_fst _ _).trans ?_) ((prod.lift_snd _ _).trans ?_)
    · rw [Category.assoc, Category.assoc, prod.braiding_inv, prod.lift_fst, prod.map_snd]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) (prod.lift_snd _ _))).symm
    · rw [Category.assoc, Category.assoc, prod.braiding_inv, prod.lift_snd, prod.map_fst,
        Category.comp_id]
      exact (prod.lift_fst _ _).symm
  rw [e, Over.comp_left, Over.comp_left]
  infer_instance

variable {K : Type u} [CommRing K] [Algebra k K]
  (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k)

/-- The unmoved map from the chart to the pairs with first lattice in the open. -/
abbrev unmovedMap (a : ℕ) (R K : Type u) [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] :
    familySource ρ (R ⊗[k] K) a ⟶ familySource ρ R a :=
  familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) (fun _ => 1)
    fun _ => ⟨1, one_mul 1⟩

/-- On the chart of a point over `U` the lattice of the graph with the projection is unmoved. -/
theorem lift_point_map_graphLattice (p : parameterSpace (k := k) (R ⊗[k] K) ⟶ graphAmbient ρ a b)
    (hq : p.left ≫ (graphLattice ρ a b).left = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K).toRingHom) ≫ u.left) :
    prod.lift (familyParameter ρ (R ⊗[k] K) a ≫ p) (ρ.ambientProjection a (R ⊗[k] K)) ≫
        prod.map (graphLattice ρ a b) (𝟙 _) =
      unmovedMap ρ a R K ≫ pairInclusion ρ u := by
  refine (prod.lift_map _ _ _ _).trans ?_
  rw [prod.comp_lift, familyMap_one_projection, Category.comp_id]
  refine congrArg (fun f => prod.lift f (ρ.ambientProjection a (R ⊗[k] K))) ?_
  refine Over.OverMorphism.ext ?_
  show ((ρ.latticeAmbient a (R ⊗[k] K)).hom ≫ p.left) ≫ (graphLattice ρ a b).left =
    (unmovedMap ρ a R K).left ≫ (ρ.latticeAmbient a R).hom ≫ u.left
  rw [Category.assoc]
  refine (congrArg ((ρ.latticeAmbient a (R ⊗[k] K)).hom ≫ ·) hq).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ u.left) (familyMap_parameter ρ a
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) (fun _ => 1)
      fun _ => ⟨1, one_mul 1⟩).symm)).trans (Category.assoc _ _ _)

variable [CharZero k] [Algebra.Smooth k R] [Algebra.Smooth k K]
  (M₀ : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K) (hM₀ : ∀ j, ∃ E, M₀ j * E = 1)
  (hC : ∀ j, ∃ E, (M₀ j).map
    (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom * E = 1)
  {E₀ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient a k))}

/-- **An invariant module on the chart.** Its inverse image by the unmoved map is the inverse image
by the shear of its restriction to the pairs over the open. -/
theorem nonempty_transferPullback_unmoved_iso
    (hE₀ : isQuasicoherentDModule _ E₀)
    (hinv : IsInvariantAlong (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.familyAction a M₀ hM₀))
      (prod.map (𝟙 (ρ.latticeAmbient b k)) (ρ.ambientProjection a K)) E₀) :
    Nonempty ((transferBimodule (unmovedMap ρ a R K ≫ pairInclusion ρ u)).sheafTensorOnSheaves.obj
        E₀ ≅
      (transferBimodule (familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K)
        (fun j => (M₀ j).map (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom)
          hC)).sheafTensorOnSheaves.obj
        ((transferBimodule (pairInclusion ρ u)).sheafTensorOnSheaves.obj E₀)) := by
  have : Smooth (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient a k).hom :=
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ b)
      (smoothSeparated_latticeAmbient ρ a)).1
  have : Smooth (ρ.latticeAmbient b k ⨯ familySource ρ K a).hom :=
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ b)
      (smoothSeparated_familySource ρ K a)).1
  have : Smooth (familySource ρ R a).hom := (smoothSeparated_familySource ρ R a).1
  let l : R →ₐ[k] R ⊗[k] K := Algebra.TensorProduct.includeLeft
  let ψ : familySource ρ (R ⊗[k] K) a ⟶ ρ.latticeAmbient b k ⨯ familySource ρ K a :=
    prod.lift (unmovedMap ρ a R K ≫ familyParameter ρ R a ≫ u)
      (familyMap ρ a (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K) (fun _ => 1)
        fun _ => ⟨1, one_mul 1⟩)
  have hp : ψ ≫ prod.map (𝟙 _) (ρ.ambientProjection a K) =
      unmovedMap ρ a R K ≫ pairInclusion ρ u := by
    rw [prod.lift_map, Category.comp_id, familyMap_one_projection, prod.comp_lift,
      familyMap_one_projection]
  have hparam : unmovedMap ρ a R K ≫ familyParameter ρ R a =
      familyMap ρ a l (fun j => (M₀ j).map
        (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom) hC ≫
          familyParameter ρ R a :=
    Over.OverMorphism.ext ((familyMap_parameter ρ a l (fun _ => 1) fun _ => ⟨1, one_mul 1⟩).trans
      (familyMap_parameter ρ a l _ hC).symm)
  have ha : ψ ≫ prod.map (𝟙 _) (ρ.familyAction a M₀ hM₀) =
      familyMap ρ a l (fun j => (M₀ j).map
        (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom) hC ≫
          pairInclusion ρ u := by
    rw [prod.lift_map, Category.comp_id, prod.comp_lift,
      familyMap_tensor_projection ρ a R K M₀ hM₀ hC, reassoc_of% hparam]
  obtain ⟨e⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong ψ _ _ hE₀ hinv
  exact ⟨(transferPullbackCongr hp).symm.app E₀ ≪≫ e.symm ≪≫ (transferPullbackCongr ha).app E₀ ≪≫
    ((transferPullbackCompIso _ (pairInclusion ρ u)).app E₀).symm⟩

end SatakePackage.LanglandsSatake

end
