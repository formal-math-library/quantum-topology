import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.GraphTranslation

/-!
# Translations of graphs in families

A family of invertible matrices over `Spec K` translates the product of the graphs with `Spec K`
on either side: the translations are isomorphisms, the inverse matrices giving the inverses.  It
also translates lattices through its graphs, and the graph of the identity acts as the identity.

## Main definitions

* `LanglandsSatake.graphLeftTranslation`, `LanglandsSatake.graphRightTranslation`.
* `LanglandsSatake.latticeShear`: the translation of a lattice by matrices over a parameter space.

## Main results

* `LanglandsSatake.isPointOf_graphLeftTranslation`,
  `LanglandsSatake.isPointOf_graphRightTranslation`.
* `LanglandsSatake.isIso_graphLeftTranslation`, `LanglandsSatake.isIso_graphRightTranslation`.
* `LanglandsSatake.isPointOf_latticeShear`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Relation

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [DecidableEq ι]

/-- The graph of the identity is a unit on the right. -/
theorem relationComp_ker_one_right (N : Submodule A (ι ⊕ κ → A)) :
    relationComp N (LinearMap.ker
      (Matrix.fromCols (1 : Matrix ι ι A) (1 : Matrix ι ι A)).mulVecLin) = N := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp, mem_ker_fromCols_one, Matrix.one_mulVec]
  constructor
  · rintro ⟨β, h, e⟩
    rwa [eq_neg_of_add_eq_zero_left h]
  · exact fun h => ⟨-(x ∘ Sum.inl), add_neg_cancel _, by rwa [neg_neg]⟩

end Relation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b : ℕ} {K : Type u} [CommRing K] [Algebra k K]

/-- The equations of the graphs of a family at a point. -/
theorem isPointOf_translationGraph (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] {X : Over (Spec (CommRingCat.of k))}
    {p : X ⟶ baseOver k K} {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hx : x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    IsPointOf (x ≫ (((p ≫ translationGraph ρ C hC) ≫ graphProj ρ b b j) ≫
        graphFactorι k (ρ.Slots j b) (ρ.Slots j b)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) A)
        ((C j).map (algebraMap K A))).mulVecLin) := by
  rw [Category.assoc p, translationGraph_proj]
  exact isPointOf_comp_matrixGraphHom p hx (C j) (hC j)

/-- Graphs agree when their equations near every point over the parameter do. -/
theorem graphAmbient_hom_ext_of_values {X : Over (Spec (CommRingCat.of k))} {p : X ⟶ baseOver k K}
    {h f g : X ⟶ graphAmbient ρ a b}
    (hfg : ∀ j (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
      (x : Spec (CommRingCat.of A) ⟶ X.left) (N : Submodule A _),
        x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)) →
        IsPointOf (x ≫ ((h ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N →
        ∃ N' : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A),
          IsPointOf (x ≫ ((f ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N' ∧
          IsPointOf (x ≫ ((g ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N') : f = g := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra K A)
    (_ : IsScalarTower k K A) (N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)),
      IsPointOf (x ≫ ((h ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N ∧
        x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (fun y => exists_nhd_over_isPointOf p _ y) ?_
  rintro A x ⟨i, i', i'', N, hN, hx⟩
  obtain ⟨N', hf, hg⟩ := hfg j A x N hx hN
  have : IsOpenImmersion (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left :=
    isOpenImmersion_graphFactorι k _ _
  refine (cancel_mono (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left).1 ?_
  rw [point_comp, point_comp]
  exact hf.unique hg

variable (a b)

/-- **Translation of graphs on the left**: `(Γ, s) ↦ (Γ_C(s) ∘ Γ, s)`. -/
def graphLeftTranslation (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    graphAmbient ρ a b ⨯ baseOver k K ⟶ graphAmbient ρ a b ⨯ baseOver k K :=
  prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C hC) prod.fst ≫ graphComp ρ a b b) prod.snd

/-- **Translation of graphs on the right**: `(Γ, s) ↦ (Γ ∘ Γ_C(s), s)`. -/
def graphRightTranslation (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    graphAmbient ρ a b ⨯ baseOver k K ⟶ graphAmbient ρ a b ⨯ baseOver k K :=
  prod.lift (prod.lift prod.fst (prod.snd ≫ translationGraph ρ C hC) ≫ graphComp ρ a a b) prod.snd

/-- The parameter is kept on the left. -/
theorem graphLeftTranslation_snd (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    graphLeftTranslation ρ a b C hC ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The parameter is kept on the right. -/
theorem graphRightTranslation_snd (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    graphRightTranslation ρ a b C hC ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

variable {a b}

/-- The values of a translation on the left. -/
theorem isPointOf_graphLeftTranslation (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ graphAmbient ρ a b ⨯ baseOver k K} {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    (hN : IsPointOf (x ≫ ((g ≫ prod.fst ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N) :
    IsPointOf (x ≫ ((g ≫ graphLeftTranslation ρ a b C hC ≫ prod.fst ≫ graphProj ρ a b j) ≫
        graphFactorι k _ _).left)
      (relationComp (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) A)
        ((C j).map (algebraMap K A))).mulVecLin) N) := by
  have h := isPointOf_translationGraph ρ C hC j (p := g ≫ prod.snd) hs
  have e : g ≫ graphLeftTranslation ρ a b C hC ≫ prod.fst ≫ graphProj ρ a b j =
      prod.lift ((g ≫ prod.snd) ≫ translationGraph ρ C hC ≫ graphProj ρ b b j)
        (g ≫ prod.fst ≫ graphProj ρ a b j) ≫ compHom k _ _ _ := by
    have e₀ : graphLeftTranslation ρ a b C hC ≫ prod.fst ≫ graphProj ρ a b j =
        prod.lift (prod.snd ≫ translationGraph ρ C hC ≫ graphProj ρ b b j)
          (prod.fst ≫ graphProj ρ a b j) ≫ compHom k _ _ _ := by
      unfold graphLeftTranslation
      rw [prod.lift_fst_assoc, Category.assoc, graphComp_proj, prod.lift_map_assoc, Category.assoc]
    rw [e₀, ← Category.assoc g, prod.comp_lift, Category.assoc g prod.snd]
  rw [e]
  rw [Category.assoc (g ≫ prod.snd)] at h
  exact isPointOf_lift_compHom h hN

/-- The values of a translation on the right. -/
theorem isPointOf_graphRightTranslation (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ graphAmbient ρ a b ⨯ baseOver k K} {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    (hN : IsPointOf (x ≫ ((g ≫ prod.fst ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) N) :
    IsPointOf (x ≫ ((g ≫ graphRightTranslation ρ a b C hC ≫ prod.fst ≫ graphProj ρ a b j) ≫
        graphFactorι k _ _).left)
      (relationComp N (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
        ((C j).map (algebraMap K A))).mulVecLin)) := by
  have h := isPointOf_translationGraph ρ C hC j (p := g ≫ prod.snd) hs
  have e : g ≫ graphRightTranslation ρ a b C hC ≫ prod.fst ≫ graphProj ρ a b j =
      prod.lift (g ≫ prod.fst ≫ graphProj ρ a b j)
        ((g ≫ prod.snd) ≫ translationGraph ρ C hC ≫ graphProj ρ a a j) ≫ compHom k _ _ _ := by
    rw [graphRightTranslation, prod.lift_fst_assoc, Category.assoc, graphComp_proj,
      prod.lift_map_assoc,
      ← Category.assoc g, prod.comp_lift]
    simp only [Category.assoc]
  rw [e]
  rw [Category.assoc (g ≫ prod.snd)] at h
  exact isPointOf_lift_compHom hN h

/-- Translations on the left by inverse matrices are inverse. -/
theorem graphLeftTranslation_comp {C D : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, C j * D j = 1) :
    graphLeftTranslation ρ a b C hC ≫ graphLeftTranslation ρ a b D hD = 𝟙 _ := by
  refine Limits.prod.hom_ext ?_
    (by rw [Category.assoc, graphLeftTranslation_snd, graphLeftTranslation_snd, Category.id_comp])
  refine graphAmbient_hom_ext_of_values ρ (p := prod.snd) (h := prod.fst)
    fun j A _ _ _ _ x N hx hN => ⟨N, ?_, by rwa [Category.id_comp]⟩
  have h₁ := isPointOf_graphLeftTranslation ρ C hC j (g := 𝟙 _) (x := x) (N := N)
    (by rwa [Category.id_comp]) (by rwa [Category.id_comp])
  have h₂ := isPointOf_graphLeftTranslation ρ D hD j (g := graphLeftTranslation ρ a b C hC)
    (x := x) (by rwa [graphLeftTranslation_snd]) (by simpa only [Category.id_comp] using h₁)
  rw [← relationComp_assoc, relationComp_ker_fromCols_one, ← Matrix.map_mul, h j,
    Matrix.map_one _ (map_zero _) (map_one _), relationComp_ker_one] at h₂
  simpa only [Category.assoc] using h₂

/-- Translations on the right by inverse matrices are inverse. -/
theorem graphRightTranslation_comp {C D : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, D j * C j = 1) :
    graphRightTranslation ρ a b C hC ≫ graphRightTranslation ρ a b D hD = 𝟙 _ := by
  refine Limits.prod.hom_ext ?_
    (by rw [Category.assoc, graphRightTranslation_snd, graphRightTranslation_snd, Category.id_comp])
  refine graphAmbient_hom_ext_of_values ρ (p := prod.snd) (h := prod.fst)
    fun j A _ _ _ _ x N hx hN => ⟨N, ?_, by rwa [Category.id_comp]⟩
  have h₁ := isPointOf_graphRightTranslation ρ C hC j (g := 𝟙 _) (x := x) (N := N)
    (by rwa [Category.id_comp]) (by rwa [Category.id_comp])
  have h₂ := isPointOf_graphRightTranslation ρ D hD j (g := graphRightTranslation ρ a b C hC)
    (x := x) (by rwa [graphRightTranslation_snd]) (by simpa only [Category.id_comp] using h₁)
  rw [relationComp_assoc, relationComp_ker_fromCols_one, ← Matrix.map_mul, h j,
    Matrix.map_one _ (map_zero _) (map_one _), relationComp_ker_one_right] at h₂
  simpa only [Category.assoc] using h₂

/-- **Invertible matrices translate on the left by an isomorphism.** -/
theorem isIso_graphLeftTranslation (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) : IsIso (graphLeftTranslation ρ a b C hC) :=
  have h : ∀ j, (hC j).choose * C j = 1 := fun j => mul_eq_one_comm.1 (hC j).choose_spec
  ⟨graphLeftTranslation ρ a b _ fun j => ⟨_, h j⟩,
    graphLeftTranslation_comp ρ hC _ fun j => (hC j).choose_spec,
    graphLeftTranslation_comp ρ _ hC h⟩

/-- **Invertible matrices translate on the right by an isomorphism.** -/
theorem isIso_graphRightTranslation (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hC : ∀ j, ∃ D, C j * D = 1) : IsIso (graphRightTranslation ρ a b C hC) :=
  have h : ∀ j, (hC j).choose * C j = 1 := fun j => mul_eq_one_comm.1 (hC j).choose_spec
  ⟨graphRightTranslation ρ a b _ fun j => ⟨_, h j⟩,
    graphRightTranslation_comp ρ hC _ h,
    graphRightTranslation_comp ρ _ hC fun j => (hC j).choose_spec⟩

variable {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k K) (v : X ⟶ ρ.latticeAmbient a k)

/-- **The translation of a lattice by a family of matrices over a parameter space.** -/
def latticeShear (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K) (hC : ∀ j, ∃ D, C j * D = 1) :
    X ⟶ ρ.latticeAmbient a k :=
  prod.lift (p ≫ translationGraph ρ C hC) v ≫ graphAct ρ a a

/-- The values of a translation of a lattice. -/
theorem isPointOf_latticeShear (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hx : x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    {V : Submodule A (ρ.Slots j a → A)} (hV : IsPointOf (x ≫ (v ≫ latticeProj ρ a j).left) V) :
    IsPointOf (x ≫ (latticeShear ρ p v C hC ≫ latticeProj ρ a j).left)
      (V.comap ((C j).map (algebraMap K A)).mulVecLin) := by
  have h := isPointOf_lift_imageHom (isPointOf_translationGraph ρ C hC j hx) hV
  rw [relationImage_ker_fromCols_one] at h
  rw [latticeShear, Category.assoc, graphAct_proj, prod.lift_map_assoc]
  exact h

/-- A lattice translated by matrices and then by inverse ones is the lattice. -/
theorem latticeShear_latticeShear {C D : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, C j * D j = 1) :
    latticeShear ρ p (latticeShear ρ p v C hC) D hD = v := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra K A)
    (_ : IsScalarTower k K A) (V : Submodule A (ρ.Slots j a → A)),
      IsPointOf (x ≫ (v ≫ latticeProj ρ a j).left) V ∧
        x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (fun y => exists_nhd_over_isPointOf p _ y) ?_
  rintro A x ⟨i, i', i'', V, hV, hx⟩
  have h₂ := isPointOf_latticeShear ρ p _ D hD j hx (isPointOf_latticeShear ρ p v C hC j hx hV)
  rw [← Submodule.comap_comp, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, h j,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one, Submodule.comap_id] at h₂
  exact h₂.unique hV

end SatakePackage.LanglandsSatake

end
