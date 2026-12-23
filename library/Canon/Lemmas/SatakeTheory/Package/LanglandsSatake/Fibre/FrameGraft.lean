import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameRows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphGraft
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetGraphImmersion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RootPair

/-!
# Grafting jets with frames over a root

Frames with a root over `R` give a family over `Spec R` of the graphs of jets conjugated to the
root and grafted with the rows of the frames: a closed immersion of the jets times `Spec R` into
the graphs over `Spec R`.  Read over the line of roots its lattice is that of the rows included in
the windows of the family, and it acts on a lattice in the coordinate of the root as the jet
followed by the action of the rows.

## Main definitions

* `LanglandsSatake.FrameRows.jetFamily`: the family over `Spec R`.
* `LanglandsSatake.FrameRows.graphMap`: the family over the line of roots.
* `LanglandsSatake.FrameRows.baseLattice`: the rows with the root.

## Main results

* `LanglandsSatake.FrameRows.isPointOf_jetFamily`: its values.
* `LanglandsSatake.FrameRows.isClosedImmersion_jetFamily`.
* `LanglandsSatake.FrameRows.graphMap_familyLattice`: its lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

open scoped Matrix Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A point over the base has algebra maps as values on affine schemes. -/
theorem exists_algHom_of_point {k : Type u} [CommRing k] {K A : Type u} [CommRing K] [Algebra k K]
    [CommRing A] [Algebra k A] {Z : Over (Spec (CommRingCat.of k))}
    {x : Spec (CommRingCat.of A) ⟶ Z.left}
    (hx : x ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) (g : Z ⟶ baseOver k K) :
    ∃ φ : K →ₐ[k] A, x ≫ g.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (x ≫ g.left)
  have hw : Spec.map (CommRingCat.ofHom (algebraMap k K) ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [Spec.map_comp, hf, ← hx, ← Over.w g, Category.assoc]
    rfl
  exact ⟨{ f.hom with
    commutes' := fun c =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hw)) c }, hf.symm⟩

/-- Maps to the lattices of a factor are equal when they are at the points with a value. -/
theorem hom_ext_of_isPointOf {k : Type u} [Field k] {ι κ : Type u} [Fintype ι] [Fintype κ]
    {Z : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ latticeFactor k ι} (v : Z ⟶ latticeFactor k κ)
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : Spec (CommRingCat.of A) ⟶ Z.left)
      (V : Submodule A (κ → A)), IsPointOf (x ≫ v.left) V → x ≫ f.left = x ≫ g.left) : f = g := by
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (V : Submodule A (κ → A)),
    IsPointOf (x ≫ v.left) V) (fun y => ?_) fun A x ⟨i, V, hV⟩ => h A x V hV
  obtain ⟨A, x, hx, hy, i, V, -, hV, -⟩ := exists_nhd_isPointOf v v y
  exact ⟨A, x, hx, hy, i, V, hV⟩

/-- The image of a preimage under a graph with an invertible first block. -/
theorem relationImage_ker_fromBlocks_comap {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι]
    [Fintype κ] {m : Type*} {T E : Matrix ι ι A} [DecidableEq ι] (hTE : T * E = 1)
    (Z : Matrix ι κ A) (Y : Matrix m κ A) (V : Submodule A (ι → A)) :
    relationImage (LinearMap.ker (Matrix.fromBlocks T Z 0 Y).mulVecLin) (V.comap T.mulVecLin) =
      V.comap Z.mulVecLin ⊓ LinearMap.ker Y.mulVecLin := by
  ext η
  simp only [mem_relationImage, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Submodule.mem_comap, Submodule.mem_inf, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · rintro ⟨ζ, hζ, h1, h2⟩
    refine ⟨?_, h2⟩
    rw [eq_neg_of_add_eq_zero_right h1]
    exact V.neg_mem hζ
  · rintro ⟨h1, h2⟩
    refine ⟨E *ᵥ -(Z *ᵥ η), ?_, ?_, h2⟩
    · rw [Matrix.mulVec_mulVec, hTE, Matrix.one_mulVec]
      exact V.neg_mem h1
    · rw [Matrix.mulVec_mulVec, hTE, Matrix.one_mulVec, neg_add_cancel]

/-- A map of the first factors followed by a map over the second. -/
def prodMapThen {C : Type*} [Category C] [HasBinaryProducts C] {Z X Y P : C} (f : Z ⟶ X)
    (g : X ⨯ P ⟶ Y ⨯ P) : Z ⨯ P ⟶ Y ⨯ P :=
  prod.map f (𝟙 P) ≫ g

/-- The second factor is kept. -/
theorem prodMapThen_snd {C : Type*} [Category C] [HasBinaryProducts C] {Z X Y P : C} (f : Z ⟶ X)
    {g : X ⨯ P ⟶ Y ⨯ P} (hg : g ≫ prod.snd = prod.snd) :
    prodMapThen f g ≫ prod.snd = prod.snd := by
  rw [prodMapThen, Category.assoc, hg, prod.map_snd, Category.comp_id]

/-- Closed immersions give closed immersions. -/
theorem isClosedImmersion_prodMapThen {S : Scheme.{u}} {Z X Y P : Over S} (f : Z ⟶ X)
    {g : X ⨯ P ⟶ Y ⨯ P} (hf : IsClosedImmersion f.left) (hg : IsClosedImmersion g.left) :
    IsClosedImmersion (prodMapThen f g).left := by
  have : IsClosedImmersion (prod.map f (𝟙 P)).left :=
    prop_prod_map (closedImmersionOver _) hf ((closedImmersionOver _).id_mem _)
  rw [prodMapThen, Over.comp_left]
  exact @IsClosedImmersion.comp _ _ _ _ _ this hg

/-- A map to a product followed by a map of its second factor. -/
def thenSecond {C : Type*} [Category C] [HasBinaryProducts C] {Z X P Q : C} (f : Z ⟶ X ⨯ P)
    (g : P ⟶ Q) : Z ⟶ X ⨯ Q :=
  f ≫ prod.map (𝟙 X) g

/-- The first factor is kept. -/
theorem thenSecond_fst {C : Type*} [Category C] [HasBinaryProducts C] {Z X P Q : C}
    (f : Z ⟶ X ⨯ P) (g : P ⟶ Q) : thenSecond f g ≫ prod.fst = f ≫ prod.fst := by
  rw [thenSecond, Category.assoc, prod.map_fst, Category.comp_id]

/-- The second factor goes on. -/
theorem thenSecond_snd {C : Type*} [Category C] [HasBinaryProducts C] {Z X P Q : C}
    {f : Z ⟶ X ⨯ P} (g : P ⟶ Q) {r : Z ⟶ P} (h : f ≫ prod.snd = r) :
    thenSecond f g ≫ prod.snd = r ≫ g := by
  rw [thenSecond, Category.assoc, prod.map_snd, ← Category.assoc, h]

/-- The values of the shift of pairs followed by the action. -/
theorem isPointOf_lift_pairShift {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {a B : ℕ} {R : Type u} [CommRing R] [Algebra k R] (s : R)
    {Z : Over (Spec (CommRingCat.of k))} {g : Z ⟶ graphAmbient ρ a B}
    {v : Z ⟶ ρ.latticeAmbient a k} {r : Z ⟶ baseOver k R} (j : Fin ρ.count) {A : Type u}
    [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    {x : Spec (CommRingCat.of A) ⟶ Z.left} {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j B → A)}
    {V : Submodule A (ρ.Slots j a → A)}
    (hg : IsPointOf (x ≫ (g ≫ graphProj ρ a B j ≫ graphFactorι k (ρ.Slots j a)
      (ρ.Slots j B)).left) N)
    (hr : x ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hV : IsPointOf (x ≫ (v ≫ latticeProj ρ a j).left) V) :
    IsPointOf (x ≫ (prod.lift (prod.lift g v) r ≫ pairShift ρ s B ≫ prod.fst ≫ graphAct ρ a B ≫
        latticeProj ρ B j).left)
      (relationImage N (V.comap (slotTranslation ρ a (algebraMap R A (-s)) j).mulVecLin)) := by
  have e : prod.lift (prod.lift g v) r ≫ pairShift ρ s B ≫ prod.fst ≫ graphAct ρ a B ≫
      latticeProj ρ B j =
      prod.lift (g ≫ graphProj ρ a B j)
          (prod.lift v r ≫ rootShift ρ a s ≫ prod.fst ≫ latticeProj ρ a j) ≫
        imageHom k (ρ.Slots j a) (ρ.Slots j B) := by
    simp only [pairShift, prod.lift_fst_assoc, graphAct_proj, prod.comp_lift_assoc,
      prod.lift_map_assoc, Category.assoc, prod.lift_snd, Category.comp_id]
  rw [e]
  exact isPointOf_lift_imageHom (by simpa only [Category.assoc] using hg)
    (isPointOf_rootShift ρ a s j (by rw [prod.lift_snd]; exact hr)
      (by rw [prod.lift_fst_assoc]; exact hV))

namespace FrameRows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N a : ℕ} {R : Type u} [CommRing R] [Algebra k R] (F : FrameRows ρ N a R)

/-- The map of the root. -/
abbrev rootHom : k[X] →ₐ[k] R := Polynomial.aeval F.root

/-- **The jets at the root grafted with the rows**, over `Spec R`. -/
def jetFamily :
    affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ graphAmbient ρ a (N + a) ⨯ baseOver k R :=
  prodMapThen (jetGraph ρ a) (familyGraft ρ (fun j => slotTranslation ρ a (-F.root) j)
    (fun j => slotTranslation_rightInverse ρ a (-F.root) j) F.rows F.exists_rightInverse_rows)

/-- The parameter is kept. -/
theorem jetFamily_snd : F.jetFamily ≫ prod.snd = prod.snd :=
  prodMapThen_snd _ (familyGraft_snd ρ _ _ _ _)

/-- It is a closed immersion. -/
theorem isClosedImmersion_jetFamily : IsClosedImmersion F.jetFamily.left :=
  isClosedImmersion_prodMapThen _ (isClosedImmersion_jetGraph ρ a)
    (isClosedImmersion_familyGraft (k := k) ρ _ _ _ _)

/-- The family of the rows of lattices. -/
def latticePoint : baseOver k R ⟶ ρ.latticeAmbient N k :=
  Pi.lift fun j => matrixPointHom k (F.latticeSlots j) (F.exists_rightInverse_latticeSlots j)

/-- The rows of lattices with the root. -/
def baseLattice : baseOver k R ⟶ ρ.latticeAmbient N k ⨯ baseOver k k[X] :=
  prod.lift F.latticePoint (baseMap k F.rootHom)

/-- The lattices of the rows. -/
@[reassoc]
theorem baseLattice_fst : F.baseLattice ≫ prod.fst = F.latticePoint :=
  prod.lift_fst _ _

/-- The root of the rows. -/
@[reassoc]
theorem baseLattice_snd : F.baseLattice ≫ prod.snd = baseMap k F.rootHom :=
  prod.lift_snd _ _

/-- **The family over the line of roots.** -/
def graphMap :
    affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ graphAmbient ρ a (N + a) ⨯ baseOver k k[X] :=
  thenSecond F.jetFamily (baseMap k F.rootHom)

/-- The graphs of the family. -/
@[reassoc]
theorem graphMap_fst : F.graphMap ≫ prod.fst = F.jetFamily ≫ prod.fst :=
  thenSecond_fst _ _

/-- The root of the family. -/
theorem graphMap_snd : F.graphMap ≫ prod.snd = prod.snd ≫ baseMap k F.rootHom :=
  thenSecond_snd _ F.jetFamily_snd

variable {A : Type u} [CommRing A] [Algebra k A]
  {x : Spec (CommRingCat.of A) ⟶ (affineJetScheme k H (2 * a) ⨯ baseOver k R).left}
  {φ : JetAlgebra k H (2 * a) →ₐ[k] A} {ψ : R →ₐ[k] A}

/-- **The values of the family**: `[T(-s), C T(-s) X; 0 Y]`. -/
theorem isPointOf_jetFamily
    (hφ : x ≫ (prod.fst : _ ⟶ affineJetScheme k H (2 * a)).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom))
    (hψ : x ≫ (prod.snd : _ ⟶ baseOver k R).left = Spec.map (CommRingCat.ofHom ψ.toRingHom))
    (j : Fin ρ.count) :
    IsPointOf (x ≫ (F.jetFamily ≫ prod.fst ≫ graphProj ρ a (N + a) j ≫
        graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))).left)
      (LinearMap.ker (Matrix.fromBlocks (slotTranslation ρ a (-ψ F.root) j)
        ((ρ.jetMatrix j a).map φ * (slotTranslation ρ a (-ψ F.root) j * (F.image j).map ψ))
        0 ((F.upper j).map ψ)).mulVecLin) := by
  let _ : Algebra R A := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  have h := isPointOf_jetGraph φ j
  have hG : ∀ {Z : Over (Spec (CommRingCat.of k))} (G : affineJetScheme k H (2 * a) ⟶ Z),
      x ≫ ((prod.fst : affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ _) ≫ G).left =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ G.left := fun G =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.left) hφ)
  replace h := (congrArg (fun f => IsPointOf f _) (hG _).symm).mp h
  rw [jetFamily, prodMapThen, Category.assoc, ← point_comp (prod.map (jetGraph ρ a) (𝟙 _))]
  have h2 := isPointOf_familyGraft ρ _ (fun j => slotTranslation_rightInverse ρ a (-F.root) j)
    F.rows F.exists_rightInverse_rows
    (x := x ≫ (prod.map (jetGraph ρ a) (𝟙 _)).left) (A := A)
    (by rw [point_comp, prod.map_snd, Category.comp_id]; exact hψ) j
    (by rw [point_comp, prod.map_fst_assoc]; exact h)
  rw [slotTranslation_map, matrixImage_graftRows_graph] at h2
  have e1 : ((F.rows j).map (algebraMap R A)).toRows₁ =
      slotTranslation ρ a (-ψ F.root) j * (F.image j).map ψ := by
    rw [rows, Matrix.fromRows_map, Matrix.toRows₁_fromRows, Matrix.map_mul, slotTranslation_map,
      map_neg]
    rfl
  have e2 : ((F.rows j).map (algebraMap R A)).toRows₂ = (F.upper j).map ψ := by
    rw [rows, Matrix.fromRows_map, Matrix.toRows₂_fromRows]
    rfl
  rw [e1, e2, map_neg] at h2
  exact h2

/-- The value of the rows of lattices. -/
theorem isPointOf_latticePoint {X' : Over (Spec (CommRingCat.of k))} {g : X' ⟶ baseOver k R}
    {y : Spec (CommRingCat.of A) ⟶ X'.left}
    (hy : y ≫ g.left = Spec.map (CommRingCat.ofHom ψ.toRingHom)) (j : Fin ρ.count) :
    IsPointOf (y ≫ (g ≫ F.latticePoint ≫ latticeProj ρ N j).left)
      (LinearMap.ker ((F.latticeSlots j).map ψ).mulVecLin) := by
  let _ : Algebra R A := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  have h := (isPointOf_matrixPointHom (k := k) (F.latticeSlots j)
    (F.exists_rightInverse_latticeSlots j)).map A
  rw [extendSubmodule_ker_of_mul_eq_one A (F.exists_rightInverse_latticeSlots j).choose_spec] at h
  have e : F.latticePoint ≫ latticeProj ρ N j =
      matrixPointHom k (F.latticeSlots j) (F.exists_rightInverse_latticeSlots j) := Pi.lift_π _ _
  rw [e, ← point_comp g, hy]
  exact h

/-- The value of the window of the root. -/
theorem isPointOf_familyOrigin {X' : Over (Spec (CommRingCat.of k))} {g : X' ⟶ baseOver k k[X]}
    {y : Spec (CommRingCat.of A) ⟶ X'.left} (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
    (hy : y ≫ g.left = Spec.map (CommRingCat.ofHom (ψ.comp F.rootHom).toRingHom))
    (j : Fin ρ.count) :
    IsPointOf (y ≫ (g ≫ familyOrigin ρ (rootPolynomial (X : k[X]) a) hf hfa ≫
        latticeProj ρ a j).left)
      (LinearMap.ker (slotOrigin ρ a (rootPolynomial (ψ F.root) a) j).mulVecLin) := by
  let _ : Algebra k[X] A := (ψ.comp F.rootHom).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((ψ.comp F.rootHom).commutes r).symm
  have h := (isPointOf_matrixPointHom (k := k) _ (exists_rightInverse_slotOrigin ρ hf hfa j)).map A
  rw [extendSubmodule_ker_of_mul_eq_one A (exists_rightInverse_slotOrigin ρ hf hfa j).choose_spec]
    at h
  have e : (slotOrigin ρ a (rootPolynomial (X : k[X]) a) j).map (algebraMap k[X] A) =
      slotOrigin ρ a (rootPolynomial (ψ F.root) a) j := by
    rw [slotOrigin, slotOrigin, ← Matrix.submatrix_map, originMatrix_map _ hf]
    congr 2
    change (rootPolynomial (X : k[X]) a).map (ψ.comp F.rootHom).toRingHom = _
    simp [rootHom]
  rw [e] at h
  rw [← point_comp g, hy, familyOrigin_proj]
  exact h

/-- The value of the inclusion of windows at the root. -/
theorem isPointOf_familyInclusion {X' : Over (Spec (CommRingCat.of k))}
    {g : X' ⟶ ρ.latticeAmbient N k ⨯ baseOver k k[X]}
    {y : Spec (CommRingCat.of A) ⟶ X'.left} (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
    (hy : y ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (ψ.comp F.rootHom).toRingHom))
    (j : Fin ρ.count)
    (hV : IsPointOf (y ≫ (g ≫ prod.fst ≫ latticeProj ρ N j).left)
      (LinearMap.ker ((F.latticeSlots j).map ψ).mulVecLin)) :
    IsPointOf (y ≫ (g ≫ familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa ≫ prod.fst ≫
          latticeProj ρ (N + a) j).left)
      (LinearMap.ker (((latticeRows (X ^ N) (rootPolynomial F.root a) N a
        (F.lattice j)).submatrix id Equiv.ulift).map ψ).mulVecLin :
          Submodule A (ρ.Slots j (N + a) → A)) := by
  let _ : Algebra k[X] A := (ψ.comp F.rootHom).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((ψ.comp F.rootHom).commutes r).symm
  set W := slotWindowInclusion ρ (rfl : N + a = N + a) (X ^ N : k[X][X])
    (rootPolynomial (X : k[X]) a)
  have e : familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa ≫ prod.fst ≫
        latticeProj ρ (N + a) j =
      prod.map (latticeProj ρ N j) (𝟙 _) ≫ matrixImageHom (W j)
        (exists_rightInverse_slotWindowInclusion ρ rfl (Polynomial.monic_X_pow N)
          (Polynomial.natDegree_X_pow N) hf hfa j) ≫ prod.fst := by
    rw [familyInclusion, ← prod.map_fst (latticeProj ρ (N + a) j) (𝟙 (baseOver k k[X])),
      ← Category.assoc, familyActHom_factor, Category.assoc]
  rw [e, ← point_comp g, Over.comp_left, ← Category.assoc (y ≫ g.left)]
  have h := isPointOf_matrixImageHom (k := k) (A := A) (W j)
    (exists_rightInverse_slotWindowInclusion ρ rfl (Polynomial.monic_X_pow N)
      (Polynomial.natDegree_X_pow N) hf hfa j)
    (x := (y ≫ g.left) ≫ (prod.map (latticeProj ρ N j) (𝟙 _)).left)
    (by rw [point_comp, point_comp, prod.map_snd, Category.comp_id]; exact hy)
    (by rw [point_comp, point_comp, prod.map_fst]; exact hV)
  convert h using 1
  -- the span of the included rows
  have hW : (latticeRows (X ^ N) (rootPolynomial F.root a) N a (F.lattice j)).submatrix id
      (Equiv.ulift : ρ.Slots j (N + a) ≃ _) = Matrix.fromBlocks (F.latticeSlots j) 0 0 1 *
        slotWindowInclusion ρ (rfl : N + a = N + a) (X ^ N : R[X])
          (rootPolynomial F.root a) j := by
    let τ : ρ.Slots j N ⊕ Fin (ρ.size j) × Fin a ≃
        Fin (ρ.size j) × Fin (2 * N) ⊕ Fin (ρ.size j) × Fin a :=
      Equiv.ulift.sumCongr (Equiv.refl _)
    have e1 : Matrix.fromBlocks (F.latticeSlots j) 0 0 (1 : Matrix (Fin (ρ.size j) × Fin a) _ R) =
        (Matrix.fromBlocks (F.lattice j) 0 0 1).submatrix id τ := by
      ext (p | p) (q | q) <;> rfl
    have e2 : slotWindowInclusion ρ (rfl : N + a = N + a) (X ^ N : R[X])
          (rootPolynomial F.root a) j =
        (windowInclusion (ρ.size j) N a (X ^ N) (rootPolynomial F.root a)).submatrix τ
          Equiv.ulift := rfl
    rw [e1, e2, Matrix.submatrix_mul_equiv, latticeRows]
  have hmap : (slotWindowInclusion ρ (rfl : N + a = N + a) (X ^ N : R[X])
      (rootPolynomial F.root a) j).map ψ = (W j).map (algebraMap k[X] A) := by
    simp only [W, slotWindowInclusion, ← Matrix.submatrix_map]
    rw [show (⇑ψ : R → A) = ⇑ψ.toRingHom from rfl,
      windowInclusion_map _ (Polynomial.monic_X_pow N) (monic_rootPolynomial _ _),
      windowInclusion_map _ (Polynomial.monic_X_pow N) hf]
    simp [rootHom, RingHom.algebraMap_toAlgebra]
  rw [hW, Matrix.map_mul, hmap, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero ψ),
    Matrix.map_zero _ (map_zero ψ), Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  ext η
  rw [mem_matrixImage, ← Matrix.fromRows_toRows ((W j).map (algebraMap k[X] A)),
    Matrix.fromBlocks_mul_fromRows]
  simp [LinearMap.mem_ker, ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    funext_iff, Sum.forall]

omit [CommRing A] [Algebra k A] in
/-- **The lattices of the family are the rows in the windows of the family.** -/
theorem graphMap_familyLattice [Nontrivial R] (hf : (rootPolynomial (X : k[X]) a).Monic)
    (hfa : (rootPolynomial (X : k[X]) a).natDegree = a) :
    F.graphMap ≫ familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa =
      (prod.snd : affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ _) ≫ F.baseLattice ≫
        familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa := by
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  · simp only [Category.assoc]
    refine hom_ext_of_isPointOf (prod.snd ≫ F.baseLattice ≫ prod.fst ≫ latticeProj ρ N j)
      fun A _ _ x V hV => ?_
    have hb := (comp_left_comp_hom _ x).symm.trans hV.comp_hom
    obtain ⟨φ, hφ⟩ := exists_algHom_of_point hb (prod.fst : _ ⟶ affineJetScheme k H (2 * a))
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_point hb (prod.snd : _ ⟶ baseOver k R)
    have hs : x ≫ ((prod.snd : affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ _) ≫
        baseMap k F.rootHom).left = Spec.map (CommRingCat.ofHom (ψ.comp F.rootHom).toRingHom) := by
      rw [Over.comp_left, ← Category.assoc, hψ]
      exact (Spec.map_comp _ _).symm
    have h1 : IsPointOf (x ≫ ((prod.snd : affineJetScheme k H (2 * a) ⨯ baseOver k R ⟶ _) ≫
        F.baseLattice ≫ familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa ≫ prod.fst ≫
            latticeProj ρ (N + a) j).left) (LinearMap.ker (((latticeRows (X ^ N)
        (rootPolynomial F.root a) N a (F.lattice j)).submatrix id Equiv.ulift).map ψ).mulVecLin :
          Submodule A (ρ.Slots j (N + a) → A)) := by
      have := F.isPointOf_familyInclusion hf hfa (g := prod.snd ≫ F.baseLattice) (y := x)
        (ψ := ψ) (by rw [Category.assoc, baseLattice_snd]; exact hs) j
        (by rw [Category.assoc, baseLattice_fst_assoc]
            exact F.isPointOf_latticePoint hψ j)
      simpa only [Category.assoc] using this
    have e : familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa ≫ prod.fst ≫
        latticeProj ρ (N + a) j =
          prod.lift (prod.fst ≫ graphProj ρ a (N + a) j)
            (prod.snd ≫ familyOrigin ρ (rootPolynomial (X : k[X]) a) hf hfa ≫ latticeProj ρ a j) ≫
            imageHom k (ρ.Slots j a) (ρ.Slots j (N + a)) := by
      rw [familyLattice_comp_fst_assoc, graphAct_proj, prod.lift_map_assoc, Category.assoc]
    rw [e, ← Category.assoc F.graphMap, prod.comp_lift]
    refine IsPointOf.unique ?_ h1
    have h2 := isPointOf_lift_imageHom (x := x) (A := A)
      (g := F.graphMap ≫ prod.fst ≫ graphProj ρ a (N + a) j)
      (h := F.graphMap ≫ prod.snd ≫ familyOrigin ρ (rootPolynomial (X : k[X]) a) hf hfa ≫
        latticeProj ρ a j)
      (by simpa only [Category.assoc, graphMap_fst_assoc] using F.isPointOf_jetFamily hφ hψ j)
      (F.isPointOf_familyOrigin hf hfa (ψ := ψ) (g := F.graphMap ≫ prod.snd)
        (by rw [graphMap_snd]; exact hs) j |> (by simpa only [Category.assoc] using ·))
    refine (congrArg (IsPointOf _) ?_).mp h2
    -- the matrices
    obtain ⟨P, P', hP, hO⟩ := exists_translatedJet_origin ρ a j φ (ψ F.root)
    obtain ⟨Q, Q', hQ, hc⟩ := F.exists_change_origin j
    set T := slotTranslation ρ a (-ψ F.root) j
    set T' := slotTranslation ρ a (ψ F.root) j
    set O := slotOrigin ρ a (rootPolynomial (ψ F.root) a) j
    set C := (ρ.jetMatrix j a).map φ
    have hT'T : T' * T = 1 := slotTranslation_mul_neg ρ a (ψ F.root) j
    have hTT' : T * T' = 1 := mul_eq_one_comm.1 hT'T
    have hV' :
        LinearMap.ker O.mulVecLin = (LinearMap.ker (O * T').mulVecLin).comap T.mulVecLin := by
      ext v
      simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hT'T]
    rw [hV', relationImage_ker_fromBlocks_comap hTT']
    have hOs : (slotOrigin ρ a (rootPolynomial F.root a) j).map ψ = O := by
      rw [slotOrigin, ← Matrix.submatrix_map,
        show (⇑ψ : R → A) = ⇑ψ.toRingHom from rfl,
        originMatrix_map _ (monic_rootPolynomial _ _)]
      simp [O, slotOrigin]
    have hc' : Matrix.fromRows (O * (F.image j).map ψ) ((F.upper j).map ψ) = Q.map ψ *
        ((latticeRows (X ^ N) (rootPolynomial F.root a) N a (F.lattice j)).submatrix id
          Equiv.ulift).map ψ := by
      have := congrArg (fun Z => Z.map ψ) hc
      simpa only [Matrix.fromRows_map, Matrix.map_mul, hOs] using this
    have hQ' : Q'.map ψ * Q.map ψ = 1 := by
      rw [← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
    have hkey : O * T' * (C * (T * (F.image j).map ψ)) = P * (O * (F.image j).map ψ) := by
      rw [translatedJet] at hO
      rw [← Matrix.mul_assoc P, ← hO]
      simp only [T, T', Matrix.mul_assoc]
    ext η
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hkey]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : Matrix.fromRows (O * (F.image j).map ψ) ((F.upper j).map ψ) *ᵥ η = 0 := by
        rw [Matrix.fromRows_mulVec, h4]
        have : P' *ᵥ ((P * (O * (F.image j).map ψ)) *ᵥ η) = 0 := by rw [h3, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP, Matrix.one_mul] at this
        rw [this, Sum.elim_zero_zero]
      rw [hc', ← Matrix.mulVec_mulVec] at h5
      have := congrArg (Q'.map ψ *ᵥ ·) h5
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ', Matrix.one_mul,
        Matrix.mulVec_zero] using this
    · intro h3
      have h5 : Matrix.fromRows (O * (F.image j).map ψ) ((F.upper j).map ψ) *ᵥ η = 0 := by
        rw [hc', ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
      rw [Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h5
      exact ⟨by rw [← Matrix.mulVec_mulVec, h5.1, Matrix.mulVec_zero], h5.2⟩
  · rw [Category.assoc, familyLattice_comp_snd, graphMap_snd, Category.assoc, Category.assoc,
      familyInclusion_comp_snd, baseLattice_snd]

omit [CommRing A] [Algebra k A] in
/-- The family acts as the jet followed by the rows, at any point. -/
theorem graphMap_rootShift_act_of {Z : Over (Spec (CommRingCat.of k))}
    (p : Z ⟶ affineJetScheme k H (2 * a) ⨯ baseOver k R) (w : Z ⟶ ρ.latticeAmbient a k) :
    prod.lift (prod.lift (p ≫ F.graphMap ≫ prod.fst) w) (p ≫ F.graphMap ≫ prod.snd) ≫
      pairShift ρ (X : k[X]) (N + a) ≫ prod.fst ≫ graphAct ρ a (N + a) =
    prod.lift (prod.lift (p ≫ prod.fst ≫ jetGraph ρ a) w ≫ graphAct ρ a a) (p ≫ prod.snd) ≫
      familyActHom ρ F.rows F.exists_rightInverse_rows ≫ prod.fst := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  refine hom_ext_of_isPointOf (w ≫ latticeProj ρ a j) fun A _ _ x V hV => ?_
  have hb := (comp_left_comp_hom (w ≫ latticeProj ρ a j) x).symm.trans hV.comp_hom
  obtain ⟨φ, hφ⟩ := exists_algHom_of_point hb (p ≫ prod.fst)
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_point hb (p ≫ prod.snd)
  set T := slotTranslation ρ a (-ψ F.root) j
  set T' := slotTranslation ρ a (ψ F.root) j
  set C := (ρ.jetMatrix j a).map φ
  have hT'T : T' * T = 1 := slotTranslation_mul_neg ρ a (ψ F.root) j
  have hTT' : T * T' = 1 := mul_eq_one_comm.1 hT'T
  have hj := F.isPointOf_jetFamily (x := x ≫ p.left) (φ := φ) (ψ := ψ)
    (by rw [point_comp]; exact hφ) (by rw [point_comp]; exact hψ) j
  rw [point_comp] at hj
  -- the lattice in the coordinate of the root
  let _ : Algebra k[X] A := (ψ.comp F.rootHom).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((ψ.comp F.rootHom).commutes r).symm
  have h1 := isPointOf_lift_pairShift (X : k[X]) (x := x) (V := V)
    (g := p ≫ F.graphMap ≫ prod.fst) (v := w) (r := p ≫ F.graphMap ≫ prod.snd) j
    (by simpa only [Category.assoc, graphMap_fst_assoc] using hj)
    (by rw [graphMap_snd, ← Category.assoc p, Over.comp_left, ← Category.assoc x, hψ]
        exact (Spec.map_comp _ _).symm) hV
  rw [show slotTranslation ρ a (algebraMap k[X] A (-X)) j = T by
    congr 1
    change (ψ.comp F.rootHom) (-X) = _
    simp [rootHom]] at h1
  have hR : prod.lift (prod.lift (p ≫ prod.fst ≫ jetGraph ρ a) w ≫ graphAct ρ a a) (p ≫ prod.snd) ≫
      familyActHom ρ F.rows F.exists_rightInverse_rows ≫ prod.fst ≫ latticeProj ρ (N + a) j =
      prod.lift (prod.lift (p ≫ prod.fst ≫ jetGraph ρ a ≫ graphProj ρ a a j)
          (w ≫ latticeProj ρ a j) ≫ imageHom k (ρ.Slots j a) (ρ.Slots j a)) (p ≫ prod.snd) ≫
        matrixImageHom (F.rows j) (F.exists_rightInverse_rows j) ≫ prod.fst := by
    rw [← prod.map_fst (latticeProj ρ (N + a) j) (𝟙 (baseOver k R)), ← Category.assoc
      (familyActHom ρ F.rows F.exists_rightInverse_rows), familyActHom_factor]
    simp only [Category.assoc, prod.lift_map_assoc, graphAct_proj, Category.comp_id]
  simp only [Category.assoc, hR]
  refine h1.unique ?_
  have hjet : IsPointOf (x ≫ (p ≫ prod.fst ≫ jetGraph ρ a ≫
      graphProj ρ a a j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A) C).mulVecLin) := by
    have h := isPointOf_jetGraph φ j
    rw [← Category.assoc p]
    exact (congrArg (fun f => IsPointOf f _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hφ)).symm).mp h
  let _ : Algebra R A := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  have h2 := isPointOf_matrixImageHom (k := k) (A := A) (F.rows j) (F.exists_rightInverse_rows j)
    (x := x ≫ (prod.lift (prod.lift (p ≫ prod.fst ≫ jetGraph ρ a ≫ graphProj ρ a a j)
      (w ≫ latticeProj ρ a j) ≫ imageHom k (ρ.Slots j a) (ρ.Slots j a)) (p ≫ prod.snd)).left)
    (by rw [point_comp, prod.lift_snd]; exact hψ)
    (by rw [point_comp, prod.lift_fst]
        exact isPointOf_lift_imageHom (by simpa only [Category.assoc] using hjet) hV)
  rw [point_comp] at h2
  refine (congrArg (IsPointOf _) ?_).mp h2
  have e1 : ((F.rows j).map (algebraMap R A)).toRows₁ = T * (F.image j).map ψ := by
    rw [rows, Matrix.fromRows_map, Matrix.toRows₁_fromRows, Matrix.map_mul, slotTranslation_map,
      map_neg]
    rfl
  have e2 : ((F.rows j).map (algebraMap R A)).toRows₂ = (F.upper j).map ψ := by
    rw [rows, Matrix.fromRows_map, Matrix.toRows₂_fromRows]
    rfl
  rw [relationImage_ker_fromBlocks_comap hTT', relationImage_ker_fromCols_one, matrixImage, e1, e2,
    Matrix.mulVecLin_mul C, Submodule.comap_comp]

end FrameRows

end SatakePackage.LanglandsSatake

end
