import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Graph.SliceClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionSquare

/-!
# The action on the slices of the graph ambient

Slice data over `R` and a family `C` over an `R`-algebra `S` give the slice as a point of the graph
ambient over `S` and a graft of the ambient of level `a` over `R` into that of level `b`.  On the
slice times the ambient of level `a` the action is the map of the family followed by the graft.

## Main definitions

* `LanglandsSatake.SliceData.pointHom`: the slice, over `k`.
* `LanglandsSatake.SliceData.graftHom`: the graft, over `k`.

## Main results

* `LanglandsSatake.SliceData.pointHom_graphAct`: the action on a slice.
* `LanglandsSatake.SliceData.isClosedImmersion_graftHom`: the graft is a closed immersion.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- The projection keeps the matrices of a point. -/
theorem ambientPoint_projection {N : ℕ} {K A : Type u} [CommRing K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] {d : ρ.AmbientDim N}
    (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) A) (J : ∀ j, Fin (d j) → ρ.Slots j N)
    (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det) :
    ρ.ambientPoint (K := K) N M J h ≫ (ρ.ambientProjection N K).left =
      ρ.ambientPoint (K := k) N M J h := by
  have hone : ∀ j, M j * (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K A) = M j :=
    fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  rw [MatrixRealisation.ambientProjection_left_eq_ambientMap,
    ρ.ambientPoint_ambientMap N (algebraMap k K) (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩)
      (IsScalarTower.algebraMap_eq k K A).symm M J J h fun j => by rw [hone]; exact h j]
  congr 1
  exact funext hone

namespace SliceData

open _root_.LanglandsSatake.SliceData

variable {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)
  {S : Type u} [CommRing S] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hC : ∀ j, IsUnit (C j).det)

omit [Algebra k R] [IsScalarTower k R S] in
/-- The point of a slice is natural in the algebra. -/
theorem map_point {A : Type u} [CommRing A] [Algebra R A] [Algebra k A] [Algebra S A]
    [IsScalarTower R S A] [IsScalarTower k S A]
    (h : ∀ j, IsUnit ((C j).map (algebraMap S A)).det) :
    Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ D.point C hC =
      D.point (fun j => (C j).map (algebraMap S A)) h := by
  have e : ∀ j, D.rows (fun j => (C j).map (algebraMap S A)) j =
      (D.rows C j).map (algebraMap S A) := fun j => by
    rw [rows, rows, ← Matrix.submatrix_map, blocks, blocks, Matrix.fromBlocks_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _), Matrix.map_mul,
      Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  have hu : ∀ j, IsUnit (((D.rows C j).map (IsScalarTower.toAlgHom k S A)).submatrix id
      (D.firstColumns j)).det := fun j => by
    rw [show (D.rows C j).map (IsScalarTower.toAlgHom k S A) = _ from (e j).symm]
    exact D.isUnit_det_firstMinor _ j
  have hu' : ∀ j, IsUnit (((D.rows C j).map (IsScalarTower.toAlgHom k S A)).submatrix id
      (Sum.inr ∘ D.secondColumns j)).det := fun j => by
    rw [show (D.rows C j).map (IsScalarTower.toAlgHom k S A) = _ from (e j).symm]
    exact D.isUnit_det_secondMinor _ h j
  refine (map_graphMatrixPoint ρ a b _ _ _ _ _ _ (IsScalarTower.toAlgHom k S A) hu hu').trans ?_
  rw [point]
  congr 1
  exact funext fun j => (e j).symm

/-- The slice, over `k`. -/
def pointHom : parameterSpace (k := k) S ⟶ graphAmbient ρ a b :=
  Over.homMk (D.point C hC) (D.point_hom C hC)

omit [Algebra k R] in
/-- The data as the matrices of a graft. -/
theorem exists_fromRows_mul_eq_one (j : Fin ρ.count) :
    ∃ T : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ Fin (D.rank j)) R,
      Matrix.fromRows (D.image j) (D.upper j) * T = 1 := by
  obtain ⟨T, hT⟩ := Grassmannian.exists_rightInverse (D.isUnit_allRows j)
  refine ⟨T.submatrix id (D.rowEquiv j).symm, ?_⟩
  have e : Matrix.fromRows (D.image j) (D.upper j) =
      (D.allRows j).submatrix (D.rowEquiv j).symm id := by
    ext x y
    simp [allRows]
  rw [e, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hT, Matrix.submatrix_one_equiv]

/-- The graft of the ambient over `R`, over `k`. -/
def graftHom : familySource (k := k) ρ R a ⟶ familySource ρ R b :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).map
    (graftAmbient (K := R) ρ D.rank_le (fun j => Matrix.fromRows (D.image j) (D.upper j))
      D.exists_fromRows_mul_eq_one)

/-- The graft lies over the spectrum of `R`. -/
theorem graftHom_parameter :
    D.graftHom ≫ familyParameter ρ R b = familyParameter ρ R a :=
  Over.OverMorphism.ext (Over.w (graftAmbient (K := R) ρ D.rank_le
    (fun j => Matrix.fromRows (D.image j) (D.upper j)) D.exists_fromRows_mul_eq_one))

/-- The graft is a closed immersion. -/
theorem isClosedImmersion_graftHom : IsClosedImmersion D.graftHom.left :=
  isClosedImmersion_graftAmbient (K := R) ρ D.rank_le
    (fun j => Matrix.fromRows (D.image j) (D.upper j)) D.exists_fromRows_mul_eq_one

/-- The graft of a point, seen over `k`. -/
theorem ambientPoint_graftHom {A : Type u} [CommRing A] [Algebra R A] [Algebra k A]
    [IsScalarTower k R A] {d : ρ.AmbientDim a} (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j a) A)
    (J : ∀ j, Fin (d j) → ρ.Slots j a) (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    (J' : ∀ j, Fin ((d j).1 + D.rank j) → ρ.Slots j b)
    (h' : ∀ j, IsUnit ((Grassmannian.blockMatrix (M j) (D.rank j) *
      (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R A)).submatrix id (J' j)).det) :
    ρ.ambientPoint (K := R) a M J h ≫ (D.graftHom ≫ ρ.ambientProjection b R).left =
      ρ.ambientPoint (K := k) b
        (d := fun j => ⟨(d j).1 + D.rank j, graft_dim_lt (D.rank_le j) (d j)⟩)
        (fun j => Grassmannian.blockMatrix (M j) (D.rank j) *
          (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R A)) J' h' := by
  have e := ambientPoint_graftAmbient (K := R) ρ D.rank_le
    (fun j => Matrix.fromRows (D.image j) (D.upper j)) D.exists_fromRows_mul_eq_one M J h J' h'
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans
    (ambientPoint_projection (k := k) (K := R)
      (d := fun j => ⟨(d j).1 + D.rank j, graft_dim_lt (D.rank_le j) (d j)⟩)
      (fun j => Grassmannian.blockMatrix (M j) (D.rank j) *
        (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R A)) J' h')

/-- **On a slice the action is the map of the family followed by the graft.** -/
theorem pointHom_graphAct (hC' : ∀ j, ∃ T, C j * T = 1) :
    prod.lift (familyParameter ρ S a ≫ D.pointHom C hC) (ρ.ambientProjection a S) ≫
        graphAct ρ a b =
      familyMap ρ a (IsScalarTower.toAlgHom k R S) C hC' ≫ D.graftHom ≫
        ρ.ambientProjection b R := by
  classical
  refine over_hom_ext_of_points (fun A x =>
    x ≫ (prod.lift (familyParameter ρ S a ≫ D.pointHom C hC) (ρ.ambientProjection a S) ≫
        graphAct ρ a b).left =
      x ≫ (familyMap ρ a (IsScalarTower.toAlgHom k R S) C hC' ≫ D.graftHom ≫
        ρ.ambientProjection b R).left) (fun y => ?_) fun A x h => h
  obtain ⟨d, J, hJ, p, hp⟩ := ρ.exists_mem_range_standardChart a S y
  let G := MvPolynomial (Grassmannian.ProductVariables J) S
  let N : ∀ j, Matrix (Fin (d j)) (ρ.Slots j a) G := Grassmannian.productNormal J S
  let CG : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) G := fun j => (C j).map (algebraMap S G)
  let XY : ∀ j, Matrix (ρ.Slots j a ⊕ Fin (D.rank j)) (ρ.Slots j b) G := fun j =>
    (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R G)
  -- near the point the moved rows and the grafted rows have unit minors
  have : p.asIdeal.IsPrime := p.isPrime
  have hinv : ∀ j, ∃ T : Matrix (ρ.Slots j a) (Fin (d j)) G, N j * CG j * T = 1 := fun j => by
    obtain ⟨T, hT⟩ := Grassmannian.exists_rightInverse (ρ.isUnit_det_productNormal a S hJ j)
    obtain ⟨T', hT'⟩ := hC' j
    refine ⟨T'.map (algebraMap S G) * T, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CG j), ← Matrix.map_mul, hT',
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    exact hT
  have h₁ : ∀ j, ∃ J₁ : Fin (d j) → ρ.Slots j a,
      ((N j * CG j).submatrix id J₁).det ∉ p.asIdeal := fun j =>
    Grassmannian.exists_minor_notMem (hinv j).choose_spec p.asIdeal p.isPrime.ne_top
  choose J₁ hJ₁ using h₁
  have h₂ : ∀ j, ∃ J₂ : Fin ((d j).1 + D.rank j) → ρ.Slots j b,
      ((Grassmannian.blockMatrix (N j * CG j) (D.rank j) * XY j).submatrix id J₂).det ∉
        p.asIdeal := fun j => by
    obtain ⟨T, hT⟩ := D.exists_fromRows_mul_eq_one j
    obtain ⟨T₀, hT₀⟩ := hinv j
    refine Grassmannian.exists_minor_notMem (S := T.map (algebraMap R G) *
      (Matrix.fromBlocks T₀ 0 0 (1 : Matrix (Fin (D.rank j)) (Fin (D.rank j)) G)).submatrix id
        finSumFinEquiv.symm) ?_ p.asIdeal p.isPrime.ne_top
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (XY j), ← Matrix.map_mul, hT,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Grassmannian.blockMatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.fromBlocks_multiply, hT₀]
    simp
  choose J₂ hJ₂ using h₂
  let g : G := (∏ j, ((N j * CG j).submatrix id (J₁ j)).det) *
    ∏ j, ((Grassmannian.blockMatrix (N j * CG j) (D.rank j) * XY j).submatrix id (J₂ j)).det
  have hg : g ∉ p.asIdeal := fun h => (p.isPrime.mem_or_mem h).elim
    (fun h => (Ideal.IsPrime.prod_mem_iff.1 h).elim fun j hj => hJ₁ j hj.2)
    (fun h => (Ideal.IsPrime.prod_mem_iff.1 h).elim fun j hj => hJ₂ j hj.2)
  let A := Localization.Away g
  let ℓ : G →ₐ[S] A := IsScalarTower.toAlgHom S G A
  let x : Spec (CommRingCat.of A) ⟶ (familySource ρ S a).left :=
    Spec.map (CommRingCat.ofHom (algebraMap G A)) ≫ ρ.standardChart a S hJ
  have := ρ.isOpenImmersion_standardChart a S hJ
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap G A))) :=
    IsOpenImmersion.of_isLocalization g
  refine ⟨CommRingCat.of A, x, inferInstance, ?_, ?_⟩
  · obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap G A)) := by
      rw [PrimeSpectrum.localization_away_comap_range A g]
      exact hg
    exact ⟨q, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hq).trans hp)⟩
  let M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j a) A := fun j => (N j).map ℓ
  let CA : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) A := fun j => (C j).map (algebraMap S A)
  have hM : ∀ j, IsUnit ((M j).submatrix id (J j)).det :=
    fun j => ρ.isUnit_det_map_productNormal a S hJ ℓ j
  have hx : x = ρ.ambientPoint (K := S) a M J hM :=
    ρ.map_ambientPoint a _ _ _ ℓ hM
  have hMC : ∀ j, M j * CA j = (N j * CG j).map ℓ := fun j => by
    rw [Matrix.map_mul, show (CG j).map ℓ = CA j from by
      ext p q
      exact (IsScalarTower.algebraMap_apply S G A _).symm]
  have hunit : ∀ z : G, z ∣ g → IsUnit (ℓ z) := fun z hz =>
    isUnit_of_dvd_unit (map_dvd _ hz) (IsLocalization.Away.algebraMap_isUnit g)
  have hM₁ : ∀ j, IsUnit ((M j * CA j).submatrix id (J₁ j)).det := fun j => by
    rw [hMC, Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact hunit _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_right _)
  have hG : ∀ j, (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R A) = (XY j).map ℓ :=
    fun j => by
      ext p q
      exact IsScalarTower.algebraMap_apply R G A _
  have hM₂ : ∀ j, IsUnit ((Grassmannian.blockMatrix (M j * CA j) (D.rank j) *
      (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R A)).submatrix id (J₂ j)).det :=
    fun j => by
      rw [hMC, hG, show Grassmannian.blockMatrix ((N j * CG j).map ℓ) (D.rank j) =
          (Grassmannian.blockMatrix (N j * CG j) (D.rank j)).map ℓ by
            rw [Grassmannian.blockMatrix, Grassmannian.blockMatrix, ← Matrix.submatrix_map,
              Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
              Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)],
        ← Matrix.map_mul, Matrix.submatrix_map,
        ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
      exact hunit _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _)
  have hr : x ≫ (familyMap ρ a (IsScalarTower.toAlgHom k R S) C hC').left = ρ.ambientPoint (K := R)
      a (fun j => M j * CA j) J₁ hM₁ := by
    rw [hx]
    exact ρ.ambientPoint_ambientMap a _ _ _ (IsScalarTower.algebraMap_eq R S A).symm M J J₁ hM hM₁
  have hr' := (congrArg (· ≫ (D.graftHom ≫ ρ.ambientProjection b R).left) hr).trans
    (D.ambientPoint_graftHom (fun j => M j * CA j) J₁ hM₁ J₂ hM₂)
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm).trans hr').symm
  rw [Over.comp_left, ← Category.assoc]
  have hCA : ∀ j, IsUnit (CA j).det := fun j => by
    change IsUnit ((C j).map (algebraMap S A)).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hC j).map _
  refine D.graphAct_point CA hCA M J hM (x ≫ (prod.lift (familyParameter ρ S a ≫ D.pointHom C hC)
      (ρ.ambientProjection a S)).left) ?_ ?_ J₂ hM₂
  · rw [Category.assoc, ← Over.comp_left, prod.lift_fst]
    change x ≫ (ρ.latticeAmbient a S).hom ≫ D.point C hC = _
    rw [← Category.assoc, hx, MatrixRealisation.ambientPoint_hom]
    exact D.map_point C hC hCA
  · rw [Category.assoc, ← Over.comp_left, prod.lift_snd, hx]
    exact ambientPoint_projection M J hM

end SliceData

end SatakePackage.LanglandsSatake

end
