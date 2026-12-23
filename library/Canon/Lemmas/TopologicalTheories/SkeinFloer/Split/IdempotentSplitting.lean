/-
Maps between complexes which split into pieces with homology in one degree.
-/
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Complexes split by natural idempotents

Let `e i` be finitely many idempotent natural endomorphisms of the identity of an abelian category
with sum one, and suppose that on a complex each `e i` kills the homology outside one degree
`d i`.  The complex is then a sum of pieces with homology in one degree, which the maps of the
derived category respect.  So between two such complexes a map of the derived category is the same
as a family of maps of homology objects.

## Main results

* `FarTopology.SkeinFloer.exists_complexEndo_splitting`: a piece, with homology in one degree.
* `FarTopology.SkeinFloer.hom_ext_of_idempotents`: maps are determined by homology.
* `FarTopology.SkeinFloer.existsUnique_hom_of_idempotents`,
  `FarTopology.SkeinFloer.exists_iso_of_idempotents`: maps and isomorphisms of homology lift.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace FarTopology.SkeinFloer

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A natural endomorphism of the identity, as an endomorphism of a complex. -/
def complexEndo (η : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) : K ⟶ K where
  f i := η.app (K.X i)
  comm' i j _ := (η.naturality (K.d i j)).symm

/-- A natural endomorphism commutes with maps of complexes. -/
theorem complexEndo_naturality (η : 𝟭 A ⟶ 𝟭 A) {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    complexEndo η K ≫ f = f ≫ complexEndo η L := by
  ext i
  exact (η.naturality (f.f i)).symm

/-- A natural endomorphism acts on homology objects as itself. -/
theorem homologyMap_complexEndo (η : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) (j : ℤ) :
    HomologicalComplex.homologyMap (complexEndo η K) j = η.app (K.homology j) := by
  rw [← cancel_epi (K.homologyπ j), HomologicalComplex.homologyπ_naturality]
  have h : HomologicalComplex.cyclesMap (complexEndo η K) j = η.app (K.cycles j) := by
    rw [← cancel_mono (K.iCycles j), HomologicalComplex.cyclesMap_i]
    exact η.naturality (K.iCycles j)
  rw [h]
  exact (η.naturality (K.homologyπ j)).symm

/-- Endomorphisms with sum one give endomorphisms of complexes with sum one. -/
theorem sum_complexEndo {ι : Type*} [Fintype ι] {e : ι → (𝟭 A ⟶ 𝟭 A)}
    (hsum : ∀ F : A, ∑ i, (e i).app F = 𝟙 F) (K : CochainComplex A ℤ) :
    ∑ i, complexEndo (e i) K = 𝟙 K := by
  ext n
  exact ((HomologicalComplex.eval A (ComplexShape.up ℤ) n).map_sum _ _).trans (hsum (K.X n))

variable [HasDerivedCategory.{w} A]

open DerivedCategory in
/-- A natural endomorphism commutes with maps of the derived category. -/
theorem map_complexEndo_comp (η : 𝟭 A ⟶ 𝟭 A) {K L : CochainComplex A ℤ}
    (f : Q.obj K ⟶ Q.obj L) :
    Q.map (complexEndo η K) ≫ f = f ≫ Q.map (complexEndo η L) := by
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let τ : Q (C := A) ⟶ Q :=
    { app := fun M => Q.map (complexEndo η M)
      naturality := fun _ _ g => by
        rw [← Q.map_comp, ← Q.map_comp, complexEndo_naturality] }
  let τ' : 𝟭 (DerivedCategory A) ⟶ 𝟭 _ := Localization.liftNatTrans Q W Q Q (𝟭 _) (𝟭 _) τ
  have h : ∀ M, τ'.app (Q.obj M) = Q.map (complexEndo η M) := fun M => by
    simp only [τ', Localization.liftNatTrans_app]
    simp [Localization.Lifting.iso, τ]
  rw [← h K, ← h L]
  exact (τ'.naturality f).symm

/-- A natural endomorphism acts on the homology objects of the derived category as itself. -/
theorem homologyFunctor_map_complexEndo (η : 𝟭 A ⟶ 𝟭 A) (K : CochainComplex A ℤ) (j : ℤ) :
    (DerivedCategory.homologyFunctor A j).map (DerivedCategory.Q.map (complexEndo η K)) =
      η.app ((DerivedCategory.homologyFunctor A j).obj (DerivedCategory.Q.obj K)) := by
  rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors A j).hom.app K),
    DerivedCategory.homologyFunctorFactors_hom_naturality, homologyMap_complexEndo]
  exact η.naturality ((DerivedCategory.homologyFunctorFactors A j).hom.app K)

/-- An idempotent which kills the homology outside the degree `d` splits off a complex with
homology in the degree `d`. -/
theorem exists_complexEndo_splitting (η : 𝟭 A ⟶ 𝟭 A) (hη : ∀ F, η.app F ≫ η.app F = η.app F)
    (K : CochainComplex A ℤ) (d : ℤ) (hK : ∀ j, j ≠ d → η.app (K.homology j) = 0) :
    ∃ (Y : CochainComplex A ℤ) (s : Y ⟶ K) (r : K ⟶ Y), s ≫ r = 𝟙 Y ∧
      r ≫ s = complexEndo η K ∧ (DerivedCategory.Q.obj Y).IsGE d ∧
        (DerivedCategory.Q.obj Y).IsLE d := by
  obtain ⟨Y, s, r, hsr, hrs⟩ := IsIdempotentComplete.idempotents_split K (complexEndo η K)
    (by ext n; exact hη (K.X n))
  refine ⟨Y, s, r, hsr, hrs, ?_⟩
  have hz : ∀ j, j ≠ d → IsZero ((DerivedCategory.homologyFunctor A j).obj
      (DerivedCategory.Q.obj Y)) := fun j hj => by
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors A j).app Y)
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (Y.homology j) = 0
    have hs : s ≫ complexEndo η K = s := by rw [← hrs, ← Category.assoc, hsr, Category.id_comp]
    have hs0 : HomologicalComplex.homologyMap s j = 0 := by
      conv_lhs => rw [← hs]
      rw [HomologicalComplex.homologyMap_comp, homologyMap_complexEndo, hK j hj, comp_zero]
    rw [← HomologicalComplex.homologyMap_id, ← hsr, HomologicalComplex.homologyMap_comp, hs0,
      zero_comp]
  exact ⟨(DerivedCategory.isGE_iff _ d).2 fun j hj => hz j hj.ne,
    (DerivedCategory.isLE_iff _ d).2 fun j hj => hz j hj.ne'⟩

/-- Between objects with homology in one degree, maps are maps of that homology. -/
theorem bijective_homologyFunctor_map (X Y : DerivedCategory A) (d : ℤ)
    [X.IsGE d] [X.IsLE d] [Y.IsGE d] [Y.IsLE d] :
    Function.Bijective fun f : X ⟶ Y => (DerivedCategory.homologyFunctor A d).map f := by
  obtain ⟨F, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X d
  obtain ⟨G, ⟨b⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y d
  let S := DerivedCategory.singleFunctor A d
  let H := DerivedCategory.homologyFunctor A d
  let c := DerivedCategory.singleFunctorCompHomologyFunctorIso A d
  have key : ∀ g : F ⟶ G, H.map (S.map g) = c.hom.app F ≫ g ≫ c.inv.app G := fun g =>
    (NatIso.naturality_2 c g).symm
  refine ⟨fun f f' h => ?_, fun ψ => ?_⟩
  · obtain ⟨g, hg⟩ := S.map_surjective (a.inv ≫ f ≫ b.hom)
    obtain ⟨g', hg'⟩ := S.map_surjective (a.inv ≫ f' ≫ b.hom)
    have h1 : H.map (S.map g) = H.map (S.map g') := by
      rw [hg, hg']
      simp only [H, Functor.map_comp]
      exact congrArg (fun φ => _ ≫ φ ≫ _) h
    rw [key, key, cancel_epi, cancel_mono] at h1
    rw [← cancel_epi a.inv, ← cancel_mono b.hom]
    simp only [Category.assoc]
    rw [← hg, ← hg', h1]
  · refine ⟨a.hom ≫ S.map (c.inv.app F ≫ H.map a.inv ≫ ψ ≫ H.map b.hom ≫ c.hom.app G) ≫ b.inv,
      ?_⟩
    change H.map (a.hom ≫ _ ≫ b.inv) = ψ
    rw [H.map_comp, H.map_comp, key]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, H]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]

variable {ι : Type*} [Fintype ι] {e : ι → (𝟭 A ⟶ 𝟭 A)} {d : ι → ℤ}
  (hidem : ∀ i (F : A), (e i).app F ≫ (e i).app F = (e i).app F)
  (hsum : ∀ F : A, ∑ i, (e i).app F = 𝟙 F) {C C' : CochainComplex A ℤ}
  (hC : ∀ i j, j ≠ d i → (e i).app (C.homology j) = 0)
  (hC' : ∀ i j, j ≠ d i → (e i).app (C'.homology j) = 0)

include hidem hsum hC hC'

/-- **Maps between split complexes are determined by homology.** -/
theorem hom_ext_of_idempotents (f g : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj C')
    (h : ∀ j, (DerivedCategory.homologyFunctor A j).map f =
      (DerivedCategory.homologyFunctor A j).map g) : f = g := by
  have key : ∀ i, DerivedCategory.Q.map (complexEndo (e i) C) ≫ f =
      DerivedCategory.Q.map (complexEndo (e i) C) ≫ g := fun i => by
    obtain ⟨Y, s, r, hsr, hrs, _, _⟩ := exists_complexEndo_splitting _ (hidem i) C (d i) (hC i)
    obtain ⟨Y', s', r', hsr', hrs', _, _⟩ :=
      exists_complexEndo_splitting _ (hidem i) C' (d i) (hC' i)
    have heq : DerivedCategory.Q.map s ≫ f ≫ DerivedCategory.Q.map r' =
        DerivedCategory.Q.map s ≫ g ≫ DerivedCategory.Q.map r' := by
      refine (bijective_homologyFunctor_map _ _ (d i)).1 ?_
      simp [h]
    have hfac : ∀ u : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj C',
        DerivedCategory.Q.map (complexEndo (e i) C) ≫ u = DerivedCategory.Q.map r ≫
          (DerivedCategory.Q.map s ≫ u ≫ DerivedCategory.Q.map r') ≫
            DerivedCategory.Q.map s' := fun u => by
      simp only [Category.assoc, ← Functor.map_comp, hrs']
      rw [← map_complexEndo_comp, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hrs]
      congr 2
      ext n
      exact (hidem i _).symm
    rw [hfac f, hfac g, heq]
  have hone : DerivedCategory.Q.map (∑ i, complexEndo (e i) C) = 𝟙 _ := by
    rw [sum_complexEndo hsum, DerivedCategory.Q.map_id]
  rw [← Category.id_comp f, ← Category.id_comp g, ← hone, Functor.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => key i

/-- **Maps of homology objects lift uniquely.** -/
theorem existsUnique_hom_of_idempotents (φ : ∀ j, C.homology j ⟶ C'.homology j) :
    ∃! f : DerivedCategory.Q.obj C ⟶ DerivedCategory.Q.obj C', ∀ j,
      (DerivedCategory.homologyFunctor A j).map f ≫
          (DerivedCategory.homologyFunctorFactors A j).hom.app C' =
        (DerivedCategory.homologyFunctorFactors A j).hom.app C ≫ φ j := by
  let ψ : ∀ j, (DerivedCategory.homologyFunctor A j).obj (DerivedCategory.Q.obj C) ⟶
      (DerivedCategory.homologyFunctor A j).obj (DerivedCategory.Q.obj C') := fun j =>
    (DerivedCategory.homologyFunctorFactors A j).hom.app C ≫ φ j ≫
    (DerivedCategory.homologyFunctorFactors A j).inv.app C'
  suffices h : ∃ f, ∀ j, (DerivedCategory.homologyFunctor A j).map f = ψ j by
    obtain ⟨f, hf⟩ := h
    have hψ : ∀ j, ψ j ≫ (DerivedCategory.homologyFunctorFactors A j).hom.app C' =
        (DerivedCategory.homologyFunctorFactors A j).hom.app C ≫ φ j := fun j =>
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        ((congrArg _ ((DerivedCategory.homologyFunctorFactors A j).inv_hom_id_app C')).trans
          (Category.comp_id _))))
    refine ⟨f, fun j => hf j ▸ hψ j, fun g hg => ?_⟩
    refine hom_ext_of_idempotents hidem hsum hC hC' g f fun j => ?_
    rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors A j).hom.app C'), hg j, hf j, hψ]
  choose Y s r hsr hrs hge hle using fun i =>
    exists_complexEndo_splitting _ (hidem i) C (d i) (hC i)
  choose Y' s' r' hsr' hrs' hge' hle' using fun i =>
    exists_complexEndo_splitting _ (hidem i) C' (d i) (hC' i)
  choose g hg using fun i => (bijective_homologyFunctor_map
    (DerivedCategory.Q.obj (Y i)) (DerivedCategory.Q.obj (Y' i)) (d i)).2
    ((DerivedCategory.homologyFunctor A (d i)).map (DerivedCategory.Q.map (s i)) ≫ ψ (d i) ≫
      (DerivedCategory.homologyFunctor A (d i)).map (DerivedCategory.Q.map (r' i)))
  refine ⟨∑ i, DerivedCategory.Q.map (r i) ≫ g i ≫ DerivedCategory.Q.map (s' i), fun j => ?_⟩
  have hterm : ∀ i, (DerivedCategory.homologyFunctor A j).map
      (DerivedCategory.Q.map (r i) ≫ g i ≫ DerivedCategory.Q.map (s' i)) =
        (e i).app _ ≫ ψ j := fun i => by
    rcases eq_or_ne j (d i) with rfl | hj
    · simp only [Functor.map_comp, hg i, Category.assoc]
      simp only [← Functor.map_comp, ← Functor.map_comp_assoc, hrs i, hrs' i,
        homologyFunctor_map_complexEndo]
      rw [show ψ (d i) ≫ (e i).app _ = (e i).app _ ≫ ψ (d i) from (e i).naturality (ψ (d i)),
        ← Category.assoc, hidem]
    · have hY : IsZero ((DerivedCategory.homologyFunctor A j).obj
          (DerivedCategory.Q.obj (Y i))) := by
        rcases hj.lt_or_gt with hj | hj
        · exact DerivedCategory.isZero_of_isGE _ (d i) j hj
        · exact DerivedCategory.isZero_of_isLE _ (d i) j hj
      rw [Functor.map_comp, Functor.map_comp, hY.eq_of_src ((DerivedCategory.homologyFunctor A
        j).map (g i)) 0, zero_comp, comp_zero]
      have h0 : (e i).app ((DerivedCategory.homologyFunctor A j).obj
          (DerivedCategory.Q.obj C)) = 0 := by
        rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors A j).hom.app C), zero_comp]
        refine ((e i).naturality _).symm.trans ?_
        exact (congrArg (_ ≫ ·) (hC i j hj)).trans comp_zero
      rw [h0, zero_comp]
  rw [Functor.map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Preadditive.sum_comp, hsum]
  exact Category.id_comp _

/-- **Isomorphisms of homology objects lift.** -/
theorem exists_iso_of_idempotents (φ : ∀ j, C.homology j ≅ C'.homology j) :
    ∃ f : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj C', ∀ j,
      (DerivedCategory.homologyFunctor A j).map f.hom ≫
          (DerivedCategory.homologyFunctorFactors A j).hom.app C' =
        (DerivedCategory.homologyFunctorFactors A j).hom.app C ≫ (φ j).hom := by
  obtain ⟨f, hf, -⟩ := existsUnique_hom_of_idempotents hidem hsum hC hC' fun j => (φ j).hom
  obtain ⟨g, hg, -⟩ := existsUnique_hom_of_idempotents hidem hsum hC' hC fun j => (φ j).inv
  refine ⟨⟨f, g, hom_ext_of_idempotents hidem hsum hC hC _ _ fun j => ?_,
    hom_ext_of_idempotents hidem hsum hC' hC' _ _ fun j => ?_⟩, hf⟩
  · rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors A j).hom.app C),
      Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hg j]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf j)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (φ j).hom_inv_id).trans (Category.comp_id _))))
  · rw [← cancel_mono ((DerivedCategory.homologyFunctorFactors A j).hom.app C'),
      Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hf j]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hg j)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (φ j).inv_hom_id).trans (Category.comp_id _))))

end FarTopology.SkeinFloer

end
