import Canon.Lemmas.LanglandsSatake.Graph.JetSlice
import Canon.Lemmas.LanglandsSatake.Graph.SliceClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction

/-!
# The jets are a closed subscheme of the graphs

The graph of a jet is the point of the trivial slice over the field, and the entries of the matrices
of the jets with the inverses of their determinants generate the functions on jets.

## Main results

* `LanglandsSatake.isClosedImmersion_jetGraph`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ)

/-- The slice of the trivial lattice over the field: no rows span the image of zero. -/
def trivialSlice : SliceData ρ a a k where
  rank _ := 0
  image _ := 1
  upper _ := 0
  upperColumns _ := Fin.elim0
  upperColumns_injective _ x := x.elim0
  isUnit_upper j := by rw [Matrix.det_isEmpty]; exact isUnit_one
  columns _ := Sum.elim id Fin.elim0
  columns_injective _ := by
    rintro (x | x) (y | y) h <;> first | exact x.elim0 | exact y.elim0 | exact congrArg _ h
  isUnit_columns j := by
    have e : (Matrix.fromRows (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
        (0 : Matrix (Fin 0) (ρ.Slots j a) k)).submatrix id (Sum.elim id Fin.elim0) = 1 := by
      ext (x | x) (y | y) <;>
        first | exact x.elim0 | exact y.elim0 | simp [Matrix.one_apply]
    rw [e, Matrix.det_one]
    exact isUnit_one

/-- **The graphs of the jets are a closed immersion.** -/
theorem isClosedImmersion_jetGraph : IsClosedImmersion (jetGraph ρ a).left := by
  set D := trivialSlice ρ a
  let C := fun j => ρ.jetMatrix j a
  have hC : ∀ j, IsUnit (C j).det := fun j => isUnit_det_jetMatrix ρ a j
  have hgen : Algebra.adjoin k (⋃ j, Set.range
      (fun p : ρ.Slots j a × ρ.Slots j a => C j p.1 p.2) ∪ {Ring.inverse (C j).det}) = ⊤ :=
    jetEntries_eq_top ρ a
  have hp : D.point C hC = (jetGraph ρ a).left := by
    refine graphAmbient_left_hom_ext ρ a a ?_ fun j => ?_
    · rw [SliceData.point_hom]
      exact (Over.w (jetGraph ρ a)).symm
    · refine IsPointOf.unique (D.isPointOf_point C hC j) ?_
      have h := isPointOf_jetGraph (ρ := ρ) (AlgHom.id k (JetAlgebra k H (2 * a))) j
      rw [show (AlgHom.id k (JetAlgebra k H (2 * a))).toRingHom = RingHom.id _ from rfl,
        show CommRingCat.ofHom (RingHom.id (JetAlgebra k H (2 * a))) = 𝟙 _ from rfl, Spec.map_id]
        at h
      replace h := (congrArg (fun f => IsPointOf f _) (Category.id_comp
        ((jetGraph ρ a).left ≫ graphAmbientFactor ρ a a j))).mp h
      refine (congrArg (IsPointOf _) ?_).mp h
      ext v
      simp only [D, trivialSlice, C, SliceData.blocks, LinearMap.mem_ker,
        Matrix.map_one _ (map_zero (algebraMap k (JetAlgebra k H (2 * a)))) (map_one _),
        Matrix.mul_one, AlgHom.coe_id, Matrix.map_id]
      change Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) _) _ *ᵥ v = 0 ↔
        Matrix.fromBlocks 1 (ρ.jetMatrix j a) (0 : Matrix (Fin 0) _ _)
          ((0 : Matrix (Fin 0) _ k).map _) *ᵥ v = 0
      rw [Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec]
      constructor
      · intro hv
        funext x
        rcases x with x | x
        · exact congrFun hv x
        · exact x.elim0
      · exact fun hv => funext fun x => congrFun hv (.inl x)
  let q : graphAmbient ρ a a ⟶ baseOver k k := Over.homMk (graphAmbient ρ a a).hom (by simp)
  have hu : 𝟙 (baseOver k k).left ≫ (baseOver k k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := Category.id_comp _
  have hpq : D.point C hC ≫ q.left = Spec.map (CommRingCat.ofHom
      (algebraMap k (JetAlgebra k H (2 * a)))) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact D.point_hom C hC
  have hκ := D.isClosedImmersion_point_preimage C hC hgen q (𝟙 _) hu hpq
  have hV : q.left ⁻¹ᵁ (𝟙 (baseOver k k).left : _ ⟶ _).opensRange = ⊤ := by
    rw [Scheme.Hom.opensRange_of_isIso, Scheme.Hom.preimage_top]
  rw [← hp, ← IsOpenImmersion.lift_fac
    (q.left ⁻¹ᵁ (𝟙 (baseOver k k).left : _ ⟶ _).opensRange).ι
    (D.point C hC) (D.range_point_subset_preimage C hC q (𝟙 _) hpq)]
  have : IsIso (q.left ⁻¹ᵁ (𝟙 (baseOver k k).left : _ ⟶ _).opensRange).ι := by
    rw [hV, ← Scheme.topIso_hom]
    infer_instance
  exact @IsClosedImmersion.comp _ _ _ _ _ hκ inferInstance

end SatakePackage.LanglandsSatake

end
