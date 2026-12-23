import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction

/-!
# Slices are equivariant for the jets

On the slice `[1 C X; 0 Y]` over an open of the lattice ambient a jet with matrix `C'` acts on the
right by `C ↦ C' C`: it is translation of the jets.

## Main results

* `LanglandsSatake.SliceData.point_rightJetAction`: the equivariance.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Kernel

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The relation of `[1 X; 0 Y]` after that of `[1 C]` is that of `[1 C X; 0 Y]`. -/
theorem relationComp_ker_fromBlocks {n : Type*} (C : Matrix ι ι A) (X : Matrix ι κ A)
    (Y : Matrix n κ A) :
    relationComp (LinearMap.ker (Matrix.fromBlocks 1 X 0 Y).mulVecLin)
        (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin) =
      LinearMap.ker (Matrix.fromBlocks 1 (C * X) 0 Y).mulVecLin := by
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_relationComp]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
    Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
    Sum.elim_comp_inr, ← Matrix.mulVec_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · rintro ⟨β, h1, h2, h3⟩
    rw [neg_add_eq_zero] at h2
    exact ⟨by rw [← h2]; exact h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨_, h1, neg_add_cancel _, h3⟩

end Kernel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b : ℕ}

namespace SliceData

open _root_.LanglandsSatake.SliceData

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra k S]
  (D : SliceData ρ a b R) (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S)
  (hC : ∀ j, IsUnit (C j).det)

/-- The matrices of a jet have invertible determinants. -/
theorem isUnit_det_map_jetMatrix (φ : JetAlgebra k H (2 * a) →ₐ[k] S) (j : Fin ρ.count) :
    IsUnit ((ρ.jetMatrix j a).map φ).det := by
  obtain ⟨D, hD⟩ := ρ.jetMatrix_rightInverse j a
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact (Matrix.isUnit_det_of_right_inverse hD).map φ

/-- The translated matrices have invertible determinants. -/
theorem isUnit_det_jetMatrix_mul (φ : JetAlgebra k H (2 * a) →ₐ[k] S) (j : Fin ρ.count)
    (hC : IsUnit (C j).det) : IsUnit (((ρ.jetMatrix j a).map φ) * C j).det := by
  rw [Matrix.det_mul]
  exact (isUnit_det_map_jetMatrix φ j).mul hC

/-- **A jet on the right translates a slice.** -/
theorem point_rightJetAction (φ : JetAlgebra k H (2 * a) →ₐ[k] S)
    (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left)
    (hx : x ≫ (prod.fst : _ ⟶ graphAmbient ρ a b).left = D.point C hC)
    (hφ : x ≫ (prod.snd : graphAmbient ρ a b ⨯ _ ⟶ affineJetScheme k H (2 * a)).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    x ≫ (rightJetAction ρ a b).left =
      D.point (fun j => (ρ.jetMatrix j a).map φ * C j)
        (fun j => isUnit_det_jetMatrix_mul C φ j (hC j)) := by
  refine graphAmbient_left_hom_ext ρ a b ?_ fun j => ?_
  · rw [Category.assoc, Over.w (rightJetAction ρ a b),
      ← Over.w (prod.fst : _ ⟶ graphAmbient ρ a b), ← Category.assoc, hx, point_hom, point_hom]
  have hN' : IsPointOf (x ≫ (((prod.fst : _ ⟶ graphAmbient ρ a b) ≫ graphProj ρ a b j) ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left)
      (LinearMap.ker (D.blocks C j).mulVecLin) := by
    rw [Category.assoc, ← point_comp prod.fst, hx]
    exact D.isPointOf_point C hC j
  have hN : IsPointOf (x ≫ (((prod.snd : graphAmbient ρ a b ⨯ _ ⟶ _) ≫ jetGraph ρ a ≫
      graphProj ρ a a j) ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) S)
        ((ρ.jetMatrix j a).map φ)).mulVecLin) := by
    rw [Category.assoc, ← point_comp prod.snd, hφ, Category.assoc]
    exact isPointOf_jetGraph φ j
  have key := isPointOf_lift_compHom hN' hN
  rw [blocks, relationComp_ker_fromBlocks, ← Matrix.mul_assoc] at key
  refine IsPointOf.unique ?_ (D.isPointOf_point _ _ j)
  convert key using 1
  refine (Category.assoc _ _ _).trans (congrArg (x ≫ ·) ?_)
  have e : rightJetAction ρ a b ≫ graphProj ρ a b j =
      prod.lift ((prod.fst : _ ⟶ graphAmbient ρ a b) ≫ graphProj ρ a b j)
        ((prod.snd : graphAmbient ρ a b ⨯ _ ⟶ _) ≫ jetGraph ρ a ≫ graphProj ρ a a j) ≫
          compHom k (ρ.Slots j a) (ρ.Slots j a) (ρ.Slots j b) := by
    rw [rightJetAction, Category.assoc, graphComp_proj, prod.map_map_assoc, Category.id_comp]
    refine congrArg (· ≫ _) ?_
    ext1 <;> simp
  rw [← e]
  · exact congrArg Over.Hom.left (Category.assoc _ _ _).symm
  · rfl

end SliceData

end SatakePackage.LanglandsSatake

end
