import Canon.Lemmas.MainEquivalence.AffineQuotient.EquivariantProjection
import Canon.Lemmas.MainEquivalence.AffineQuotient.NormalMatrices
import Canon.MainEquivalence.TwoSidedMap

/-!
# The action on pairs of a point of a group and a normal matrix

A group `G` acts from two sides on itself, and by conjugation on the matrices that are normal to it
when the projection to the Lie algebra is equivariant.

## Main results

* `MainEquivalence.exists_affineCoaction`: natural actions on points come from coactions.
* `MainEquivalence.GroupNeighbourhood.IsUniversal.exists_coaction`: the action of `G × G` on pairs
  of a point and a normal matrix.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra Opposite SatakeTheory.DerivedFoundations
  TensorProduct
open scoped Kronecker Matrix

namespace MainEquivalence

section Coaction

variable {k H R : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- A natural action on the points of an affine scheme comes from a coaction. -/
theorem exists_affineCoaction
    (a : ∀ (T : Type u) [CommRing T] [Algebra k T], Points k H T → (R →ₐ[k] T) → (R →ₐ[k] T))
    (one : ∀ (T : Type u) [CommRing T] [Algebra k T] (x : R →ₐ[k] T), a T 1 x = x)
    (mul : ∀ (T : Type u) [CommRing T] [Algebra k T] (g h : Points k H T) (x : R →ₐ[k] T),
      a T (g * h) x = a T g (a T h x))
    (natural : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (f : T →ₐ[k] T') (g : Points k H T) (x : R →ₐ[k] T),
        f.comp (a T g x) = a T' (pointsMap k H f g) (f.comp x)) :
    ∃ c : AffineCoaction k H R, ∀ (T : Type u) [CommRing T] [Algebra k T] (g : Points k H T)
      (x : R →ₐ[k] T), translate c.coact (algHom g) x = a T g x := by
  let F : ActedFunctor (affineGroupFunctor k H) :=
    { space := coyoneda.obj (op (CommAlgCat.of k R))
      act T :=
        { toFun g x := CommAlgCat.ofHom (a T g x.hom)
          map_one' := funext fun x => CommAlgCat.hom_ext (one T x.hom)
          map_mul' g h := funext fun x => CommAlgCat.hom_ext (mul T g h x.hom) }
      natural f g x := CommAlgCat.hom_ext (natural f.hom g x.hom) }
  obtain ⟨c, hc, -⟩ := existsUnique_affineAction_eq F rfl
  refine ⟨c, fun T _ _ g x => ?_⟩
  exact congrArg CommAlgCat.Hom.hom (congrFun (DFunLike.congr_fun
    (congrFun (eq_of_heq (ActedFunctor.mk.inj hc).2) (CommAlgCat.of k T)) g)
      (CommAlgCat.ofHom x))

end Coaction

namespace GroupNeighbourhood

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {v : Fin n → Fin n → H}
  (hv : FDComod.IsComatrix (k := k) v) {P : Matrix (Fin n × Fin n) (Fin n × Fin n) k}
  {T : Type u} [CommRing T] [Algebra k T]

/-- The matrix of an inverse point is an inverse. -/
theorem pointMatrix_mul_inv (g : Points k H T) :
    pointMatrix hv T g * pointMatrix hv T g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- Conjugation by an inverse point is an inverse. -/
theorem conjMatrix_mul_inv (g : Points k H T) :
    conjMatrix hv T g * conjMatrix hv T g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

variable {hv} in
/-- Conjugation does not change where the product is étale. -/
theorem IsEquivariant.productDet_conj (hP : IsEquivariant hv P) (g : Points k H T)
    (y : Matrix (Fin n) (Fin n) T) :
    productDet P (pointMatrix hv T g * y * pointMatrix hv T g⁻¹) = productDet P y := by
  have h₁ : 1 + pointMatrix hv T g * y * pointMatrix hv T g⁻¹ =
      pointMatrix hv T g * (1 + y) * pointMatrix hv T g⁻¹ := by
    rw [mul_add, add_mul, mul_one, pointMatrix_mul_inv]
  have h₂ : (1 : Matrix (Fin n) (Fin n) T) ⊗ₖ (pointMatrix hv T g * y * pointMatrix hv T g⁻¹) =
      conjMatrix hv T g * (1 ⊗ₖ y) * conjMatrix hv T g⁻¹ := by
    change _ = ((pointMatrix hv T g⁻¹)ᵀ ⊗ₖ pointMatrix hv T g) * (1 ⊗ₖ y) *
      ((pointMatrix hv T g⁻¹⁻¹)ᵀ ⊗ₖ pointMatrix hv T g⁻¹)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.transpose_mul,
      inv_inv, pointMatrix_mul_inv, Matrix.transpose_one]
  have h₃ : productMatrix P (pointMatrix hv T g * y * pointMatrix hv T g⁻¹) =
      conjMatrix hv T g * productMatrix P y * conjMatrix hv T g⁻¹ := by
    rw [productMatrix, h₂, mul_assoc _ (conjMatrix hv T g⁻¹), hP, productMatrix, mul_add, add_mul,
      mul_one, conjMatrix_mul_inv]
    simp only [mul_assoc]
  rw [productDet, productDet, h₁, h₃, Matrix.det_mul_right_comm, pointMatrix_mul_inv, one_mul,
    Matrix.det_mul_right_comm, conjMatrix_mul_inv, one_mul]

variable {hv} in
/-- Conjugates of normal matrices are normal. -/
theorem IsEquivariant.isNormal_conj (hP : IsEquivariant hv P) (g : Points k H T)
    {y : Matrix (Fin n) (Fin n) T} (hy : IsNormal P y) :
    IsNormal P (pointMatrix hv T g * y * pointMatrix hv T g⁻¹) := by
  refine ⟨?_, (hP.productDet_conj g y).symm ▸ hy.2⟩
  rw [← conjMatrix_mulVec, Matrix.mulVec_mulVec, ← hP, ← Matrix.mulVec_mulVec, hy.1,
    Matrix.mulVec_zero]

variable {R : Type u} [CommRing R] [Algebra k R] {α : H →ₐ[k] R} {Y : Matrix (Fin n) (Fin n) R}

/-- The left factor of a point of `G × G`. -/
abbrev leftPoint (g : Points k (H ⊗[k] H) T) : Points k H T :=
  pointsPrecomp (includeLeftBialgHom k H H) (.of k T) g

/-- The right factor of a point of `G × G`. -/
abbrev rightPoint (g : Points k (H ⊗[k] H) T) : Points k H T :=
  pointsPrecomp (includeRightBialgHom k H H) (.of k T) g

variable {hv} in
/-- **The action of `G × G`** on pairs of a point of `G` and a normal matrix: `(g₁, g₂)` takes
`(a, y)` to `(g₁ a g₂⁻¹, g₁ y g₁⁻¹)`. -/
theorem IsUniversal.exists_coaction (hP : IsEquivariant hv P) (hR : IsUniversal P α Y) :
    ∃ c : AffineCoaction k (H ⊗[k] H) R, ∀ (T : Type u) [CommRing T] [Algebra k T]
      (g : Points k (H ⊗[k] H) T) (x : R →ₐ[k] T),
        Points.ofAlgHom k H ((translate c.coact (algHom g) x).comp α) =
            leftPoint g * Points.ofAlgHom k H (x.comp α) * (rightPoint g)⁻¹ ∧
          Y.map (translate c.coact (algHom g) x) =
            pointMatrix hv T (leftPoint g) * Y.map x * pointMatrix hv T (leftPoint g)⁻¹ := by
  have h (T : Type u) [CommRing T] [Algebra k T] (g : Points k (H ⊗[k] H) T) (x : R →ₐ[k] T) :
      ∃ x' : R →ₐ[k] T, Points.ofAlgHom k H (x'.comp α) =
          leftPoint g * Points.ofAlgHom k H (x.comp α) * (rightPoint g)⁻¹ ∧
        Y.map x' = pointMatrix hv T (leftPoint g) * Y.map x * pointMatrix hv T (leftPoint g)⁻¹ := by
    obtain ⟨x', hx', -⟩ := hR.2 T (algHom (leftPoint g * Points.ofAlgHom k H (x.comp α) *
      (rightPoint g)⁻¹)) _ (hP.isNormal_conj (leftPoint g) (hR.1.map x))
    exact ⟨x', (congrArg _ hx'.1).trans (algHom_injective (algHom_ofAlgHom _)), hx'.2⟩
  choose a ha ha' using h
  have ext' {T : Type u} [CommRing T] [Algebra k T] {x x' : R →ₐ[k] T}
      (h : Points.ofAlgHom k H (x.comp α) = Points.ofAlgHom k H (x'.comp α))
      (h' : Y.map x = Y.map x') : x = x' := hR.algHom_ext (bijective_ofAlgHom.1 h) h'
  have one (T : Type u) [CommRing T] [Algebra k T] (x : R →ₐ[k] T) : a T 1 x = x :=
    ext' (by simp [ha]) (by simp [ha'])
  have mul (T : Type u) [CommRing T] [Algebra k T] (g h : Points k (H ⊗[k] H) T) (x : R →ₐ[k] T) :
      a T (g * h) x = a T g (a T h x) :=
    ext' (by simp [ha, mul_assoc]) (by simp [ha', mul_assoc])
  have natural {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (f : T →ₐ[k] T') (g : Points k (H ⊗[k] H) T) (x : R →ₐ[k] T) :
      f.comp (a T g x) = a T' (pointsMap k _ f g) (f.comp x) := by
    refine ext' ?_ ?_
    · rw [ha]
      refine (congrArg (pointsMap k H f) (ha T g x)).trans ?_
      rw [map_mul, map_mul, map_inv]
      rfl
    · rw [ha']
      refine (congrArg (fun M : Matrix (Fin n) (Fin n) T => M.map f) (ha' T g x)).trans ?_
      rw [Matrix.map_mul, Matrix.map_mul, ← pointMatrix_pointsMap, ← pointMatrix_pointsMap, map_inv]
      rfl
  obtain ⟨c, hc⟩ := exists_affineCoaction a one mul natural
  exact ⟨c, fun T _ _ g x => by rw [hc]; exact ⟨ha T g x, ha' T g x⟩⟩

end GroupNeighbourhood

end MainEquivalence

end
