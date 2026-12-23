import Canon.Lemmas.MainEquivalence.AffineQuotient.NormalCoaction
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Tactic.NoncommRing

/-!
# The product of a group and its normal matrices is étale

Let `G` be a smooth group of matrices. Every matrix near `(1 + y) g`, for a point `g` of `G` and a
normal matrix `y`, is a product of this form in exactly one way.

## Main definitions

* `MainEquivalence.GroupNeighbourhood.nearMatrix hv y a`: the matrix `(1 + y) a`.

## Main results

* `MainEquivalence.etale_of_existsUnique`: maps with unique lifts are étale.
* `MainEquivalence.GroupNeighbourhood.IsUniversal.existsUnique_lift`: the product has unique lifts.
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory.DerivedFoundations
open scoped Kronecker Matrix

namespace MainEquivalence

section Etale

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

/-- A map of algebras of finite type is étale when it has unique lifts. -/
theorem etale_of_existsUnique [Algebra.FiniteType k A] [Algebra.FiniteType k R] (φ : A →ₐ[k] R)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (ξ : A →ₐ[k] B) (x' : R →ₐ[k] B ⧸ I),
        x'.comp φ = (Ideal.Quotient.mkₐ k I).comp ξ →
          ∃! x : R →ₐ[k] B, x.comp φ = ξ ∧ (Ideal.Quotient.mkₐ k I).comp x = x') :
    φ.toRingHom.Etale := by
  let _ : Algebra A R := φ.toRingHom.toAlgebra
  have _ : IsScalarTower k A R := .of_algebraMap_eq fun a => (φ.commutes a).symm
  have h₁ : Algebra.FormallyEtale A R := by
    refine Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ?_
    let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    have _ : IsScalarTower k A B := .of_algebraMap_eq fun _ => rfl
    refine ⟨fun f g hfg => ?_, fun f => ?_⟩
    · obtain ⟨x, -, hx⟩ := h B I hI (IsScalarTower.toAlgHom k A B)
        ((Ideal.Quotient.mkₐ k I).comp (f.restrictScalars k))
        (AlgHom.ext fun a => congrArg (Ideal.Quotient.mk I) (f.commutes a))
      have h' (f' : R →ₐ[A] B) (h' : (Ideal.Quotient.mkₐ k I).comp (f'.restrictScalars k) =
          (Ideal.Quotient.mkₐ k I).comp (f.restrictScalars k)) : f'.restrictScalars k = x :=
        hx _ ⟨AlgHom.ext fun a => f'.commutes a, h'⟩
      have h₁ := (h' f rfl).trans (h' g (AlgHom.ext fun a => (DFunLike.congr_fun hfg a).symm)).symm
      exact AlgHom.ext fun a => DFunLike.congr_fun h₁ a
    · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h B I hI (IsScalarTower.toAlgHom k A B) (f.restrictScalars k)
        (AlgHom.ext fun a => f.commutes a)
      exact ⟨{ x with commutes' := fun a => DFunLike.congr_fun hx a },
        AlgHom.ext fun a => DFunLike.congr_fun hx' a⟩
  have h₂ : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have h₃ : Algebra.FinitePresentation A R := .of_restrict_scalars_finitePresentation k A R
  exact { }

end Etale

namespace GroupNeighbourhood

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {v : Fin n → Fin n → H}
  {hv : FDComod.IsComatrix (k := k) v} {P : Matrix (Fin n × Fin n) (Fin n × Fin n) k}
  {B : Type u} [CommRing B] [Algebra k B]

/-- A projection to the tangent space is idempotent. -/
theorem IsTangentProjection.map_mul_map (hP : IsTangentProjection hv P) :
    P.map (algebraMap k B) * P.map (algebraMap k B) = P.map (algebraMap k B) := by
  have h := hP.mul_conjMatrix_mul (1 : Points k H B)
  rwa [map_one, mul_one, one_mul] at h

/-- The derivative of the product takes `z` to `z + y (P z)`. -/
theorem productMatrix_mulVec (y z : Matrix (Fin n) (Fin n) B) {w : Matrix (Fin n) (Fin n) B}
    (hw : w.vec = P.map (algebraMap k B) *ᵥ z.vec) :
    productMatrix P y *ᵥ z.vec = (z + y * w).vec := by
  rw [productMatrix, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hw,
    ← Matrix.vec_mul_eq_mulVec, Matrix.vec_add]

variable {I : Ideal B}

/-- Products of matrices with entries in an ideal of square zero are zero. -/
theorem mul_eq_zero_of_mem (hI : I ^ 2 = ⊥) {x y : Matrix (Fin n) (Fin n) B} (hx : ∀ i j, x i j ∈ I)
    (hy : ∀ i j, y i j ∈ I) : x * y = 0 := by
  rw [pow_two] at hI
  ext i j
  refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => ?_)
  exact Ideal.mem_bot.1 (hI ▸ Ideal.mul_mem_mul (hx i l) (hy l j))

/-- Near solutions of `(1 + y) g = 1 + y₀` can be corrected. -/
theorem IsTangentProjection.exists_mul_eq (hP : IsTangentProjection hv P) (hI : I ^ 2 = ⊥)
    {y ε : Matrix (Fin n) (Fin n) B} (hy : IsUnit (productMatrix P y).det) (hε : ∀ i j, ε i j ∈ I) :
    ∃ (c : Points k H B) (η : Matrix (Fin n) (Fin n) B),
      pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1 ∧ (∀ i j, η i j ∈ I) ∧
        P.map (algebraMap k B) *ᵥ η.vec = 0 ∧ (1 + y + η) * pointMatrix hv B c = 1 + y + ε := by
  have hz (p) : ((productMatrix P y)⁻¹ *ᵥ ε.vec) p ∈ I :=
    sum_mem fun q _ => I.mul_mem_left _ (hε q.2 q.1)
  obtain ⟨z, hz'⟩ := Matrix.vec_bijective.2 ((productMatrix P y)⁻¹ *ᵥ ε.vec)
  rw [← hz'] at hz
  obtain ⟨c, hc, hc'⟩ := (hP hI).2 z.vec hz
  have hζ (i j) : (pointMatrix hv B c - 1) i j ∈ I := by
    rw [show (pointMatrix hv B c - 1) i j = _ from congrFun hc' (j, i)]
    exact sum_mem fun q _ => I.mul_mem_left _ (hz q)
  have hη (i j) : (z - (pointMatrix hv B c - 1)) i j ∈ I := I.sub_mem (hz (j, i)) (hζ i j)
  refine ⟨c, z - (pointMatrix hv B c - 1), hc, hη, ?_, ?_⟩
  · rw [Matrix.vec_sub, Matrix.mulVec_sub, hc', Matrix.mulVec_mulVec, hP.map_mul_map, sub_self]
  · have h₁ := productMatrix_mulVec y z hc'
    rw [hz', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hy, Matrix.one_mulVec,
      Matrix.vec_inj] at h₁
    have h₂ := mul_eq_zero_of_mem hI hη hζ
    have h₃ (m : Matrix (Fin n) (Fin n) B) : (1 + y + (z - (m - 1))) * m =
        (z - (m - 1)) * (m - 1) + (1 + y + (z + y * (m - 1))) := by
      noncomm_ring
    rw [h₁, h₃, h₂, zero_add]

/-- Near the unit element, the factors `1 + y` and `g` are determined by their product. -/
theorem IsTangentProjection.eq_of_mul_eq (hP : IsTangentProjection hv P) (hI : I ^ 2 = ⊥)
    {y η : Matrix (Fin n) (Fin n) B} (hy : IsUnit (productMatrix P y).det)
    (hη : P.map (algebraMap k B) *ᵥ η.vec = 0) {c : Points k H B}
    (hc : pointsMap k H (Ideal.Quotient.mkₐ k I) c = 1)
    (h : (1 + y + η) = (1 + y) * pointMatrix hv B c) : η = 0 ∧ pointMatrix hv B c = 1 := by
  have h₁ := (hP hI).1 c hc
  have h₂ := productMatrix_mulVec (P := P) y (pointMatrix hv B c - 1 - η)
    (w := pointMatrix hv B c - 1) (by rw [Matrix.vec_sub _ η, Matrix.mulVec_sub, h₁, hη, sub_zero])
  have h₃ (m : Matrix (Fin n) (Fin n) B) (h : 1 + y + η = (1 + y) * m) :
      m - 1 - η + y * (m - 1) = 0 := by
    have h₄ : η = (1 + y) * m - (1 + y) := by rw [← h, add_sub_cancel_left]
    rw [h₄]
    noncomm_ring
  rw [h₃ _ h, Matrix.vec_zero] at h₂
  have h₄ := congrArg ((productMatrix P y)⁻¹ *ᵥ ·) h₂
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hy, Matrix.one_mulVec,
    Matrix.mulVec_zero, Matrix.vec_eq_zero_iff, sub_eq_zero] at h₄
  rw [h₄, hη, eq_comm, Matrix.vec_eq_zero_iff] at h₁
  exact ⟨h₁, sub_eq_zero.1 (h₄.trans h₁)⟩

/-- The matrix `(1 + y) a` of a matrix `y` and a point `a` of a group. -/
def nearMatrix (hv : FDComod.IsComatrix (k := k) v) (y : Matrix (Fin n) (Fin n) B)
    (a : H →ₐ[k] B) : Matrix (Fin n) (Fin n) B :=
  (1 + y) * pointMatrix hv B (Points.ofAlgHom k H a)

/-- The matrix `(1 + y) a` commutes with maps of algebras. -/
theorem map_nearMatrix {B' : Type u} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
    (y : Matrix (Fin n) (Fin n) B) (a : H →ₐ[k] B) :
    (nearMatrix hv y a).map f = nearMatrix hv (y.map f) (f.comp a) := by
  rw [nearMatrix, Matrix.map_mul, Matrix.map_add _ (map_add f),
    Matrix.map_one _ (map_zero f) (map_one f)]
  rfl

/-- Points with the same matrix are equal when the entries generate the functions. -/
theorem eq_of_pointMatrix_eq (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
    (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) {g g' : Points k H B}
    (h : pointMatrix hv B g = pointMatrix hv B g') : g = g' := by
  have h₁ : pointMatrix hv B g⁻¹ = pointMatrix hv B g'⁻¹ := by
    have h₂ := pointMatrix_mul_inv hv g'
    rw [← h] at h₂
    rw [← mul_one (pointMatrix hv B g⁻¹), ← h₂, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      one_mul]
  obtain ⟨a, rfl⟩ := bijective_ofAlgHom.2 g
  obtain ⟨a', rfl⟩ := bijective_ofAlgHom.2 g'
  refine congrArg _ (AlgHom.ext_of_adjoin_eq_top hgen ?_)
  rintro _ (rfl | ⟨p, rfl⟩)
  · have h₂ (a : H →ₐ[k] B) : a (antipode k (Matrix.of v).det) =
        (pointMatrix hv B (Points.ofAlgHom k H a)⁻¹).det :=
      (a.comp (antipodeAlgHom k H)).map_det (Matrix.of v)
    rw [h₂, h₂, h₁]
  · exact congrFun₂ h p.1 p.2

variable {R : Type u} [CommRing R] [Algebra k R] {α : H →ₐ[k] R} {Y : Matrix (Fin n) (Fin n) R}

/-- Near points with the same product are equal. -/
theorem IsUniversal.eq_of_map_nearMatrix_eq (hR : IsUniversal P α Y)
    (hP : IsTangentProjection hv P)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) (hI : I ^ 2 = ⊥)
    {x x' : R →ₐ[k] B} (h : (Ideal.Quotient.mkₐ k I).comp x = (Ideal.Quotient.mkₐ k I).comp x')
    (h' : (nearMatrix hv Y α).map x = (nearMatrix hv Y α).map x') : x = x' := by
  let g := Points.ofAlgHom k H (x.comp α)
  let g' := Points.ofAlgHom k H (x'.comp α)
  have hg : pointsMap k H (Ideal.Quotient.mkₐ k I) g = pointsMap k H (Ideal.Quotient.mkₐ k I) g' :=
    algHom_injective (AlgHom.ext fun a => DFunLike.congr_fun h (α a))
  have h₁ := hR.1.map x
  have h₂ := hR.1.map x'
  have h₃ := hP.eq_of_mul_eq hI (isUnit_of_mul_isUnit_right h₁.2) (η := Y.map x' - Y.map x)
    (c := g * g'⁻¹) (by rw [Matrix.vec_sub, Matrix.mulVec_sub, h₁.1, h₂.1, sub_zero])
    (by rw [map_mul, map_inv, hg, mul_inv_cancel]) (by
      rw [map_nearMatrix, map_nearMatrix] at h'
      have h₄ := congrArg (· * pointMatrix hv B g'⁻¹) h'
      simp only [nearMatrix, mul_assoc] at h₄
      rw [add_assoc, add_sub_cancel, map_mul]
      refine Eq.trans ?_ h₄.symm
      rw [pointMatrix_mul_inv, mul_one])
  refine hR.algHom_ext (bijective_ofAlgHom.1 ?_) (sub_eq_zero.1 h₃.1).symm
  exact mul_inv_eq_one.1 (eq_of_pointMatrix_eq hgen (h₃.2.trans (map_one _).symm))

/-- **The product is étale**: it has unique lifts for ideals of square zero. -/
theorem IsUniversal.existsUnique_lift [Algebra.FormallySmooth k H] (hR : IsUniversal P α Y)
    (hP : IsTangentProjection hv P)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) (hI : I ^ 2 = ⊥)
    (x' : R →ₐ[k] B ⧸ I) {M : Matrix (Fin n) (Fin n) B}
    (hM : M.map (Ideal.Quotient.mkₐ k I) = (nearMatrix hv Y α).map x') :
    ∃! x : R →ₐ[k] B, (nearMatrix hv Y α).map x = M ∧ (Ideal.Quotient.mkₐ k I).comp x = x' := by
  let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
  have hx' := hR.1.map x'
  obtain ⟨a, ha⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ (x'.comp α)
  obtain ⟨y, hy, hyq⟩ : ∃ y : Matrix (Fin n) (Fin n) B, P.map (algebraMap k B) *ᵥ y.vec = 0 ∧
      y.map q = Y.map x' := by
    choose y hy using fun i j => hq (Y.map x' i j)
    obtain ⟨y', hy'⟩ := Matrix.vec_bijective.2 ((Matrix.of y).vec -
      P.map (algebraMap k B) *ᵥ (Matrix.of y).vec)
    have hy₁ : (Matrix.of y).map q = Y.map x' := Matrix.ext hy
    refine ⟨y', ?_, Matrix.vec_inj.1 ?_⟩
    · rw [hy', Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.map_mul_map, sub_self]
    · have h := map_mulVec_vec q P (.of y)
      rw [hy₁, hx'.1] at h
      rw [Matrix.vec_map, hy', ← hy₁]
      funext p
      exact (map_sub q _ _).trans ((congrArg (_ - ·) (congrFun h p)).trans (sub_zero _))
  have hyd : IsUnit (productDet P y) := by
    refine (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).1 ?_
    have h := map_productDet q P y
    rw [hyq] at h
    exact h ▸ hx'.2
  let g := Points.ofAlgHom k H a
  have hg : pointsMap k H q g = Points.ofAlgHom k H (x'.comp α) :=
    algHom_injective (AlgHom.ext fun b => DFunLike.congr_fun ha b)
  rw [map_nearMatrix] at hM
  have hMg : (M * pointMatrix hv B g⁻¹ - (1 + y)).map q = 0 := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, ← pointMatrix_pointsMap, hM, map_inv, hg,
      nearMatrix, mul_assoc, pointMatrix_mul_inv, mul_one, Matrix.map_add _ (map_add q),
      Matrix.map_one _ (map_zero q) (map_one q), hyq, sub_self]
  obtain ⟨c, η, hc, hη, hη', h⟩ := hP.exists_mul_eq hI (isUnit_of_mul_isUnit_right hyd)
    (ε := M * pointMatrix hv B g⁻¹ - (1 + y)) fun i j =>
      Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ hMg i j)
  have hyη : (y + η).map q = Y.map x' := by
    rw [Matrix.map_add _ (map_add q), hyq]
    exact add_eq_left.2 (Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (hη i j))
  have hn : IsNormal P (y + η) := by
    refine ⟨by rw [Matrix.vec_add, Matrix.mulVec_add, hy, hη', add_zero], ?_⟩
    refine (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).1 ?_
    have h := map_productDet q P (y + η)
    rw [hyη] at h
    exact h ▸ hx'.2
  obtain ⟨x, ⟨hx, hxY⟩, -⟩ := hR.2 B (algHom (c * g)) (y + η) hn
  have hx₁ : (nearMatrix hv Y α).map x = M := by
    have h₁ : Points.ofAlgHom k H (x.comp α) = c * g :=
      algHom_injective ((algHom_ofAlgHom _).trans hx)
    rw [map_nearMatrix, hxY, nearMatrix, h₁, map_mul, ← mul_assoc, ← add_assoc, h, add_sub_cancel,
      mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hx₂ : q.comp x = x' := by
    refine hR.algHom_ext (bijective_ofAlgHom.1 ?_) ?_
    · refine Eq.trans ?_ hg
      have h₁ : pointsMap k H q (c * g) = pointsMap k H q g := by rw [map_mul, hc, one_mul]
      rw [← h₁]
      exact algHom_injective (AlgHom.ext fun b => congrArg q (DFunLike.congr_fun hx b))
    · refine Eq.trans ?_ hyη
      rw [← hxY]
      rfl
  exact ⟨x, ⟨hx₁, hx₂⟩, fun x₁ h₁ => hR.eq_of_map_nearMatrix_eq hP hgen hI
    (h₁.2.trans hx₂.symm) (h₁.1.trans hx₁.symm)⟩

end GroupNeighbourhood

end MainEquivalence

end
