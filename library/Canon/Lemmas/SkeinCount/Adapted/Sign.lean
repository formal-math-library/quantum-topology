/-
The intersection sign of a curve and the chain of a brane, read in adapted coordinates.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.Manifold.Intersection

/-!
# Intersection signs in adapted coordinates

The sign of a pair of points is the sign of a determinant in any positive frame of the target.
In the coordinates `y₁, y₂ | y₃, x₁, x₂, x₃` of `ℂ³`, which are positive, a pair of vectors and four
vectors tangent to `{y₁ = y₂ = 0}` form a triangular matrix with two diagonal blocks.

## Main statements

* `Manifold.intersectionSign_eq_sign_det`: the sign read in a positive frame of the target.
* `SkeinsOnBranes.det_complexFrame_eq_mul`: the determinant of the triangular matrix.
-/

open Module
open scoped Manifold

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {g : B → N} {a : A} {b : B}

/-- The sign of a pair of points is the sign of the determinant, in a positive frame of the
target, of the images of positive frames of the two sources. -/
theorem intersectionSign_eq_sign_det {na nb : ℕ} (hna : finrank ℝ EA = na)
    (hnb : finrank ℝ EB = nb) (hV : na + nb = finrank ℝ V)
    (bA : Basis (Fin na) ℝ EA) (bB : Basis (Fin nb) ℝ EB)
    (hA : (bA.reindex (finCongr hna.symm)).orientation = oA.toFun a)
    (hB : (bB.reindex (finCongr hnb.symm)).orientation = oB.toFun b)
    (c : Basis (Fin (finrank ℝ V)) ℝ V) (L : EN ≃ₗ[ℝ] V)
    (hN : _root_.Orientation.reindex ℝ V (finCongr L.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ EN)) L
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))) = c.orientation)
    (h : f a = g b) :
    intersectionSign oA oB oN f g a b =
      SignType.sign ((c.reindex ((finSumFinEquiv.trans (finCongr hV)).symm)).det (Sum.elim
        (fun i => L (mfderiv IA IN f a (bA i))) fun j => L (mfderiv IB IN g b (bB j)))) := by
  classical
  let φ := sumDeriv IA IB IN f g a b
  let d : Fin na ⊕ Fin nb ≃ Fin (finrank ℝ V) := finSumFinEquiv.trans (finCongr hV)
  let v : Fin na ⊕ Fin nb → V := Sum.elim
    (fun i => L (mfderiv IA IN f a (bA i))) fun j => L (mfderiv IB IN g b (bB j))
  let P : Basis (Fin na ⊕ Fin nb) ℝ (EA × EB) := bA.prod bB
  let Df : EA →ₗ[ℝ] EN := (mfderiv IA IN f a).toLinearMap
  let Dg : EB →ₗ[ℝ] EN := (mfderiv IB IN g b).toLinearMap
  have hv : ∀ i, L (φ (P i)) = v i := by
    rintro (i | j)
    · simp only [φ, P, v, Sum.elim_inl, Basis.prod_apply, LinearMap.inl_apply, Function.comp_apply]
      change L (Df (bA i) + Dg 0) = L (Df (bA i))
      rw [map_zero, add_zero]
    · simp only [φ, P, v, Sum.elim_inr, Basis.prod_apply, LinearMap.inr_apply, Function.comp_apply]
      change L (Df 0 + Dg (bB j)) = L (Dg (bB j))
      rw [map_zero, zero_add]
  change intersectionSign oA oB oN f g a b = SignType.sign ((c.reindex d.symm).det v)
  have hrank : finrank ℝ (EA × EB) = finrank ℝ EN := by
    rw [finrank_prod, hna, hnb, hV, L.finrank_eq]
  by_cases hd : (c.reindex d.symm).det v = 0
  · rw [intersectionSign_of_not_bijective fun hb => ?_, hd]
    · simp
    let w := P.map ((LinearEquiv.ofBijective φ hb).trans L)
    have hwv : ⇑w = v := funext fun i => hv i
    exact ((c.reindex d.symm).isUnit_det w).ne_zero (hwv ▸ hd)
  · have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
      ((Basis.is_basis_iff_det (c.reindex d.symm)).2 (isUnit_iff_ne_zero.2 hd)).2
    have hsurj : Function.Surjective φ := fun y => by
      obtain ⟨w, hw⟩ := (Submodule.span_le (p := LinearMap.range (L.toLinearMap.comp φ))).2
        (by rintro _ ⟨i, rfl⟩; exact ⟨P i, hv i⟩) (hsp.ge (Submodule.mem_top (x := L y)))
      exact ⟨w, L.injective hw⟩
    have hb : Function.Bijective φ :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩
    let K := LinearEquiv.ofBijective φ hb
    let e : Fin na ⊕ Fin nb ≃ Fin (finrank ℝ (EA × EB)) :=
      ((finCongr hna.symm).sumCongr (finCongr hnb.symm)).trans
        (_root_.Orientation.finSumFinrankEquiv ℝ EA EB)
    have hprod : _root_.Orientation.prod
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b) =
          (P.reindex e).orientation := by
      have hA' : (bA.reindex (finCongr hna.symm)).orientation =
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a) := hA
      have hB' : (bB.reindex (finCongr hnb.symm)).orientation =
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b) := hB
      rw [← hA', ← hB', _root_.Orientation.prod_basis_orientation]
      congr 1
      apply Basis.eq_of_apply_eq
      intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      rcases j with j | j <;> simp [e, P, Basis.prod_apply]
    let c' := ((P.reindex e).map (K.trans L)).reindex (finCongr (K.trans L).finrank_eq)
    have hcd : ∀ i, c' (d i) = v i := fun i => by
      have hi : (finCongr (K.trans L).finrank_eq).symm (d i) = e i := by
        apply Fin.ext
        rcases i with i | i <;>
          simp [d, e, _root_.Orientation.finSumFinrankEquiv, hna]
      simp only [c', Basis.reindex_apply, hi, Basis.map_apply, Equiv.symm_apply_apply,
        LinearEquiv.trans_apply]
      exact hv i
    have hdet : c.det c' = (c.reindex d.symm).det v := by
      rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_submatrix_equiv_self d]
      congr 1
      ext i j
      simp [Basis.toMatrix_apply, hcd j]
    have hiff : c'.orientation = c.orientation ↔ 0 < (c.reindex d.symm).det v := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, hdet]
    have hmap : _root_.Orientation.reindex ℝ V (finCongr L.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ EN)) L
          (_root_.Orientation.reindex ℝ EN (finCongr K.finrank_eq)
            (_root_.Orientation.map _ K
              (_root_.Orientation.prod
                (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
                (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b))))) =
          c'.orientation := by
      rw [hprod, ← Basis.orientation_map, ← Basis.orientation_reindex, ← Basis.orientation_map,
        ← Basis.orientation_reindex]
      congr 1
      apply Basis.eq_of_apply_eq
      intro i
      simp [c', Basis.reindex_apply]
    have hinj : Function.Injective fun o : _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) =>
        _root_.Orientation.reindex ℝ V (finCongr L.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ EN)) L o) :=
      (_root_.Orientation.reindex ℝ V _).injective.comp (_root_.Orientation.map _ L).injective
    unfold intersectionSign
    rw [dif_pos ⟨h, hb⟩]
    have key := hinj.eq_iff.symm.trans ((Eq.congr hmap hN).trans hiff)
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [if_neg, sign_neg hneg]
      · rfl
      exact key.not.2 (not_lt.2 hneg.le)
    · rw [if_pos, sign_pos hpos]
      · rfl
      exact key.2 hpos

end Manifold

namespace SkeinsOnBranes

/-- The coordinates of the frame of `ℂ³`. -/
theorem complexFrame_repr (z : Fin 3 → ℂ) (i : Fin (finrank ℝ (Fin 3 → ℂ))) :
    complexFrame.repr z i = if (i : ℕ) % 2 = 0 then
      (z ⟨(i : ℕ) / 2, by
        have := i.2
        simp only [finrank_real_of_complex, Module.finrank_fin_fun] at this
        omega⟩).re
      else (z ⟨(i : ℕ) / 2, by
        have := i.2
        simp only [finrank_real_of_complex, Module.finrank_fin_fun] at this
        omega⟩).im := by
  rw [complexFrame, Basis.repr_reindex_apply, Basis.smulTower_repr]
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h2 | h2 <;>
    simp [Complex.coe_basisOneI_repr, finProdFinEquiv, Fin.divNat, Fin.modNat, h2]

/-- Two vectors and four vectors tangent to `{y₁ = y₂ = 0}`: their determinant in the frame of
`ℂ³` is the product of the minors in `y₁, y₂` and in `y₃, x₁, x₂, x₃`. -/
theorem det_complexFrame_eq_mul (h6 : 2 + 4 = finrank ℝ (Fin 3 → ℂ)) (p : Fin 2 → Fin 3 → ℂ)
    (q : Fin 4 → Fin 3 → ℂ) (h0 : ∀ j, (q j 0).im = 0) (h1 : ∀ j, (q j 1).im = 0) :
    (complexFrame.reindex (finSumFinEquiv.trans (finCongr h6)).symm).det (Sum.elim p q) =
      (Matrix.of fun i j : Fin 2 => ![(p j 0).im, (p j 1).im] i).det *
        (Matrix.of fun i j : Fin 4 => ![(q j 2).im, (q j 0).re, (q j 1).re, (q j 2).re] i).det := by
  let M := (complexFrame.reindex (finSumFinEquiv.trans (finCongr h6)).symm).toMatrix (Sum.elim p q)
  let σ : Equiv.Perm (Fin 2 ⊕ Fin 4) := finSumFinEquiv.trans
    ((⟨![1, 3, 5, 0, 2, 4], ![3, 0, 4, 1, 5, 2], by decide, by decide⟩ :
      Fin (2 + 4) ≃ Fin (2 + 4)).trans finSumFinEquiv.symm)
  have hσ : Equiv.Perm.sign σ = 1 := by decide
  have hM : M.det = (M.submatrix σ id).det := by rw [Matrix.det_permute, hσ]; simp
  rw [Basis.det_apply, hM, ← Matrix.det_fromBlocks_zero₁₂ _
    (Matrix.of fun i j => complexFrame.repr (p j)
      (finCongr h6 (finSumFinEquiv (σ (Sum.inr i)))))]
  congr 1
  ext i j
  rcases i with i | i <;> fin_cases i <;> rcases j with j | j <;>
    simp [M, σ, Basis.toMatrix_apply, complexFrame_repr, h0, h1, finSumFinEquiv, Fin.addCases,
      Fin.castLT, Fin.subNat]

end SkeinsOnBranes
