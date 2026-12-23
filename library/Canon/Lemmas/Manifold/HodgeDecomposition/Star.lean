/-
The Hodge star on the coefficients of forms in positively oriented orthonormal frames.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coefficients
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Mathlib.Data.Fintype.Sort
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Hodge star in a positively oriented orthonormal frame

On the increasing enumeration of a set of vectors of a positively oriented orthonormal basis the
Hodge star of a form takes the value of the form on the complementary set, with the sign of the
permutation that lists the complementary set first. So the Hodge star of all degrees reads as
`FormCoeff.star` on the coefficients in such a frame.

## Main definitions

* `Manifold.IsPosOrthoFrame g o x L`: a linear map from `ℝⁿ` to a tangent space takes the
  standard basis to an orthonormal basis of the orientation.
* `Manifold.pointStar g o x`: the Hodge star of forms of all degrees at a point.

## Main results

* `Orientation.hodgeStar_apply_orderEmbOfFin`: the values on an orthonormal basis.
* `Manifold.IsPosOrthoFrame.formCoeff_pointStar`: the star in a positive frame.
-/

open Module Finset
open scoped RealInnerProductSpace Manifold ContDiff Bundle

noncomputable section

namespace FormCoeff

/-- The sign of the permutation that lists a set and then its complement. -/
theorem sign_listing {k l : ℕ} {S : Finset (Fin (k + l))} (hS : S.card = k) (hSc : Sᶜ.card = l) :
    ((Equiv.Perm.sign (finSumFinEquiv.symm.trans (finSumEquivOfFinset hS hSc)) : ℤ) : ℝ) =
      starSign S := by
  set σ := finSumFinEquiv.symm.trans (finSumEquivOfFinset hS hSc)
  have hl : ∀ i, σ (Fin.castAdd l i) = S.orderEmbOfFin hS i := fun i => by
    simp [σ]
  have hr : ∀ j, σ (Fin.natAdd k j) = Sᶜ.orderEmbOfFin hSc j := fun j => by
    simp [σ]
  have hout : ∀ q : Fin (k + l),
      (∏ p ∈ Finset.Iio q, (if σ p < σ q then (1 : ℤˣ) else -1)) =
        ∏ p, if p < q ∧ ¬ σ p < σ q then (-1 : ℤˣ) else 1 := fun q => by
    rw [← Finset.prod_filter]
    rw [show (Finset.univ.filter fun p => p < q ∧ ¬ σ p < σ q) =
      (Finset.Iio q).filter fun p => ¬ σ p < σ q from by ext p; simp]
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
  have h : Equiv.Perm.sign σ = ∏ j : Fin l, ∏ i : Fin k,
      if ¬ S.orderEmbOfFin hS i < Sᶜ.orderEmbOfFin hSc j then (-1 : ℤˣ) else 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_congr rfl fun q _ => hout q,
      Fin.prod_univ_add, Finset.prod_eq_one, one_mul]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_add]
      refine (mul_eq_left.2 (Finset.prod_eq_one fun j' _ => if_neg ?_)).trans
        (Finset.prod_congr rfl fun i _ => ?_)
      · rintro ⟨h1, h2⟩
        rw [hr, hr] at h2
        exact h2 ((Sᶜ.orderEmbOfFin hSc).lt_iff_lt.2
          (Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 h1))))
      · rw [hl, hr]
        have hlt : Fin.castAdd l i < Fin.natAdd k j := by simp [Fin.lt_def]; omega
        simp [hlt]
    · intro i _
      refine Finset.prod_eq_one fun p _ => if_neg ?_
      rintro ⟨h1, h2⟩
      obtain ⟨i', rfl⟩ : ∃ i', Fin.castAdd l i' = p :=
        ⟨⟨p, (Fin.lt_def.1 h1).trans (by simp)⟩, rfl⟩
      rw [hl, hl] at h2
      exact h2 ((S.orderEmbOfFin hS).lt_iff_lt.2 (Fin.lt_def.2 (Fin.lt_def.1 h1)))
  rw [h, Finset.prod_comm, starSign, shuffleSign]
  push_cast
  rw [← Fintype.prod_of_injective _ (S.orderEmbOfFin hS).injective
    (fun i => posSign (S.orderEmbOfFin hS i) Sᶜ) (fun a => if a ∈ S then posSign a Sᶜ else 1)
    (fun a ha => if_neg fun h' => ha (by rw [Finset.range_orderEmbOfFin]; exact h'))
    (fun i => (if_pos (S.orderEmbOfFin_mem hS i)).symm) |>.trans (Fintype.prod_ite_mem S _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [posSign_eq]
  have hcard : #(Sᶜ.filter (· < S.orderEmbOfFin hS i)) =
      #(Finset.univ.filter fun j => ¬ S.orderEmbOfFin hS i < Sᶜ.orderEmbOfFin hSc j) := by
    rw [← Finset.card_map (Sᶜ.orderEmbOfFin hSc).toEmbedding]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, not_lt]
    constructor
    · rintro ⟨ha, hlt⟩
      obtain ⟨j, rfl⟩ : a ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      exact ⟨j, hlt.le, rfl⟩
    · rintro ⟨j, hle, rfl⟩
      refine ⟨Sᶜ.orderEmbOfFin_mem hSc j, lt_of_le_of_ne hle fun he => ?_⟩
      exact Finset.mem_compl.1 (Sᶜ.orderEmbOfFin_mem hSc j) (he ▸ S.orderEmbOfFin_mem hS i)
  rw [hcard, ← Finset.prod_const, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

end FormCoeff

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Hodge star on the enumeration of the complement of a set takes the value of the form on
the set, with the sign of the set followed by its complement. -/
theorem hodgeStar_apply_orderEmbOfFin {n k l : ℕ} [Fact (finrank ℝ W = n)]
    (o : Orientation ℝ W (Fin n)) (hn : k + l = n) (B : OrthonormalBasis (Fin (k + l)) ℝ W)
    (hB : o.volumeForm (B ∘ Fin.cast hn.symm) = 1) {S : Finset (Fin (k + l))} (hS : S.card = k)
    (hSc : Sᶜ.card = l) (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l α (B ∘ Sᶜ.orderEmbOfFin hSc) =
      FormCoeff.starSign S • α (B ∘ S.orderEmbOfFin hS) := by
  subst hn
  set σ := finSumFinEquiv.symm.trans (finSumEquivOfFinset hS hSc)
  set b := B.reindex σ.symm
  have hb : ⇑b = B ∘ σ := by simp [b]
  have hl : b ∘ Fin.castAdd l = B ∘ S.orderEmbOfFin hS := by
    funext i; simp [hb, σ]
  have hr : b ∘ Fin.natAdd k = B ∘ Sᶜ.orderEmbOfFin hSc := by
    funext j; simp [hb, σ]
  have hvol : o.volumeForm b = FormCoeff.starSign S := by
    rw [hb, o.volumeForm.map_perm, show o.volumeForm B = 1 from hB,
      ← FormCoeff.sign_listing hS hSc, Units.smul_def, zsmul_one]
  rw [← hr, o.hodgeStar_apply_natAdd rfl b α, hl, ← hvol]
  rfl

end Orientation

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- A linear map to the tangent space at `x` takes the standard basis to an orthonormal basis
with the orientation of the manifold. -/
def IsPosOrthoFrame (x : M) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x) : Prop :=
  ∃ B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
    (∀ i, L (FormCoeff.stdBasis n i) = B i) ∧
    (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
    (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

/-- The Hodge star of forms of all degrees at a point. -/
def pointStar (x : M) (w : (q : ℕ) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    (q : ℕ) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ :=
  fun q =>
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    haveI : Fact (finrank ℝ (TangentSpace (𝓡 n) x) = finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨rfl⟩
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    (o.toFun x).hodgeStar q (w (n - q))

variable {g o}

/-- **The Hodge star in a positive frame.** -/
theorem IsPosOrthoFrame.formCoeff_pointStar {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (w : (q : ℕ) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    FormCoeff.formCoeff (fun q => (pointStar g o x w q).compContinuousLinearMap L) =
      FormCoeff.star (FormCoeff.formCoeff fun q => (w q).compContinuousLinearMap L) := by
  obtain ⟨B, hLB, hon, ho⟩ := hL
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : Fact (finrank ℝ (TangentSpace (𝓡 n) x) = finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨rfl⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hB : Orthonormal ℝ B := orthonormal_iff_ite.mpr hon
  refine PiLp.ext fun T => ?_
  rw [FormCoeff.star_apply]
  have key : ∀ (k l : ℕ) (hn : k + l = n) (S : Finset (Fin n)) (hS : S.card = k) (hSc : Sᶜ.card = l),
      (o.toFun x).hodgeStar l (w k) (L ∘ FormCoeff.stdBasis n ∘ Sᶜ.orderEmbOfFin hSc) =
        FormCoeff.starSign S * w k (L ∘ FormCoeff.stdBasis n ∘ S.orderEmbOfFin hS) := by
    intro k l hn S hS hSc
    subst hn
    have hvol : (o.toFun x).volumeForm (B.toOrthonormalBasis hB ∘ Fin.cast hE) = 1 := by
      have hb : ((B.toOrthonormalBasis hB).reindex (finCongr hE.symm)).toBasis.orientation =
          o.toFun x := by
        rw [OrthonormalBasis.reindex_toBasis, Basis.toBasis_toOrthonormalBasis]
        exact ho
      have h := Orientation.volumeForm_robust (o.toFun x)
        ((B.toOrthonormalBasis hB).reindex (finCongr hE.symm)) hb
      rw [h, OrthonormalBasis.reindex_toBasis, Basis.toBasis_toOrthonormalBasis]
      refine Eq.trans ?_ (Basis.det_self (B.reindex (finCongr hE.symm)))
      congr 1
      funext i
      simp
    have hf : ⇑L ∘ ⇑(FormCoeff.stdBasis (k + l)) = ⇑(B.toOrthonormalBasis hB) := by
      funext i
      rw [Function.comp_apply, Basis.coe_toOrthonormalBasis]
      exact hLB i
    rw [← Function.comp_assoc, ← Function.comp_assoc, hf,
      Orientation.hodgeStar_apply_orderEmbOfFin _ hE.symm _ hvol hS hSc, smul_eq_mul]
  have hT : T.card ≤ n := (Finset.card_le_univ T).trans (Fintype.card_fin n).le
  have hTc : Tᶜ.card = n - T.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [FormCoeff.formCoeff_apply (k := T.card) rfl, FormCoeff.formCoeff_apply hTc,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h := key (n - T.card) T.card (Nat.sub_add_cancel hT) Tᶜ hTc (by rw [compl_compl])
  have he : ⇑(Tᶜᶜ.orderEmbOfFin (by rw [compl_compl] : Tᶜᶜ.card = T.card)) = T.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique _
      (fun i => by simpa only [compl_compl] using Finset.orderEmbOfFin_mem _ _ i)
      (OrderEmbedding.strictMono _)
  rw [he] at h
  exact h

end Manifold

end
