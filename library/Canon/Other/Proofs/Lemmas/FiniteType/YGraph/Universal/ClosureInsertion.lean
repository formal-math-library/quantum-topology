import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet

/-!
# Inserting commutators of pure braids into a closure

Right multiplication by a commutator of pure braids keeps the components of the closure, their
linking numbers and so the indices of inertia of the linking matrix. So the new braid presents a
homology sphere, with the same numbers, exactly when the old one does.

## Main results

* `Canon.BraidGroup.exists_linkingMatrix_closedLink_eq_submatrix`
* `Canon.BraidGroup.IsClosureClass.exists_mul_commutator`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open BraidGroup

/-- The indices of inertia do not depend on the numbering of rows and columns. -/
theorem IntegralForm.sigPos_sigNeg_realForm_submatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n ℤ) (e : m ≃ n) :
    sigPos (realForm (A.submatrix e e)) = sigPos (realForm A) ∧
      sigNeg (realForm (A.submatrix e e)) = sigNeg (realForm A) := by
  have h : (realForm (A.submatrix e e)).Equivalent (realForm A) :=
    ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e.symm, fun x => by
      show realForm A (x ∘ e.symm) = realForm (A.submatrix e e) x
      simp only [realForm_eq_dotProduct, dotProduct, Matrix.mulVec, Matrix.map_apply,
        Matrix.submatrix_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp]
      simp⟩⟩
  exact ⟨h.sigPos_eq, h.sigNeg_eq⟩

/-- Framed closed links with one framing number at each position, for two braids which differ by a
commutator of pure braids, have one linking matrix up to the numbering of the components. -/
theorem BraidGroup.exists_linkingMatrix_closedLink_eq_submatrix {n : ℕ} {u v : BraidWord n}
    {q : BraidGroup n} (hq : q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆)
    (hv : ofWord v = ofWord u * q) {φ : Fin n → ℤ}
    {a : Fin u.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i, IsFraming (u.closedLink.curve i) (a i))
    {b : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i, IsFraming (v.closedLink.curve i) (b i))
    (hφa : ∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, a, ha⟩ (u.componentAt p) = φ p)
    (hφb : ∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, b, hb⟩ (v.componentAt p) = φ p) :
    ∃ e : Fin v.closedLink.numComponents ≃ Fin u.closedLink.numComponents,
      (∀ p, e (v.componentAt p) = u.componentAt p) ∧
        (⟨v.closedLink, b, hb⟩ : SpatialFramedLink).linkingMatrix =
          (⟨u.closedLink, a, ha⟩ : SpatialFramedLink).linkingMatrix.submatrix e e := by
  have hπ : toPerm (ofWord v) = toPerm (ofWord u) := by
    rw [hv, map_mul, toPerm_eq_one_of_mem_commutator hq, mul_one]
  have hiff : ∀ p p', v.componentAt p = v.componentAt p' ↔ u.componentAt p = u.componentAt p' :=
    fun p p' => by rw [v.componentAt_eq_iff, u.componentAt_eq_iff, hπ]
  obtain ⟨s, hs⟩ := v.componentAt_surjective.hasRightInverse
  have he : Function.Bijective fun j => u.componentAt (s j) :=
    ⟨fun j j' h => by rw [← hs j, ← hs j', (hiff _ _).2 h], fun i => by
      obtain ⟨p, rfl⟩ := u.componentAt_surjective i
      exact ⟨v.componentAt p, (hiff _ _).1 (hs _)⟩⟩
  refine ⟨Equiv.ofBijective _ he, fun p => (hiff _ _).1 (hs _), ?_⟩
  ext j k
  obtain ⟨p, rfl⟩ := v.componentAt_surjective j
  obtain ⟨p', rfl⟩ := v.componentAt_surjective k
  simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply, (hiff _ _).1 (hs _)]
  by_cases h : v.componentAt p = v.componentAt p'
  · rw [← h, ← (hiff _ _).1 h]
    simp only [SpatialFramedLink.linkingMatrix, dif_pos, hφa, hφb]
  · obtain ⟨hgu, hlu⟩ := u.exists_isLabelledClosure_closedLink
    obtain ⟨hgv, hlv⟩ := v.exists_isLabelledClosure_closedLink
    have hu' : u.componentAt p ≠ u.componentAt p' := fun h' => h ((hiff _ _).2 h')
    have hcv : crossingCount (ofWord v) v.componentAt s(v.componentAt p, v.componentAt p') =
        2 * (⟨v.closedLink, b, hb⟩ : SpatialFramedLink).linkingMatrix (v.componentAt p)
          (v.componentAt p') :=
      (hlv.crossingCount_eq h).trans (congrArg (2 * ·) ((dif_neg h).trans (dif_neg h).symm))
    have hcu : crossingCount (ofWord u) u.componentAt s(u.componentAt p, u.componentAt p') =
        2 * (⟨u.closedLink, a, ha⟩ : SpatialFramedLink).linkingMatrix (u.componentAt p)
          (u.componentAt p') :=
      (hlu.crossingCount_eq hu').trans (congrArg (2 * ·) ((dif_neg hu').trans (dif_neg hu').symm))
    rw [hv, crossingCount_mul, crossingCount_eq_zero_of_mem_commutator hq, add_zero] at hcv
    have hlab : (fun j => u.componentAt (s j)) ∘ v.componentAt = u.componentAt :=
      funext fun x => (hiff _ _).1 (hs _)
    have hcomp := crossingCount_comp (ofWord u) v.componentAt he.injective
      s(v.componentAt p, v.componentAt p')
    rw [hlab, Sym2.map_mk, (hiff _ _).1 (hs _), (hiff _ _).1 (hs _), hcv, hcu] at hcomp
    omega

/-- With a presentation of a class, the product with a commutator of pure braids has one too, on
any word, with the same indices of inertia. -/
theorem BraidGroup.IsClosureClass.exists_mul_commutator {n : ℕ} {β q : BraidGroup n}
    {φ : Fin n → ℤ} {c : HomologySphereClass} (h : IsClosureClass β φ c)
    (hq : q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) {u v : BraidWord n} (hu : ofWord u = β)
    (hv : ofWord v = β * q)
    {a : Fin u.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i, IsFraming (u.closedLink.curve i) (a i))
    (hφa : ∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, a, ha⟩ (u.componentAt p) = φ p) :
    ∃ (b : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hb : ∀ i, IsFraming (v.closedLink.curve i) (b i)) (M : OrientedHomologySphere),
      (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, b, hb⟩ (v.componentAt p) = φ p) ∧
        SpatialFramedLink.IsSurgeryPresentation ⟨v.closedLink, b, hb⟩ M.orientation ∧
        IsClosureClass (β * q) φ M.toClass ∧
        SpatialFramedLink.sigmaPos ⟨v.closedLink, b, hb⟩ =
          SpatialFramedLink.sigmaPos ⟨u.closedLink, a, ha⟩ ∧
        SpatialFramedLink.sigmaNeg ⟨v.closedLink, b, hb⟩ =
          SpatialFramedLink.sigmaNeg ⟨u.closedLink, a, ha⟩ := by
  -- the given word carries a presentation with the same numbers
  obtain ⟨a', ha', M, hφ', hM, -⟩ := h.exists_closedLink hu
  have hdet' : IsUnit (⟨u.closedLink, a', ha'⟩ : SpatialFramedLink).linkingMatrix.det :=
    ClosedOrientedManifold.IsPresentedBy.isUnit_det (M := M.toClosedOrientedManifold)
      ⟨M.toClosedOrientedManifold, hM, AreOrientedHomeomorphic.refl _⟩ M.isIntegralHomologySphere
  have hdet : IsUnit (⟨u.closedLink, a, ha⟩ : SpatialFramedLink).linkingMatrix.det := by
    convert hdet' using 2
    ext i j
    obtain ⟨p, rfl⟩ := u.componentAt_surjective i
    obtain ⟨p', rfl⟩ := u.componentAt_surjective j
    by_cases hij : u.componentAt p = u.componentAt p'
    · rw [← hij]
      simp only [SpatialFramedLink.linkingMatrix, dif_pos, hφ', hφa]
    · simp only [SpatialFramedLink.linkingMatrix, dif_neg hij]
  obtain ⟨s, hs⟩ := v.componentAt_surjective.hasRightInverse
  obtain ⟨b, hb, hn⟩ :=
      SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink fun j => φ (s j)
  have hπ : toPerm (ofWord v) = toPerm (ofWord u) := by
    rw [hu, hv, map_mul, toPerm_eq_one_of_mem_commutator hq, mul_one]
  have hφb : ∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, b, hb⟩ (v.componentAt p) = φ p :=
    fun p => by
      rw [hn, ← hφa, ← hφa]
      refine congrArg _ ((u.componentAt_eq_iff _ _).2 ?_)
      rw [← hπ, ← v.componentAt_eq_iff]
      exact hs _
  obtain ⟨e, -, hmat⟩ := exists_linkingMatrix_closedLink_eq_submatrix hq
    (hv.trans (hu ▸ rfl)) ha hb hφa hφb
  obtain ⟨N, hN⟩ := SpatialFramedLink.exists_isSurgeryPresentation ⟨v.closedLink, b, hb⟩
  obtain ⟨L', hiso, τ, ψ, σ, hτ, g⟩ := hN
  obtain ⟨r, t, hrt⟩ := hiso.exists_linkingMatrix_eq
  have hL' : IsUnit L'.linkingMatrix.det := by
    rw [← Matrix.det_submatrix_equiv_self r,
      show L'.linkingMatrix.submatrix r r = Matrix.diagonal (fun i => (t i : ℤ)) *
          (⟨v.closedLink, b, hb⟩ : SpatialFramedLink).linkingMatrix *
            Matrix.diagonal (fun i => (t i : ℤ)) from ?_, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self, Matrix.det_diagonal]
    · exact ((IsUnit.prod_iff.2 fun i _ => (t i).isUnit).mul hdet).mul
        (IsUnit.prod_iff.2 fun i _ => (t i).isUnit)
    · ext i k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, hrt, Units.val_mul]
      ring
  let M' : OrientedHomologySphere :=
    { N with isIntegralHomologySphere :=
        SpatialFramedLink.isIntegralHomologySphere_of_isUnit_det hτ g hL' }
  obtain ⟨hgv, hlv⟩ := v.exists_isLabelledClosure_closedLink
  have hM' : SpatialFramedLink.IsSurgeryPresentation ⟨v.closedLink, b, hb⟩ M'.orientation :=
    ⟨L', hiso, τ, ψ, σ, hτ, g⟩
  refine ⟨b, hb, M', hφb, hM', ⟨v.closedLink, _, _, b, hb, v.componentAt, M', hv ▸ hlv, hφb,
    hM', rfl⟩, ?_, ?_⟩
  · unfold SpatialFramedLink.sigmaPos
    rw [hmat]
    exact (IntegralForm.sigPos_sigNeg_realForm_submatrix _ e).1
  · unfold SpatialFramedLink.sigmaNeg
    rw [hmat]
    exact (IntegralForm.sigPos_sigNeg_realForm_submatrix _ e).2

end Canon
