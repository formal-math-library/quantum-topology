import Canon.Lemmas.MainEquivalence.Levi.LeadingRows
import Canon.Lemmas.MainEquivalence.Levi.Sections
import Canon.Lemmas.MainEquivalence.Parabolic.DetectedPoles
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.InducedTwice
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Poles of the Levi part of a modification

Let `M ⊆ P ⊆ G` be the fixed points and the attractor of a one-parameter group of a torus that acts
on `G`, and `Q` a torsor under `M` on a curve times an affine base. A modification of the torsor
under `P` that `Q` induces gives a modification of `Q`. The poles of the latter, in a representation
of `G`, are at most those of the former.

## Main results

* `MainEquivalence.HasPolesLE.leviPart`: the poles of the modification of `Q`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
  PositiveGradedBialgebra SatakeTheory.Parabolic HopfAlgebra.BorelTorus

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {H Y : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Y]
  {T : CharacterAction k H Y} {l : Y →+ ℤ} {n : ℕ} {c : Fin n → Fin n → H} {y : Fin n → Y}
  {a : I → ℤ}

section Contraction

variable {L : Type u} [CommRing L] [HopfAlgebra k L] {r : L →ₐc[k] H} {i : H →ₐc[k] L}
  [IsMonHom (algHomEquivSpec (r : L →ₐ[k] H))]
  [IsAffineHom ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))).hom]

/-- The poles of the modification under the fixed points that a modification under a contracted
group induces. -/
theorem HasPolesLE.inducedOff_of_isContraction {P : SchemeTorsor ((Spec (.of H)).asOver
      (Spec (.of k))) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {f : R →ₐ[k] A}
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
    (hr : IsContraction T l r i) (hc : FDComod.IsComatrix (k := k) c)
    (hy : ∀ i j, c i j ∈ T.grading (y i - y j)) (h : HasPolesLE a c off) :
    HasPolesLE a (fun p q ↦ i (c p q)) (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) := by
  have : IsAffine ((Spec (.of A)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of A)))
  obtain ⟨e, φ, hφ, hle⟩ := h
  obtain ⟨v⟩ := exists_affineRestriction (inducedAlong (algHomEquivSpec (r : L →ₐ[k] H)) N)
    (discι (paramTuple x f))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel (inducedOff (algHomEquivSpec (r : L →ₐ[k] H)) off) v
  obtain ⟨p, hp⟩ := exists_homAlong_point (alongInduced r N) v e
  obtain ⟨σ, hσ⟩ := hr.exists_homAlong_comp_eq_id (discAlong r x P f)
  have hI := isBandIdeal_discKer (paramTuple x f)
  refine ⟨v, ψ, hψ, fun m n hmn ↦ Submodule.smul_le.2 fun s hs w hw ↦ ?_⟩
  obtain ⟨J, N, hJ⟩ := exists_prod_pointDiscIdeal_mul_eq (paramTuple x f) n
  obtain ⟨_, t, q, ht, hq, h₁⟩ := hI.exists_inverse_family N
  rw [← hJ] at ht hq
  refine mem_smul_of_forall_smul_mem ht hq h₁ fun b hb ↦ ?_
  rw [← algebraMap_smul (puncturedRing (paramTuple x f)) s, smul_smul]
  refine hr.smul_mem_rowsImage hc hy hI.injective (puncturedAlong_comp r x P f)
    (comp_eq_of_isAffineModel r hφ hψ hp).symm hσ (fun w hw ↦ ?_) hw
  rw [mul_smul, algebraMap_smul]
  exact smul_mem_of_mem_smul hb (hle m n hmn (Submodule.smul_mem_smul hs hw))

/-- The poles of the modification under the fixed points, for a modification of an induced torsor
under a contracted group. -/
theorem HasPolesLE.leviPart_of_isContraction [IsMonHom (algHomEquivSpec (i : H →ₐ[k] L))]
    [IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {m : Modification A x (inducedAlong (algHomEquivSpec (i : H →ₐ[k] L)) Q)}
    (hr : IsContraction T l r i) (hc : FDComod.IsComatrix (k := k) c)
    (hy : ∀ i j, c i j ∈ T.grading (y i - y j))
    (hir : algHomEquivSpec (i : H →ₐ[k] L) ≫ algHomEquivSpec (r : L →ₐ[k] H) = 𝟙 _)
    (h : HasPolesLE a c m.off) :
    HasPolesLE a (fun p q ↦ i (c p q)) (leviPart hir m).off := by
  have h₁ := (h.inducedOff_of_isContraction hr hc hy).of_isPush
    (m := inducedModification (algHomEquivSpec (r : L →ₐ[k] H)) m) (isComatrix_comp i hc)
    (isPush_leviPart hir m).symm
  have h₂ := HasPolesLE.of_inducedOff (isComatrix_comp i hc) h₁
  have h₃ := HasPolesLE.of_inducedOff (isComatrix_comp r (isComatrix_comp i hc)) h₂
  simp only [hr.apply_apply] at h₃
  exact h₃

end Contraction

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- **The poles of the Levi part** of a modification are at most its poles. -/
theorem HasPolesLE.leviPart (hc : FDComod.IsComatrix (k := k) c)
    (hy : ∀ i j, c i j ∈ T.grading (y i - y j))
    {Q : SchemeTorsor (leviGroup T l) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {m : Modification A x (inducedAlong (leviToParabolic T l) Q)}
    (h : HasPolesLE a c (inducedModification (parabolicInclusion T l) m).off) :
    HasPolesLE a (fun i j ↦ Ideal.Quotient.mk (fixedIdeal T l) (c i j))
      (leviPart (leviToParabolic_parabolicToLevi T l) m).off :=
  (HasPolesLE.of_inducedOff (r := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) hc
    h).leviPart_of_isContraction (isContraction_attractor T l)
      (isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) hc)
      (fun i j ↦ mk_mem_grading _ (hy i j)) (leviToParabolic_parabolicToLevi T l)

end MainEquivalence
