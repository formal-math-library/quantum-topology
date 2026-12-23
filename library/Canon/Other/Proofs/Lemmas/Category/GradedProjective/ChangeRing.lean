import Canon.Other.Proofs.Category.GradedProjective.Shift

/-!
# Graded projective modules under a change of rings

A ring homomorphism between graded algebras, possibly over different rings, that keeps degrees
sends summands of shifted free modules to summands of shifted free modules: apply it to the
entries. This is additive, commutes with shifts, and gives a linear map of Grothendieck groups.

## Main definitions

* `Canon.GradedProjective.changeRing`: the functor.
* `Canon.GradedProjective.K0.changeRing`: the map of Grothendieck groups.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

variable {k k' A B : Type*} [CommRing k] [CommRing k'] [Ring A] [Algebra k A] [Ring B]
  [Algebra k' B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k' B}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
  (ψ : A →+* B) (hψ : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 n → ψ a ∈ ℬ n)

/-- The module with the idempotent matrix whose entries are the images under `ψ`. -/
@[simps index deg idem]
def changeRingObj (X : GradedProjective 𝒜) : GradedProjective ℬ where
  index := X.index
  deg := X.deg
  idem := X.idem.map ψ
  idem_mem i j := hψ (X.idem_mem i j)
  idem_mul_idem := by rw [← Matrix.map_mul, X.idem_mul_idem]

/-- The change of rings along `ψ`: apply it to the entries. -/
@[simps obj]
def changeRing : GradedProjective 𝒜 ⥤ GradedProjective ℬ where
  obj := changeRingObj ψ hψ
  map f := homMk ((matrix f).map ψ) (fun i j => hψ (matrix_mem f i j))
    (Matrix.map_mul.symm.trans (congrArg (fun M => M.map ψ) (idem_mul_matrix f)))
    (Matrix.map_mul.symm.trans (congrArg (fun M => M.map ψ) (matrix_mul_idem f)))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext Matrix.map_mul

@[simp] lemma matrix_changeRing_map {X Y : GradedProjective 𝒜} (f : X ⟶ Y) :
    matrix ((changeRing ψ hψ).map f) = (matrix f).map ψ := rfl

instance : (changeRing ψ hψ).Additive where
  map_add {_ _ _ _} := hom_ext (Matrix.ext fun _ _ => map_add ψ _ _)

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] in
lemma changeRingObj_ofIdempotent (a : ℤ) (e : A) (he : e ∈ 𝒜 0) (hee : e * e = e) :
    changeRingObj ψ hψ (ofIdempotent a e he hee) =
      ofIdempotent a (ψ e) (hψ he) (by rw [← map_mul, hee]) := rfl

/-- The change of rings on Grothendieck groups. -/
def K0.changeRing : K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 ℬ :=
  let f : K0 𝒜 →+ K0 ℬ := SplitK0.map (GradedProjective.changeRing ψ hψ)
  { f with
    map_smul' := K0.map_smul_of_shift f fun n X => by
      refine (SplitK0.map_of (GradedProjective.changeRing ψ hψ) ((shift n).obj X)).trans ?_
      refine Eq.trans ?_
        (congrArg _ (SplitK0.map_of (GradedProjective.changeRing ψ hψ) X).symm)
      exact (K0.T_smul_of n (changeRingObj ψ hψ X)).symm }

@[simp] lemma K0.changeRing_of (X : GradedProjective 𝒜) :
    K0.changeRing ψ hψ (K0.of X) = K0.of (changeRingObj ψ hψ X) :=
  SplitK0.map_of (GradedProjective.changeRing ψ hψ) X

end Canon.GradedProjective

end
