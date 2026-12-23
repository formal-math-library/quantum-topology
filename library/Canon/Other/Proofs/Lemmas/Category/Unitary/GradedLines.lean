import Canon.Other.Proofs.Lemmas.Category.GradedVect.Mat
import Canon.Other.Proofs.Lemmas.Category.GradedVect.SmallModel
import Canon.Other.Proofs.Lemmas.Category.Unitary.MatUnitary

/-!
# Graded spaces inside unitary additive completions

If every object is an orthogonal sum of members of a family, every formal direct sum is unitarily
isomorphic to one of the members, sorted by their degrees.
-/

open CategoryTheory

noncomputable section

namespace Canon.MonoidalUnitaryStructure

universe w v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  (U : MonoidalUnitaryStructure A) {L : Type} [Fintype L] {s : L → A}

attribute [local instance] Mat_.linear

/-- Orthogonal decompositions into members of a family make every formal direct sum unitarily
isomorphic to the image of a dimension vector. -/
theorem exists_unitary_gradedLines_iso
    (hdec : ∀ Z : A, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (idx : ι → L)
      (u : ∀ a, s (idx a) ⟶ Z), ∑ a, U.dagger (u a) ≫ u a = 𝟙 Z ∧ ∀ a b, u a ≫ U.dagger (u b) =
        if h : a = b then eqToHom (congrArg (s ∘ idx) h) else 0)
    (M : Mat_ A) :
    ∃ (n : GradedVect.SmallModel.{w} ℂ L) (e : (gradedLines s (k := ℂ)).obj n.space ≅ M),
      U.conjTranspose e.hom = e.inv := by
  classical
  choose ι fι dι idx u htot horth using fun i : M.ι => hdec (M.X i)
  let d : (Σ i, ι i) → L := fun a => idx a.1 a.2
  let n : GradedVect.SmallModel.{w} ℂ L := ⟨fun x => Fintype.card {a // d a = x}⟩
  let ev : (Σ x, Fin (n.mult x)) ≃ Σ i, ι i :=
    (Equiv.sigmaCongrRight fun x => (Fintype.equivFin {a // d a = x}).symm).trans
      (Equiv.sigmaFiberEquiv d)
  have hev : ∀ b, b.1 = d (ev b) := fun b => (((Fintype.equivFin _).symm b.2).2).symm
  let N : Mat_ A := { ι := Σ i, ι i, X := fun a => s (d a) }
  let g : N ⟶ M := fun a i =>
    if h : a.1 = i then u a.1 a.2 ≫ eqToHom (congrArg M.X h) else 0
  have hg : ∀ a, g a a.1 = u a.1 a.2 := fun a => (dif_pos rfl).trans (Category.comp_id _)
  have hg0 : ∀ {a i}, a.1 ≠ i → g a i = 0 := fun h => dif_neg h
  have hd0 : ∀ X Y : A, U.dagger (0 : X ⟶ Y) = 0 := fun X Y =>
    map_zero (AddMonoidHom.mk' U.dagger U.dagger_add)
  have h₁ : g ≫ U.conjTranspose g = 𝟙 N := Mat_.hom_ext _ _ fun a b => by
    rw [Mat_.comp_apply,
      Finset.sum_eq_single a.1 (fun z _ hz => by rw [hg0 (Ne.symm hz), Limits.zero_comp])
        (fun h => absurd (Finset.mem_univ _) h), hg]
    show u a.1 a.2 ≫ U.dagger (g b a.1) = _
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    by_cases h : j = i
    · subst h
      rw [hg ⟨j, b⟩, horth]
      by_cases hab : a = b
      · subst hab
        rw [Mat_.id_apply_self, dif_pos rfl, eqToHom_refl]
        rfl
      · rw [Mat_.id_apply_of_ne _ _ _ (fun h => hab (eq_of_heq (Sigma.mk.inj h).2)), dif_neg hab]
    · rw [hg0 (show (⟨j, b⟩ : Σ i, ι i).1 ≠ i from h), hd0, Limits.comp_zero,
        Mat_.id_apply_of_ne _ _ _ (fun h' => h (Sigma.mk.inj h').1.symm)]
  have h₂ : U.conjTranspose g ≫ g = 𝟙 M := Mat_.hom_ext _ _ fun i j => by
    rw [Mat_.comp_apply]
    show ∑ a : Σ i, ι i, U.dagger (g a i) ≫ g a j = _
    rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun z _ hz => Finset.sum_eq_zero fun a _ => by
        rw [hg0 (show (⟨z, a⟩ : Σ i, ι i).1 ≠ i from hz), hd0, Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self, ← htot i]
      exact Finset.sum_congr rfl fun a _ => by rw [hg ⟨i, a⟩]
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      exact Finset.sum_eq_zero fun a _ => by
        rw [hg0 (show (⟨i, a⟩ : Σ i, ι i).1 ≠ j from h), Limits.comp_zero]
  let φ : ∀ b : (Σ x, Fin (n.mult x)), s b.1 ≅ s (d (ev b)) :=
    fun b => eqToIso (congrArg s (hev b))
  let r : (gradedLines s (k := ℂ)).obj n.space ≅ N :=
    Mat_.reindexIso (M := (gradedLines s (k := ℂ)).obj n.space) (N := N) ev φ
  refine ⟨n, r ≪≫ ⟨g, U.conjTranspose g, h₁, h₂⟩, ?_⟩
  show U.conjTranspose (r.hom ≫ g) = U.conjTranspose g ≫ r.inv
  rw [U.conjTranspose_comp]
  exact congrArg (_ ≫ ·) (U.conjTranspose_reindexIso
    (M := (gradedLines s (k := ℂ)).obj n.space) (N := N) ev φ fun b => U.dagger_eqToHom
        (congrArg s (hev b)))

end Canon.MonoidalUnitaryStructure

end
