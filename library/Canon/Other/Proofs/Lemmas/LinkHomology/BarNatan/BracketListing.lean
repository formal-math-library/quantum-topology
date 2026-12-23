import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Listings of the columns of the tangle bracket

Listing the states of the columns in any way gives an isomorphic complex.
-/

namespace CategoryTheory.Mat_

variable {C : Type*} [Category C] [Preadditive C]

/-- Listing the summands of a formal direct sum along an equivalence gives an isomorphic one. -/
theorem exists_reindex (M : Mat_ C) {ι : Type} [Fintype ι] (e : ι ≃ M.ι) :
    ∃ f : (⟨ι, fun i => M.X (e i)⟩ : Mat_ C) ≅ M,
      (∀ i, f.hom i (e i) = 𝟙 (M.X (e i))) ∧ ∀ i j, j ≠ e i → f.hom i j = 0 := by
  classical
  let F : (⟨ι, fun i => M.X (e i)⟩ : Mat_ C) ⟶ M := fun i j =>
    if h : e i = j then eqToHom (congrArg M.X h) else 0
  let G : M ⟶ (⟨ι, fun i => M.X (e i)⟩ : Mat_ C) := fun j i =>
    if h : e i = j then eqToHom (congrArg M.X h.symm) else 0
  refine ⟨⟨F, G, ?_, ?_⟩, fun i => by simp [F], fun i j h => dif_neg (Ne.symm h)⟩
  · refine hom_ext _ _ fun i i' => ?_
    rw [comp_apply, Finset.sum_eq_single (e i)
      (fun j _ hj => by simp only [F, dif_neg (Ne.symm hj), Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : i = i'
    · subst h; simp [F, G]
    · simp [F, G, Ne.symm h, id_apply_of_ne _ _ _ h]
  · refine hom_ext _ _ fun j j' => ?_
    rw [comp_apply, Finset.sum_eq_single (e.symm j)
      (fun i _ hi => by
        simp only [G, dif_neg (show ¬ e i = j from fun h => hi (by rw [← h, e.symm_apply_apply])),
          Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : j = j'
    · subst h; simp [F, G]
    · simp [F, G, h, id_apply_of_ne _ _ _ h]

end CategoryTheory.Mat_

namespace Canon.VirtualTangleDiagram

open CategoryTheory UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- The differential of the bracket is the matrix of the signed edges. -/
theorem bracketAlong_d {ι : ℤ → Type} [∀ r, Fintype (ι r)] (hD : D.IsPlanar)
    (e : ∀ r, ι r ≃ D.Layer r) (r : ℤ) (x : ι r) (z : ι (r + 1)) :
    (D.bracketAlong k hD e).d r (r + 1) x z = edgeEntry k hD (e r x).1 (e (r + 1) z).1 := by
  have h : (D.bracketAlong k hD e).d r (r + 1) =
      fun i j => edgeEntry k hD (e r i).1 (e (r + 1) j).1 := by
    unfold bracketAlong
    exact (dif_pos rfl).trans (Category.comp_id _)
  rw [h]

/-- The bracket with any listing of its columns is isomorphic to the bracket, by the matrices of
the listing. -/
theorem exists_bracketAlong_iso {ι : ℤ → Type} [∀ r, Fintype (ι r)] (hD : D.IsPlanar)
    (e : ∀ r, ι r ≃ D.Layer r) :
    ∃ g : D.bracketAlong k hD e ≅ D.bracket k hD,
      (∀ r i, g.hom.f r i (e r i) = 𝟙 (((D.bracket k hD).X r).X (e r i))) ∧
        ∀ r i j, j ≠ e r i → g.hom.f r i j = 0 := by
  classical
  have hex := fun r => Mat_.exists_reindex ((D.bracket k hD).X r) (e r)
  choose f hf hf' using hex
  refine ⟨HomologicalComplex.Hom.isoOfComponents f ?_, hf, hf'⟩
  rintro i _ (rfl : i + 1 = _)
  refine Mat_.hom_ext _ _ fun x y => ?_
  refine (Mat_.comp_apply _ _ x y).trans (Eq.trans ?_ (Mat_.comp_apply _ _ x y).symm)
  refine (Finset.sum_eq_single (e i x)
    (fun z _ hz => (congrArg (· ≫ _) (hf' i x z hz)).trans Limits.zero_comp)
      (fun h => absurd (Finset.mem_univ _) h)).trans (Eq.trans ?_
    (Finset.sum_eq_single ((e (i + 1)).symm y) (fun z _ hz =>
      (congrArg (_ ≫ ·) (hf' (i + 1) z y
        (fun h => hz (by rw [h]; exact ((e (i + 1)).symm_apply_apply z).symm)))).trans
      Limits.comp_zero)
      (fun h => absurd (Finset.mem_univ _) h)).symm)
  generalize hz : (e (i + 1)).symm y = z
  obtain rfl : e (i + 1) z = y := by subst hz; exact Equiv.apply_symm_apply _ _
  refine ((congrArg (· ≫ _) (hf i x)).trans (Category.id_comp _)).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (hf (i + 1) z)).trans (Category.comp_id _)).symm
  exact (bracketAlong_d hD (fun _ => Equiv.refl _) i (e i x) (e (i + 1) z)).trans
    (bracketAlong_d hD e i x z).symm

/-- The bracket with any listing of its columns is isomorphic to the bracket. -/
theorem nonempty_bracketAlong_iso {ι : ℤ → Type} [∀ r, Fintype (ι r)] (hD : D.IsPlanar)
    (e : ∀ r, ι r ≃ D.Layer r) : Nonempty (D.bracketAlong k hD e ≅ D.bracket k hD) :=
  let ⟨g, _⟩ := exists_bracketAlong_iso (k := k) hD e
  ⟨g⟩

end Canon.VirtualTangleDiagram
