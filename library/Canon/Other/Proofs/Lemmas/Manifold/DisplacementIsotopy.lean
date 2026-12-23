import Canon.Other.Proofs.Lemmas.Manifold.Slab.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.BoundedDisplacement

/-!
# Isotopies by compactly supported displacements

A compactly supported displacement of a finite-dimensional space whose shrunk multiples all give
injective maps is the end of an isotopy supported in the support of the displacement, and so of
every space that contains the vector space as an open piece.

## Main results

* `Canon.exists_isotopic_of_displacement`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- Where a vector space is an open piece, a compactly supported displacement with injective
intermediate maps is the end of an isotopy of the whole space. -/
theorem exists_isotopic_of_displacement {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] {j : E → X} (hj : IsOpenEmbedding j)
    {v : E → E} (hv : Continuous v) (hsupp : HasCompactSupport v)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun x => x + τ • v x) :
    ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ (∀ x, h (j x) = j (x + v x)) ∧
      ∀ y ∉ j '' tsupport v, h y = y := by
  obtain ⟨C, hC⟩ := hv.bounded_above_of_compact_support hsupp
  let s : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hs : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  let G : ℝ × E → ℝ × E := fun p => (p.1, p.2 + s p.1 • v p.2)
  have hGc : Continuous G := continuous_fst.prodMk (continuous_snd.add
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).smul
      (hv.comp continuous_snd)))
  obtain ⟨e, he⟩ := exists_homeomorph_of_bounded_displacement hGc
    (fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [G] at h₁ h₂
      rw [h₁] at h₂
      exact Prod.ext h₁ (hinj _ (hs q.1) h₂))
    (C := C) (fun p => by
      simp only [G, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs p.1).1]
      refine max_le ((norm_nonneg _).trans (hC p.2)) ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs p.1).2).trans (hC p.2))
  have hsI : ∀ t : I, s t = t := fun t => by simp [s]
  have hfst : ∀ q, (e.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← e.apply_symm_apply q, he]
  let F : I × E ≃ₜ I × E :=
    { toFun := fun p => (p.1, (e ((p.1 : ℝ), p.2)).2)
      invFun := fun p => (p.1, (e.symm ((p.1 : ℝ), p.2)).2)
      left_inv := fun p => by
        have h : ((p.1 : ℝ), (e ((p.1 : ℝ), p.2)).2) = e ((p.1 : ℝ), p.2) := by simp [he, G]
        show (p.1, (e.symm ((p.1 : ℝ), (e ((p.1 : ℝ), p.2)).2)).2) = p
        rw [h, e.symm_apply_apply]
      right_inv := fun p => by
        show (p.1, (e ((p.1 : ℝ), (e.symm ((p.1 : ℝ), p.2)).2)).2) = p
        rw [show ((p.1 : ℝ), (e.symm ((p.1 : ℝ), p.2)).2) = e.symm ((p.1 : ℝ), p.2) from
          Prod.ext (hfst ((p.1 : ℝ), p.2)).symm rfl, e.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF : ∀ (t : I) x, F (t, x) = (t, x + (t : ℝ) • v x) := fun t x => by
    show (t, (e ((t : ℝ), x)).2) = _
    simp [he, G, hsI]
  obtain ⟨h, hiso, hjh, hfix⟩ := exists_isotopic_of_supported hj F (fun _ => rfl)
    (fun x => by simp [hF]) hsupp (fun t x hx => by simp [hF, image_eq_zero_of_notMem_tsupport hx])
  exact ⟨h, hiso, fun x => by simp [hjh, hF], hfix⟩

end Canon

end
