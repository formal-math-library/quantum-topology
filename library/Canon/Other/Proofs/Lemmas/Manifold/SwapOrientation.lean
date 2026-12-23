import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A line before a plane or after it

Moving a line from before a plane to after it is a cyclic change of frames of three vectors, so it
keeps product orientations.
-/

noncomputable section

open Module Set Function

namespace Canon

variable {E L : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]

/-- Exchanging a line and a plane keeps the product orientations. -/
theorem preservesOrientation_prodComm_line_plane (hL : finrank ℝ L = 1) (hE : finrank ℝ E = 2)
    (a : Orientation ℝ L (Fin (finrank ℝ L))) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation (LinearEquiv.prodComm ℝ L E).toLinearMap (prodOrientation a o)
      (prodOrientation o a) := by
  induction a using Module.Ray.ind with | h f hf =>
  induction o using Module.Ray.ind with | h g hg =>
  rw [prodOrientation_rayOfNeZero, prodOrientation_rayOfNeZero]
  have h : finrank ℝ (E × L) = finrank ℝ (L × E) := by
    rw [finrank_prod, finrank_prod, add_comm]
  let b := ((finBasis ℝ L).prod (finBasis ℝ E)).reindex (prodFrameEquiv L E)
  rw [preservesOrientation_rayOfNeZero_iff _ _ h b]
  let σ : Equiv.Perm (Fin (finrank ℝ (E × L))) := (finCongr h).trans
    ((prodFrameEquiv L E).symm.trans ((Equiv.sumComm _ _).trans (prodFrameEquiv E L)))
  have hval : ∀ i, (σ i : ℕ) = ((i : ℕ) + 2) % 3 := fun i => by
    obtain ⟨s, hs⟩ := (prodFrameEquiv L E).surjective (finCongr h i)
    have hs' : (prodFrameEquiv L E s : ℕ) = (i : ℕ) := congrArg Fin.val hs
    simp only [σ, Equiv.trans_apply, ← hs, Equiv.symm_apply_apply]
    rcases s with s | s <;> have := s.isLt <;>
      simp [prodFrameEquiv, finSumFinEquiv] at hs' ⊢ <;> omega
  have hcube : σ * σ * σ = 1 := Equiv.ext fun i => Fin.ext <| by
    have := i.isLt.trans_le (le_of_eq (finrank_prod (R := ℝ) (M := E) (M' := L)))
    simp only [Equiv.Perm.mul_apply, hval, Equiv.Perm.one_apply]
    omega
  have hsign : Equiv.Perm.sign σ = 1 := by
    have h1 := congrArg Equiv.Perm.sign hcube
    simpa [Int.units_mul_self] using h1
  have hb : (b : _ → L × E) = prodFrame (finBasis ℝ L) (finBasis ℝ E) := by
    funext i
    rcases hs : (prodFrameEquiv L E).symm i with s | s <;> simp [b, prodFrame, hs]
  have himg : frameMap (LinearEquiv.prodComm ℝ L E).toLinearMap h b =
      prodFrame (finBasis ℝ E) (finBasis ℝ L) ∘ σ := by
    funext i
    rw [hb]
    rcases hs : (prodFrameEquiv L E).symm (Fin.cast h i) with s | s <;>
      simp [frameMap, prodFrame, σ, hs]
  rw [himg, AlternatingMap.map_perm, hsign, one_smul, hb, prodForm_apply, prodForm_apply,
    mul_comm (g (finBasis ℝ E))]
  exact mul_self_pos.2 (mul_ne_zero ((f.map_basis_ne_zero_iff _).2 hf)
    ((g.map_basis_ne_zero_iff _).2 hg))

end Canon

end
