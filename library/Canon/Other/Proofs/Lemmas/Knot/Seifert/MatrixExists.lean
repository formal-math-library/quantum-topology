import Canon.Other.Proofs.Lemmas.Knot.GenusRank.EvenRank
import Canon.Other.Proofs.Lemmas.Knot.Linking.GridDualityMod
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Complement
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SmoothLoop
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmoothLoopSpace

/-!
# Every Seifert surface has a Seifert matrix

The first homology of a Seifert surface is finitely generated, and linking with the loops of the
complement gives, modulo every prime, every homomorphism of it to the integers modulo that prime.
Hence it is free, and a basis of smooth loops gives a Seifert matrix.

## Main results

* `Canon.SeifertSurface.module_free_firstHomology`
* `Canon.SeifertSurface.exists_isSeifertMatrix`
-/

noncomputable section

namespace Canon

open GaussIntegral

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The first homology of a Seifert surface is free. -/
theorem module_free_firstHomology (y : F.carrier) :
    Module.Free ℤ (AbelianizedFundamentalGroup F.carrier y) := by
  have := F.firstHomology_fg y
  let ι : C(F.carrier, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  let Loops := {δ : ℝ → EuclideanSpace ℝ (Fin 3) //
    ContDiff ℝ 1 δ ∧ Function.Periodic δ 1 ∧ ∀ t, δ t ∈ F.carrierᶜ}
  let b : (Loops →₀ ℤ) →+ AbelianizedFundamentalGroup F.carrier y →+ ℤ :=
    Finsupp.liftAddHom fun δ => zmultiplesHom _ (linkingWith δ.2.1 δ.2.2.1 ι
      (fun x s e => δ.2.2.2 s (e ▸ x.2)) y)
  obtain ⟨x₀, hx₀⟩ := F.isPathConnected_compl.nonempty
  obtain ⟨r, ⟨e⟩⟩ := GenusRank.exists_addEquiv_of_pairing b fun p _ c => by
    obtain ⟨z, hz⟩ := exists_linkingWith_eq_zmod F.isCompact F.isPathConnected_compl ⟨x₀, hx₀⟩
      (fun x _ hO => F.exists_isSimplyConnected_subset x hO) y c
    obtain ⟨δ, hδ, hδp, hδF, q, hq, hqz⟩ :=
      exists_contDiff_homologyClass F.isCompact.isClosed.isOpen_compl z
    refine ⟨Finsupp.single ⟨δ, hδ, hδp, hδF⟩ 1, fun a => ?_⟩
    obtain ⟨γ, hγ, hγp, hγF, h0, rfl⟩ := F.exists_contDiff_loopClass a
    have h : AreDisjointLoops γ δ :=
      ⟨hγ, hδ, hγp, hδp, fun s t e => hδF t (e ▸ hγF s)⟩
    rw [loopClass]
    simp only [b, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    rw [← hqz] at hz
    refine (hz γ hγ hγp hγF _ fun _ => rfl).symm.trans ?_
    rw [linkingWith_eq_linkingNumber hγ hγp _ _ q hq h]
    refine congrArg Int.cast ((linkingNumber_comm h).symm.trans (Eq.symm ?_))
    exact linkingWith_eq_linkingNumber hδ hδp ι _ _ (fun _ => rfl) h.symm
  exact Module.Free.of_equiv e.symm.toIntLinearEquiv

/-- **Every Seifert surface has a Seifert matrix.** -/
theorem exists_isSeifertMatrix :
    ∃ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ), F.IsSeifertMatrix S :=
  have := F.module_free_firstHomology (Classical.arbitrary F.carrier)
  F.exists_isSeifertMatrix_of_free (Classical.arbitrary F.carrier)

end SeifertSurface

end Canon
