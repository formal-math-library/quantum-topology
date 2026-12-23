import Canon.Lemmas.MainEquivalence.Groups.Isogeny

/-!
# Connected reductive groups without roots

## Main results

* `MainEquivalence.injective_torus_of_simpleRoots_eq_empty`: such a group is its torus.
-/

noncomputable section

open RootPairing Set HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group without simple roots is its torus. -/
theorem injective_torus_of_simpleRoots_eq_empty (hH : IsReductive k H) (P : Pinning k H X)
    (hP : P.simpleRoots = ∅) : Function.Injective P.torus := by
  obtain ⟨ι, _, R, b, _, hR, T, -⟩ := exists_triangularFrame hH P
  have hb : IsEmpty b.support := ⟨fun i ↦ (hP ▸ hR.image_support ▸ mem_image_of_mem R.root i.2 :
    R.root i ∈ (∅ : Set X))⟩
  obtain ⟨Φ, ⟨hΦ, -⟩, -⟩ := existsUnique_bialgHom hH T (BialgHom.id k (AddMonoidAlgebra k X))
    isEmptyElim isEmptyElim (fun _ i ↦ isEmptyElim i) (fun _ i ↦ isEmptyElim i)
    fun i ↦ isEmptyElim i
  have h := (existsUnique_bialgHom hH T P.torus isEmptyElim isEmptyElim (fun _ i ↦ isEmptyElim i)
    (fun _ i ↦ isEmptyElim i) fun i ↦ isEmptyElim i).unique (y₁ := Φ.comp P.torus)
    (y₂ := BialgHom.id k H) ⟨?_, isEmptyElim, isEmptyElim⟩ ⟨?_, isEmptyElim, isEmptyElim⟩
  · exact Function.LeftInverse.injective (g := Φ) fun a ↦ DFunLike.congr_fun h a
  · exact BialgHom.ext fun a ↦ DFunLike.congr_fun hΦ (P.torus a)
  · rfl

end MainEquivalence

end
