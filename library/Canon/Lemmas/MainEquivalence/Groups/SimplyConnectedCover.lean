import Canon.Lemmas.MainEquivalence.Groups.Cover

/-!
# Simply connected covers of semisimple groups

If only `0` vanishes on all coroots of a connected reductive group, there is an isogeny to it from a
group whose coroots generate its coweights.

## Main results

* `MainEquivalence.exists_isIsogeny_simplyConnected`
-/

noncomputable section

universe u

open HopfAlgebra Module Set

namespace MainEquivalence

/-- **The simply connected cover** of a semisimple group. -/
theorem exists_isIsogeny_simplyConnected {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] [ConnectedSpace (PrimeSpectrum H)] (h : IsReductive k H)
    (P : Pinning k H Λ) (hP : ∀ x : Λ, (∀ c ∈ P.positiveCoroots, c x = 0) → x = 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (Y : Type u) (_ : AddCommGroup Y)
      (_ : Module.Free ℤ Y) (_ : Module.Finite ℤ Y) (P₁ : Pinning k A Y) (φ : H →ₐc[k] A)
      (f : Λ →+ Y), IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A) ∧ IsIsogeny P₁ P φ f ∧
        AddSubgroup.closure P₁.positiveCoroots = ⊤ := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  let L := Submodule.span ℤ (range R.coroot)
  have hL (i) : R.coroot i ∈ L := Submodule.subset_span ⟨i, rfl⟩
  have := isReduced_sublatticeDatum L hL
  obtain ⟨A, _, _, hA, _, P₁, hP₁⟩ := (sublatticeBase L hL b).exists_pinning k
  have : Algebra.Smooth k A := hA.1
  let f : Λ →+ Dual ℤ L := (restrictWeight R L).toAddMonoidHom
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun x hx =>
    hP x fun c ⟨α, hα, hc⟩ => by
      obtain ⟨i, rfl⟩ := hb.range_root.ge (P.positiveRoots_subset hα)
      obtain rfl := hc.unique _ (hb.isCoroot i)
      exact DFunLike.congr_fun hx (⟨R.coroot i, hL i⟩ : L)
  obtain ⟨φ, hφ⟩ := exists_isIsogeny hA h hf ((finite_quotient_range_iff hf).2 (le_antisymm
      (LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf)
      ((finrank_linearMap_self ℤ ℤ L).trans_le ((Submodule.finrank_le L).trans
        (finrank_linearMap_self ℤ ℤ Λ).le))))
    (by rw [← hP₁.image_support, ← hb.image_support, image_image]; rfl) fun α hα c hc => by
      obtain ⟨i, -, rfl⟩ := hb.image_support ▸ hα
      obtain rfl := hc.unique _ (hP₁.isCoroot i)
      exact hb.isCoroot i
  exact ⟨A, _, _, _, _, _, _, P₁, φ, f, hA, ‹_›, hφ,
    closure_positiveCoroots_eq_top hP₁ (span_coroot_sublatticeDatum _)⟩

end MainEquivalence

end
