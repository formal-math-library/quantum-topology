import Canon.Lemmas.MainEquivalence.Groups.Component
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning
import Canon.MainEquivalence.SimplePinning

/-!
# Simple factors of reductive groups

Up to an isogeny every connected reductive group with a root is the product of a simple, simply
connected group and a group with fewer simple roots.

## Main results

* `MainEquivalence.exists_isDual`: the dual pinned group.
* `MainEquivalence.exists_simple_isProduct`: the simple factor.
-/

noncomputable section

open HopfAlgebra TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)]

/-- A pinned connected reductive group has a dual. -/
theorem exists_isDual (h : IsReductive k H) (P : Pinning k H X) :
    ∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd) (Pd : Pinning k Hd (Module.Dual ℤ X)),
      (IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd)) ∧ P.IsDual Pd := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, hev, _, ⟨F⟩⟩ := h.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      h hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  obtain ⟨Hd, _, _, hd, hc, Pd, hPd⟩ := RootPairing.Base.exists_pinning (P := R.flip) k b.flip
  exact ⟨Hd, _, _, Pd, ⟨hd, hc⟩, ι, ‹_›, R, b, hev, hb, hPd⟩

/-- **The simple factor.** Up to an isogeny every connected reductive group with a root is the
product of a simple, simply connected group and a group with fewer simple roots. -/
theorem exists_simple_isProduct (h : IsReductive k H) (P : Pinning k H X)
    (hP : P.simpleRoots.Nonempty) :
    ∃ (A B Ad Bd : Type u) (_ : CommRing A) (_ : HopfAlgebra k A) (_ : CommRing B)
      (_ : HopfAlgebra k B) (_ : CommRing Ad) (_ : HopfAlgebra k Ad) (_ : CommRing Bd)
      (_ : HopfAlgebra k Bd) (Y Z : Type u) (_ : AddCommGroup Y) (_ : Module.Free ℤ Y)
      (_ : Module.Finite ℤ Y) (_ : AddCommGroup Z) (_ : Module.Free ℤ Z) (_ : Module.Finite ℤ Z)
      (P₁ : Pinning k A Y) (P₂ : Pinning k B Z) (Pd₁ : Pinning k Ad (Module.Dual ℤ Y))
      (Pd₂ : Pinning k Bd (Module.Dual ℤ Z)) (Q : Pinning k (A ⊗[k] B) (Y × Z))
      (Qd : Pinning k (Ad ⊗[k] Bd) (Module.Dual ℤ (Y × Z))) (φ : H →ₐc[k] A ⊗[k] B)
      (f : X →+ Y × Z),
      (IsReductive k A ∧ ConnectedSpace (PrimeSpectrum A)) ∧
      (IsReductive k B ∧ ConnectedSpace (PrimeSpectrum B)) ∧
      (IsReductive k Ad ∧ ConnectedSpace (PrimeSpectrum Ad)) ∧
      (IsReductive k Bd ∧ ConnectedSpace (PrimeSpectrum Bd)) ∧
      P₁.IsDual Pd₁ ∧ P₂.IsDual Pd₂ ∧
      IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧
      IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Y Z).dualMap.toAddMonoidHom
        (LinearMap.snd ℤ Y Z).dualMap.toAddMonoidHom ∧
      IsIsogeny Q P φ f ∧ IsSimplyConnectedSimple P₁ ∧
      P₁.simpleRoots.ncard ≤ P.simpleRoots.ncard ∧
      P₂.simpleRoots.ncard < P.simpleRoots.ncard := by
  have : Algebra.Smooth k H := h.1
  have hfin : P.simpleRoots.Finite := P.finite_positiveRoots.subset P.simpleRoots_subset
  -- a least part of the simple roots that is orthogonal to the rest
  obtain ⟨S, ⟨hS, hne, hS'⟩, hmin⟩ := Set.Finite.exists_minimal
    (s := {S | S ⊆ P.simpleRoots ∧ S.Nonempty ∧
      ∀ α ∈ S, ∀ β ∈ P.simpleRoots \ S, ∀ c, P.IsCoroot α c → c β = 0})
    (hfin.finite_subsets.subset fun S hS ↦ hS.1)
    ⟨P.simpleRoots, subset_rfl, hP, fun _ _ β hβ ↦ absurd hβ.1 hβ.2⟩
  obtain ⟨A, B, _, _, _, _, Y, Z, _, _, _, _, _, _, P₁, P₂, Q, φ, f, hA, hA', hB, hB', hQ, hφ, hcl,
    hf, h₁, h₂⟩ := exists_orthogonal_product h P hS hS'
  obtain ⟨Ad, _, _, Pd₁, hAd, hd₁⟩ := exists_isDual hA P₁
  obtain ⟨Bd, _, _, Pd₂, hBd, hd₂⟩ := exists_isDual hB P₂
  have := hAd.2
  have := hBd.2
  obtain ⟨Qd, hQd⟩ := exists_isProduct (X := Module.Dual ℤ (Y × Z)) hAd.1 hBd.1 Pd₁ Pd₂
    (j₁ := (LinearMap.fst ℤ Y Z).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ Y Z).dualMap.toAddMonoidHom)
    (Module.dualProdDualEquivDual ℤ Y Z).bijective
  refine ⟨A, B, Ad, Bd, _, _, _, _, _, _, _, _, Y, Z, _, _, _, _, _, _, P₁, P₂, Pd₁, Pd₂, Q, Qd, φ,
    f, ⟨hA, hA'⟩, ⟨hB, hB'⟩, hAd, hBd, hd₁, hd₂, hQ, hQd, hφ, ⟨h₁ ▸ hne.image _, ?_, hcl⟩, ?_, ?_⟩
  · intro S₁ hS₁ ⟨x, hx⟩ horth
    have hle := hmin (y := {α ∈ S | (f α).1 ∈ S₁}) ⟨fun α hα ↦ hS hα.1, ?_, fun α hα β hβ c hc ↦ ?_⟩
      fun α hα ↦ hα.1
    · exact hS₁.antisymm (h₁ ▸ Set.image_subset_iff.2 fun α hα ↦ (hle hα).2)
    · obtain ⟨α, hα, rfl⟩ := h₁ ▸ hS₁ hx
      exact ⟨α, hα, hx⟩
    by_cases hβS : β ∈ S
    · have : Algebra.Smooth k A := hA.1
      have : Algebra.Smooth k B := hB.1
      have : Algebra.Smooth k (A ⊗[k] B) := (isReductive_tensorProduct hA hB).1.1
      obtain ⟨ι, _, R, b, -, hb, -⟩ := exists_triangularFrame hA P₁
      obtain ⟨i, -, hi⟩ := hb.image_support.ge (hS₁ hα.2)
      have hc₁ := hi ▸ hb.isCoroot i
      have hc₂ := hQ.isCoroot_left hc₁ (AddMonoidHom.coprod_comp_inl _ 0)
        (AddMonoidHom.coprod_comp_inr _ 0)
      rw [AddMonoidHom.inl_apply, ← hf α hα.1] at hc₂
      rw [hc.unique _ (hφ.isCoroot_comp hc.1 hc₂)]
      exact (add_zero _).trans
        (horth _ hα.2 _ ⟨h₁ ▸ ⟨β, hβS, rfl⟩, fun h ↦ hβ.2 ⟨hβS, h⟩⟩ _ hc₁)
    · exact hS' α hα.1 β ⟨hβ.1, hβS⟩ c hc
  · exact h₁ ▸ (Set.ncard_image_le (hfin.subset hS)).trans (Set.ncard_le_ncard hS hfin)
  · exact h₂ ▸ (Set.ncard_image_le hfin.sdiff).trans_lt
      (Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h ↦ (h (hS hne.some_mem)).2 hne.some_mem⟩ hfin)

end MainEquivalence
