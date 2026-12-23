import Canon.NumberTheory.GaloisRepresentation.FiniteFlat


noncomputable section

namespace FiniteFlatWidening.GoodModule

theorem isGood_trivial_padicInt_indiscrete :
    letI : TopologicalSpace ℤ_[3] := ⊤
    (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℤ_[3]).IsGood := by
  let _ : TopologicalSpace ℤ_[3] := ⊤
  have : IndiscreteTopology ℤ_[3] := ⟨rfl⟩
  intro U hU _
  have hUtop : (U : Set ℤ_[3]) = Set.univ := by
    rcases (IndiscreteTopology.isOpen_iff (U : Set ℤ_[3])).1 hU with h | h
    · exact absurd (h ▸ U.zero_mem : (0 : ℤ_[3]) ∈ (∅ : Set ℤ_[3])) (Set.notMem_empty _)
    · exact h
  have : Subsingleton (ℤ_[3] ⧸ U) := ⟨fun a b => by
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    rw [Submodule.Quotient.eq, ← SetLike.mem_coe, hUtop]
    exact Set.mem_univ _⟩
  have : Subsingleton (Multiplicative (ℤ_[3] ⧸ U)) := inferInstanceAs (Subsingleton (ℤ_[3] ⧸ U))
  have : Subsingleton (ℤ_[3] →ₐ[ℤ_[3]] PadicAlgCl 3) :=
    ⟨fun f g => AlgHom.ext fun x => (f.commutes x).trans (g.commutes x).symm⟩
  have : Subsingleton (WithConv (ℤ_[3] →ₐ[ℤ_[3]] PadicAlgCl 3)) :=
    ⟨fun a b => WithConv.ofConv_injective (Subsingleton.elim _ _)⟩
  exact ⟨ℤ_[3], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ },
    fun _ _ => Subsingleton.elim _ _⟩

theorem not_isProfinite_trivial_padicInt_indiscrete :
    ¬ (letI : TopologicalSpace ℤ_[3] := ⊤
      (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℤ_[3]).IsProfinite) := by
  let _ : TopologicalSpace ℤ_[3] := ⊤
  have : IndiscreteTopology ℤ_[3] := ⟨rfl⟩
  intro h
  have : T2Space ℤ_[3] := h.t2Space
  have hc : IsOpen ({0}ᶜ : Set ℤ_[3]) := isClosed_singleton.isOpen_compl
  rcases (IndiscreteTopology.isOpen_iff _).1 hc with h1 | h1
  · have h1' : (1 : ℤ_[3]) ∈ ({0}ᶜ : Set ℤ_[3]) := one_ne_zero
    rw [h1] at h1'
    exact h1'
  · have h0 : (0 : ℤ_[3]) ∈ ({0}ᶜ : Set ℤ_[3]) := h1 ▸ Set.mem_univ _
    exact h0 rfl

end FiniteFlatWidening.GoodModule
