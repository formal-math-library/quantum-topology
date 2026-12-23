/-
Andersen's criterion for the indecomposable tilting modules of quantum `sl₂`.
-/
import Canon.Lemmas.Tilting.RankOneExistence
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Andersen's criterion for quantum `sl₂`

Let `g` be an element of an algebra `A` over a field.  The quantum trace at `g` of the
endomorphisms of the finite-dimensional representations of `A` is cyclic
(`Hopf.FDRep.quantumTrace_comp_comm`), so its vanishing on all endomorphisms of a representation
passes to isomorphic representations and to direct summands.  For a pivotal element `g` of a
Hopf algebra it vanishes on all endomorphisms of `M ⊗ X` as soon as the endomorphisms of `M` are
the scalars and the trace of `g` on `M` is zero (`Hopf.FDRep.quantumTrace_tensor_eq_zero`).

For the restricted quantum group of type `A₁` at a unit `ξ` of a field of characteristic zero
with `ξ ^ 2` of order `ℓ ≥ 2`:

* `Tilting.quantumTrace_eq_zero_of_isIndecomposableTilting`: the quantum trace at `K_{2ρ}`
  vanishes on every endomorphism of an indecomposable tilting module of highest weight
  `n ≥ ℓ - 1`;
* `Tilting.trace_antipode_K_twoRho_of_isIndecomposableTilting`: the trace of the inverse of
  `K_{2ρ}` on an indecomposable tilting module of highest weight `n < ℓ` is the quantum integer
  `[n + 1]`.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace FDRep

section Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] (g : A)

/-- The quantum trace at an element `g` is cyclic on morphisms of representations. -/
theorem quantumTrace_comp_comm {M N : FDRep k A} (f : M ⟶ N) (h : N ⟶ M) :
    Hopf.quantumTraceB M.ρ g (f ≫ h).1 = Hopf.quantumTraceB N.ρ g (h ≫ f).1 := by
  rw [Hopf.quantumTraceB, Hopf.quantumTraceB, comp_val, comp_val, ← LinearMap.comp_assoc,
    ← h.2 g, LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc]

/-- Isomorphic representations have the same trace of the action of an element `g`. -/
theorem trace_eq_of_iso {M N : FDRep k A} (e : M ≅ N) :
    LinearMap.trace k M.V (M.ρ g) = LinearMap.trace k N.V (N.ρ g) := by
  have h := quantumTrace_comp_comm g e.hom e.inv
  rw [e.hom_inv_id, e.inv_hom_id, Hopf.quantumTraceB, Hopf.quantumTraceB, id_val, id_val,
    LinearMap.comp_id, LinearMap.comp_id] at h
  exact h

/-- If the quantum trace at `g` vanishes on all endomorphisms of a representation, it vanishes
on all endomorphisms of every isomorphic representation. -/
theorem quantumTrace_eq_zero_of_iso {M N : FDRep k A} (e : M ≅ N)
    (hN : ∀ f : N ⟶ N, Hopf.quantumTraceB N.ρ g f.1 = 0) (f : M ⟶ M) :
    Hopf.quantumTraceB M.ρ g f.1 = 0 := by
  have h := quantumTrace_comp_comm g (f ≫ e.hom) e.inv
  rw [Category.assoc, e.hom_inv_id, Category.comp_id] at h
  rw [h]
  exact hN _

/-- If the quantum trace at `g` vanishes on all endomorphisms of a direct sum of two
representations, it vanishes on all endomorphisms of each summand. -/
theorem quantumTrace_eq_zero_of_prod {M N : FDRep k A}
    (h : ∀ f : prod M N ⟶ prod M N, Hopf.quantumTraceB (prod M N).ρ g f.1 = 0) :
    (∀ f : M ⟶ M, Hopf.quantumTraceB M.ρ g f.1 = 0) ∧
      ∀ f : N ⟶ N, Hopf.quantumTraceB N.ρ g f.1 = 0 := by
  constructor
  · intro f
    let i : M ⟶ prod M N := ⟨LinearMap.inl k M.V N.V, isRepHom_inl M.ρ N.ρ⟩
    let p : prod M N ⟶ M := ⟨LinearMap.fst k M.V N.V, isRepHom_fst M.ρ N.ρ⟩
    have hip : i ≫ p = 𝟙 M := hom_ext (LinearMap.ext fun m => rfl)
    have h1 := quantumTrace_comp_comm g (f ≫ i) p
    rw [Category.assoc, hip, Category.comp_id] at h1
    rw [h1]
    exact h _
  · intro f
    let i : N ⟶ prod M N := ⟨LinearMap.inr k M.V N.V, isRepHom_inr M.ρ N.ρ⟩
    let p : prod M N ⟶ N := ⟨LinearMap.snd k M.V N.V, isRepHom_snd M.ρ N.ρ⟩
    have hip : i ≫ p = 𝟙 N := hom_ext (LinearMap.ext fun m => rfl)
    have h1 := quantumTrace_comp_comm g (f ≫ i) p
    rw [Category.assoc, hip, Category.comp_id] at h1
    rw [h1]
    exact h _

end Algebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- Let `g` be a pivotal element, and let `M` be a representation whose endomorphisms are the
scalars and on which the trace of `g` vanishes.  Then the quantum trace at `g` vanishes on all
endomorphisms of every tensor product `M ⊗ X`: it is the quantum trace of the partial trace
over `X`, an endomorphism of `M`. -/
theorem quantumTrace_tensor_eq_zero (hg : IsPivotalElem k g) {M : FDRep k A}
    (hM : ∀ p : M ⟶ M, ∃ c : k, p.1 = c • LinearMap.id)
    (h0 : LinearMap.trace k M.V (M.ρ g) = 0) (X : FDRep k A) (h : M ⊗ X ⟶ M ⊗ X) :
    Hopf.quantumTraceB (M ⊗ X).ρ g h.1 = 0 := by
  let _ := pivotalCategory hg
  have h1 := PivotalCategoryB.rightTrace_tensor h
  obtain ⟨c, hc⟩ := hM (@Pivotal.rightPartialTrace (FDRep k A) _ _ X (Xᘁ : FDRep k A) _
    (PivotalCategoryB.leftDualPairing X) M M h)
  rw [rightTrace_eq hg, rightTrace_eq hg] at h1
  have h2 := congrArg (fun φ : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => φ.1 (1 : k)) h1
  simp only [smul_val, id_val, LinearMap.smul_apply, LinearMap.id_apply] at h2
  have h3 : Hopf.quantumTraceB (M ⊗ X).ρ g h.1 = Hopf.quantumTraceB M.ρ g
      (@Pivotal.rightPartialTrace (FDRep k A) _ _ X (Xᘁ : FDRep k A) _
        (PivotalCategoryB.leftDualPairing X) M M h).1 := by
    simpa using h2
  rw [h3, hc, Hopf.quantumTraceB, LinearMap.comp_smul, LinearMap.comp_id, map_smul, h0, smul_zero]

end Hopf

end FDRep

end Hopf

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- For quantum `sl₂` at a parameter `ξ` with `ξ ^ 2` of order `ℓ ≥ 2`, the quantum trace at
`K_{2ρ}` vanishes on every endomorphism of a tensor product of the Weyl module of highest weight
`ℓ - 1` with a finite-dimensional representation: the endomorphisms of that Weyl module are the
scalars and its dimension is the quantum integer `[ℓ] = 0`. -/
theorem quantumTrace_rankOneWeyl_tensor_eq_zero (hℓ : 2 ≤ orderOf (ξ ^ 2))
    (X : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ))
    (h : rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1) ⊗ X ⟶
      rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1) ⊗ X) :
    Hopf.quantumTraceB (rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1) ⊗ X).ρ
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
        (CartanDatum.typeA 1).twoRho) h.1 = 0 := by
  refine Hopf.FDRep.quantumTrace_tensor_eq_zero
    (M := rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1))
    (RestrictedUq.isPivotalElem_K_twoRho (CartanDatum.typeA 1) ξ isFiniteType_typeA_one)
    (fun p => exists_eq_smul_of_isRepHom_weylModule (CartanDatum.typeA 1) F ξ _
      (orderOf (ξ ^ 2) - 1) rfl p.2) ?_ X h
  have h1 := quantumTrace_K_twoRho_typeA_one ξ
    (rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1)) (𝟙 _)
  rw [Hopf.quantumTraceB, Hopf.quantumTraceB, Hopf.FDRep.id_val, LinearMap.comp_id,
    LinearMap.comp_id] at h1
  have h2 : ((orderOf (ξ ^ 2) - 1 : ℕ) : ℤ) + 1 = ((orderOf (ξ ^ 2) : ℕ) : ℤ) := by omega
  rw [h1, trace_antipode_K_twoRho_rankOneWeyl, h2]
  exact (qInt_natCast_eq_zero_iff_orderOf_dvd ξ hℓ _).2 dvd_rfl

/-- For quantum `sl₂` at a parameter `ξ` with `ξ ^ 2` of order `ℓ ≥ 2`, the quantum trace at
`K_{2ρ}` vanishes on every endomorphism of an indecomposable tilting module of highest weight
`n ≥ ℓ - 1`: such a module is a direct summand of the tensor product of the Weyl module of
highest weight `ℓ - 1` with a tilting module of greatest weight `n - ℓ + 1`. -/
theorem quantumTrace_eq_zero_of_isIndecomposableTilting (hℓ : 2 ≤ orderOf (ξ ^ 2)) {n : ℕ}
    (hn : orderOf (ξ ^ 2) ≤ n + 1)
    {M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)}
    (hM : IsIndecomposableTilting (CartanDatum.typeA 1) ξ (fun _ => (n : ℤ)) M) (f : M ⟶ M) :
    Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
      (CartanDatum.typeA 1).twoRho) f.1 = 0 := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have hq : qFactorial (ξ ^ (CartanDatum.typeA 1).d default) (orderOf (ξ ^ 2) - 1) ≠ 0 := by
    rw [hd, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf ξ hℓ (by omega)
  have hS : isTilting (CartanDatum.typeA 1) ξ
      (rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1)) :=
    ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) F ξ _ (orderOf (ξ ^ 2) - 1) rfl,
      isTilting_weylModule_of_qFactorial_ne_zero (CartanDatum.typeA 1) F ξ _
        (orderOf (ξ ^ 2) - 1) rfl hq⟩
  obtain ⟨hw, hwmax⟩ := weightSpace_rankOneWeyl_ne_bot_and_sub_mem_closure (CartanDatum.typeA 1)
    ξ (orderOf (ξ ^ 2) - 1)
  obtain ⟨X, hX, hx, hxmax⟩ := exists_isTilting_greatest (CartanDatum.typeA 1) ξ
    (n + 1 - orderOf (ξ ^ 2))
  have h := RestrictedUq.weightSpace_tensorRep_add_ne_bot_and_sub_mem_closure hS.1 hX.1
    hw hwmax hx hxmax
  have e : ((fun _ => ((orderOf (ξ ^ 2) - 1 : ℕ) : ℤ)) +
      fun _ => ((n + 1 - orderOf (ξ ^ 2) : ℕ) : ℤ) : Fin 1 → ℤ) = fun _ => (n : ℤ) := by
    funext i
    rw [Pi.add_apply]
    omega
  rw [e] at h
  obtain ⟨M', hM', hQ⟩ := exists_isIndecomposableTilting_of_greatest (CartanDatum.typeA 1) ξ
    (fun M => ∀ f : M ⟶ M, Hopf.quantumTraceB M.ρ
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
        (CartanDatum.typeA 1).twoRho) f.1 = 0)
    (fun _ _ hQ => Hopf.FDRep.quantumTrace_eq_zero_of_prod _ hQ)
    (fun _ _ ⟨e⟩ hQ => Hopf.FDRep.quantumTrace_eq_zero_of_iso _ e hQ)
    (rankOneWeyl (CartanDatum.typeA 1) ξ (orderOf (ξ ^ 2) - 1) ⊗ X)
    (isTilting_tensorObj (CartanDatum.typeA 1) ξ hS hX)
    (quantumTrace_rankOneWeyl_tensor_eq_zero ξ hℓ X) _ h.1 h.2
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting (CartanDatum.typeA 1) ξ hM hM'
  exact Hopf.FDRep.quantumTrace_eq_zero_of_iso _ e' hQ f

/-- For quantum `sl₂`, when the quantum factorial `[n]!` does not vanish at `ξ` the Weyl module
of highest weight `n` is an indecomposable tilting module of highest weight `n`. -/
theorem isIndecomposableTilting_rankOneWeyl_of_qFactorial_ne_zero (n : ℕ)
    (h : qFactorial (ξ ^ (CartanDatum.typeA 1).d default) n ≠ 0) :
    IsIndecomposableTilting (CartanDatum.typeA 1) ξ (fun _ => (n : ℤ))
      (rankOneWeyl (CartanDatum.typeA 1) ξ n) := by
  obtain ⟨hw, hwmax⟩ := weightSpace_rankOneWeyl_ne_bot_and_sub_mem_closure (CartanDatum.typeA 1)
    ξ n
  refine ⟨⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) F ξ _ n rfl,
    isTilting_weylModule_of_qFactorial_ne_zero (CartanDatum.typeA 1) F ξ _ n rfl h⟩,
    ⟨nontrivial_rankOneWeyl (CartanDatum.typeA 1) ξ n, fun e he => ?_⟩, hw, hwmax⟩
  rcases eq_zero_or_eq_id_of_isRepHom_weylModule (CartanDatum.typeA 1) F ξ _ n rfl e.2
    (congrArg Subtype.val he) with h | h
  · exact Or.inl (Hopf.FDRep.hom_ext h)
  · exact Or.inr (Hopf.FDRep.hom_ext h)

/-- For quantum `sl₂` at a parameter `ξ` with `ξ ^ 2` of order `ℓ ≥ 2`, the trace of the action
of the inverse of `K_{2ρ}` on an indecomposable tilting module of highest weight `n < ℓ` is the
quantum integer `[n + 1]`: the module is isomorphic to the Weyl module of highest weight `n`. -/
theorem trace_antipode_K_twoRho_of_isIndecomposableTilting (hℓ : 2 ≤ orderOf (ξ ^ 2)) {n : ℕ}
    (hn : n < orderOf (ξ ^ 2))
    {M : Hopf.FDRep F (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ)}
    (hM : IsIndecomposableTilting (CartanDatum.typeA 1) ξ (fun _ => (n : ℤ)) M) :
    LinearMap.trace F M.V (M.ρ (HopfAlgebra.antipode F
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
          (CartanDatum.typeA 1).twoRho))) =
      qInt ξ ((n : ℤ) + 1) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  have hq : qFactorial (ξ ^ (CartanDatum.typeA 1).d default) n ≠ 0 := by
    rw [hd, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf ξ hℓ hn
  obtain ⟨e⟩ := nonempty_iso_of_isIndecomposableTilting (CartanDatum.typeA 1) ξ hM
    (isIndecomposableTilting_rankOneWeyl_of_qFactorial_ne_zero ξ n hq)
  rw [Hopf.FDRep.trace_eq_of_iso _ e, trace_antipode_K_twoRho_rankOneWeyl]

end Tilting
