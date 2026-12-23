/-
An irreducible representation of a reductive group on which no simple root vector vanishes.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.QuantumGroup.FrobeniusAdjunction

/-!
# An irreducible representation without zeros

A connected reductive group has a finite-dimensional irreducible representation on which no simple
root vector acts as zero.  It is the representation of highest weight `2ρ`, which is found as the
simple module of highest weight `2 ℓ ρ` over the quantum group at a root of unity of order `ℓ`.

## Main result

* `StatementNotions.AzumayaFibre.exists_irreducible_classical`
-/

open QuantumGroup StatementNotions.SmallHopf
open ReductiveDatum envelopingAlgebra

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- There is an irreducible representation on which no `e_i`, `f_i` vanishes. -/
theorem exists_irreducible_classical (hq : G.IsFrobeniusOrder q) :
    ∃ (L : ClassicalRep G ℂ) (_ : Module.Finite ℂ L.V), Hopf.IsIrreducibleRep L.ρ ∧
      ∀ i, L.ρ (ι G ℂ (lieAlgebra.e G ℂ i)) ≠ 0 ∧ L.ρ (ι G ℂ (lieAlgebra.f G ℂ i)) ≠ 0 := by
  classical
  set y : Λ := ∑ i, G.cartan.twoRho i • G.root i
  have hy (i : I) : G.coroot i y = 2 := G.coroot_sum_twoRho_smul_root i
  have hx (μ : Λ →+ ℤ) : μ ((orderOf q : ℤ) • y) = orderOf q * μ y := by
    rw [map_zsmul, smul_eq_mul]
  obtain ⟨L, v, hv0, hv, hE, hirr⟩ := exists_irreducible (G := G) q (x := (orderOf q : ℤ) • y)
    fun i => by
      rw [hx, hy]
      positivity
  have := L.property.1
  set σ := L.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)
  have hxy : ((orderOf q : ℤ) • fun i => G.coroot i y) =
      fun i => G.coroot i ((orderOf q : ℤ) • y) := funext fun i => (hx (G.coroot i)).symm
  have hk := RestrictedUq.killsSmall_of_irreducible (x := fun i => G.coroot i y) G.isFiniteType
    hq.one_lt hq.odd hq.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q) (fun i j h => hq.serreExp_le h)
    hirr (hxy ▸ weight_le_weightSpace L.obj _ hv) hv0 fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, hE i r hr]
  -- the small quantum group acts trivially
  have hL := FurtherNotions.ModuliAlgebra.isLocallyFiniteDim_free L
  set ρ := LusztigRep.invariantsAction hq hL
  have hρ (a : RestrictedUq G.latticeDatum ℂ q) (w : L.obj.smallInvariants) :
      L.obj.ρ a w = ρ (G.quantumFrobenius q a) w :=
    (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).rho_apply_smallInvariants hq hL a w
  have hvS : v ∈ L.obj.smallInvariants := by
    refine L.obj.mem_smallInvariants.2 ⟨fun i => hE i 1 one_ne_zero, fun i => ?_, fun μ => ?_⟩
    · rw [← RestrictedUq.ofRootLattice_F]
      exact LinearMap.congr_fun (hk.map_F_one i) v
    · rw [L.obj.K_apply μ _ v hv, hx, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        Units.val_one, one_smul]
  have htop : L.obj.smallInvariants = ⊤ := (hirr.2 _ fun a w hw => by
    rw [AlgHom.comp_apply, hρ _ ⟨w, hw⟩]
    exact Subtype.prop _).resolve_left ((Submodule.ne_bot_iff _).2 ⟨v, hvS, hv0⟩)
  have h0 : (⟨v, hvS⟩ : L.obj.smallInvariants) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  refine ⟨frobeniusPushforwardRep hq ⟨L.obj, hL⟩,
    .of_injective L.obj.smallInvariants.subtype Subtype.val_injective,
    (⟨⟨_, 0, h0⟩, fun P hP => ?_⟩ : Hopf.IsIrreducibleRep ρ), fun i => ?_⟩
  · have h1 := Submodule.map_injective_of_injective (f := L.obj.smallInvariants.subtype)
      Subtype.val_injective
    refine (hirr.2 (P.map L.obj.smallInvariants.subtype) ?_).imp
      (fun h => h1 (h.trans (Submodule.map_bot _).symm)) fun h => h1 (h.trans (by simp [htop]))
    rintro a _ ⟨u, hu, rfl⟩
    exact ⟨_, hP _ u hu, (hρ _ u).symm⟩
  · have hℓ : (orderOf q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans hq.one_lt).ne'
    have h1 : L.obj.invE hq i * L.obj.invF hq i ≠ L.obj.invF hq i * L.obj.invE hq i := fun h => by
      have h2 := L.obj.invH_apply_of_mem (G.coroot i) ⟨v, hvS⟩ hv
      rw [← L.obj.lie_invE_invF hq i, LieRing.of_associative_ring_bracket, sub_eq_zero.2 h, hx, hy,
        Int.cast_mul, Int.cast_natCast] at h2
      exact hv0 ((smul_eq_zero.1 h2.symm).resolve_left
        (div_ne_zero (mul_ne_zero hℓ two_ne_zero) hℓ))
    rw [← LusztigRep.invariantsAction_e hq hL, ← LusztigRep.invariantsAction_f hq hL] at h1
    exact ⟨fun h => h1 (by rw [show ρ _ = 0 from h, zero_mul, mul_zero]),
      fun h => h1 (by rw [show ρ _ = 0 from h, zero_mul, mul_zero])⟩

end StatementNotions.AzumayaFibre
