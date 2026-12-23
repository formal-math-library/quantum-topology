import Canon.Lemmas.Stratified.Standardization

/-!
# The stratification with one stratum

Every ring `A` has the standard stratification with the single idempotent `1`. Its stratum
algebra is `A`, its standardization functor does not change a module, every module is a
standardization, and the modules with a filtration by standard modules are the projective ones.
-/

universe u

namespace StandardStratification

variable (A : Type u) [Ring A]

/-- The two-sided ideal of the single idempotent `1` is the whole ring. -/
theorem chainIdeal_const_one : chainIdeal (fun _ : Fin 1 => (1 : A)) 1 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩)

/-- The standard stratification of a ring with the single idempotent `1`. -/
def trivial : StandardStratification A where
  length := 1
  idem := fun _ => 1
  isIdempotentElem := fun _ => IsIdempotentElem.one
  chainIdeal_length := by
    exact chainIdeal_const_one A
  projective := by
    intro i
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.2
    rw [hi, Nat.zero_add, chainIdeal_const_one, Ideal.map_top]
    exact Module.Projective.of_equiv' Submodule.topEquiv.symm

theorem trivial_length : (trivial A).length = 1 := rfl

theorem trivial_idem (i : Fin (trivial A).length) : (trivial A).idem i = 1 := rfl

theorem stratumIdem_trivial (i : Fin (trivial A).length) : (trivial A).stratumIdem i = 1 := by
  exact map_one (Ideal.Quotient.mk ((trivial A).ideal i))

/-- The ideal before the only stratum is zero. -/
theorem ideal_trivial (i : Fin (trivial A).length) : (trivial A).ideal i = ⊥ := by
  have hi : (i : ℕ) = 0 := Nat.lt_one_iff.1 i.2
  show chainIdeal (trivial A).idem (i : ℕ) = ⊥
  rw [hi]
  exact chainIdeal_zero _

/-- For the stratification with one stratum the map of the ring to the algebra of the stratum
is bijective. -/
theorem toStratumRing_trivial_bijective (i : Fin (trivial A).length) :
    Function.Bijective ((trivial A).toStratumRing i (stratumIdem_trivial A i)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_,
    (trivial A).toStratumRing_surjective i _⟩
  have h1 : Ideal.Quotient.mk ((trivial A).ideal i) a = 0 := by
    rw [← (trivial A).coe_toStratumRing i (stratumIdem_trivial A i), ha]
    rfl
  rwa [Ideal.Quotient.eq_zero_iff_mem, ideal_trivial, Ideal.mem_bot] at h1

/-- For the stratification with one stratum the algebra of the stratum is the ring itself. -/
noncomputable def trivialStratumEquiv (i : Fin (trivial A).length) :
    A ≃+* (trivial A).StratumRing i :=
  RingEquiv.ofBijective _ (toStratumRing_trivial_bijective A i)

theorem trivialStratumEquiv_apply (i : Fin (trivial A).length) (a : A) :
    trivialStratumEquiv A i a = (trivial A).toStratumRing i (stratumIdem_trivial A i) a :=
  rfl

section Module

variable (V : Type u) [AddCommGroup V] [Module A V]

/-- A module over a ring as a module over the algebra of the only stratum, which acts through
its identification with the ring. -/
noncomputable def trivialStratumModule (i : Fin (trivial A).length) :
    ModuleCat.{u} ((trivial A).StratumRing i) :=
  letI : Module ((trivial A).StratumRing i) V :=
    Module.compHom V ((trivialStratumEquiv A i).symm : (trivial A).StratumRing i →+* A)
  ModuleCat.of ((trivial A).StratumRing i) V

theorem trivialStratumModule_smul (i : Fin (trivial A).length) (c : (trivial A).StratumRing i)
    (v : trivialStratumModule A V i) :
    c • v = ((trivialStratumEquiv A i).symm c • (show V from v) : V) :=
  rfl

/-- For the stratification with one stratum the standardization of a module, seen as a module
over the algebra of the stratum, is the module itself. -/
noncomputable def standardizationTrivialEquiv (i : Fin (trivial A).length) :
    ((trivial A).standardization i).obj (trivialStratumModule A V i) ≃ₗ[A] V :=
  { (trivial A).standardizationAddEquiv i (stratumIdem_trivial A i)
      (trivialStratumModule A V i) with
    map_smul' := fun a x => by
      show (trivial A).standardizationAddEquiv i (stratumIdem_trivial A i)
        (trivialStratumModule A V i) (a • x) = _
      rw [standardizationAddEquiv_smul, trivialStratumModule_smul, ← trivialStratumEquiv_apply,
        RingEquiv.symm_apply_apply]
      rfl }

end Module

/-- For the stratification with one stratum every module is a standardization. -/
theorem hasFiltration_standardizationModule_trivial (V : Type u) [AddCommGroup V] [Module A V] :
    Tilting.HasFiltration A (fun x => (trivial A).standardizationModule x) V := by
  exact Tilting.hasFiltration_of_linearEquiv_apply
    (fun x => (trivial A).standardizationModule x)
    (i := ⟨⟨0, Nat.one_pos⟩, trivialStratumModule A V _⟩)
    (standardizationTrivialEquiv A V _).symm

/-- For the stratification with one stratum the modules with a filtration by standard modules
are the projective modules. -/
theorem hasFiltration_standardModule_trivial_iff (V : Type u) [AddCommGroup V] [Module A V] :
    Tilting.HasFiltration A (fun x => (trivial A).standardModule x) V ↔
      Module.Projective A V := by
  constructor
  · intro h
    refine Tilting.HasFiltration.projective (fun x => ?_) h
    obtain ⟨i, P, hP⟩ := x
    have := RingHomInvPair.of_ringEquiv (trivialStratumEquiv A i)
    have := RingHomInvPair.of_ringEquiv_symm (trivialStratumEquiv A i)
    let e := (trivial A).standardizationAddEquiv i (stratumIdem_trivial A i) P
    let e₂ : P ≃ₛₗ[((trivialStratumEquiv A i).symm : (trivial A).StratumRing i →+* A)]
        ((trivial A).standardization i).obj P :=
      { e.symm with
        map_smul' := fun c p => by
          show e.symm (c • p) = (trivialStratumEquiv A i).symm c • e.symm p
          rw [AddEquiv.symm_apply_eq]
          show c • p = (trivial A).standardizationAddEquiv i (stratumIdem_trivial A i) P
            ((trivialStratumEquiv A i).symm c • e.symm p)
          rw [standardizationAddEquiv_smul, ← trivialStratumEquiv_apply,
            RingEquiv.apply_symm_apply]
          exact congrArg (c • ·) (e.apply_symm_apply p).symm }
    exact Module.Projective.of_equiv e₂
  · intro hV
    have := RingHomInvPair.of_ringEquiv (trivialStratumEquiv A ⟨0, Nat.one_pos⟩)
    have := RingHomInvPair.of_ringEquiv_symm (trivialStratumEquiv A ⟨0, Nat.one_pos⟩)
    have hQ : Module.Projective ((trivial A).StratumRing ⟨0, Nat.one_pos⟩)
        (trivialStratumModule A V ⟨0, Nat.one_pos⟩) := by
      let e₂ : V ≃ₛₗ[((trivialStratumEquiv A ⟨0, Nat.one_pos⟩ : A ≃+* _) :
          A →+* (trivial A).StratumRing ⟨0, Nat.one_pos⟩)]
          trivialStratumModule A V ⟨0, Nat.one_pos⟩ :=
        { AddEquiv.refl V with
          map_smul' := fun a v => by
            show a • v = (trivialStratumEquiv A ⟨0, Nat.one_pos⟩).symm
              (trivialStratumEquiv A ⟨0, Nat.one_pos⟩ a) • v
            rw [RingEquiv.symm_apply_apply] }
      exact Module.Projective.of_equiv e₂
    exact Tilting.hasFiltration_of_linearEquiv_apply
      (fun x => (trivial A).standardModule x)
      (i := ⟨⟨0, Nat.one_pos⟩, ⟨trivialStratumModule A V _, hQ⟩⟩)
      (standardizationTrivialEquiv A V _).symm

end StandardStratification
