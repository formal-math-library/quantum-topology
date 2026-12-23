import Canon.NumberTheory.GaloisRepresentation.Purity
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

noncomputable section

namespace NT.Witnesses.NumberTheory.GaloisRepresentation.Purity

variable (S : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- `𝟙 S` is a terminal object of the pro-étale site of `S`. -/
def proEtIdIsTerminal : IsTerminal (Scheme.ProEt.mk (𝟙 S)) :=
  haveI : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    WeaklyEtale.instIsMultiplicativeScheme.toContainsIdentities
  MorphismProperty.Over.mkIdTerminal (@WeaklyEtale : MorphismProperty Scheme.{u}) S

/-- Pro-étale `H⁰(S, ℤ_ℓ)` is the group of continuous maps `S → ℤ_ℓ`. -/
def ellAdicCohomologyZeroEquiv : S.EllAdicCohomology ℓ 0 ≃+ C(S, ℤ_[ℓ]) :=
  (Sheaf.H.equiv₀ _ (proEtIdIsTerminal S)).trans AddEquiv.ulift

/-- Continuous maps out of a one-point space are their value. -/
def continuousMapUniqueEquiv (T : Type*) [TopologicalSpace T] [Unique T] :
    C(T, ℤ_[ℓ]) ≃+ ℤ_[ℓ] where
  toFun g := g default
  invFun a := ContinuousMap.const T a
  left_inv g := by ext t; simp [Unique.eq_default t]
  right_inv a := rfl
  map_add' _ _ := rfl

/-- `ℚ_ℓ` is `ℤ_ℓ` with `ℓ` inverted, as a localisation of `ℤ`-modules. -/
theorem isLocalizedModule_padic {M : Type*} [AddCommGroup M] (e : M ≃+ ℤ_[ℓ]) :
    IsLocalizedModule (Submonoid.powers (ℓ : ℤ))
      ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).toAddMonoidHom.comp e.toAddMonoidHom).toIntLinearMap where
  map_units x := by
    obtain ⟨_, n, rfl⟩ := x
    have h : ((ℓ : ℚ_[ℓ]) ^ n) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
    refine (Module.End.isUnit_iff _).2 ⟨fun a b hab => ?_, fun b => ⟨((ℓ : ℚ_[ℓ]) ^ n)⁻¹ * b, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, zsmul_eq_mul] at hab
      push_cast at hab
      exact mul_left_cancel₀ h hab
    · simp only [Module.algebraMap_end_apply, zsmul_eq_mul]
      push_cast
      exact mul_inv_cancel_left₀ h b
  surj y := by
    have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖y‖ hℓ
    have hn' : ‖(ℓ : ℚ_[ℓ]) ^ n * y‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      have : (0 : ℝ) < (ℓ : ℝ) ^ n := pow_pos (by linarith) n
      rw [inv_mul_le_iff₀ this, mul_one]
      exact hn.le
    let z : ℤ_[ℓ] := ⟨_, hn'⟩
    refine ⟨⟨e.symm z, ⟨_, n, rfl⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, zsmul_eq_mul]
    push_cast
    show _ = algebraMap ℤ_[ℓ] ℚ_[ℓ] (e (e.symm z))
    rw [e.apply_symm_apply]
    rfl
  exists_of_eq {x₁ x₂} h := ⟨1, by
    simpa using e.injective (Subtype.ext (by simpa using h))⟩

variable (K : Type u) [Field K]

/-- `Spec K ×_{Spec K} Spec K̄ = Spec K̄` is a single point. -/
instance uniqueGeometricBaseChangeSpec : Unique (Scheme.geometricBaseChange (𝟙 (Spec (.of K)))) :=
  (Scheme.homeoOfIso (asIso (pullback.snd (𝟙 (Spec (.of K)))
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))).toEquiv.unique

/-- `H⁰(Spec K̄, ℤ_ℓ)[1/ℓ] = ℚ_ℓ`. -/
def localizedCohomologyZeroEquiv :
    LocalizedModule (Submonoid.powers (ℓ : ℤ))
      ((Scheme.geometricBaseChange (𝟙 (Spec (.of K)))).EllAdicCohomology ℓ 0) ≃+ ℚ_[ℓ] :=
  let e := (ellAdicCohomologyZeroEquiv _ ℓ).trans (continuousMapUniqueEquiv ℓ _)
  haveI := isLocalizedModule_padic ℓ e
  let i := IsLocalizedModule.iso (Submonoid.powers (ℓ : ℤ))
    ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).toAddMonoidHom.comp e.toAddMonoidHom).toIntLinearMap
  AddEquiv.mk' i.toEquiv i.map_add

/-- `ℚ_ℓ` with the trivial action of `Gal(K̄/K)`, as an `ℓ`-adic representation. -/
def trivialLAdicRep : LAdicRep ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
  ⟨FDRep.of (Representation.trivial ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ℚ_[ℓ]),
    by
      let := moduleTopology ℚ_[ℓ] ℚ_[ℓ]
      exact continuous_snd⟩



/-- The trivial `3`-adic representation of `Gal(𝔽̄₂/𝔽₂)` is a line. This says nothing about étale
cohomology. -/
theorem finrank_trivialLAdicRepZMod2 :
    Module.finrank ℚ_[3] (trivialLAdicRep 3 (ZMod 2)).obj = 1 :=
  Module.finrank_self ℚ_[3]

end NT.Witnesses.NumberTheory.GaloisRepresentation.Purity
