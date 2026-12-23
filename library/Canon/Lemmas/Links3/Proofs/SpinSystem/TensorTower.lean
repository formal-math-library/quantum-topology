import Canon.Lemmas.Links3.SpinSystem.LocalObservables
import Canon.Lemmas.TensorTower.Basic

/-!
# The infinite tensor power of a matrix algebra and a spin chain

The proofs build the infinite tensor power `TensorTower n` of the algebra of `n × n` matrices from
matrices indexed by configurations. It is the algebra of local observables of the spin system with
`n` levels at every natural number, whose local algebras consist of operators.

## Main results

* `Published3.Links.SpinSystem.locEquiv`, `Published3.Links.SpinSystem.locEquiv_incl`: the local
  algebras are isomorphic, and so are the inclusions `x ↦ x ⊗ 1`.
* `Published3.Links.SpinSystem.towerEquiv`: the isomorphism of the infinite tensor powers.
* `Published3.Links.SpinSystem.towerEquiv_of`,
  `Published3.Links.SpinSystem.normalizedTrace_towerEquiv`,
  `Published3.Links.SpinSystem.towerEquiv_mem_supportedOn_iff`: it carries the embeddings of the
  local algebras, the normalised trace and the local subalgebras to one another.
-/

open Quantum.Lattice TensorTower

namespace Published3.Links.SpinSystem

variable {n : ℕ} {T T' : Finset ℕ}

/-- **Local algebras.** The matrices indexed by the configurations of a finite set of sites are the
operators on the space with the configurations as its standard basis. -/
noncomputable def locEquiv (n : ℕ) (T : Finset ℕ) : Loc n T ≃⋆ₐ[ℂ] VolumeOp (fun _ : ℕ => n) T :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The matrix of the operator of a matrix. -/
theorem opMatrix_locEquiv (x : Loc n T) : opMatrix (locEquiv n T x) = x :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply x

/-- **Inclusions.** The two inclusions `x ↦ x ⊗ 1` of the algebra of a finite set of sites in that
of a larger one agree. -/
theorem locEquiv_incl (h : T ⊆ T') (x : Loc n T) :
    locEquiv n T' (incl h x) = includeOp h (locEquiv n T x) := by
  refine opMatrix_injective (Matrix.ext fun p q => ?_)
  rw [opMatrix_includeOp, opMatrix_locEquiv, opMatrix_locEquiv, incl_apply, inclFun_apply]
  rfl

/-- The homomorphism from the infinite tensor power to the local observables of the spin system. -/
noncomputable def towerHom (n : ℕ) : TensorTower n →⋆ₐ[ℂ] LocalObservables fun _ : ℕ => n :=
  StarDirectLimit.lift (A := Loc n) (fun _ _ h => incl h)
    (fun T => (LocalObservables.of T).comp
      (locEquiv n T : Loc n T →⋆ₐ[ℂ] VolumeOp (fun _ : ℕ => n) T))
    fun _ _ h x => (congrArg _ (locEquiv_incl h x)).trans (LocalObservables.of_includeOp h _)

/-- The homomorphism on the algebra of a finite set of sites. -/
theorem towerHom_of (x : Loc n T) :
    towerHom n (TensorTower.of T x) = LocalObservables.of T (locEquiv n T x) := rfl

/-- The homomorphism from the local observables of the spin system to the infinite tensor power. -/
noncomputable def towerInv (n : ℕ) : (LocalObservables fun _ : ℕ => n) →⋆ₐ[ℂ] TensorTower n :=
  LocalObservables.lift
    (fun T => (TensorTower.of T).comp
      ((locEquiv n T).symm : VolumeOp (fun _ : ℕ => n) T →⋆ₐ[ℂ] Loc n T))
    fun X Y h x => by
      have e := locEquiv_incl h ((locEquiv n X).symm x)
      rw [StarAlgEquiv.apply_symm_apply] at e
      exact (congrArg (TensorTower.of Y) ((locEquiv n Y).symm_apply_eq.2 e.symm)).trans
        (of_incl h _)

/-- The inverse homomorphism on the algebra of a finite set of sites. -/
theorem towerInv_of (x : VolumeOp (fun _ : ℕ => n) T) :
    towerInv n (LocalObservables.of T x) = TensorTower.of T ((locEquiv n T).symm x) := rfl

/-- **Infinite tensor powers.** The infinite tensor power of the `n × n` matrices is isomorphic to
the algebra of local observables of the spin system with `n` levels at every natural number. -/
noncomputable def towerEquiv (n : ℕ) : TensorTower n ≃⋆ₐ[ℂ] LocalObservables fun _ : ℕ => n :=
  StarAlgEquiv.ofStarAlgHom (towerHom n) (towerInv n)
    (StarAlgHom.ext fun a => by
      obtain ⟨T, x, rfl⟩ := TensorTower.exists_of a
      rw [StarAlgHom.comp_apply, towerHom_of, towerInv_of, StarAlgEquiv.symm_apply_apply]
      rfl)
    (LocalObservables.hom_ext fun T x => by
      rw [StarAlgHom.comp_apply, towerInv_of, towerHom_of, StarAlgEquiv.apply_symm_apply]
      rfl)

/-- **Embeddings.** The isomorphism carries the embeddings of the local algebras to one another. -/
theorem towerEquiv_of (x : Loc n T) :
    towerEquiv n (TensorTower.of T x) = LocalObservables.of T (locEquiv n T x) := rfl

/-- **Traces.** The isomorphism carries the normalised traces to one another. -/
theorem normalizedTrace_towerEquiv [NeZero n] (a : TensorTower n) :
    LocalObservables.normalizedTrace (towerEquiv n a) = tr a := by
  obtain ⟨T, x, rfl⟩ := TensorTower.exists_of a
  rw [towerEquiv_of, LocalObservables.normalizedTrace_of, opMatrix_locEquiv]
  rfl

/-- **Local subalgebras.** The isomorphism carries the subalgebras of a finite set of sites to one
another. -/
theorem towerEquiv_mem_supportedOn_iff (a : TensorTower n) :
    towerEquiv n a ∈ LocalObservables.supportedOn T ↔ a ∈ loc n T := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(locEquiv n T).symm x, (towerEquiv n).injective ?_⟩
    refine (towerEquiv_of _).trans (Eq.trans ?_ hx)
    exact congrArg (LocalObservables.of T) ((locEquiv n T).apply_symm_apply x)
  · rintro ⟨x, rfl⟩
    exact ⟨locEquiv n T x, rfl⟩

end Published3.Links.SpinSystem
