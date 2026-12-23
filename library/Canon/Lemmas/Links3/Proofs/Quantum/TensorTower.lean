import Canon.Lemmas.Links3.SpinSystem.LocalObservables
import Canon.Lemmas.TensorTower.Basic

/-!
# The infinite tensor power of a matrix algebra is an algebra of local observables

The tower `TensorTower n` of matrix algebras over the finite sets of natural numbers is the algebra
of local observables of the spin system with `n` levels at each natural number.

* `Published3.Links.TensorTower.localEquiv`: matrices on the configurations of a finite set of sites
  are the operators of these sites.
* `Published3.Links.TensorTower.localEquiv_incl`: this respects the inclusions `x ↦ x ⊗ 1`.
* `Published3.Links.TensorTower.equiv`: the isomorphism of the two algebras.
* `Published3.Links.TensorTower.equiv_of`: it respects the embeddings of the finite sets of sites.
* `Published3.Links.TensorTower.map_loc`: it respects the local algebras.
* `Published3.Links.TensorTower.normalizedTrace_equiv`: it respects the normalised traces.
-/

open Quantum.Lattice

noncomputable section

namespace Published3.Links.TensorTower

variable {n : ℕ} {T T' : Finset ℕ}

/-- A matrix indexed by the configurations of the sites `T` is an operator of these sites. -/
def localEquiv (n : ℕ) (T : Finset ℕ) :
    _root_.TensorTower.Loc n T ≃⋆ₐ[ℂ] VolumeOp (fun _ : ℕ => n) T :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The operator of a matrix `x` multiplies the vectors by `x`. -/
theorem localEquiv_apply (x : _root_.TensorTower.Loc n T)
    (v : EuclideanSpace ℂ (∀ _ : T, Fin n)) (p : ∀ _ : T, Fin n) :
    (localEquiv n T x : VolumeOp (fun _ : ℕ => n) T) v p = ∑ q, x p q * v q :=
  rfl

/-- The matrix of the operator of `x` is `x`. -/
private theorem opMatrix_localEquiv (x : _root_.TensorTower.Loc n T) (p q : ∀ _ : T, Fin n) :
    opMatrix (localEquiv n T x) p q = x p q :=
  congrFun (congrFun (StarAlgEquiv.symm_apply_apply _ x) p) q

/-- The two inclusions `x ↦ x ⊗ 1` in the algebra of a larger set of sites are the same. -/
theorem localEquiv_incl (h : T ⊆ T') (x : _root_.TensorTower.Loc n T) :
    localEquiv n T' (_root_.TensorTower.incl h x) = includeOp h (localEquiv n T x) := by
  refine opMatrix_injective (Matrix.ext fun p q => (opMatrix_localEquiv _ p q).trans
    (Eq.trans ?_ (opMatrix_includeOp h (localEquiv n T x) p q).symm))
  exact if_congr Iff.rfl (opMatrix_localEquiv x _ _).symm rfl

/-- The homomorphism from the infinite tensor power to the local observables. -/
private def toObservables (n : ℕ) : TensorTower n →⋆ₐ[ℂ] LocalObservables (fun _ : ℕ => n) :=
  StarDirectLimit.lift (fun _ _ h => _root_.TensorTower.incl (n := n) h)
    (fun T => (LocalObservables.of T).comp (localEquiv n T).toStarAlgHom) fun _ T' h x =>
      (congrArg (LocalObservables.of T') (localEquiv_incl h x)).trans
        (LocalObservables.of_includeOp h (localEquiv n _ x))

/-- The homomorphism from the local observables to the infinite tensor power. -/
private def ofObservables (n : ℕ) : LocalObservables (fun _ : ℕ => n) →⋆ₐ[ℂ] TensorTower n :=
  LocalObservables.lift
    (fun T => (_root_.TensorTower.of T).comp (localEquiv n T).symm.toStarAlgHom) fun T T' h a => by
      obtain ⟨x, rfl⟩ := (localEquiv n T).surjective a
      refine (congrArg (fun b => _root_.TensorTower.of T' ((localEquiv n T').symm b))
        (localEquiv_incl h x).symm).trans ?_
      exact ((congrArg (_root_.TensorTower.of T') ((localEquiv n T').symm_apply_apply _)).trans
        (_root_.TensorTower.of_incl h x)).trans
          (congrArg (_root_.TensorTower.of T) ((localEquiv n T).symm_apply_apply x).symm)

/-- The infinite tensor power of the algebra of `n × n` matrices is the algebra of local
observables of the spin system with `n` levels at each of the sites `0, 1, 2, …`. -/
def equiv (n : ℕ) : TensorTower n ≃⋆ₐ[ℂ] LocalObservables (fun _ : ℕ => n) :=
  StarAlgEquiv.ofStarAlgHom (toObservables n) (ofObservables n)
    (StarAlgHom.ext fun x => by
      obtain ⟨T, x, rfl⟩ := _root_.TensorTower.exists_of x
      exact congrArg (_root_.TensorTower.of T) ((localEquiv n T).symm_apply_apply x))
    (LocalObservables.hom_ext fun T a =>
      congrArg (LocalObservables.of T) ((localEquiv n T).apply_symm_apply a))

/-- The isomorphism respects the embeddings of the algebras of finite sets of sites. -/
theorem equiv_of (T : Finset ℕ) (x : _root_.TensorTower.Loc n T) :
    equiv n (_root_.TensorTower.of T x) = LocalObservables.of T (localEquiv n T x) :=
  rfl

/-- The isomorphism respects the subalgebras of finite sets of sites. -/
theorem map_loc (n : ℕ) (T : Finset ℕ) :
    (_root_.TensorTower.loc n T).map (equiv n).toStarAlgHom =
      LocalObservables.supportedOn (d := fun _ : ℕ => n) T := by
  ext a
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨localEquiv n T x, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨(localEquiv n T).symm a, rfl⟩,
      congrArg (LocalObservables.of T) ((localEquiv n T).apply_symm_apply a)⟩

/-- The isomorphism respects the normalised traces. -/
theorem normalizedTrace_equiv [NeZero n] (x : TensorTower n) :
    LocalObservables.normalizedTrace (equiv n x) = _root_.TensorTower.tr x := by
  obtain ⟨T, x, rfl⟩ := _root_.TensorTower.exists_of x
  exact (LocalObservables.normalizedTrace_of T (localEquiv n T x)).trans
    (congrArg (· / _) (Finset.sum_congr rfl fun p _ => opMatrix_localEquiv x p p))

end Published3.Links.TensorTower
