import Canon.Lemmas.Links3.SpinSystem.Volume

/-!
# Moving the sites of an operator

An injection `φ` of sites carries an operator of a finite set `X` of sites to one of the set `φ X`.

* `Published3.SpinSystem.moveSites`: this homomorphism of star algebras.
* `Published3.SpinSystem.opMatrix_moveSites`: its matrix entries.
* `Published3.SpinSystem.inclusion_moveSites`: it commutes with `x ↦ x ⊗ 1`.
* `Published3.SpinSystem.moveSites_surjective`: it is surjective.
-/

open Quantum.Lattice

namespace Published3.SpinSystem

variable {V W : Type*} {d : W → ℕ} (φ : V ↪ W)

/-- The injection from a finite set of sites to its image. -/
def siteMap (X : Finset V) : ↥X ↪ ↥(X.map φ) where
  toFun x := ⟨φ x, Finset.mem_map_of_mem φ x.2⟩
  inj' _ _ h := Subtype.ext (φ.injective (congrArg Subtype.val h))

/-- The injection from a finite set of sites to its image is surjective. -/
theorem siteMap_surjective (X : Finset V) : Function.Surjective (siteMap φ X) := fun y => by
  obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

variable [DecidableEq V] [DecidableEq W]

/-- The operator of the finite set `φ X` of sites that an operator of `X` becomes when the site `x`
is renamed `φ x`. -/
noncomputable def moveSites (X : Finset V) :
    VolumeOp (fun x => d (φ x)) X →⋆ₐ[ℂ] VolumeOp d (X.map φ) :=
  LatticeDynamics.embedOperator (fun y : ↥(X.map φ) => Fin (d y.1)) (siteMap φ X)

/-- The matrix entries of the moved operator are those of the operator at the configurations that
are moved back. -/
theorem opMatrix_moveSites (X : Finset V) (a : VolumeOp (fun x => d (φ x)) X)
    (u v : ∀ y : ↥(X.map φ), Fin (d y)) :
    opMatrix (moveSites φ X a) u v =
      opMatrix a (fun x => u ⟨φ x, Finset.mem_map_of_mem φ x.2⟩)
        fun x => v ⟨φ x, Finset.mem_map_of_mem φ x.2⟩ := by
  refine (congrFun (congrFun (LatticeDynamics.toEuclideanCLM_symm_embedOperator
    (fun y : ↥(X.map φ) => Fin (d y.1)) (siteMap φ X) a) u) v).trans
      (if_pos fun y hy => absurd ?_ hy)
  obtain ⟨x, rfl⟩ := siteMap_surjective φ X y
  exact Finset.mem_map_of_mem _ (Finset.mem_univ x)

/-- Moving the sites commutes with the inclusions `x ↦ x ⊗ 1`. -/
theorem inclusion_moveSites {X Y : Finset V} (h : X ⊆ Y) (a : VolumeOp (fun x => d (φ x)) X) :
    inclusion (Finset.map_subset_map.2 h) (moveSites φ X a) = moveSites φ Y (inclusion h a) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  refine (opMatrix_includeOp (Finset.map_subset_map.2 h) (moveSites φ X a) u v).trans (.trans ?_
    ((opMatrix_moveSites φ Y _ u v).trans (opMatrix_includeOp h a _ _)).symm)
  by_cases hu : ∀ y : ↥(Y.map φ), (y : W) ∉ X.map φ → u y = v y
  · exact (if_pos hu).trans ((opMatrix_moveSites φ X a _ _).trans
      (if_pos fun x hx => hu (siteMap φ Y x) fun hX => hx ((Finset.mem_map' φ).1 hX)).symm)
  · refine (if_neg hu).trans (if_neg fun hu' => hu fun y hy => ?_).symm
    obtain ⟨x, rfl⟩ := siteMap_surjective φ Y y
    exact hu' x fun hX => hy (Finset.mem_map_of_mem φ hX)

/-- Every operator of the image of a finite set of sites is a moved operator. -/
theorem moveSites_surjective (X : Finset V) : Function.Surjective (moveSites (d := d) φ X) :=
  fun b => by
  let e := LatticeDynamics.configEquiv (fun y => Fin (d y)) φ X
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun p q => opMatrix b (e p) (e q)),
    opMatrix_injective (Matrix.ext fun u v => ?_)⟩
  rw [opMatrix_moveSites, opMatrix, StarAlgEquiv.symm_apply_apply]
  exact congrArg₂ (opMatrix b) (e.apply_symm_apply u) (e.apply_symm_apply v)

end Published3.SpinSystem
