/-
Relative homology of an open set with finitely many cocores added.
-/
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.SingularHomology.PairExcision

/-!
# Adding cocores to an open set

Let an open set `A` and a set `A'` containing it differ inside
disjoint open tubes `ℝⁿ × F` of `A'`, where it is the axes `{0} × F`, with `F` contractible, as
happens when a sublevel set of a flow grows past critical points of index `n`.  Excision to the tubes and the projection of a tube
to `ℝⁿ` show that the relative homology of `(A', A)` is free on the tubes in degree `n` and zero
in the other degrees.

## Main results

* `AlgebraicTopology.relativeHomology.exists_generator_tube`: the class of one tube.
* `AlgebraicTopology.relativeHomology.exists_basis_tubes`: the basis in degree `n` by the tubes.
* `AlgebraicTopology.relativeHomology.isZero_tubes`: the vanishing in the other degrees.
-/

open CategoryTheory Limits Set Function

namespace AlgebraicTopology.relativeHomology

universe v

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] {F : Type} [TopologicalSpace F]
  [ContractibleSpace F] {n : ℕ}

/-- The projection of a product with a contractible space to the first factor, as a homotopy
equivalence. -/
private noncomputable def fstEquiv (E : Type) [TopologicalSpace E] :
    ContinuousMap.HomotopyEquiv (E × F) E :=
  ((ContinuousMap.HomotopyEquiv.refl E).prodCongr (ContractibleSpace.hequiv F Unit).some).trans
    (Homeomorph.prodPUnit E).toHomotopyEquiv

/-- A tube modulo its complement of the core has the local homology of `ℝⁿ` at the origin. -/
theorem nonempty_iso_tube (e : C((Fin n → ℝ) × F, X)) (he : Topology.IsOpenEmbedding e)
    {V : Set X} (hV : V = e '' {p | p.1 ≠ 0}) (h : V ⊆ range e) (k : ℕ) :
    Nonempty (relativeHomology R (range e) V h k ≅
      relativeHomology R (univ : Set (Fin n → ℝ)) {0}ᶜ (subset_univ _) k) := by
  subst hV
  let P : Set ((Fin n → ℝ) × F) := {p | p.1 ≠ 0}
  have h₁ : IsIso (relativeHomology.map R e (subset_univ P) h
      (fun p _ => mem_range_self p) (mapsTo_image e P) k) := by
    refine isIso_map_of_quasiIso R _ _ h _ _ ?_ ?_ k
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        ((Homeomorph.Set.univ _).trans he.isEmbedding.toHomeomorph).toHomotopyEquiv
        fun _ => Subtype.ext rfl
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        (he.isEmbedding.homeomorphImage P).toHomotopyEquiv fun _ => Subtype.ext rfl
  let fst : C((Fin n → ℝ) × F, Fin n → ℝ) := ⟨Prod.fst, continuous_fst⟩
  let eP : ↥P ≃ₜ ↥({0}ᶜ : Set (Fin n → ℝ)) × F :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₂ : IsIso (relativeHomology.map R fst (subset_univ P)
      (subset_univ ({0}ᶜ : Set (Fin n → ℝ))) (mapsTo_univ _ _) (fun _ hp => hp) k) := by
    refine isIso_map_of_quasiIso R _ _ _ _ _ ?_ ?_ k
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        ((Homeomorph.Set.univ _).toHomotopyEquiv.trans ((fstEquiv (Fin n → ℝ)).trans
          (Homeomorph.Set.univ _).symm.toHomotopyEquiv)) fun _ => rfl
    · exact quasiIso_singularChainMap_of_homotopyEquiv R _
        (eP.toHomotopyEquiv.trans (fstEquiv _)) fun _ => rfl
  exact ⟨(asIso (relativeHomology.map R e (subset_univ P) h (fun p _ => mem_range_self p)
    (mapsTo_image e P) k)).symm ≪≫ asIso (relativeHomology.map R fst (subset_univ P)
      (subset_univ ({0}ᶜ : Set (Fin n → ℝ))) (mapsTo_univ _ _) (fun _ hp => hp) k)⟩

/-- A tube has a generator of its homology modulo the complement of the core. -/
theorem exists_generator_tube (e : C((Fin n → ℝ) × F, X)) (he : Topology.IsOpenEmbedding e) :
    ∃ g : relativeHomology R (range e) (e '' {p | p.1 ≠ 0}) (image_subset_range _ _) n,
      Function.Bijective fun r : R => r • g := by
  obtain ⟨c⟩ := nonempty_linearEquiv_pi_compl_zero R n
  obtain ⟨E⟩ := nonempty_iso_tube R e he rfl (image_subset_range _ _) n
  refine ⟨(c.trans E.toLinearEquiv.symm) 1, ?_⟩
  have : (fun r : R => r • (c.trans E.toLinearEquiv.symm) 1) = c.trans E.toLinearEquiv.symm :=
    funext fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  rw [this]
  exact (c.trans E.toLinearEquiv.symm).bijective

variable {ι : Type*} {A A' : Set X} (h : A ⊆ A') (e : ι → C((Fin n → ℝ) × F, X))
  (hA : IsOpen A) (he : ∀ i, Topology.IsOpenEmbedding (e i)) (hsub : ∀ i, range (e i) ⊆ A')
  (hmem : ∀ i p, e i p ∈ A ↔ p.1 ≠ 0) (hdisj : Pairwise (Disjoint on fun i => range (e i)))
  (hdiff : A' \ A ⊆ ⋃ i, range (e i))
include hA he hsub hmem hdiff

omit [ContractibleSpace F] in
/-- Excision reduces the pair to the tubes. -/
private theorem isIso_map_iUnion_tubes (k : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X)
      (iUnion_mono fun _ => image_subset_range _ _ :
        (⋃ i, e i '' {p | p.1 ≠ 0}) ⊆ ⋃ i, range (e i)) h
      (iUnion_subset hsub) (iUnion_subset fun i => by
        rintro _ ⟨p, hp, rfl⟩
        exact (hmem i p).2 hp) k) := by
  set T := ⋃ i, range (e i) with hT
  have hTo : IsOpen T := isOpen_iUnion fun i => (he i).isOpen_range
  have hTA : T ⊆ A' := iUnion_subset hsub
  have e₁ : T = A' \ (A' \ T) := (sdiff_sdiff_cancel_left hTA).symm
  have e₂ : (⋃ i, e i '' {p | p.1 ≠ 0}) = A \ (A' \ T) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(hmem i p).2 hp, fun hx' => hx'.2 (mem_iUnion.2 ⟨i, p, rfl⟩)⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (not_not.1 fun hT' => hx.2 ⟨h hx.1, hT'⟩ : x ∈ T)
      exact mem_iUnion.2 ⟨i, p, (hmem i p).1 hx.1, rfl⟩
  have hclos : closure (A' \ T) ∩ A' ⊆ A := fun x hx => by
    by_contra hxA
    exact (closure_minimal (fun y hy => hy.2) hTo.isClosed_compl hx.1) (hdiff ⟨hx.2, hxA⟩)
  exact isIso_map_excision' R h (iUnion_mono fun i => image_subset_range _ _) e₁ e₂ hA hclos
    inter_subset_left _ _ k

include hdisj

omit [ContractibleSpace F] in
/-- **The relative homology of added cocores is free on them in degree `n`**: the images of
generators of the tubes form a basis. -/
theorem exists_basis_tubes
    (g : ∀ i, relativeHomology R (range (e i)) (e i '' {p | p.1 ≠ 0}) (image_subset_range _ _) n)
    (hg : ∀ i, Function.Bijective fun r : R => r • g i) :
    ∃ b : Module.Basis ι R (relativeHomology R A' A h n),
      ∀ i, b i = (relativeHomology.map R (ContinuousMap.id X) (image_subset_range _ _) h (hsub i)
        (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := hx
          exact (hmem i p).2 hp) n).hom (g i) := by
  classical
  have := isIso_map_iUnion_tubes R h e hA he hsub hmem hdiff n
  refine ⟨(iUnionBasis R (fun i => range (e i)) (fun i => e i '' {p | p.1 ≠ 0})
    (fun i => image_subset_range _ _) hdisj
    (fun i => ⟨range (e i), (he i).isOpen_range,
      inter_eq_left.2 (subset_iUnion (fun j => range (e j)) i)⟩) n g hg).map
    (asIso (relativeHomology.map R (ContinuousMap.id X) _ h _ _ n)).toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, iUnionBasis_apply]
  exact congrArg (fun f => f.hom (g i))
    (relativeHomology.map_id_comp_map_id R (image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _) h _ _ _ _ _ _ n)

/-- **The relative homology of added cocores vanishes outside degree `n`.** -/
theorem isZero_tubes {k : ℕ} (hk : k ≠ n) : IsZero (relativeHomology R A' A h k) := by
  have := isIso_map_iUnion_tubes R h e hA he hsub hmem hdiff k
  let E := asIso (relativeHomology.map R (ContinuousMap.id X)
    (iUnion_mono fun _ => image_subset_range _ _ :
      (⋃ i, e i '' {p | p.1 ≠ 0}) ⊆ ⋃ i, range (e i)) h (iUnion_subset hsub)
    (iUnion_subset fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact (hmem i p).2 hp) k)
  have hs := fun i => ModuleCat.subsingleton_of_isZero ((isZero_pi_compl_zero R hk).of_iso
    (nonempty_iso_tube R (e i) (he i) rfl (image_subset_range _ _) k).some)
  have := subsingleton_iUnion R (fun i => range (e i)) (fun i => e i '' {p | p.1 ≠ 0})
    (fun i => image_subset_range _ _) hdisj
    (fun i => ⟨range (e i), (he i).isOpen_range,
      inter_eq_left.2 (subset_iUnion (fun j => range (e j)) i)⟩) k hs
  exact (ModuleCat.isZero_of_subsingleton _).of_iso E.symm

end AlgebraicTopology.relativeHomology
