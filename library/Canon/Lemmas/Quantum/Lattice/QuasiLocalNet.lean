/-
The local net of a quasi-local algebra.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The net of a quasi-local algebra

The images of the local algebras in a quasi-local algebra form a local net with dense union, and
the embeddings of the local algebras are isometric.

* `Quantum.Lattice.localRange`: the image of the operators of a finite volume.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isLocalNet_localRange`: these images form a local net.
-/

open LatticeDynamics

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The images of the local algebras in `A`. -/
noncomputable def localRange (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (S : Finset V) :
    StarSubalgebra ℂ A :=
  (ι S).range

/-- The image of a local operator is in the image of its volume. -/
theorem apply_mem_localRange (X : Finset V) (a : VolumeOp d X) : ι X a ∈ localRange ι X :=
  ⟨a, rfl⟩

/-- A signed permutation of the states of a one-point image is an embedded one. -/
theorem exists_signedPerm_eq_embedOperator {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (L : Y → Type*) [∀ y, Fintype (L y)] [∀ y, DecidableEq (L y)] (f : X ↪ Y)
    (S : Finset X) {T : Finset Y} (hT : S.map f = T) (σ : Equiv.Perm (∀ i : T, L i))
    (ε : (∀ i : T, L i) → ℤˣ) :
    ∃ m ∈ signedPermSet (∀ i : S, L (f i)), localOpOn T (signedPermMatrix σ ε) =
      embedOperator L f (localOpHom (L := fun x => L (f x)) S m) := by
  subst hT
  let c := configEquiv L f S
  refine ⟨_, mem_signedPermSet (c.trans (σ.trans c.symm)) (fun u => ε (c u)), ?_⟩
  rw [localOpHom_apply, embedOperator_localOpOn]
  congr 1
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, signedPermMatrix, Matrix.of_apply]
  simp [c, Equiv.trans_apply]

namespace IsQuasiLocalAlgebra

variable (hι : IsQuasiLocalAlgebra d ι)
include hι

/-- The embeddings of the local algebras are isometric. -/
theorem norm_apply (X : Finset V) (a : VolumeOp d X) : ‖ι X a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map (ι X) (hι.injective X) a

/-- The images of the local algebras grow with the volume. -/
theorem monotone_localRange : Monotone (localRange ι) := by
  rintro S T h _ ⟨a, rfl⟩
  exact ⟨includeOp h a, hι.apply_includeOp h a⟩

/-- The images of disjoint volumes commute. -/
theorem commute_apply {S T : Finset V} (h : Disjoint S T) (a : VolumeOp d S) (b : VolumeOp d T) :
    Commute (ι S a) (ι T b) := by
  rw [← hι.apply_includeOp Finset.subset_union_left a (Λ := S ∪ T),
    ← hι.apply_includeOp Finset.subset_union_right b (Λ := S ∪ T)]
  exact ((isLocalNet_volumeNet (S ∪ T)).commute h _ (includeOp_mem_volumeNet _ a) _
    (includeOp_mem_volumeNet _ b)).map (ι (S ∪ T))

/-- The images of the local algebras form a local net. -/
theorem isLocalNet_localRange : IsLocalNet (localRange ι) where
  mono := hι.monotone_localRange
  commute S T h a ha b hb := by
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact hι.commute_apply h a b
  isClosed S :=
    (AddMonoidHomClass.isometry_of_norm (ι S) (hι.norm_apply S)).isClosedEmbedding.isClosed_range
  exists_twirl x := by
    classical
    set S₀ : Finset ↥({x} : Finset V) := {⟨x, Finset.mem_singleton_self x⟩}
    set f₀ := (ι {x}).comp (localOpHom (L := fun y : ↥({x} : Finset V) => Fin (d y.1)) S₀)
    set M := signedPermSet (∀ i : S₀, Fin (d i.1.1))
    refine ⟨M.image f₀, ⟨_, Finset.mem_image_of_mem _ (mem_signedPermSet (Equiv.refl _) 1)⟩,
      Finset.forall_mem_image.2 fun m hm =>
        ⟨Unitary.map_mem f₀ (signedPermSet_group hm hm).1, ⟨_, rfl⟩⟩, ?_⟩
    rintro S _ ⟨a, rfl⟩
    set U := insert x S
    have hxU : {x} ⊆ U := Finset.singleton_subset_iff.2 (Finset.mem_insert_self x S)
    have hSU : S ⊆ U := Finset.subset_insert x S
    have hEU : S.erase x ⊆ U := (Finset.erase_subset x S).trans hSU
    set g := (includeHom (d := d) hxU).comp
      (localOpHom (L := fun y : ↥({x} : Finset V) => Fin (d y.1)) S₀)
    set G := M.image g with hG
    set x' : ↥U := ⟨x, Finset.mem_insert_self x S⟩
    have hfg : M.image f₀ = G.image (ι U) := by
      rw [hG, Finset.image_image]
      refine Finset.image_congr fun m _ => ?_
      simp [f₀, g, hι.apply_includeOp hxU]
    have hset : ({i | (i : V) ∈ ({x} : Finset V)} : Finset ↥U) = {x'} := by
      ext i
      simp [x', Subtype.ext_iff]
    have hunit : ∀ u ∈ G, u ∈ unitary _ ∧ u ∈ operatorNet ↥U (fun y => Fin (d y.1)) {x'} := by
      refine Finset.forall_mem_image.2 fun m hm =>
        ⟨Unitary.map_mem g (signedPermSet_group hm hm).1, ?_⟩
      have h := includeOp_mem_volumeNet hxU
        (localOpHom (L := fun y : ↥({x} : Finset V) => Fin (d y.1)) S₀ m)
      rw [volumeNet, hset, ← includeHom_apply] at h
      exact h
    have hmul : ∀ u ∈ G, ∀ w ∈ G, u * w ∈ G ∧ u * star w ∈ G := by
      simp only [hG, Finset.forall_mem_image, ← map_star, ← map_mul]
      exact fun u hu w hw => ⟨Finset.mem_image_of_mem _ (signedPermSet_group hu hw).2.1,
        Finset.mem_image_of_mem _ (signedPermSet_group hu hw).2.2⟩
    have hperm : ∀ σ ε, localOpOn {x'} (signedPermMatrix σ ε) ∈ G := fun σ ε => by
      obtain ⟨m, hm, he⟩ := exists_signedPerm_eq_embedOperator (fun y : ↥U => Fin (d y.1))
        (siteInclusion hxU) S₀ (T := {x'}) (Finset.map_singleton _ _) σ ε
      rw [he]
      exact Finset.mem_image_of_mem g hm
    have herase : ({i | (i : V) ∈ S.erase x} : Finset ↥U) =
        ({i | (i : V) ∈ S} : Finset ↥U).erase x' := by
      ext i
      simp [x', Subtype.ext_iff]
    have hb := twirl_mem_operatorNet hunit hmul hperm (includeOp_mem_volumeNet hSU a)
    rw [← herase] at hb
    obtain ⟨b, hb⟩ := exists_eq_includeOp hEU hb
    refine ⟨b, ?_⟩
    rw [hfg, Finset.card_image_of_injective _ (hι.injective U),
      Finset.sum_image fun _ _ _ _ h => hι.injective U h]
    change ι _ b = _
    rw [← hι.apply_includeOp hEU b, ← hb, map_smul, map_sum]
    simp [← map_star, hι.apply_includeOp hSU a]

end IsQuasiLocalAlgebra

end Quantum.Lattice
