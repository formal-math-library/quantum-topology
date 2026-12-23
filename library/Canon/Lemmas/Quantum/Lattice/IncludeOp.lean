/-
The inclusions of finite volumes and the local net of one volume.
-/
import Canon.Lemmas.LatticeDynamics.EmbeddedNet
import Canon.Quantum.Lattice.Interaction

/-!
# Operators of sub-volumes

`includeOp` is the star homomorphism embedding the operators of a set of sites, and inside one
volume the operators of the sets of sites of the ambient space form a local net.

* `Quantum.Lattice.includeHom`: `includeOp` as a homomorphism of star algebras.
* `Quantum.Lattice.volumeNet`: the net of a volume.
* `Quantum.Lattice.exists_eq_includeOp`: members of the net are included operators.
-/

open LatticeDynamics

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The inclusion of the sites of `X` into those of `Λ`. -/
def siteInclusion {X Λ : Finset V} (h : X ⊆ Λ) : ↥X ↪ ↥Λ :=
  ⟨fun i => ⟨i.1, h i.2⟩, fun _ _ e => Subtype.ext (Subtype.mk.inj e)⟩

/-- `includeOp` as a homomorphism of star algebras. -/
noncomputable def includeHom {X Λ : Finset V} (h : X ⊆ Λ) : VolumeOp d X →⋆ₐ[ℂ] VolumeOp d Λ :=
  embedOperator (fun y : ↥Λ => Fin (d y.1)) (siteInclusion h)

/-- The homomorphism is `includeOp`. -/
@[simp]
theorem includeHom_apply {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X) :
    includeHom h a = includeOp h a := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  refine (toEuclideanCLM_symm_embedOperator (fun y : ↥Λ => Fin (d y.1)) (siteInclusion h) a).trans
    ?_
  rw [includeOp, localOpOn, StarAlgEquiv.symm_apply_apply]
  ext u v
  simp only [Matrix.of_apply]
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, siteInclusion]
  refine imp_congr_left (not_congr ⟨?_, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩)
  rintro ⟨j, rfl⟩
  exact j.2

variable (d) in
/-- The operators of a volume acting only on the sites in a set of the ambient space. -/
noncomputable def volumeNet (Λ : Finset V) (S : Finset V) : StarSubalgebra ℂ (VolumeOp d Λ) :=
  operatorNet ↥Λ (fun y => Fin (d y.1)) ({i | (i : V) ∈ S} : Finset ↥Λ)

/-- Included operators act on their sites. -/
theorem includeOp_mem_volumeNet {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X) :
    includeOp h a ∈ volumeNet d Λ X :=
  mem_operatorNet.2 ⟨_, rfl⟩

/-- An operator on a set of sites inside the volume is an included operator. -/
theorem exists_eq_includeOp {S Λ : Finset V} (h : S ⊆ Λ) {O : VolumeOp d Λ}
    (hO : O ∈ volumeNet d Λ S) : ∃ a, O = includeOp h a := by
  obtain ⟨M, rfl⟩ := mem_operatorNet.1 hO
  let e : (∀ x : ↥S, Fin (d x.1)) → ∀ i : ({i | (i : V) ∈ S} : Finset ↥Λ), Fin (d i.1.1) :=
    fun u i => u ⟨i.1.1, (Finset.mem_filter.1 i.2).2⟩
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (M.submatrix e e), ?_⟩
  rw [includeOp, StarAlgEquiv.symm_apply_apply]
  rfl

/-- The net of a volume is a local net. -/
theorem isLocalNet_volumeNet (Λ : Finset V) : IsLocalNet (volumeNet d Λ) := by
  have hP := isLocalNet_operatorNet (X := ↥Λ) (L := fun y => Fin (d y.1))
  refine ⟨fun S T hST => hP.mono fun i hi => ?_, fun S T hST a ha b hb => hP.commute ?_ a ha b hb,
    fun S => hP.isClosed _, fun x => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hST hi
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact Finset.disjoint_left.1 hST hi hi'
  by_cases hx : x ∈ Λ
  · obtain ⟨G, hne, hG, hav⟩ := hP.exists_twirl ⟨x, hx⟩
    refine ⟨G, hne, fun u hu => ⟨(hG u hu).1, ?_⟩, fun S a ha => ?_⟩
    · have h : ({i | (i : V) ∈ ({x} : Finset V)} : Finset ↥Λ) = {⟨x, hx⟩} := by
        ext i
        simp [Subtype.ext_iff]
      rw [volumeNet, h]
      exact (hG u hu).2
    · have h : ({i | (i : V) ∈ S.erase x} : Finset ↥Λ) =
          ({i | (i : V) ∈ S} : Finset ↥Λ).erase ⟨x, hx⟩ := by
        ext i
        simp [Subtype.ext_iff]
      rw [volumeNet, h]
      exact hav _ a ha
  · refine ⟨{1}, Finset.singleton_nonempty _, fun u hu => ?_, fun S a ha => ?_⟩
    · rw [Finset.mem_singleton.1 hu]
      exact ⟨one_mem _, one_mem _⟩
    · have h : ({i | (i : V) ∈ S.erase x} : Finset ↥Λ) = ({i | (i : V) ∈ S} : Finset ↥Λ) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_iff_right_iff_imp]
        exact fun _ hi => hx (hi ▸ i.2)
      rw [volumeNet, h, Finset.card_singleton, Finset.sum_singleton, star_one, one_mul, mul_one,
        Nat.cast_one, inv_one, one_smul]
      exact ha

end Quantum.Lattice
