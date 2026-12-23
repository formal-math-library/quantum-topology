import Canon.Lemmas.MainEquivalence.Groups.Isogeny
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Mathlib.Algebra.Lie.Sl2

/-!
# Homomorphisms of a pinned group and their lifts along isogenies

A homomorphism from a pinned connected reductive group to another affine group is determined by its
values on the torus and the vectors of the pinning. It lifts along a homomorphism that is bijective
on Lie algebras as soon as its restriction to the torus does.

## Main results

* `MainEquivalence.bialgHom_ext_pinning`: uniqueness of homomorphisms.
* `MainEquivalence.exists_comp_eq_of_bijective_map`: lifts.
-/

noncomputable section

open HopfAlgebra RootPairing

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The differential on the Lie algebra of a torus. -/
theorem map_torusLie_eq (φ : H →ₐc[k] AddMonoidAlgebra k X) (Φ : A →ₐc[k] H) (l : X →+ k) :
    PointDerivation.map Φ (torusLie φ l) = torusLie (φ.comp Φ) l :=
  PointDerivation.ext fun a ↦ by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, BialgHom.comp_apply]

/-- The differential of a torus mapped to another one. -/
theorem torusLie_mapDomainBialgHom_comp {Y : Type u} [AddCommGroup Y] (f : X →+ Y)
    (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : Y →+ k) :
    torusLie ((AddMonoidAlgebra.mapDomainBialgHom k f).comp φ) l = torusLie φ (l.comp f) :=
  PointDerivation.ext fun a ↦ by
    rw [toForm_torusLie, toForm_torusLie]
    exact characterForm_mapDomainBialgHom f l _

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Φ Ψ : A →ₐc[k] H}

/-- A homomorphism from a group with a frame is determined by the torus and the vectors. -/
theorem bialgHom_ext_frame [Algebra.FiniteType k H] {ι Y : Type u} [AddCommGroup Y]
    {R : RootDatum ι X Y} {b : R.Base} {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (T : TriangularFrame φ b)
    (ht : ∀ l, PointDerivation.map Φ (torusLie φ l) = PointDerivation.map Ψ (torusLie φ l))
    (he : ∀ i, PointDerivation.map Φ (T.e i) = PointDerivation.map Ψ (T.e i))
    (hf : ∀ i, PointDerivation.map Φ (T.f i) = PointDerivation.map Ψ (T.f i)) : Φ = Ψ := by
  have h : ∀ s, PointDerivation.map Φ (Sum.elim (torusLie φ) (Sum.elim T.e T.f) s) =
      PointDerivation.map Ψ (Sum.elim (torusLie φ) (Sum.elim T.e T.f) s) := by
    rintro (l | i | i)
    · exact ht l
    · exact he i
    · exact hf i
  exact eq_of_forall_toForm_eq _ _ T.lieSpan_generators
    (fun s a ↦ by rw [← PointDerivation.toForm_map, h]) fun _ _ ↦
      (PointDerivation.toForm_map _ _ _).symm

variable [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}

/-- **A homomorphism from a pinned group is determined by the torus and the pinning vectors.** -/
theorem bialgHom_ext_pinning [Algebra.FiniteType k A] (hH : IsReductive k H)
    (ht : ∀ l, PointDerivation.map Φ (torusLie P.torus l) =
      PointDerivation.map Ψ (torusLie P.torus l))
    (he : ∀ α ∈ P.simpleRoots, PointDerivation.map Φ (P.rootVector α) =
      PointDerivation.map Ψ (P.rootVector α)) : Φ = Ψ := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, b, _, hb, T, hT, -⟩ := exists_triangularFrame hH P
  have hTe (i : b.support) : PointDerivation.map Φ (T.e i) = PointDerivation.map Ψ (T.e i) := by
    rw [hT]
    exact he _ (hb.image_support ▸ Set.mem_image_of_mem _ i.2)
  refine bialgHom_ext_frame T ht hTe fun i ↦ ?_
  set c := corootMap k R i
  have hc : c (R.root i) = 2 := by
    rw [corootMap_apply, root_coroot'_eq_pairing, pairing_same, Int.cast_ofNat]
  have hef : ⁅T.e i, T.f i⁆ = torusLie P.torus c := (T.lie_e_f i i).trans (if_pos rfl)
  have hf : ⁅PointDerivation.map Φ (torusLie P.torus c),
      PointDerivation.map Φ (T.f i) - PointDerivation.map Ψ (T.f i)⁆ =
        (-2 : k) • (PointDerivation.map Φ (T.f i) - PointDerivation.map Ψ (T.f i)) := by
    rw [lie_sub, ← LieHom.map_lie, ht, ← LieHom.map_lie, T.lie_torus_f, hc, map_smul, map_smul,
      smul_sub]
  by_contra h
  have h₂ : IsSl2Triple (PointDerivation.map Φ (torusLie P.torus c))
      (PointDerivation.map Φ (T.e i)) (PointDerivation.map Φ (T.f i)) :=
    { h_ne_zero := fun h0 ↦ by
        rw [h0, zero_lie, eq_comm, smul_eq_zero, sub_eq_zero] at hf
        exact hf.elim (by norm_num) h
      lie_e_f := by rw [← LieHom.map_lie, hef]
      lie_h_e_nsmul := by rw [← LieHom.map_lie, T.lie_torus_e, hc, map_smul, ofNat_smul_eq_nsmul]
      lie_h_f_nsmul := by
        rw [← LieHom.map_lie, T.lie_torus_f, hc, map_smul, neg_smul, ofNat_smul_eq_nsmul] }
  obtain ⟨n, hn⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := h₂)
    { ne_zero := sub_ne_zero.2 h
      lie_h := hf
      lie_e := by rw [lie_sub, ← LieHom.map_lie, hTe, ← LieHom.map_lie, hef, ht, sub_self] }
  have : ((n + 2 : ℕ) : k) = 0 := by push_cast; rw [← hn]; norm_num
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

/-- **Lifts along isogenies.** A homomorphism from a pinned group to `Spec B` lifts along a
homomorphism to `Spec B` which is bijective on Lie algebras if it does so on the torus. -/
theorem exists_comp_eq_of_bijective_map (hH : IsReductive k H) {φ : B →ₐc[k] A}
    (hφ : Function.Bijective (PointDerivation.map φ)) {h : B →ₐc[k] H}
    {ψ : A →ₐc[k] AddMonoidAlgebra k X} (hψ : ψ.comp φ = P.torus.comp h) :
    ∃ δ : A →ₐc[k] H, δ.comp φ = h ∧ P.torus.comp δ = ψ := by
  classical
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, b, _, -, T, -, -⟩ := exists_triangularFrame hH P
  have hl (l : X →+ k) : PointDerivation.map φ (torusLie ψ l) =
      PointDerivation.map h (torusLie P.torus l) := by
    rw [map_torusLie_eq, map_torusLie_eq, hψ]
  choose e he using fun i ↦ hφ.2 (PointDerivation.map h (T.e i))
  choose f hf using fun i ↦ hφ.2 (PointDerivation.map h (T.f i))
  obtain ⟨δ, ⟨hδ, hδe, hδf⟩, -⟩ := existsUnique_bialgHom hH T ψ e f
    (fun l i ↦ hφ.1 <| by
      rw [LieHom.map_lie, hl, he, ← LieHom.map_lie, T.lie_torus_e, map_smul, map_smul, he])
    (fun l i ↦ hφ.1 <| by
      rw [LieHom.map_lie, hl, hf, ← LieHom.map_lie, T.lie_torus_f, map_smul, map_smul, hf])
    (fun i j ↦ hφ.1 <| by
      rw [LieHom.map_lie, he, hf, ← LieHom.map_lie, T.lie_e_f]
      split_ifs
      · exact (hl _).symm
      · rw [map_zero, map_zero])
  refine ⟨δ, bialgHom_ext_frame T (fun l ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_, hδ⟩
  · rw [HopfAlgebra.map_comp, map_torusLie_eq, hδ, hl]
  · rw [HopfAlgebra.map_comp, hδe, he]
  · rw [HopfAlgebra.map_comp, hδf, hf]

end MainEquivalence

end
