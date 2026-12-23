import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Families
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Invariance

/-!
# The intersection number does not depend on the isotopy

Two isotopies which move the first handlebody of a splitting pair into general position are
joined by running one backwards and then the other forwards. The count of the meetings with the
second handlebody is constant along this family, so both isotopies give one intersection number.

## Main results

* `Canon.CassonHeegaard.IsSplittingPair.eq_of_hasIntersectionNumber`
* `Canon.CassonHeegaard.IsSplittingPair.intersectionNumber_eq`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {f f' h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {u v : SUTwoTuple (Fin g)}

/-- A sign depends only on the map near an irreducible tuple, where all tuples are irreducible. -/
theorem HasLocalSign.congr_left {s : ℤ} (hs : HasLocalSign f h u v s) (hu : IsIrreducibleTuple u)
    (he : ∀ x, IsIrreducibleTuple x → f' x = f x) : HasLocalSign f' h u v s := by
  have hD : differentialMatrix f' u = differentialMatrix f u := by
    ext r c
    have h0 : update u c.1 (u c.1 * oneParameter c.2 0) = u := by simp [oneParameter_zero]
    exact congrFun (velocity_congr (((hasTangents_update u c.1 c.2).eventually_isIrreducible
      (h0.symm ▸ hu)).mono fun t ht => he _ ht)) r
  unfold HasLocalSign IsTangentAt at hs ⊢
  obtain ⟨hm, ⟨⟨⟨F, hF, hFf⟩, hf⟩, hh⟩, hsign⟩ := hs
  rw [hD, he u hu]
  refine ⟨hm, ⟨⟨⟨F, hF, ?_⟩, hf⟩, hh⟩, hsign⟩
  filter_upwards [hFf, (isOpen_setOf_isIrreducibleTuple _).mem_nhds hu] with x hx hxi
  rw [hx, he x hxi]

variable {Φ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} {n k : ℤ}

/-- An intersection number is the sign of homology times a count of meetings of any map that
agrees with the moved restriction at irreducible tuples. -/
theorem HasIntersectionNumber.exists_hasClassSum (H : HasIntersectionNumber wU wV Φ n)
    (he : ∀ x, IsIrreducibleTuple x → f x = Φ 1 (restriction wU x)) :
    ∃ m, HasClassSum f (restriction wV) (irreduciblePairs g) m ∧
      n = (homologyMatrix wU wV).det.sign * m := by
  obtain ⟨-, -, -, R, s, hR, hex, rfl⟩ := H
  refine ⟨_, ⟨R, s, fun p hp => ?_, fun u v hp e => ?_, rfl⟩, rfl⟩
  · obtain ⟨hu, hv, hs⟩ := hR p hp
    exact ⟨⟨hu, hv⟩, hs.congr_left hu he⟩
  · exact hex u v hp.1 hp.2 ((he u hp.1).symm.trans e)

/-- All isotopies give a splitting pair one intersection number. -/
theorem IsSplittingPair.eq_of_hasIntersectionNumber (h : IsSplittingPair wU wV)
    (H : HasIntersectionNumber wU wV Φ n) (H' : HasIntersectionNumber wU wV Ψ k) : n = k := by
  have hΦ : IsEquivariantIsotopy Φ := H.2.1
  have hΨ : IsEquivariantIsotopy Ψ := H'.2.1
  have hx : ∀ x, IsIrreducibleTuple x → restriction wU x ∈ surfaceRepresentations g :=
    fun x hx => h.handlebodyImage_left_subset ⟨x, hx, rfl⟩
  obtain ⟨a, ha, rfl⟩ := H.exists_hasClassSum
    (f := fun x => Ψ 0 (Φ (1 - 0) (restriction wU x))) fun x hx' => by
      rw [sub_zero, hΨ.zero _ ((hΦ.bijOn 1).mapsTo (hx x hx'))]
  obtain ⟨b, hb, rfl⟩ := H'.exists_hasClassSum
    (f := fun x => Ψ 1 (Φ (1 - 1) (restriction wU x))) fun x hx' => by
      rw [sub_self, hΦ.zero _ (hx x hx')]
  congr 1
  exact (((isEquivariantFamily_restriction h.handlebodyImage_left_subset).comp_isotopy hΦ
    (τ := fun t => 1 - t) (contDiff_const.sub contDiff_id)).comp_isotopy hΨ
      (τ := id) contDiff_id).classSum_eq
    (isEquivariantFamily_restriction h.handlebodyImage_right_subset) isOpen_irreduciblePairs
    (fun p hp k => conjugate_mem_irreduciblePairs hp k) (fun p hp => hp)
    (h.isCompact_isotopy_meetings hΦ hΨ) ha hb

/-- The intersection number of a splitting pair is the one given by any isotopy. -/
theorem IsSplittingPair.intersectionNumber_eq (h : IsSplittingPair wU wV)
    (H : HasIntersectionNumber wU wV Φ n) : intersectionNumber wU wV = n := by
  classical
  have hex : ∃ m Ψ, HasIntersectionNumber wU wV Ψ m := ⟨n, Φ, H⟩
  rw [intersectionNumber, dif_pos hex]
  obtain ⟨Ψ, hΨ⟩ := hex.choose_spec
  exact h.eq_of_hasIntersectionNumber hΨ H

end Canon.CassonHeegaard

end
