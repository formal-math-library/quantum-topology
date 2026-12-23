import Canon.Lemmas.Links3.Proofs.StableMappingClass.AbelianisedTorelli
import Canon.Lemmas.Links3.Proofs.StableMappingClass.BoundingPair
import Canon.Lemmas.Links3.Proofs.Surface.SeparatingTwist
import Canon.Lemmas.Links3.Surface.BoundingPairMap
import Canon.Lemmas.Links3.Surface.SubsurfaceExtension
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration
import Canon.Published3.Surface.TorelliGenerators

/-!
# Generators of the Torelli group

The proofs about the Torelli group of a surface with one boundary circle use the separating twists
about single handles and the bounding pair maps of neighbouring handles, for the standard curves.
The official generators are the separating twists and the bounding pair maps for all curves. They
contain the conjugates of the first ones by the mapping classes of the surface, and both these
conjugates and the official generators generate the Torelli group.

## Main results

* `Published3.Links.TorelliSeeds.conj_mem_torelliGenerators`: the conjugates are generators.
* `Published3.Links.TorelliSeeds.closure_torelliGenerators`: the official generators generate.
* `Published3.Links.TorelliSeeds.closure_conj_torelliSeeds`: the conjugates generate the same group.
-/

open FreeGroup (of)
open StableMappingClass StableMappingClass.Torelli
open Published3.Links.SymplecticAction Published3.BoundaryAut
open scoped commutatorElement

namespace Published3.Links.TorelliSeeds

variable {g : ℕ}

/-- The twist of the proofs about a single handle is the official one. -/
theorem stabilizerEquiv_sepTwist {i : ℕ} (h : i < g) (e : Fin 1 ↪o Fin g) (he : (e 0 : ℕ) = i) :
    (stabilizerEquiv g (sepTwist i (i + 1) h)).1 = subsurfaceTwist e := by
  refine (SeparatingTwist.congr_sepTwist i (i + 1) h).trans ?_
  have key : ∀ (k : ℕ) (e' : Fin k ↪o Fin g) (_ : k = 1) (_ : ∀ j, (e' j : ℕ) = i + j),
      subsurfaceTwist e' = subsurfaceTwist e := by
    rintro _ e' rfl h'
    refine congrArg subsurfaceTwist (DFunLike.ext _ _ fun j => Fin.ext ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (h' 0).trans he.symm
  exact key _ _ (Nat.add_sub_cancel_left ..) fun _ => rfl

/-- The conjugates of the generators of the proofs are official generators. -/
theorem conj_mem_torelliGenerators (φ : BoundaryAut g) {x : Surface.Johnson.wordStabilizer g}
    (hx : x ∈ torelliSeeds g) : (φ * stabilizerEquiv g x * φ⁻¹).1 ∈ torelliGenerators g := by
  obtain ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ := hx
  · refine Or.inr ⟨φ, ⟨i, by omega⟩, ⟨i + 1, h⟩, Fin.mk_lt_mk.2 i.lt_succ_self, ?_⟩
    rw [BoundingPair.stabilizerEquiv_bpMap ⟨i, by omega⟩ ⟨i + 1, h⟩, boundingPairMap,
      boundingPairMap, one_mul, inv_one, mul_one]
  · let e : Fin 1 ↪o Fin g := OrderEmbedding.ofStrictMono (fun _ => ⟨i, h⟩)
      (Subsingleton.strictMono _)
    refine Or.inl ⟨φ, 1, e, one_pos, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, stabilizerEquiv_sepTwist h e rfl, Subgroup.coe_inv]

/-- The conjugates generate the normal subgroup that the generators of the proofs generate. -/
theorem mem_closure {y : Surface.Johnson.wordStabilizer g}
    (hy : y ∈ Subgroup.normalClosure (torelliSeeds g)) : (stabilizerEquiv g y).1 ∈ Subgroup.closure
      {t | ∃ φ : BoundaryAut g, ∃ x ∈ torelliSeeds g, t = (φ * stabilizerEquiv g x * φ⁻¹).1} := by
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, hx, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hc
    exact Subgroup.subset_closure ⟨stabilizerEquiv g c, x, hx, by rw [map_mul, map_mul, map_inv]⟩
  | one => simp
  | mul x y _ _ hx hy => simpa using mul_mem hx hy
  | inv x _ hx => simpa using hx

/-- The conjugates generate the Torelli group. -/
theorem torelli_le_closure (g : ℕ) : torelli g ≤ Subgroup.closure
    {t | ∃ φ : BoundaryAut g, ∃ x ∈ torelliSeeds g, t = (φ * stabilizerEquiv g x * φ⁻¹).1} := by
  intro t ht
  obtain ⟨α, rfl⟩ := (MulAut.congr (AbelianisedTorelli.rename g)).surjective t
  have hα := (AbelianisedTorelli.congr_mem_torelli_iff α).1 ht
  have h : AbelianisedTorelli.rename g = relabel g := MulEquiv.toMonoidHom_injective <|
    FreeGroup.ext_hom _ _ fun x => by rcases x with i | i <;> rfl
  rw [h]
  exact mem_closure (y := ⟨α, hα.1⟩)
    (ker_wordAction_le inferInstance Subgroup.subset_normalClosure hα.2)

/-- The official generators lie in the Torelli group. -/
theorem torelliGenerators_subset (g : ℕ) : torelliGenerators g ⊆ torelli g := by
  rintro t (⟨φ, k, e, -, rfl⟩ | ⟨φ, p, h, -, rfl⟩)
  · refine conj_mem_torelli φ
      (stabilise_mem_torelli e ⟨MulAction.mem_stabilizer_iff.2 ?_, fun x => ?_⟩)
    · change MulAut.conj _ _ = _
      rw [MulAut.conj_apply, mul_inv_cancel_right]
    · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · exact boundingPairMap_mem_torelli φ p h

/-- **Powell's theorem.** The official generators generate the Torelli group. -/
theorem closure_torelliGenerators (g : ℕ) :
    Subgroup.closure (torelliGenerators g) = torelli g :=
  le_antisymm ((Subgroup.closure_le _).2 (torelliGenerators_subset g)) <|
    (torelli_le_closure g).trans <| Subgroup.closure_mono <| by
      rintro _ ⟨φ, x, hx, rfl⟩
      exact conj_mem_torelliGenerators φ hx

/-- The conjugates of the generators of the proofs generate the same group. -/
theorem closure_conj_torelliSeeds (g : ℕ) : Subgroup.closure
    {t | ∃ φ : BoundaryAut g, ∃ x ∈ torelliSeeds g, t = (φ * stabilizerEquiv g x * φ⁻¹).1} =
      Subgroup.closure (torelliGenerators g) :=
  le_antisymm (Subgroup.closure_mono (by
    rintro _ ⟨φ, x, hx, rfl⟩
    exact conj_mem_torelliGenerators φ hx))
    ((closure_torelliGenerators g).trans_le (torelli_le_closure g))

end Published3.Links.TorelliSeeds
