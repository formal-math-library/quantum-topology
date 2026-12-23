import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric
import Canon.Lemmas.SharedLemmasB.Proofs.FusionCategory
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Non-degenerate braided fusion categories, absolutely and over a symmetric category

Let `C` be a braided fusion category over the symmetric fusion category `E`.  It is non-degenerate
over `E` when its transparent objects are those of `E`, and non-degenerate when they are the sums
of copies of the unit object.  The second notion is the first one over a trivial `E`.

## Main results

* `SharedLemmasB.NondegenerateOver.hasTrivialMugerCenter_iff`: `C` is non-degenerate if and only if it
  is non-degenerate over `E` and every simple object of `E` is isomorphic to the unit object.
-/

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace SharedLemmasB.NondegenerateOver

variable {k : Type w} [Field k]

/-- A fusion category in the sense of `CategoryTheory.IsFusionCategory` is one in the sense of
`TensorCat.IsFusion`. -/
theorem isFusion (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [h : IsFusionCategory k C] :
    TensorCat.IsFusion k C :=
  have := isFusionCategory_iff.2 h
  TensorCat.IsFusion.of_otherFusionCategory k C

variable {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [IsFusionCategory k E]
  [SymmetricCategory E] (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E)

/-- A braided fusion category over `E` is non-degenerate if and only if it is non-degenerate over
`E` and every simple object of `E` is isomorphic to the unit object. -/
theorem hasTrivialMugerCenter_iff :
    TensorCat.HasTrivialMugerCenter C.carrier ↔
      (∃ N : NondegenerateBraidedFusionCatOver.{w, v, u, v₁, u₁} k E,
        N.toBraidedFusionCatOver = C) ∧ ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) := by
  have := isFusion (k := k) E
  have := isFusion (k := k) C.carrier
  have := TensorCat.simple_unit_of_isSemisimple k (C := E)
  have := TensorCat.simple_unit_of_isSemisimple k (C := C.carrier)
  have : HasFiniteBiproducts E := Abelian.hasFiniteBiproducts
  have : HasFiniteBiproducts C.carrier := Abelian.hasFiniteBiproducts
  let ε := Functor.Monoidal.εIso C.η.toFunctor
  refine ⟨fun hT => ?_, ?_⟩
  · refine ⟨⟨{ C with mugerCenter_le_essImage := fun X hX => ?_ }, rfl⟩, fun X hX => ?_⟩
    · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hT X fun Y _ => hX Y
      exact ⟨⨁ fun _ : Fin n => 𝟙_ E, ⟨C.η.toFunctor.mapBiproduct _ ≪≫
        biproduct.mapIso (fun _ => ε.symm) ≪≫ (biproduct.uniqueUpToIso _ hb).symm ≪≫ e.symm⟩⟩
    · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hT _ fun Y _ => C.η.obj_mem_mugerCenter X Y
      obtain ⟨i, hi⟩ : ∃ i, e.hom ≫ b.π i ≠ 0 := by
        by_contra! h0
        refine id_nonzero X (C.η.toFunctor.map_injective ?_)
        rw [C.η.toFunctor.map_id, C.η.toFunctor.map_zero, ← cancel_mono e.hom, Category.id_comp,
          zero_comp, ← Category.comp_id e.hom, ← IsBilimit.total hb, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h0 j, zero_comp]
      obtain ⟨f, hf⟩ := C.η.toFunctor.map_surjective ((e.hom ≫ b.π i) ≫ ε.hom)
      have hf0 : f ≠ 0 := fun h0 => hi <| by
        rw [← cancel_mono ε.hom, ← hf, h0, C.η.toFunctor.map_zero, zero_comp]
      have := isIso_of_hom_simple hf0
      exact ⟨asIso f⟩
  · rintro ⟨⟨N, rfl⟩, hE⟩
    refine (TensorCat.hasTrivialMugerCenter_iff_forall_simple k).2 fun X hX hT => ?_
    obtain ⟨Y, ⟨e⟩⟩ := N.mugerCenter_le_essImage X fun Z => hT Z trivial
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e'⟩⟩ := TensorCat.exists_bicone_simple k Y
    obtain ⟨f, hf⟩ : ∃ f : X ⟶ 𝟙_ N.carrier, f ≠ 0 := by
      by_contra! h0
      have hi (i : Fin n) : e'.hom ≫ b.π i = 0 := by
        obtain ⟨φ⟩ := hE (S i) (hS i)
        have h := h0 (e.inv ≫ N.η.toFunctor.map ((e'.hom ≫ b.π i) ≫ φ.hom) ≫ ε.inv)
        rw [← cancel_mono φ.hom, zero_comp]
        refine N.η.toFunctor.map_injective ?_
        rw [N.η.toFunctor.map_zero, ← cancel_mono ε.inv, ← cancel_epi e.inv, h, zero_comp,
          comp_zero]
      have hY : e'.hom = 0 := by
        rw [← Category.comp_id e'.hom, ← IsBilimit.total hb, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hi i, zero_comp]
      refine id_nonzero X ?_
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← N.η.toFunctor.map_id, ← e'.hom_inv_id, hY,
        zero_comp, N.η.toFunctor.map_zero, zero_comp, comp_zero]
    have := isIso_of_hom_simple hf
    exact ⟨asIso f⟩

end SharedLemmasB.NondegenerateOver
