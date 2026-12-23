/-
A monoidal automorphism over super vector spaces that is not braided.
-/
import Canon.Lemmas.TensorCat.VecG.PushforwardComp
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# An equivalence over super vector spaces without a braiding

On the product of super vector spaces and the toric code, exchanging the lines `e` and `em` is a
monoidal linear equivalence that is compatible with the identification of super vector spaces, by
a monoidal isomorphism.  It sends a boson to a fermion, so no isomorphic functor is braided.  So
compatibility with the identifications and the tensor products does not imply compatibility with
the braidings.

## Main results

* `ShortProofs.HigherFusion.exists_monoidal_not_braided_toric`: that equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

namespace ShortProofs.HigherFusion

variable (k : Type*) [Field k]

/-- Over super vector spaces a monoidal linear automorphism of their product with the toric code
need not be isomorphic to a braided functor. -/
theorem exists_monoidal_not_braided_toric (h2 : (2 : k) ≠ 0) :
    ∃ (F : VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)) ⥤
          VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) (_ : F.Monoidal),
      (F.Additive ∧ F.Linear k ∧ F.IsEquivalence) ∧
      (∃ i : pushforward (sVecToSVecToric k).toCocycleHom ⋙ F ≅
          pushforward (sVecToSVecToric k).toCocycleHom, NatTrans.IsMonoidal i.hom) ∧
      ∀ G : VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)) ⥤
          VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)),
        Nonempty (G ≅ F) → IsEmpty G.Braided := by
  let ψ : CocycleHom (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))
      (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)) :=
    { toMonoidHom := AddMonoidHom.toMultiplicative ((AddMonoidHom.id (ZMod 2)).prodMap
        ((AddMonoidHom.fst (ZMod 2) (ZMod 2)).prod
          (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2))))
      map_cocycle := fun _ _ _ => rfl }
  have hinj : Function.Injective ψ.toMonoidHom := by
    intro p q h
    have h1 : p.toAdd.1 = q.toAdd.1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
    have h3 : p.toAdd.2.1 = q.toAdd.2.1 := congrArg (fun z => (Multiplicative.toAdd z).2.1) h
    have h4 : p.toAdd.2.1 + p.toAdd.2.2 = q.toAdd.2.1 + q.toAdd.2.2 :=
      congrArg (fun z => (Multiplicative.toAdd z).2.2) h
    exact Multiplicative.toAdd.injective
      (Prod.ext h1 (Prod.ext h3 (add_left_cancel (h3 ▸ h4))))
  refine ⟨pushforward ψ, pushforward_monoidal ψ,
    ⟨pushforward_additive .., pushforward_linear ..,
      { faithful := pushforward_faithful _
        full := pushforward_full _ hinj
        essSurj := ⟨fun X => (essImage_pushforward_iff _ X).2 fun i =>
          Finite.surjective_of_injective hinj (X.deg i)⟩ }⟩,
    ⟨pushforwardCompIso (sVecToSVecToric k).toCocycleHom ψ (sVecToSVecToric k).toCocycleHom
      fun a => Multiplicative.toAdd.injective (Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)),
      isMonoidal_pushforwardCompIso _ _ _ _⟩,
    fun G ⟨θ⟩ => ⟨fun hG => ?_⟩⟩
  have hX : (β_ (single k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))
      (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)))
      (single k _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)))).hom = 𝟙 _ := by
    rw [braiding_hom_eq, id_eq_mono]
    refine mono_congr (fun _ => rfl) fun _ => ?_
    change ((zsign k (0 * 0 + 1 * 0) : kˣ) : k) = 1
    simp [zsign_zero]
  obtain ⟨i, hi⟩ := exists_deg_eq_of_iso (θ.app (single k _
    (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)))) PUnit.unit
  have h1 := braid_self_eq_one_of_braiding_self_eq_id _
    (braiding_self_eq_id_of_braided G _ hX) i
  rw [hi, sVecToricCocycle_braid, zsign_eq_one_iff k h2] at h1
  exact absurd h1 (by change ¬ ((0 : ZMod 2) * 0 + 1 * (1 + 0) = 0); decide)

end ShortProofs.HigherFusion
