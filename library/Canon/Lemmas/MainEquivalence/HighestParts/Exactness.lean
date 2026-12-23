import Canon.MainEquivalence.HighestPart
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Highest parts are exact

The graded representations with bounded weights have biproducts and subobjects, and the functor to
their highest parts is additive and keeps monomorphisms and epimorphisms.

## Main results

* `MainEquivalence.mono_functor_map`, `MainEquivalence.epi_functor_map`: these maps.
* `MainEquivalence.exists_fac`: images.
-/

open CategoryTheory HopfAlgebra FDComod Limits
open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence

section Level

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L}

instance : (levelRepresentations ψ).IsClosedUnderSubobjects where
  prop_of_mono f _ hY n hn := (Submodule.eq_bot_iff _).2 fun v hv => by
    have h := (Submodule.eq_bot_iff _).1 (hY n hn) _
      (SatakeCategory.map_mem_weightSpace (levelCocharacter ψ) f hv)
    exact injective_of_mono f (h.trans (map_zero _).symm)

theorem levelRepresentations_biproduct {n : ℕ} {W : Fin n → FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)}
    [HasBiproduct W] (h : ∀ j, levelRepresentations ψ (W j)) : levelRepresentations ψ (⨁ W) := by
  intro n hn
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h₁ := congrArg Hom.toLinearMap (biproduct.total (f := W))
  rw [toLinearMap_sum] at h₁
  refine (LinearMap.congr_fun h₁ v).symm.trans ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h₂ := (Submodule.eq_bot_iff _).1 (h j n hn) _
      (SatakeCategory.map_mem_weightSpace (levelCocharacter ψ) (biproduct.π W j) hv)
  exact (congrArg (Hom.toLinearMap (biproduct.ι W j)) h₂).trans (map_zero _)

instance : HasFiniteBiproducts (levelRepresentations ψ).FullSubcategory where
  out n := ⟨fun W => by
    have := Abelian.hasFiniteBiproducts (C := FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ))
    let P := levelRepresentations ψ
    let b : Limits.Bicone W :=
      { pt := ⟨⨁ fun j => (W j).obj, levelRepresentations_biproduct fun j => (W j).property⟩
        π := fun j => P.homMk (biproduct.π (fun j => (W j).obj) j)
        ι := fun j => P.homMk (biproduct.ι (fun j => (W j).obj) j)
        ι_π := fun i j => by
          split_ifs with h
          · subst h
            exact P.hom_ext (biproduct.ι_π_self _ i)
          · exact P.hom_ext (biproduct.ι_π_ne _ h) }
    exact HasBiproduct.mk ⟨b, isBilimitOfTotal b (P.ι.map_injective (by
      rw [P.ι.map_sum]
      exact biproduct.total))⟩⟩

instance : (corestrict (graphHom j 1).toCoalgHom).Additive where

variable (D : HighestPart ψ j)

instance (V) : Mono (D.incl.app V) := mono_of_injective (D.injective V)

instance : D.functor.Additive where
  map_add {V W f g} := (cancel_mono (D.incl.app W)).1 <| by
    rw [D.incl.naturality, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp,
      D.incl.naturality, D.incl.naturality]

/-- The highest parts of subrepresentations. -/
theorem mono_functor_map {V W : (levelRepresentations ψ).FullSubcategory} (f : V ⟶ W)
    [Mono f.hom] : Mono (D.functor.map f) := by
  have : Mono (((levelRepresentations ψ).ι ⋙ corestrict (graphHom j 1).toCoalgHom).map f) :=
    mono_of_injective (injective_of_mono f.hom)
  have : Mono (D.functor.map f ≫ D.incl.app W) := by
    rw [D.incl.naturality]
    infer_instance
  exact mono_of_mono _ (D.incl.app W)

/-- The highest parts of quotient representations. -/
theorem epi_functor_map {V W : (levelRepresentations ψ).FullSubcategory} (f : V ⟶ W)
    [Epi f.hom] : Epi (D.functor.map f) := by
  classical
  refine epi_of_surjective fun w => ?_
  have hw := (D.range_eq W).le ⟨w, rfl⟩
  obtain ⟨v, hv⟩ := surjective_of_epi f.hom (Hom.toLinearMap (D.incl.app W) w)
  obtain ⟨u, hu⟩ := (D.range_eq V).ge (act_weightFunctional_mem (levelCocharacter ψ) V.obj 0 v)
  refine ⟨u, D.injective W ?_⟩
  have h₁ := LinearMap.congr_fun (congrArg Hom.toLinearMap (D.incl.naturality f)) u
  have h₂ := LinearMap.congr_fun (act_comm (weightFunctional (levelCocharacter ψ) 0) f.hom) v
  refine h₁.trans ((congrArg (Hom.toLinearMap f.hom) hu).trans (h₂.trans ?_))
  refine (congrArg (act (weightFunctional (levelCocharacter ψ) 0) W.obj) hv).trans ?_
  exact (act_weightFunctional_eq (levelCocharacter ψ) W.obj hw 0).trans (if_pos rfl)

/-- The image of a map of highest parts. -/
theorem exists_fac {V : (levelRepresentations ψ).FullSubcategory} (q : V ⟶ V) :
    ∃ (W : (levelRepresentations ψ).FullSubcategory) (p : V ⟶ W) (m : W ⟶ V), p ≫ m = q ∧
      Epi (D.functor.map p) ∧ Mono (D.functor.map m) := by
  let P := levelRepresentations ψ
  let W : P.FullSubcategory := ⟨image q.hom, P.prop_of_mono (image.ι q.hom) V.property⟩
  let p : V ⟶ W := P.homMk (factorThruImage q.hom)
  let m : W ⟶ V := P.homMk (image.ι q.hom)
  have : Epi p.hom := inferInstanceAs (Epi (factorThruImage q.hom))
  have : Mono m.hom := inferInstanceAs (Mono (image.ι q.hom))
  exact ⟨W, p, m, P.hom_ext (image.fac q.hom), epi_functor_map D p, mono_functor_map D m⟩

end Level

end MainEquivalence

end
