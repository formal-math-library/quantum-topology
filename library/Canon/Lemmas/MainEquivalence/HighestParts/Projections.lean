import Canon.Lemmas.MainEquivalence.HighestParts.Existence

/-!
# Projections to the highest parts

A representation with weights at most zero is the sum of its part of weight zero and the parts of
negative weights. The projection to the part of weight zero is compatible with maps and with tensor
products.

## Main results

* `CategoryTheory.Functor.exists_retraction`: projections to monoidal subfunctors.
* `MainEquivalence.HighestPart.exists_projection`: the projections of graded representations to
  their highest parts.
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod WithConv Functor.LaxMonoidal
open scoped TensorProduct

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  [MonoidalCategory 𝒟]

/-- **Projections to monoidal subfunctors**, from monoidal endomorphisms that fix the subfunctor and
have values in it. -/
theorem exists_retraction {F T : 𝒞 ⥤ 𝒟} [F.LaxMonoidal] [T.LaxMonoidal] (i : F ⟶ T)
    [∀ V, Mono (i.app V)] [NatTrans.IsMonoidal i] (q : T ⟶ T) [NatTrans.IsMonoidal q]
    (hq : ∀ V, ∃ p : T.obj V ⟶ F.obj V, p ≫ i.app V = q.app V) (hi : i ≫ q = i) :
    ∃ p : T ⟶ F, NatTrans.IsMonoidal p ∧ i ≫ p = 𝟙 _ := by
  choose p hp using hq
  refine ⟨{ app := p
            naturality := fun V W f => (cancel_mono (i.app W)).1 ?_ }, ⟨?_, fun V W => ?_⟩, ?_⟩
  · rw [Category.assoc, hp, q.naturality, ← hp, Category.assoc, Category.assoc, i.naturality]
  · refine (cancel_mono (i.app _)).1 ?_
    rw [Category.assoc, hp, NatTrans.IsMonoidal.unit, NatTrans.IsMonoidal.unit]
  · refine (cancel_mono (i.app _)).1 ?_
    rw [Category.assoc, Category.assoc, hp, NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor,
      tensorHom_comp_tensorHom_assoc, hp, hp]
  · ext V
    refine (cancel_mono (i.app V)).1 ?_
    rw [NatTrans.comp_app, Category.assoc, hp, ← NatTrans.comp_app, hi, NatTrans.id_app,
      Category.id_comp]

end CategoryTheory.Functor

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] L}

/-- If all weights are at most zero, the projection to the part of weight zero is compatible with
tensor products. -/
theorem act_weightFunctional_zero_tensorObj {M N : FDComod k H}
    (hM : ∀ n, 0 < n → weightSpace ψ M n = ⊥) (hN : ∀ n, 0 < n → weightSpace ψ N n = ⊥) :
    act (weightFunctional ψ 0) (M ⊗ N) =
      TensorProduct.map (act (weightFunctional ψ 0) M) (act (weightFunctional ψ 0) N) := by
  classical
  refine TensorProduct.ext' fun v w => ?_
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight ψ M v
  obtain ⟨g, hg, rfl⟩ := exists_finsupp_weight ψ N w
  simp only [Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [act_weightFunctional_eq ψ (M ⊗ N) (SatakeCategory.tmul_mem_weightSpace ψ (hf b) (hg a)),
    TensorProduct.map_tmul, act_weightFunctional_eq ψ M (hf b), act_weightFunctional_eq ψ N (hg a)]
  by_cases hb : f b = 0
  · simp only [hb, TensorProduct.zero_tmul, ite_self]
  by_cases ha : g a = 0
  · simp only [ha, TensorProduct.tmul_zero, ite_self]
  have hb' := not_lt.1 fun h => hb ((Submodule.eq_bot_iff _).1 (hM b h) _ (hf b))
  have ha' := not_lt.1 fun h => ha ((Submodule.eq_bot_iff _).1 (hN a h) _ (hg a))
  rcases eq_or_ne b 0 with rfl | hb₀
  · rcases eq_or_ne a 0 with rfl | ha₀
    · simp
    · simp [ha₀]
  · rw [if_neg (by omega), if_neg (by omega), TensorProduct.zero_tmul]

/-- **The projections to the highest parts** are a monoidal transformation. -/
theorem HighestPart.exists_projection (D : HighestPart ψ j)
    (h : ∀ n ξ, Commute (toConv (weightFunctional ψ n))
      (toConv (ξ ∘ₗ j.toCoalgHom.toLinearMap))) :
    ∃ p : (levelRepresentations ψ).ι ⋙ corestrict (graphHom j 1).toCoalgHom ⟶ D.functor,
      NatTrans.IsMonoidal p ∧ D.incl ≫ p = 𝟙 _ := by
  let T := (levelRepresentations ψ).ι ⋙ corestrict (graphHom j 1).toCoalgHom
  let f (V : (levelRepresentations ψ).FullSubcategory) : V.obj →ₗ[k] V.obj :=
    act (weightFunctional (levelCocharacter ψ) 0) V.obj
  have hf (V) : f V ∈ homSubmodule (T.obj V) (T.obj V) := by
    refine mem_homSubmodule_of_forall_act_comm (M := T.obj V) (N := T.obj V) _ fun ξ => ?_
    refine Eq.trans (congrArg (f V ∘ₗ ·) (act_corestrictObj _ ξ V.obj)) (Eq.trans ?_
      (congrArg (· ∘ₗ f V) (act_corestrictObj _ ξ V.obj).symm))
    exact (act_comp_act _ _ _).trans ((congrArg (fun α => act (ofConv α) V.obj)
      (commute_levelCocharacter h 0 ξ).eq).trans (act_comp_act _ _ _).symm)
  let q : T ⟶ T :=
    { app := fun V => ofHom (M := T.obj V) (N := T.obj V) (f V) (hf V)
      naturality := fun V W g => hom_ext (act_comm _ g.hom).symm }
  have hq : NatTrans.IsMonoidal q := by
    refine ⟨hom_ext (LinearMap.ext fun c => ?_), fun V W => hom_ext ?_⟩
    · exact (act_weightFunctional_eq _ _
        (SatakeCategory.mem_weightSpace_unitObj_zero (levelCocharacter ψ) c) 0).trans (if_pos rfl)
    · exact TensorProduct.ext' fun v w => LinearMap.congr_fun
        (act_weightFunctional_zero_tensorObj V.property W.property) (v ⊗ₜ[k] w)
  have hm (V) : Mono (D.incl.app V) := mono_of_injective (D.injective V)
  refine Functor.exists_retraction D.incl q (fun V => exists_comp_eq (D.injective V) ?_) ?_
  · rw [D.range_eq]
    rintro _ ⟨v, rfl⟩
    exact act_weightFunctional_mem _ V.obj 0 v
  · ext V
    refine hom_ext (LinearMap.ext fun v => ?_)
    exact (act_weightFunctional_eq _ V.obj ((D.range_eq V).le ⟨v, rfl⟩) 0).trans (if_pos rfl)

end MainEquivalence
