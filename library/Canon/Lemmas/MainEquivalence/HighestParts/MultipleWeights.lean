import Canon.Lemmas.MainEquivalence.HighestParts.TwistedLabels

/-!
# The multiples of a highest weight

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group, and let `χ` be
the character of `M` of a function that cuts out the open cell.  The irreducible representations
whose highest parts are the powers of `χ` have the multiples of one highest weight, and the highest
parts of the maps from their products are isomorphisms or zero.

## Main result

* `MainEquivalence.HighestPart.exists_multiples`
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic
open scoped TensorProduct

noncomputable section

universe u

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π)) {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g) {μ : X}
  (hdμ : T.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))

include hH hl hD hd hdμ

/-- An irreducible representation whose highest part is the power `χⁿ` of the character of a cell
function: its degree, highest weight and highest weight vector. -/
theorem exists_semiInvariant {n : ℕ} {V : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory} [Simple V.obj]
    (i : D.functor.obj V ≅ characterObj (ι (π d) ^ n) hg.pow) :
    HasWeight (degreeCocharacter k H) (n * l μ) V.obj ∧
      let U := (corestrict (graphHom (.id k H) 1).toCoalgHom).obj V.obj
      Simple U ∧ T.IsHighestWeight U (n • μ) ∧ ∃ v : U, v ≠ 0 ∧
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor U
          (U.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l) := by
  obtain ⟨U, _, u, hu₀, hu, -⟩ := hd.exists_simple_isHighestWeight hH T hl hdμ n
  obtain ⟨hU, ⟨e⟩⟩ := exists_functor_obj_iso_characterObj hH hl hD D hd hdμ hu₀ hu rfl hg.pow rfl
  have := full hH hD D
  let q : ⟨_, hU⟩ ⟶ V := D.functor.preimage (e.hom ≫ i.inv)
  have := simple_ofDegree (n * l μ) U
  have : Simple (characterObj _ (hg.pow (n := n))) :=
    simple_of_finrank_eq_one _ (Module.finrank_self k)
  have hq : q.hom ≠ 0 := fun h => id_nonzero (characterObj _ (hg.pow (n := n))) <| by
    have h₁ : e.hom ≫ i.inv = 0 := (D.functor.map_preimage _).symm.trans
      ((congrArg D.functor.map (ObjectProperty.hom_ext _ h : q = 0)).trans
        (D.functor.map_zero _ _))
    rw [← e.inv_hom_id, ← Category.comp_id e.hom, ← i.inv_hom_id, reassoc_of% h₁,
      Limits.zero_comp, Limits.comp_zero]
  have := isIso_of_hom_simple hq
  let W := (corestrict (graphHom (.id k H) 1).toCoalgHom).obj V.obj
  let f : U →ₗ[k] W :=
    Hom.toLinearMap (M := corestrictObj (ofDegree k H (n * l μ)) U) (N := V.obj) q.hom
  have hf : Function.Bijective f := (isIso_iff_bijective_toLinearMap q.hom).1 this
  have hf' (x : U) : W.coact (f x) = f.rTensor H (U.coact x) := by
    have h (t : U ⊗[k] H) : (graphHom (.id k H) 1).toCoalgHom.toLinearMap.lTensor W
        (f.rTensor _ ((ofDegree k H (n * l μ)).toLinearMap.lTensor U t)) = f.rTensor H t := by
      induction t with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul v a => exact congrArg (f v ⊗ₜ[k] ·) (graphHom_one_ofDegree a)
    exact (congrArg _ (Hom.comm_apply q.hom x)).trans (h _)
  let φ : U ⟶ W := ofHom f (LinearMap.ext hf')
  have : IsIso φ := (isIso_iff_bijective_toLinearMap φ).2 hf
  have hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor W
      (W.coact (f u)) = f u ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l) := by
    rw [hf', ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hu, LinearMap.rTensor_tmul]
  have hv₀ : f u ≠ 0 := (map_ne_zero_iff f hf.1).2 hu₀
  refine ⟨fun x => ?_, Simple.of_iso (asIso φ).symm, hd.isHighestWeight hH T hl hdμ hv₀ hv, f u,
    hv₀, hv⟩
  obtain ⟨y, rfl⟩ := hf.2 x
  exact mem_weightSpace.1 (SatakeCategory.map_mem_weightSpace _ q.hom
    (mem_weightSpace.2 (hasWeight_ofDegree _ U y)))

/-- **The multiples of a highest weight**, as graded representations: `V n` has the highest weight
`n μ` and the degree `n m`, and the parabolic subgroup multiplies its highest weight vector by a
character. The highest parts of maps from products that are not zero are isomorphisms. -/
theorem exists_multiples {V₀ : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory} {m : ℤ}
    (hm : HasWeight (degreeCocharacter k H) m V₀.obj) (hs : Simple V₀.obj)
    (i : D.functor.obj V₀ ≅ characterObj _ hg) :
    ∃ V : ℕ → (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      T.torus)).FullSubcategory, V 1 = V₀ ∧ V 0 = 𝟙_ _ ∧
      (∀ n : ℕ, HasWeight (degreeCocharacter k H) (n * m) (V n).obj ∧
        let U := (corestrict (graphHom (.id k H) 1).toCoalgHom).obj (V n).obj
        Simple U ∧ T.IsHighestWeight U (n • μ) ∧ ∃ v : U, v ≠ 0 ∧
          (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor U
            (U.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l)) ∧
      ∀ n (f : V 1 ⊗ V n ⟶ V (n + 1)), f ≠ 0 → IsIso (D.functor.map f) := by
  have hex (n : ℕ) : ∃ V : (levelRepresentations _).FullSubcategory, Simple V.obj ∧
      Nonempty (D.functor.obj V ≅ characterObj (ι (π d) ^ n) hg.pow) := by
    obtain ⟨U, _, u, hu₀, hu, -⟩ := hd.exists_simple_isHighestWeight hH T hl hdμ n
    obtain ⟨hU, h⟩ := exists_functor_obj_iso_characterObj hH hl hD D hd hdμ hu₀ hu rfl hg.pow rfl
    exact ⟨⟨_, hU⟩, simple_ofDegree _ U, h⟩
  choose V' hV' using hex
  let V : ℕ → (levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory
    | 0 => 𝟙_ _
    | 1 => V₀
    | n + 2 => V' (n + 2)
  have hV (n : ℕ) : Simple (V n).obj ∧
      Nonempty (D.functor.obj (V n) ≅ characterObj (ι (π d) ^ n) hg.pow) := by
    match n with
    | 0 => exact ⟨inferInstanceAs (Simple (𝟙_ (FDComod _ _))),
        ⟨(Functor.Monoidal.εIso D.functor).symm ≪≫ (characterObjOne _ (pow_zero _)).symm⟩⟩
    | 1 => exact ⟨hs, ⟨i ≪≫ eqToIso (by congr 1; rw [pow_one])⟩⟩
    | n + 2 => exact hV' (n + 2)
  have h (n : ℕ) :=
    have := (hV n).1
    exists_semiInvariant hH hl hD D hd hdμ hg (hV n).2.some
  have hr (n : ℕ) : Module.finrank k (D.functor.obj (V n)) = 1 :=
    (finrank_eq_of_iso (hV n).2.some).trans (Module.finrank_self k)
  have hml : m = l μ := by
    obtain ⟨h₁, -, -, v, hv, -⟩ := h 1
    rw [Nat.cast_one, one_mul] at h₁
    by_contra hne
    exact hv (Submodule.disjoint_def.1 ((iSupIndep_weightSpace _ V₀.obj).pairwiseDisjoint hne) v
      (mem_weightSpace.2 (hm v)) (mem_weightSpace.2 (h₁ v)))
  refine ⟨V, rfl, rfl, fun n => hml ▸ h n, fun n f hf => ?_⟩
  have := (hV (n + 1)).1
  have : Epi f.hom := epi_of_nonzero_to_simple fun h => hf (ObjectProperty.hom_ext _ h)
  have := epi_functor_map D f
  have hs := surjective_of_epi (D.functor.map f)
  exact (isIso_iff_bijective_toLinearMap _).2
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_of_iso (Functor.Monoidal.μIso D.functor (V 1) (V n)).symm).trans
        ((finrank_tensorObj _ _).trans ((congrArg₂ (· * ·) (hr 1) (hr n)).trans
          (hr (n + 1)).symm)))).2 hs, hs⟩

end MainEquivalence.HighestPart

end
