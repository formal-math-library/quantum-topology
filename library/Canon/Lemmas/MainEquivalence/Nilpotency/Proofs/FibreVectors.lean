import Canon.Lemmas.MainEquivalence.Deformations.FiltrationTraces
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ComplexVectors
import Canon.Lemmas.TensorCat.IntegralRep

/-!
# Sections of the image of a representation under a fibre functor

Let `Γ` be an additive monoidal functor from vector spaces to a category where the endomorphisms of
the unit are the scalars.  A section of the image of a vector space is the image of a vector.  If
`Γ` after forgetting the group is a functor on representations, then a section of the image of a
representation comes from a vector that acts nilpotently if the section does.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_map_fromGround`: sections are images of vectors.
* `SatakeTheory.MainEquivalence.isNilpotent_of_sectionMap`: nilpotent sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Functors

variable {B C D : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] {W W' : B ⥤ C} [W.LaxMonoidal] [W'.LaxMonoidal] {N V V' : B}
  (s : 𝟙_ C ⟶ W.obj N) (t : N ⊗ V ⟶ V')

/-- The image of the map of a section. -/
theorem map_sectionMap (F : C ⥤ D) [F.LaxMonoidal] :
    F.map (sectionMap s t) = sectionMap (W := W ⋙ F) (ε F ≫ F.map s) t := by
  have h := left_unitality_inv F (W.obj V)
  rw [sectionMap, sectionMap, F.map_comp, ← h]
  simp only [comp_μ, Functor.map_comp, comp_whiskerRight, Category.assoc, Functor.comp_map,
    Functor.comp_obj, μ_natural_left_assoc]

/-- Maps of sections are natural. -/
theorem sectionMap_comp_app (e : W ⟶ W') [NatTrans.IsMonoidal e] :
    sectionMap s t ≫ e.app V' = e.app V ≫ sectionMap (s ≫ e.app N) t := by
  simp only [sectionMap, Category.assoc, NatTrans.naturality, comp_whiskerRight,
    leftUnitor_inv_naturality_assoc]
  rw [NatTrans.IsMonoidal.tensor_assoc, tensorHom_def_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc]

end Functors

variable {k : Type u} [Field k]

section Representations

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The operator of a vector of a representation. -/
theorem toLinearMap_sectionMap {V W W' : FDComod.{u, u} k H} (l : V) (t : V ⊗ W ⟶ W') :
    FDComod.Hom.toLinearMap (sectionMap (W := restrictRep (Bialgebra.counitBialgHom k H))
      (fromGround (V := forgetRep V) l) t) =
        FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k V W l :=
  LinearMap.ext fun w => congrArg (fun v => FDComod.Hom.toLinearMap t (v ⊗ₜ[k] w)) (one_smul k l)

end Representations

variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  {Γ : FDComod.{u, u} k k ⥤ D} [Γ.Monoidal]

/-- A monoidal functor on vector spaces is faithful at zero. -/
theorem eq_zero_of_map_eq_zero (h₁ : 𝟙 (𝟙_ D) ≠ 0) {V W : FDComod.{u, u} k k} {f : V ⟶ W}
    (hf : Γ.map f = 0) : f = 0 := by
  by_contra h
  obtain ⟨v, hv⟩ : ∃ v : V.carrier, FDComod.Hom.toLinearMap f v ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (FDComod.hom_ext (LinearMap.ext h'))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
  have e : fromGround v ≫ f ≫ groundHom (W := 𝟙_ (FDComod.{u, u} k k)) φ = 𝟙 _ :=
    FDComod.hom_ext (LinearMap.ext_ring ((congrArg (fun v => φ (FDComod.Hom.toLinearMap f v))
      (one_smul k v)).trans hφ))
  have h₀ : 𝟙 (Γ.obj (𝟙_ _)) = 0 := by
    rw [← Γ.map_id, ← e, Γ.map_comp, Γ.map_comp, hf, Limits.zero_comp, Limits.comp_zero]
  refine h₁ ?_
  rw [← (Functor.Monoidal.εIso Γ).hom_inv_id, ← Category.id_comp (Functor.Monoidal.εIso Γ).inv, h₀,
    Limits.zero_comp, Limits.comp_zero]

/-- **A vector acts nilpotently** if its image under a fibre functor does. -/
theorem isNilpotent_of_sectionMap {H : Type u} [CommRing H] [HopfAlgebra k H]
    {Ω : FDComod.{u, u} k H ⥤ D} [Ω.LaxMonoidal] (h₁ : 𝟙 (𝟙_ D) ≠ 0)
    (e : restrictRep (Bialgebra.counitBialgHom k H) ⋙ Γ ≅ Ω) [NatTrans.IsMonoidal e.hom]
    {V W : FDComod.{u, u} k H} {l : V} {t : V ⊗ W ⟶ W}
    (h : IsNilpotent (show End (Ω.obj W) from sectionMap ((ε Γ ≫ Γ.map
      (fromGround (V := forgetRep V) l)) ≫ e.hom.app V) t)) :
    IsNilpotent (FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k V W l : Module.End k W) := by
  obtain ⟨n, hn⟩ := h
  let Φ := restrictRep (Bialgebra.counitBialgHom k H)
  let g : End (Φ.obj W) := sectionMap (W := Φ) (fromGround (V := forgetRep V) l) t
  have hg : Γ.map g ≫ e.hom.app W = e.hom.app W ≫ sectionMap _ t :=
    (congrArg (· ≫ e.hom.app W) (map_sectionMap (W := Φ) _ t Γ)).trans
      (sectionMap_comp_app _ t e.hom)
  have h₀ : g ^ n = 0 := by
    refine eq_zero_of_map_eq_zero (Γ := Γ) h₁ ?_
    refine (map_pow (Functor.mapEnd (Φ.obj W) Γ) g n).trans ((cancel_mono (e.hom.app W)).1 ?_)
    refine (IntegralRep.pow_comp_eq hg n).trans ((congrArg (e.hom.app W ≫ ·) hn).trans ?_)
    rw [Limits.comp_zero, Limits.zero_comp]
  have h₂ (m : ℕ) : FDComod.Hom.toLinearMap (g ^ m) =
      (FDComod.Hom.toLinearMap t ∘ₗ TensorProduct.mk k V W l : Module.End k W) ^ m := by
    induction m with
    | zero => rfl
    | succ m h =>
      rw [pow_succ, pow_succ, ← h, ← toLinearMap_sectionMap]
      rfl
  exact ⟨n, (h₂ n).symm.trans (congrArg FDComod.Hom.toLinearMap h₀)⟩

/-- **Every section of the image of a vector space is the image of a vector.** -/
theorem exists_eq_map_fromGround [Γ.Additive]
    (hΓ : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f ≫ ε Γ = ε Γ ≫ Γ.map (c • 𝟙 (𝟙_ (FDComod.{u, u} k k))))
    {V : FDComod.{u, u} k k} (s : 𝟙_ D ⟶ Γ.obj V) :
    ∃ v : V.carrier, s = ε Γ ≫ Γ.map (fromGround v) := by
  let b := Module.finBasis k V.carrier
  choose c hc using fun i => hΓ (s ≫ Γ.map (groundHom (W := 𝟙_ (FDComod.{u, u} k k)) (b.coord i)) ≫
    (Functor.Monoidal.εIso Γ).inv)
  refine ⟨∑ i, c i • b i, ?_⟩
  have h : ∑ i, groundHom (W := 𝟙_ (FDComod.{u, u} k k)) (b.coord i) ≫ fromGround (b i) = 𝟙 V := by
    refine FDComod.hom_ext (LinearMap.ext fun v => ?_)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply]
    exact b.sum_repr v
  have h' : fromGround (∑ i, c i • b i) = ∑ i, (c i • 𝟙 (𝟙_ (FDComod.{u, u} k k))) ≫
      fromGround (b i) := by
    refine FDComod.hom_ext (LinearMap.ext_ring ?_)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply]
    refine (one_smul k _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (· • b i) (mul_one (c i)).symm
  rw [← Category.comp_id s, ← Γ.map_id, ← h, h', Γ.map_sum, Γ.map_sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Γ.map_comp, Γ.map_comp, ← Category.assoc, ← Category.assoc, ← hc i]
  simp

end SatakeTheory.MainEquivalence

end
