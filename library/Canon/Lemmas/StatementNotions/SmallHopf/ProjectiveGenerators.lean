/-
The objects of `Rep_q(G)` with a projective restriction generate it.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Canon.Lemmas.PrTensor.DayRepresentable
import Canon.Lemmas.StatementNotions.SmallHopf.ProjectiveObjects
import Canon.Lemmas.StatementNotions.SmallHopf.SquareProduct
import Canon.Lemmas.StatementNotions.VectorProduct.RegularModule

/-!
# The objects with a projective restriction

The objects of finite dimension of `Rep_q(G)` whose restriction to the small quantum group `u_q` is
projective generate `Rep_q(G)` under colimits, and `u_q` is a retract of one of these restrictions.

* `StatementNotions.SmallHopf.colimitsClosure_projectiveObjects`
* `StatementNotions.SmallHopf.exists_retract`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct QuantumGroup
open FurtherNotions.ModuliAlgebra StatementNotions.VectorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A finite sum of copies of an object of finite dimension has finite dimension. -/
theorem finite_biproduct [HasFiniteBiproducts (LocallyFiniteLusztigRep G ℂ q)]
    (X : LocallyFiniteLusztigRep G ℂ q) [Module.Finite ℂ X.obj.V] (n : ℕ) :
    Module.Finite ℂ (⨁ fun _ : Fin n => X).obj.V := by
  let b := biproduct.ι (fun _ : Fin n => X)
  refine Module.Finite.of_surjective (∑ i, lin (b i) ∘ₗ LinearMap.proj i) fun v =>
    ⟨fun i => lin (biproduct.π (fun _ : Fin n => X) i) v, ?_⟩
  let φ : ((⨁ fun _ : Fin n => X) ⟶ ⨁ fun _ : Fin n => X) →+ Module.End ℂ (⨁ fun _ => X).obj.V :=
    { toFun := lin, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := congrArg φ (biproduct.total (f := fun _ : Fin n => X))
  rw [map_sum] at h
  have h' := LinearMap.congr_fun h v
  rw [LinearMap.sum_apply] at h' ⊢
  exact h'

/-- A surjective morphism is an epimorphism. -/
theorem epi_of_surjective {X Y : LocallyFiniteLusztigRep G ℂ q} {f : X ⟶ Y}
    (hf : Function.Surjective (lin f)) : Epi f where
  left_cancellation g h e := lin_ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact LinearMap.congr_fun (congrArg lin e) x)

variable (G q) in
/-- The objects of finite dimension with a projective restriction to the small quantum group. -/
def projectiveObjects : ObjectProperty (LocallyFiniteLusztigRep G ℂ q) :=
  fun X => Module.Finite ℂ X.obj.V ∧ Projective ((restriction G q).obj X)

variable [hq : Fact (G.IsFrobeniusOrder q)]

variable (G q) in
/-- These objects generate the category under colimits. -/
theorem colimitsClosure_projectiveObjects :
    (projectiveObjects G q).colimitsClosure (fun J : Cat.{0, 0} => (J : Type)) = ⊤ := by
  obtain ⟨T, p, hT, hT', hp⟩ := exists_projective_epi G q
  obtain ⟨t, ht⟩ := hp (1 : ℂ)
  obtain ⟨S, hS, hfin, hiso⟩ := exists_small_finite G ℂ q
  obtain ⟨hab, -⟩ := exists_abelian G ℂ q
  have := hasColimits G ℂ q
  let F (i : Shrink.{0} (Subtype S)) := T ⊗ ((equivShrink _).symm i).1
  have key (X : LocallyFiniteLusztigRep G ℂ q) (v : X.obj.V) :
      ∃ (i : Shrink.{0} (Subtype S)) (g : F i ⟶ X), v ∈ LinearMap.range (lin g) := by
    obtain ⟨Y, f, hY, w, rfl⟩ := exists_finite_hom X v
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hiso Y hY
    obtain ⟨i, hi⟩ := (equivShrink (Subtype S)).symm.surjective ⟨Z, hZ⟩
    obtain rfl : ((equivShrink (Subtype S)).symm i).1 = Z := congrArg Subtype.val hi
    refine ⟨i, p ▷ _ ≫ (λ_ _).hom ≫ e.inv ≫ f, t ⊗ₜ[ℂ] lin e.hom w, ?_⟩
    change lin f (lin e.inv ((show ℂ from lin p t) • lin e.hom w)) = lin f w
    rw [ht, one_smul]
    exact congrArg (lin f) (LinearMap.congr_fun (congrArg lin e.hom_inv_id) w)
  have h := PrTensorLemmas.colimitsClosure_eq_top_of_epi_sigma F fun X => by
    choose i g hg using key X
    refine ⟨X.obj.V, i, Sigma.desc g, epi_of_surjective fun v => ?_⟩
    obtain ⟨w, hw⟩ := hg v
    refine ⟨lin (Sigma.ι (fun v => F (i v)) v) w, ?_⟩
    exact (LinearMap.congr_fun (congrArg lin (Sigma.ι_desc (f := fun v => F (i v)) g v)) w).trans hw
  refine top_unique (h.symm.trans_le (ObjectProperty.colimitsClosure_monotone _ ?_))
  rintro _ ⟨i⟩
  have := hfin _ ((equivShrink (Subtype S)).symm i).2
  have := standardDual ((equivShrink (Subtype S)).symm i).1
  exact ⟨inferInstanceAs (Module.Finite ℂ (T.obj.V ⊗[ℂ] _)), projective_restriction_tensorObj_left
    (M' := ((equivShrink (Subtype S)).symm i).1ᘁ) hT'⟩

/-- The algebra is a retract of one of the restrictions. -/
theorem exists_retract : ∃ t, projectiveObjects G q t ∧
    ∃ (s : ModuleCat.of (SmallHopf G q) (SmallHopf G q) ⟶
        (BialgebraRep.equivModuleCat ℂ (SmallHopf G q)).functor.obj ((restriction G q).obj t))
      (r : (BialgebraRep.equivModuleCat ℂ (SmallHopf G q)).functor.obj ((restriction G q).obj t) ⟶
        ModuleCat.of (SmallHopf G q) (SmallHopf G q)), s ≫ r = 𝟙 _ := by
  obtain ⟨T, p, hT, hT', hp⟩ := exists_projective_epi G q
  obtain ⟨t, ht⟩ := hp (1 : ℂ)
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have hTP : Function.Injective (localRep (T ⊗ ofFree P)) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => (injective_iff_map_eq_zero _).1 hP a
      (LinearMap.ext fun w => ?_)
    have h := LinearMap.congr_fun (((restriction G q).map (p ▷ ofFree P ≫ (λ_ _).hom)).comm a)
      (t ⊗ₜ[ℂ] w)
    change lin (p ▷ ofFree P ≫ (λ_ _).hom) (localRep (T ⊗ ofFree P) a (t ⊗ₜ[ℂ] w)) =
      rep P a ((show ℂ from lin p t) • w) at h
    rw [ht, one_smul, ha] at h
    exact h.symm.trans (map_zero _)
  obtain ⟨φ, hφ0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := ℂ) (H := SmallHopf G q)
  have : Module.Finite ℂ (T ⊗ ofFree P).obj.V :=
    inferInstanceAs (Module.Finite ℂ (T.obj.V ⊗[ℂ] P.obj.V))
  obtain ⟨n, f, x, hf, hfx⟩ := ChainFactorization.SmallImage.exists_sum_apply_eq_of_bijective
    (localRep (T ⊗ ofFree P)) hTP φ (Hopf.mulRight_apply_bijective hφ0 hφ)
    (Algebra.lmul ℂ (SmallHopf G q)) 1
  obtain ⟨s, r, hsr⟩ := exists_sum_comp_eq_id (X := (restriction G q).obj (T ⊗ ofFree P)) hf hfx
  let F := tensorLeft T ⋙ restriction G q ⋙
    (BialgebraRep.equivModuleCat ℂ (SmallHopf G q)).functor
  have := (isCocontinuousLinear_restriction G q).1
  have := (isCocontinuousLinear_equivModuleCat ℂ (SmallHopf G q)).1
  have : F.Additive := inferInstance
  have := hasColimits G ℂ q
  have : HasFiniteBiproducts (LocallyFiniteLusztigRep G ℂ q) :=
    HasFiniteBiproducts.of_hasFiniteCoproducts
  have : Module.Finite ℂ (ofFree P).obj.V := P.property.1
  have := finite_biproduct (ofFree P) n
  have := standardDual (⨁ fun _ : Fin n => ofFree P)
  exact ⟨_, ⟨inferInstanceAs (Module.Finite ℂ (T.obj.V ⊗[ℂ] (⨁ fun _ => ofFree P).obj.V)),
    projective_restriction_tensorObj_left (M := ⨁ fun _ : Fin n => ofFree P)
      (M' := (⨁ fun _ : Fin n => ofFree P)ᘁ) hT'⟩, exists_retract_biproduct F s r hsr⟩

end StatementNotions.SmallHopf

end
