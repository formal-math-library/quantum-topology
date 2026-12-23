import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneSequences

/-!
# Exact sequences of sheaves of locally constant functions

## Main results

* `WebsterWilliamson.shortExact_locallyConstantMap`: exact sequences of values.
* `WebsterWilliamson.exists_shortExact_powerSystem`: the `ℓ`-adic sheaf of rank one as a quotient of
  the sheaf with values in the coefficient ring.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]

section

variable {M₁ M₂ M₃ : ℕᵒᵖ ⥤ ModuleCat.{0} O} {θ₁ : Aut M₁} {θ₂ : Aut M₂} {θ₃ : Aut M₃} {f : M₁ ⟶ M₂}
  {g : M₂ ⟶ M₃} (hf : θ₁.hom ≫ f = f ≫ θ₂.hom) (hg : θ₂.hom ≫ g = g ≫ θ₃.hom)
  (h₁ : ∀ m, Function.Injective (f.app m)) (h₂ : ∀ m, Function.Exact (f.app m) (g.app m))
  (h₃ : ∀ m, Function.Surjective (g.app m)) (Z : Set (SemiInvariant S))

include h₁ h₂ h₃

/-- An exact sequence of values gives an exact sequence of sheaves of locally constant functions. -/
theorem shortExact_locallyConstantMap : ∃ w, (ShortComplex.mk (locallyConstantMap F hf Z)
    (locallyConstantMap F hg Z) w).ShortExact := by
  have hfg : f ≫ g = 0 := NatTrans.ext (funext fun m ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (h₂ m (f.app m x)).2 ⟨x, rfl⟩))
  refine ⟨locallyConstantMap_comp_eq_zero Z hf hg hfg,
    { exact := exact_of_exists_isEtale _ fun p
        (x : LocallyConstant (p.locus Z) (M₂.obj (.op p.level))) hx P ↦ ?_
      mono_f := (sheafToPresheaf _ _).mono_of_mono_map ((NatTrans.mono_iff_mono_app _).2 fun p ↦
        (ModuleCat.mono_iff_injective _).2 fun
          (x y : LocallyConstant (p.unop.locus Z) (M₁.obj (.op p.unop.level))) h ↦
            LocallyConstant.ext fun P ↦ h₁ _ (DFunLike.congr_fun
              (F := LocallyConstant (p.unop.locus Z) (M₂.obj (.op p.unop.level))) h P))
      epi_g := (ShortComplex.exact_iff_epi
        (.mk _ (0 : _ ⟶ locallyConstantSheaf F M₃ θ₃ Z) comp_zero) rfl).1
          (exact_of_exists_isEtale _ fun p
            (x : LocallyConstant (p.locus Z) (M₃.obj (.op p.level))) _ P ↦ ?_) }⟩
  · have hx' (P) : ∃ y, f.app _ y = x P := (h₂ _ _).1 (DFunLike.congr_fun
      (F := LocallyConstant (p.locus Z) (M₃.obj (.op p.level))) hx P)
    refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, x.map (Function.invFun (f.app _)), ?_⟩
    refine Eq.trans (LocallyConstant.ext fun P ↦ Function.invFun_eq (hx' P))
      (congr($((locallyConstantSheaf F M₂ θ₂ Z).obj.map_id (.op p)) x)).symm
  · refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, x.map (Function.surjInv (h₃ _)), ?_⟩
    refine Eq.trans (LocallyConstant.ext fun P ↦ Function.surjInv_eq (h₃ _) _)
      (congr($((locallyConstantSheaf F M₃ θ₃ Z).obj.map_id (.op p)) x)).symm

end

/-- The constant `ℓ`-adic sheaf of rank one on the common zeros of functions, as a quotient of the
sheaf with values in the coefficient ring. -/
theorem exists_shortExact_powerSystem [IsDomain O] [CharZero O] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (u : Oˣ)
    (Z : Set (SemiInvariant S)) :
    ∃ w, (ShortComplex.mk (locallyConstantMap F (scalarAut_hom_comp u (powerInclusion (ℓ : O))) Z)
      (locallyConstantMap F (scalarAut_hom_comp u (toQuotients ℓ O)) Z) w).ShortExact := by
  refine shortExact_locallyConstantMap _ _ (fun m ↦ mul_right_injective₀ (M₀ := O)
    (pow_ne_zero m.unop (Nat.cast_ne_zero.2 hℓ))) (fun m x ↦ ?_)
      (fun _ ↦ Submodule.mkQ_surjective _) Z
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

end WebsterWilliamson
