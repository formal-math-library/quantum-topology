import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# Exact sequences of constant Weil sheaves

Exact sequences of projective systems of modules with an automorphism give exact sequences of
constant Weil sheaves.

## Main definitions and results

* `WebsterWilliamson.constantMap`: the map of constant Weil sheaves.
* `WebsterWilliamson.shortExact_constantMap`: the exact sequences.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M₁ M₂ M₃ : ℕᵒᵖ ⥤ ModuleCat.{0} R} {θ₁ : Aut M₁}
  {θ₂ : Aut M₂} {θ₃ : Aut M₃} {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃} (hf : θ₁.hom ≫ f = f ≫ θ₂.hom)
  (hg : θ₂.hom ≫ g = g ≫ θ₃.hom)

variable (S F) in
/-- The map of constant Weil sheaves that a map of their values induces. -/
def constantMap : Weil.constantSystem S F θ₁ ⟶ Weil.constantSystem S F θ₂ :=
  ObjectProperty.homMk
    { f := Functor.whiskerRight f (Weil.constantSheaf S F R)
      h := NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        ModuleCat.hom_ext (LinearMap.ext fun (s : LocallyConstant (PrimeSpectrum p.unop.ring) _) ↦
          LocallyConstant.ext fun P ↦ (congr(($hf).app m (s P))).symm)))) }

/-- An exact sequence of values gives an exact sequence of constant Weil sheaves. -/
theorem shortExact_constantMap (h₁ : ∀ m, Function.Injective (f.app m))
    (h₂ : ∀ m, Function.Exact (f.app m) (g.app m)) (h₃ : ∀ m, Function.Surjective (g.app m)) :
    ∃ w, (ShortComplex.mk (constantMap S F hf) (constantMap S F hg) w).ShortExact := by
  have w : constantMap S F hf ≫ constantMap S F hg = 0 :=
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
        fun (s : LocallyConstant (PrimeSpectrum p.unop.ring) (M₁.obj m)) ↦
          LocallyConstant.ext fun P ↦ (h₂ m).apply_apply_eq_zero (s P)))))))
  have hE : (ShortComplex.mk _ _ w).Exact := by
    refine ((ShortComplex.mk _ _ w).exact_map_iff_of_faithful (forgetSystem S F R)).1
      (exact_of_evaluation fun m ↦ exact_of_locally _ fun p s hs ↦
        ⟨⊤, GrothendieckTopology.top_mem _ _, fun q a _ ↦ ?_⟩)
    let s' : LocallyConstant (PrimeSpectrum p.ring) (M₂.obj m) := s
    have hs' (P : PrimeSpectrum p.ring) : g.app m (s' P) = 0 :=
      DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.ring) (M₃.obj m)) hs P
    exact ⟨(s'.map (Function.invFun (f.app m))).comap (Weil.spectrumMap a), LocallyConstant.ext
      fun P ↦ Function.invFun_eq ((h₂ m _).1 (hs' _))⟩
  have : Mono (constantMap S F hf) := by
    have (m : ℕᵒᵖ) : Mono (((forgetSystem S F R).map (constantMap S F hf)).app m) :=
      mono_of_injective fun p s t h ↦ LocallyConstant.ext fun P ↦ h₁ m
        (DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.unop.ring) (M₂.obj m)) h P)
    exact (forgetSystem S F R).mono_of_mono_map (NatTrans.mono_of_mono_app _)
  have : Epi (constantMap S F hg) := by
    have (m : ℕᵒᵖ) : Epi (((forgetSystem S F R).map (constantMap S F hg)).app m) :=
      epi_of_locally fun p t ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun q a _ ↦
        let t' : LocallyConstant (PrimeSpectrum p.ring) (M₃.obj m) := t
        ⟨(t'.map (Function.surjInv (h₃ m))).comap (Weil.spectrumMap a),
          LocallyConstant.ext fun _ ↦ Function.surjInv_eq (h₃ m) _⟩⟩
    exact (forgetSystem S F R).epi_of_epi_map (NatTrans.epi_of_epi_app _)
  exact ⟨w, { exact := hE }⟩

end WebsterWilliamson
