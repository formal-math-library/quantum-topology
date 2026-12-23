/-
Existence and uniqueness of the functor of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FunctorExamples
import Canon.StatementNotions.GTLFunctor

/-!
# Existence and uniqueness of the functor of Gautam and Toledano Laredo

The functor from the non-congruent modules over a Yangian to the modules over the quantum loop
algebra exists for all parameters and constants of the source, and it is unique.

## Main results

* `StatementNotions.MeromorphicTensor.exists_isGTLFunctor`: existence.
* `StatementNotions.MeromorphicTensor.isGTLFunctor_iff_existsUnique_iso`: uniqueness.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open CategoryTheory QuantumGroup FurtherProofs.GautamToledanoLaredo
open scoped ModuleCat

variable {I : Type} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}

/-- **The functor of Gautam and Toledano Laredo** exists if `ħ` is not rational, `q = exp(πiħ)` and
`c_i^+ c_i^- = d_i Γ(ħ d_i)²`. -/
theorem exists_isGTLFunctor (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    ∃ (Φ : ObjectProperty.FullSubcategory
        (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V) ⥤
          ModuleCat.{0} (QuantumAffine C q))
      (g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V), IsGTLFunctor C ħ c g := by
  obtain ⟨Φ, g, h1, h2⟩ := exists_functor_isGTLAction hq hħ hc
  exact ⟨Φ, g, h1, fun {V W} => h2 V W⟩

variable {Φ Φ' : ObjectProperty.FullSubcategory
    (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V) ⥤
      ModuleCat.{0} (QuantumAffine C q)}
  {g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V} {g' : ∀ V, V.obj ≃ₗ[ℂ] Φ'.obj V}

/-- **The functor is unique**: the functors of Gautam and Toledano Laredo are those isomorphic to
one of them, by one isomorphism which respects the identifications of the spaces. -/
theorem isGTLFunctor_iff_existsUnique_iso (h : IsGTLFunctor C ħ c g) :
    IsGTLFunctor C ħ c g' ↔ ∃! e : Φ ≅ Φ', ∀ V v, e.hom.app V (g V v) = g' V v := by
  constructor
  · intro h'
    have h0 V (a : QuantumAffine C q) w : g' V ((g V).symm (a • w)) =
        a • g' V ((g V).symm w) := by
      simpa using apply_symm_smul (h.isGTLAction V) (h'.isGTLAction V) (.refl _ _) a ((g V).symm w)
    let t V : Φ.obj V ≅ Φ'.obj V :=
      LinearEquiv.toModuleIso { (g V).symm.trans (g' V) with map_smul' := h0 V }
    have ht {V} v : (t V).hom (g V v) = g' V v := congrArg (g' V) ((g V).symm_apply_apply v)
    have hext {V} {N : ModuleCat.{0} (QuantumAffine C q)} {k k' : Φ.obj V ⟶ N}
        (hk : ∀ v, k (g V v) = k' (g V v)) : k = k' :=
      ModuleCat.hom_ext (LinearMap.ext ((g V).surjective.forall.2 hk))
    refine ⟨NatIso.ofComponents t fun {V W} f => hext fun v => ?_, fun V v => ht v,
      fun e he => Iso.ext (NatTrans.ext (funext fun V => hext fun v => (he V v).trans (ht v).symm))⟩
    refine (congrArg (t W).hom (h.param_and_map_apply.2 f v)).trans ?_
    rw [ht, ← h'.param_and_map_apply.2 f v, ← ht]
    rfl
  · rintro ⟨e, he, -⟩
    refine ⟨fun V => ?_, fun {V W} => ⟨(h.param_and_map_apply (V := V) (W := V)).1, fun f v => ?_⟩⟩
    · let j : Φ.obj V ≃ₗ[ℂ] Φ'.obj V := (e.app V).toLinearEquiv.restrictScalars ℂ
      have hj : g' V = (g V).trans j := LinearEquiv.ext fun v => (he V v).symm
      exact hj ▸ isGTLAction_trans (h.isGTLAction V) j (e.app V).toLinearEquiv.map_smul
    · rw [← he, ← he, ← h.param_and_map_apply.2 f v]
      exact (ConcreteCategory.congr_hom (e.hom.naturality f) (g V v)).symm

end StatementNotions.MeromorphicTensor
