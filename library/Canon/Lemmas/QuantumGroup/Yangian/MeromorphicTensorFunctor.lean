/-
Meromorphic tensor structures in terms of the functor of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopAssoc
import Canon.Lemmas.QuantumGroup.Yangian.MeromorphicTensorClauses
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FunctorExistence

/-!
# Meromorphic tensor structures on the functor of Gautam and Toledano Laredo

The functor `Γ` of Gautam and Toledano Laredo goes from the non-congruent modules over the Yangian
to the modules over the quantum loop algebra.  A meromorphic tensor structure on it consists of
isomorphisms `Γ(V) ⊗_ζ Γ(W) → Γ(V ⊗_s W)` of modules.

## Main results

* `QuantumGroup.Yangian.isMeromorphicTensorStructure_iff_isGTLFunctor`
-/

noncomputable section

open CategoryTheory Filter StatementNotions TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}

/-- The zero module is non-congruent. -/
private theorem isNonCongruentModule_punit :
    IsNonCongruentModule C ħ (ModuleCat.of (Yangian C ħ) PUnit.{1}) := by
  refine ⟨inferInstance, fun s i a ha => ?_⟩
  have h := ha 1 fun n => Subsingleton.elim _ _
  simp at h

variable [Fintype I] {Γ : ObjectProperty.FullSubcategory
    (fun V : ModuleCat.{0} (Yangian C ħ) => IsNonCongruentModule C ħ V) ⥤
      ModuleCat.{0} (QuantumAffine C q)}
  {g : ∀ V, V.obj ≃ₗ[ℂ] Γ.obj V}
  {J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- **Meromorphic tensor structures on the functor `Γ` of Gautam and Toledano Laredo.**  Let `Γ`
be this functor, with `Γ(V) = V` as a space by `g V`.  The operators `J_{V,W}(s)` are a meromorphic
tensor structure if and only if, for all non-congruent modules, they are a meromorphic function of
`s` with values in `GL(V ⊗ W)`, natural in `V` and `W`, and isomorphisms of modules
`Γ(V) ⊗_ζ Γ(W) ≅ Γ(V ⊗_s W)`, `ζ = exp(2πis)`, which satisfy
`J_{U ⊗_{s₁} V,W}(s₂) (J_{U,V}(s₁) ⊗ 1) = J_{U,V ⊗_{s₂} W}(s₁ + s₂) (1 ⊗ J_{V,W}(s₂))`. -/
theorem isMeromorphicTensorStructure_iff_isGTLFunctor (h : IsGTLFunctor C ħ c g) :
    IsMeromorphicTensorStructure C ħ q c J ↔
      (∀ V W : ObjectProperty.FullSubcategory fun V : ModuleCat.{0} (Yangian C ħ) =>
          IsNonCongruentModule C ħ V,
        (∀ (φ : Module.Dual ℂ (V.obj ⊗[ℂ] W.obj)) x,
          MeromorphicOn (fun s => φ (J V.obj W.obj s x)) Set.univ) ∧
        (∀ᶠ s in codiscrete ℂ, IsUnit (J V.obj W.obj s)) ∧
        (∀ {V' W'} (f : V ⟶ V') (k : W ⟶ W'), ∀ᶠ s in codiscrete ℂ, ∀ x,
          J V'.obj W'.obj s (map (f.hom.hom.restrictScalars ℂ) (k.hom.hom.restrictScalars ℂ) x) =
            map (f.hom.hom.restrictScalars ℂ) (k.hom.hom.restrictScalars ℂ)
              (J V.obj W.obj s x)) ∧
        ∀ᶠ s in codiscrete ℂ, ∀ (U) (e : V.obj ⊗[ℂ] W.obj ≃ₗ[ℂ] U.obj)
          (T : ModuleCat.{0} (QuantumAffine C q)) (t : Γ.obj V ⊗[ℂ] Γ.obj W ≃ₗ[ℂ] T),
          IsDrinfeldTensor C ħ s e → QuantumAffine.IsDrinfeldTensor C q
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)) t →
          ∃ j : T ≅ Γ.obj U, ∀ v w,
            j.hom (t (g V v ⊗ₜ g W w)) = g U (e (J V.obj W.obj s (v ⊗ₜ w)))) ∧
      ∀ U V W : ObjectProperty.FullSubcategory fun V : ModuleCat.{0} (Yangian C ħ) =>
          IsNonCongruentModule C ħ V,
        ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ, ∀ (P Q : ModuleCat.{0} (Yangian C ħ))
          (e : U.obj ⊗[ℂ] V.obj ≃ₗ[ℂ] P) (e' : V.obj ⊗[ℂ] W.obj ≃ₗ[ℂ] Q),
          IsNonCongruentModule C ħ P → IsNonCongruentModule C ħ Q →
          IsDrinfeldTensor C ħ s₁ e → IsDrinfeldTensor C ħ s₂ e' → ∀ x,
            TensorProduct.assoc ℂ _ _ _ (e.symm.rTensor _ (J P W.obj s₂
              (e.rTensor _ ((J U.obj V.obj s₁).rTensor _ x)))) =
            e'.symm.lTensor _ (J U.obj Q (s₁ + s₂) (e'.lTensor _
              ((J V.obj W.obj s₂).lTensor _ (TensorProduct.assoc ℂ _ _ _ x)))) := by
  constructor
  · intro H
    refine ⟨fun V W => ⟨H.meromorphic _ _ V.2 W.2, H.isUnit _ _ V.2 W.2,
      fun {V' W'} f k => H.natural _ _ _ _ V.2 V'.2 W.2 W'.2 f.hom k.hom, ?_⟩, fun U V W => ?_⟩
    · filter_upwards [H.isUnit _ _ V.2 W.2, H.intertwines _ _ V.2 W.2] with s hs hi U e T t he ht
      let L := LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).1 hs)
      let F := t.symm.trans ((TensorProduct.congr (g V) (g W)).symm.trans
        (L.trans (e.trans (g U))))
      refine ⟨LinearEquiv.toModuleIso { F with
        map_smul' := hi U.obj e _ _ _ T (g V) (g W) (g U) t he U.2 (h.isGTLAction V)
          (h.isGTLAction W) (h.isGTLAction U) ht }, fun v w => ?_⟩
      change g U (e (L ((TensorProduct.congr (g V) (g W)).symm (t.symm (t (g V v ⊗ₜ g W w)))))) = _
      simp [L]
    · filter_upwards [H.hexagon _ _ _ U.2 V.2 W.2] with s₁ h₁
      filter_upwards [h₁] with s₂ h₂ P Q e e' hP hQ he he' x
      exact h₂ P Q e e' he he' hP hQ x
  · rintro ⟨h1, h2⟩
    let O : ObjectProperty.FullSubcategory fun V : ModuleCat.{0} (Yangian C ħ) =>
      IsNonCongruentModule C ħ V := ⟨_, isNonCongruentModule_punit⟩
    obtain ⟨hħ, hq, hc⟩ := (h.param_and_map_apply (V := O) (W := O)).1
    refine ⟨hħ, hq, hc, fun _ => id, fun V W hV hW => (h1 ⟨V, hV⟩ ⟨W, hW⟩).1,
      fun V V' W W' hV hV' hW hW' f k => (h1 ⟨V, hV⟩ ⟨W, hW⟩).2.2.1 (V' := ⟨V', hV'⟩)
        (W' := ⟨W', hW'⟩) ⟨f⟩ ⟨k⟩, fun V W hV hW => (h1 ⟨V, hV⟩ ⟨W, hW⟩).2.1,
      fun V W hV hW => ?_, fun U V W hU hV hW => ?_⟩
    · filter_upwards [(h1 ⟨V, hV⟩ ⟨W, hW⟩).2.2.2] with s hs U e GV GW GU T gV gW gU t he hU hgV
        hgW hgU ht a x
      have hk {V : ModuleCat.{0} (Yangian C ħ)} (hV : IsNonCongruentModule C ħ V)
          {G : ModuleCat.{0} (QuantumAffine C q)} {k : V ≃ₗ[ℂ] G}
          (hk : IsGTLAction (q := q) C ħ c k) (a : QuantumAffine C q) (x : Γ.obj ⟨V, hV⟩) :
          ((g ⟨V, hV⟩).symm.trans k) (a • x) = a • ((g ⟨V, hV⟩).symm.trans k) x := by
        simpa using MeromorphicTensor.apply_symm_smul (h.isGTLAction ⟨V, hV⟩) hk (.refl _ _) a
          ((g ⟨V, hV⟩).symm x)
      obtain ⟨j, hj⟩ := hs ⟨U, hU⟩ e T _ he (GTL.isDrinfeldTensor_congr (hk hV hgV) (hk hW hgW) ht)
      have h3 (y : V ⊗[ℂ] W) : j.hom (t (TensorProduct.congr gV gW y)) =
          g ⟨U, hU⟩ (e (J V W s y)) := by
        induction y with
        | zero => simp
        | tmul v w => simpa using hj v w
        | add y y' hy hy' => simp only [map_add, hy, hy']
      have h4 (y : T) : gU (e (J V W s ((TensorProduct.congr gV gW).symm (t.symm y)))) =
          ((g ⟨U, hU⟩).symm.trans gU) (j.hom y) := by
        have := h3 ((TensorProduct.congr gV gW).symm (t.symm y))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
        simp [this]
      rw [h4, h4, ← hk hU hgU, map_smul]
    · filter_upwards [h2 ⟨U, hU⟩ ⟨V, hV⟩ ⟨W, hW⟩] with s₁ h₁
      filter_upwards [h₁] with s₂ h₂ P Q e e' he he' hP hQ x
      exact h₂ P Q e e' hP hQ he he' x

end QuantumGroup.Yangian

end
