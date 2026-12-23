import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Yoneda
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.RegularModule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# Module functors that reach the unit

If endomorphisms of the unit of a cocomplete multifusion category `C` are faithfully seen by
their action on a compact object `g` of a semisimple module category `M`, the unit is a direct
summand of the value at `g` of the internal morphisms out of `g`, a module functor from `M` to `C`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace Canon

universe w v u₁ u₂

attribute [local instance] MonoidalCategory.selfLeftAction

variable {k : Type w} [Field k]

variable {C : Type u₁} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {M : Type u₂} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalLeftAction C M]

/-- If an endomorphism of the unit that acts by zero on the compact object `g` is zero, some
cocontinuous module functor to `C` has a value with the unit as a direct summand. -/
theorem CocontinuousModuleFunctor.exists_retract_unit
    (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m))
    (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
    (g : M) [IsFinitelyPresentable.{v} g] (hg : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ⊵ₗ g = 0 → e = 0) :
    ∃ (φ : CocontinuousModuleFunctor k C M C) (m : M),
      Nonempty (Retract (𝟙_ C) (φ.obj.functor.obj m)) := by
  obtain ⟨U, adj, -, hU, htau⟩ := exists_internalHom hMr hMl g
  have hC : ∀ x : C, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ C) :=
    fun x ↦ ⟨inferInstanceAs (tensorRight x).Additive, inferInstanceAs ((tensorRight x).Linear k),
      IsIndMultifusionCategory.preservesColimits_tensorRight (k := k) x⟩
  have : Mono (InternalEnd.one adj) := Preadditive.mono_of_cancel_zero _ fun {W} a ha ↦ by
    obtain ⟨r, hr⟩ :=
      IsIndFiniteSemisimple.exists_retraction_of_mono k (kernel.ι (InternalEnd.one adj))
    have := (hMr g).additive
    have h : (r ≫ kernel.ι (InternalEnd.one adj)) ⊵ₗ g = 0 := by
      have h0 : (r ≫ kernel.ι (InternalEnd.one adj) ≫ InternalEnd.one adj) ⊵ₗ g ≫
          InternalEnd.ev adj g = 0 := by
        rw [kernel.condition, comp_zero]
        exact (congrArg (· ≫ InternalEnd.ev adj g)
          ((MonoidalLeftAction.actionRight C g).map_zero _ _)).trans zero_comp
      rw [← Category.assoc r, comp_actionHomLeft, Category.assoc,
        InternalEnd.one_ev] at h0
      exact (cancel_mono (λₗ[C] g).hom).1 (h0.trans zero_comp.symm)
    have hι : kernel.ι (InternalEnd.one adj) = 0 := by
      have h1 := kernel.ι (InternalEnd.one adj) ≫= hg _ h
      rwa [← Category.assoc, hr, Category.id_comp, comp_zero] at h1
    rw [← kernel.lift_ι _ a ha, hι, comp_zero]
  obtain ⟨r, hr⟩ := IsIndFiniteSemisimple.exists_retraction_of_mono k (InternalEnd.one adj)
  exact ⟨CocontinuousModuleFunctor.free adj hU hC (𝟙_ C), g,
    ⟨(Retract.mk (InternalEnd.one adj) r hr).trans
      (Retract.ofIso (ρ_ (U.obj g)).symm)⟩⟩

end Canon
