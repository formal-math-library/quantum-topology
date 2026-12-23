import Canon.Lemmas.MainEquivalence.Chart.TorusFrame

/-!
# Base change of glued bundles

A map of points of the stack of bundles for a Borel subgroup with a given torus bundle is a map of
algebras and a base change along it. So it carries the point of the group that glues the first
bundle to one that glues the second.

## Main results

* `LanglandsStatement.TorusFrame.IsGluedBy.of_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra TensorProduct ClassicalLanglands

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}

/-- **Base changes of glued bundles** are glued by the image of the point. -/
theorem IsGluedBy.of_hom {a b : BunUnipotentPoint P X F}
    {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)} (h : w.IsGluedBy a γ) (m : a ⟶ b) :
    w.IsGluedBy b (pointsMap k H
      (Algebra.TensorProduct.map m.borel.map.hom (AlgHom.id k w.curve.A)) γ) := by
  obtain ⟨g, e₀, e₁, rfl, h₀, h₁, h₂, h₃, h⟩ := h
  let f := m.borel.map.hom
  let t := m.borel.torsor
  let s (B : Type u) [CommRing B] [Algebra k B] : a.borel.algebra ⊗[k] B →ₐ[k]
    b.borel.algebra ⊗[k] B := Algebra.TensorProduct.map f (AlgHom.id k B)
  have hp₀ : (algHomEquivSpec (s w.curve.A₀) ≫ e₀) ≫ a.borel.torsor.proj =
      w.cover.chart₀ b.borel.algebra ≫ (X ◁ algHomEquivSpec f) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₀).trans (w.cover.map_chart₀ f))
  have hp₁ : (algHomEquivSpec (s w.curve.A₁) ≫ e₁) ≫ a.borel.torsor.proj =
      w.cover.chart₁ b.borel.algebra ≫ (X ◁ algHomEquivSpec f) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (w.cover.map_chart₁ f))
  have hs (B : Type u) [CommRing B] [Algebra k B] : algHomEquivSpec (s B) ≫
      algHomEquivSpec (Algebra.TensorProduct.includeRight : B →ₐ[k] a.borel.algebra ⊗[k] B) =
        algHomEquivSpec Algebra.TensorProduct.includeRight := by
    rw [← algHomEquivSpec_comp]
    exact congrArg _ (AlgHom.ext fun x => by simp [s])
  have hl₀ := t.isPullback.lift_fst _ _ hp₀
  have hl₁ := t.isPullback.lift_fst _ _ hp₁
  have hm₀ := t.isPullback.lift_snd _ _ hp₀
  have hm₁ := t.isPullback.lift_snd _ _ hp₁
  refine ⟨(s w.curve.A).comp g, t.isPullback.lift _ _ hp₀, t.isPullback.lift _ _ hp₁, rfl, hm₀, hm₁,
    ?_, ?_, ?_⟩
  · rw [← m.hom_toFixed, ← Category.assoc, hl₀, Category.assoc, h₂, ← Category.assoc, hs]
  · rw [← m.hom_toFixed, ← Category.assoc, hl₁, Category.assoc, h₃, ← Category.assoc, hs]
  · have hr₀ : algHomEquivSpec ((w.curve.res₀ b.borel.algebra).restrictScalars k) ≫
        algHomEquivSpec (s w.curve.A₀) = algHomEquivSpec (s w.curve.A) ≫
          algHomEquivSpec ((w.curve.res₀ a.borel.algebra).restrictScalars k) := by
      rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
      exact congrArg _ (Algebra.TensorProduct.ext' fun _ _ => rfl)
    have hr₁ : algHomEquivSpec ((w.curve.res₁ b.borel.algebra).restrictScalars k) ≫
        algHomEquivSpec (s w.curve.A₁) = algHomEquivSpec (s w.curve.A) ≫
          algHomEquivSpec ((w.curve.res₁ a.borel.algebra).restrictScalars k) := by
      rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
      exact congrArg _ (Algebra.TensorProduct.ext' fun _ _ => rfl)
    refine t.isPullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₁) hr₁).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) t.act_hom).trans ?_))
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd, comp_lift_assoc]
      refine congrArg₂ (CartesianMonoidalCategory.lift · · ≫ a.borel.torsor.act) ?_
        (algHomEquivSpec_comp _ _)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl₀).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₀) hr₀).trans (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm₁).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) b.borel.torsor.act_proj).trans ?_))
      refine (lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hm₀).trans (w.cover.isPullback_chart b.borel.algebra).w))

end LanglandsStatement.TorusFrame

end
