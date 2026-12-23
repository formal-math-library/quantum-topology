import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Factorisation.RootedHom

/-!
# Morphisms of chains with roots from the roots of single inputs

The root of a run is the product of those of its inputs, so a morphism of chains lifts to roots
when it does on the roots of single inputs, compatibly with squares.

## Main results

* `SatakeTheory.exists_rootedHom_of_inputs`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.Hecke (runPush isRunPushed_iff)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Maps of the roots of single inputs give a morphism** over one of chains when they square to
the images of relative determinants. -/
theorem exists_rootedHom_of_inputs (hH : IsReductive k H) {A B : RootedChainPoint.{u, w} k H X}
    (c : ChainPoint.Hom A.chain B.chain)
    (h₀ : ∀ {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap c.operation D E), E.carrier.Subsingleton →
        ∃ r : A.root D →ₛₗ[c.map.hom.toRingHom] B.root E,
          ChainPoint.IsRootSquare c h (A.isRoot D) (B.isRoot E) r) :
    ∃ m : A ⟶ B, RootedChainPoint.Hom.chain m = c := by
  have hc (E) : RootSet.IsComap c.operation (RootSet.comap c.operation E) E :=
    RootSet.isComap_comap c.operation E
  have hpush {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :=
    LanglandsTheory.exists_runPushMap hH f h
  choose r₀ hr₀ using fun E hE => h₀ (hc E) hE
  obtain ⟨r, ⟨hr, hrm⟩, -⟩ := LanglandsTheory.existsUnique_runMaps
    (Factorisation.isRootProduct_comap A c.operation) (fun _ => A.mul_bijective _)
    (T := fun D => B.root D) (ν := fun h => B.mul h)
    ⟨fun _ _ _ _ => B.mul_mul _ _ _ _, fun _ _ => B.mul_swap _ _⟩ r₀
  have hsquare (E) (x y) : B.square E (r E x ⊗ₜ r E y) =
      runPush hpush c (hc E) (A.square _ (x ⊗ₜ y)) := by
    induction E using LanglandsTheory.runs_induction with
    | h₁ E hE =>
      rw [hr E hE]
      exact (isRunPushed_iff hpush c _).1 (hr₀ E hE x y)
    | @h₂ E₁ E₂ E₃ h e₁ e₂ =>
      obtain ⟨t, rfl⟩ := (A.mul_bijective (h.comap (hc E₁) (hc E₂) (hc E₃))).2 x
      obtain ⟨s, rfl⟩ := (A.mul_bijective (h.comap (hc E₁) (hc E₂) (hc E₃))).2 y
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
      | tmul x₁ x₂ =>
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
        | tmul y₁ y₂ =>
          obtain ⟨μ, -, hμ⟩ := LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH B.chain h
          rw [hrm h, hrm h, (hμ _ _ _).1 (B.square_mul h (r E₁ x₁) (r E₁ y₁) (r E₂ x₂) (r E₂ y₂)),
            e₁, e₂]
          exact ((hμ _ _ _).1 (LanglandsTheory.isRunComposite_of_isRunPushed hH c (hc E₁) (hc E₂)
            (hc E₃) _ h ((isRunPushed_iff hpush c _).2 rfl) ((isRunPushed_iff hpush c _).2 rfl)
            ((isRunPushed_iff hpush c _).2 rfl)
            (A.square_mul (h.comap (hc E₁) (hc E₂) (hc E₃)) x₁ y₁ x₂ y₂))).symm
  obtain ⟨m, hm, -⟩ := LanglandsTheory.Hecke.exists_rootedHom
    (LanglandsSpectral.invertible_runDet_chainPoint hH) hpush c
    (fun {D E} h => (r E).comp (A.rootCast h.eq_comap))
    (fun {D E} h x y => by
      obtain rfl := h.eq_comap
      exact hsquare E x y)
    (fun {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y => by
      obtain rfl := h₁.eq_comap
      obtain rfl := h₂.eq_comap
      obtain rfl := h₃.eq_comap
      exact hrm h' x y)
  exact ⟨m, hm⟩

end SatakeTheory
