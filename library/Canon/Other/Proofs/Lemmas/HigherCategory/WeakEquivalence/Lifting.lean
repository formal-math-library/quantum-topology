import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial

/-!
# Lifts along acyclic monomorphisms

A monomorphism which is a weak equivalence has the left lifting property with respect to the Kan
fibrations between Kan complexes.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd)
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed

universe u

namespace Canon

variable {A M E B : SSet.{u}}

/-- Two maps into a Kan complex which agree on an acyclic monomorphism are homotopic relative to
it. -/
theorem exists_homotopy_rel_of_isWeakEquivalence [SSet.KanComplex B] (i : A ⟶ M) [Mono i]
    (hi : IsWeakEquivalence i) (u v : M ⟶ B) (h : i ≫ u = i ≫ v) :
    ∃ T : M ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ T = u ∧ SSet.ι₁ ≫ T = v ∧
      i ▷ Δ[1] ≫ T = fst _ _ ≫ i ≫ u := by
  classical
  let φ : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ B :=
    { app := fun n ↦ ↾fun z ↦
        if SSet.stdSimplex.asOrderHom z.2.1 0 = 0 then u.app n z.1 else v.app n z.1
      naturality := fun n m a ↦ by
        ext ⟨x, ⟨s, hs⟩⟩
        have hconst : ∀ k, SSet.stdSimplex.asOrderHom s k = SSet.stdSimplex.asOrderHom s 0 := by
          intro k
          by_contra hk
          apply hs
          intro j
          by_contra hj
          simp only [not_exists] at hj
          have := hj k
          have := hj 0
          omega
        change ite (SSet.stdSimplex.asOrderHom s (a.unop.toOrderHom 0) = 0) _ _ =
          B.map a (ite (SSet.stdSimplex.asOrderHom s 0 = 0) _ _)
        rw [hconst]
        split
        · exact NatTrans.naturality_apply u a x
        · exact NatTrans.naturality_apply v a x }
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence i hi (inferInstance : SSet.KanComplex B)
    (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι (inferInstanceAs (Mono _))
  have sq : CommSq (curry φ) (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι
      ((MonoidalClosed.pre i).app B) (curry (fst A Δ[1] ≫ i ≫ u)) := by
    refine ⟨uncurry_injective ?_⟩
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry]
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change (if _ then u.app n (i.app n z.1) else v.app n (i.app n z.1)) = u.app n (i.app n z.1)
    split
    · rfl
    · exact (congr_arg (fun t ↦ t.app n z.1) h).symm
  have hl : M ◁ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι ≫ uncurry sq.lift = φ := by
    rw [← uncurry_natural_left, sq.fac_left, uncurry_curry]
  refine ⟨uncurry sq.lift, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (congr_arg (fun t : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ B ↦
      t.app n (x, ⟨(SSet.ι₀.app n x).2, fun hs ↦ by
        obtain ⟨k, hk⟩ := hs 1
        exact absurd (show (0 : Fin 2) = 1 from hk) (by decide)⟩)) hl).trans ?_
    change (if (0 : Fin 2) = 0 then u.app n x else v.app n x) = u.app n x
    exact if_pos rfl
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (congr_arg (fun t : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ B ↦
      t.app n (x, ⟨(SSet.ι₁.app n x).2, fun hs ↦ by
        obtain ⟨k, hk⟩ := hs 0
        exact absurd (show (1 : Fin 2) = 0 from hk) (by decide)⟩)) hl).trans ?_
    change (if (1 : Fin 2) = 0 then u.app n x else v.app n x) = v.app n x
    exact if_neg (by decide)
  · rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]

/-- A monomorphism which is a weak equivalence lifts against a Kan fibration between Kan
complexes. -/
theorem exists_lift_of_isWeakEquivalence [SSet.KanComplex E] [SSet.KanComplex B] (p : E ⟶ B)
    [Fibration p] (i : A ⟶ M) [Mono i] (hi : IsWeakEquivalence i) (σ : A ⟶ E) (τ : M ⟶ B)
    (w : σ ≫ p = i ≫ τ) : ∃ L : M ⟶ E, i ≫ L = σ ∧ L ≫ p = τ := by
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence i hi σ
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_homotopy_rel_of_isWeakEquivalence i hi τ (v ≫ p)
    (by rw [← w, reassoc_of% hv])
  obtain ⟨L, hL, hL'⟩ := exists_lift_start p i (fst A Δ[1] ≫ σ) T
    (by rw [hT, Category.assoc, w]) v
    (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hv]) hT₁.symm
  exact ⟨L, by rw [hL, ← Category.assoc, SSet.ι₀_fst, Category.id_comp], hL'.trans hT₀⟩

end Canon
