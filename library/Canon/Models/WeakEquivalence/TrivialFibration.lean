import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts

universe u

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory SemiCartesianMonoidalCategory Opposite

namespace WeakEquivalence

variable (S : SSet.{u})

/-- The two ends of the cylinder `S ⊗ Δ[1]` are disjoint. -/
theorem ι₀_app_ne_ι₁_app (n : SimplexCategoryᵒᵖ) (a b : S.obj n) :
    (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app n a ≠ (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app n b := by
  intro e
  have h0 : (snd S Δ[1]).app n ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app n a) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : S ⟶ Δ[1]).app n a :=
    congrArg (fun φ : S ⟶ Δ[1] => φ.app n a) (SSet.ι₀_snd S)
  have h1 : (snd S Δ[1]).app n ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app n b) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : S ⟶ Δ[1]).app n b :=
    congrArg (fun φ : S ⟶ Δ[1] => φ.app n b) (SSet.ι₁_snd S)
  have e1 := h0.symm.trans ((congrArg ((snd S Δ[1]).app n) e).trans h1)
  have key : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op
        ((Δ[1] : SSet.{u}).map (n.unop.const ⦋0⦌ 0).op v) = v := fun v => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      SimplexCategory.hom_zero_zero (_ ≫ _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have e2 : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 1 :=
    (key _).symm.trans ((congrArg
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) e1).trans (key _))
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective e2) (by decide)

/-- The map `S ⨿ S ⟶ S ⊗ Δ[1]` induced by the two end inclusions `ι₀` and `ι₁` into the
cylinder `S ⊗ Δ[1]` is a monomorphism. -/
theorem mono_coprod_desc_ι : Mono (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  obtain ⟨-, -, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1
    ⟨isColimitMapCoconeBinaryCofanEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
      coprod.inl coprod.inr (isColimitOfPreserves _ (coprodIsCoprod S S))⟩
  have hsurj : ∀ x : (S ⨿ S).obj n, (∃ a, (coprod.inl : S ⟶ S ⨿ S).app n a = x) ∨
      ∃ b, (coprod.inr : S ⟶ S ⨿ S).app n b = x := fun x => by
    exact (Set.ext_iff.1 hcompl.codisjoint.eq_top x).2 (Set.mem_univ x)
  have hl (a : S.obj n) : (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁).app n
      ((coprod.inl : S ⟶ S ⨿ S).app n a) = (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app n a :=
    congrArg (fun φ : S ⟶ S ⊗ Δ[1] => φ.app n a) (coprod.inl_desc _ _)
  have hr (a : S.obj n) : (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁).app n
      ((coprod.inr : S ⟶ S ⨿ S).app n a) = (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app n a :=
    congrArg (fun φ : S ⟶ S ⊗ Δ[1] => φ.app n a) (coprod.inr_desc _ _)
  have f0 (a : S.obj n) : (fst S Δ[1]).app n ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app n a) = a :=
    congrArg (fun φ : S ⟶ S => φ.app n a) (SSet.ι₀_fst S)
  have f1 (a : S.obj n) : (fst S Δ[1]).app n ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app n a) = a :=
    congrArg (fun φ : S ⟶ S => φ.app n a) (SSet.ι₁_fst S)
  intro x x' e
  rcases hsurj x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hsurj x' with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [hl, hl] at e
    rw [← f0 a, e, f0]
  · rw [hl, hr] at e
    exact absurd e (ι₀_app_ne_ι₁_app S n a b)
  · rw [hr, hl] at e
    exact absurd e.symm (ι₀_app_ne_ι₁_app S n b a)
  · rw [hr, hr] at e
    rw [← f1 a, e, f1]

variable {S} {T : SSet.{u}} (p : S ⟶ T)

/-- A map that lifts against the boundary inclusions has a section `s` with `p ≫ s` homotopic to the
identity. -/
theorem exists_section_homotopy
    (hp : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    ∃ s : T ⟶ S, s ≫ p = 𝟙 T ∧ Nonempty (SSet.Homotopy (p ≫ s) (𝟙 S)) := by
  have hm : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hp n
  have h1 : HasLiftingProperty (⊥ : T.Subcomplex).ι p :=
    hm _ (MorphismProperty.monomorphisms.infer_property _)
  have sq1 : CommSq (SSet.Subcomplex.isInitialBot.to S) (⊥ : T.Subcomplex).ι p (𝟙 T) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq1.lift ≫ p = 𝟙 T := sq1.fac_right
  have := mono_coprod_desc_ι S
  have h2 : HasLiftingProperty (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁) p :=
    hm _ (MorphismProperty.monomorphisms.infer_property _)
  have sq2 : CommSq (coprod.desc (p ≫ sq1.lift) (𝟙 S))
      (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁) p (fst S Δ[1] ≫ p) :=
    ⟨coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, Category.assoc, hs, Category.comp_id,
        ← Category.assoc, SSet.ι₀_fst, Category.id_comp])
      (by rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
        ← Category.assoc, SSet.ι₁_fst, Category.id_comp])⟩
  refine ⟨sq1.lift, hs, ⟨{ h := sq2.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · have e := congrArg (fun φ => coprod.inl ≫ φ) sq2.fac_left
    simp only [coprod.inl_desc, coprod.inl_desc_assoc] at e
    exact e
  · have e := congrArg (fun φ => coprod.inr ≫ φ) sq2.fac_left
    simp only [coprod.inr_desc, coprod.inr_desc_assoc] at e
    exact e
  · ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- A map that lifts against the boundary inclusions is a homotopy equivalence on chains. -/
theorem exists_homotopyEquiv_chainComplex {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] (M : C)
    (hp : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    ∃ e : HomotopyEquiv (S.chainComplex M) (T.chainComplex M),
      e.hom = SSet.chainComplexMap p M := by
  obtain ⟨s, hs, ⟨H⟩⟩ := exists_section_homotopy p hp
  exact ⟨
    { hom := SSet.chainComplexMap p M
      inv := SSet.chainComplexMap s M
      homotopyHomInvId :=
        (Homotopy.ofEq (((SSet.chainComplexFunctor C).obj M).map_comp p s).symm).trans
          ((H.chainComplexMap M).trans
            (Homotopy.ofEq (((SSet.chainComplexFunctor C).obj M).map_id S)))
      homotopyInvHomId := Homotopy.ofEq (by
        rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]) }, rfl⟩

end WeakEquivalence
