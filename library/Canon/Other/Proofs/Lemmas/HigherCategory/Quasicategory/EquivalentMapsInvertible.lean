import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Equivalent maps into a quasicategory

In a quasicategory invertible homotopies reverse and compose, so equivalent maps are joined by one
of them, and a map equivalent to a constant one has values in the core.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {C S : SSet.{u}} {f g l : C ⟶ S}

/-- A homotopy with the interval in front. -/
noncomputable abbrev Homotopy.cylinder (H : Homotopy f g) : Δ[1] ⊗ C ⟶ S :=
  lift (snd _ _) (fst _ _) ≫ H.h

theorem Homotopy.atTime_zero_cylinder (H : Homotopy f g) : atTime 0 C ≫ H.cylinder = f := by
  refine Eq.trans ?_ H.h₀
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    congrArg (H.h.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  ext k; rfl

theorem Homotopy.atTime_one_cylinder (H : Homotopy f g) : atTime 1 C ≫ H.cylinder = g := by
  refine Eq.trans ?_ H.h₁
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    congrArg (H.h.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  ext k; rfl

/-- The edges traced by points are those of the tracks. -/
theorem Homotopy.IsInvertible.cylinder {H : Homotopy f g} (hH : H.IsInvertible) :
    IsPointwiseInvertible H.cylinder := fun c ↦ by
  refine isEquivalenceEdge_of_edge_eq ?_ (hH c)
  refine congrArg (H.h.app _) (Prod.ext ?_ (stdSimplex.objEquiv.injective ?_))
  · exact Edge.id_edge c
  · ext k; fin_cases k <;> rfl

/-- A pointwise invertible cylinder is an invertible homotopy between its ends. -/
theorem IsPointwiseInvertible.exists_homotopy {h : Δ[1] ⊗ C ⟶ S} (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 C ≫ h = f) (h₁ : atTime 1 C ≫ h = g) :
    ∃ H : Homotopy f g, H.IsInvertible := by
  let H : Homotopy f g :=
    { h := lift (snd _ _) (fst _ _) ≫ h
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by
        refine Eq.trans ?_ h₀
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
          congrArg (h.app m) (Prod.ext (stdSimplex.objEquiv.injective ?_) rfl)
        ext k; rfl
      h₁ := by
        refine Eq.trans ?_ h₁
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
          congrArg (h.app m) (Prod.ext (stdSimplex.objEquiv.injective ?_) rfl)
        ext k; rfl }
  refine ⟨H, fun c ↦ isEquivalenceEdge_of_edge_eq ?_ (hh c)⟩
  refine congrArg (h.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
  · ext k; fin_cases k <;> rfl
  · exact (Edge.id_edge c).symm

variable [Quasicategory S]

/-- Invertible homotopies into a quasicategory reverse. -/
theorem Homotopy.IsInvertible.exists_reverse {H : Homotopy f g} (hH : H.IsInvertible) :
    ∃ H' : Homotopy g f, H'.IsInvertible := by
  obtain ⟨K, hK, -, hK'⟩ := hH.cylinder.exists_inverse_lift hasEquivalenceHornFillers.lifts_from
    (Limits.terminal.from _) (Limits.terminal.hom_ext _ _)
  exact hK'.exists_homotopy ((atTime_inverseSide hK).1.trans H.atTime_one_cylinder)
    ((atTime_inverseSide hK).2.trans H.atTime_zero_cylinder)

/-- Invertible homotopies into a quasicategory compose. -/
theorem Homotopy.IsInvertible.exists_comp {H : Homotopy f g} (hH : H.IsInvertible)
    {K : Homotopy g l} (hK : K.IsInvertible) : ∃ L : Homotopy f l, L.IsInvertible := by
  obtain ⟨H', hH'⟩ := hH.exists_reverse
  let A : ((Δ[1] : SSet.{u}) ⊗ C).Subcomplex :=
    Subcomplex.preimage (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (fst _ _)
  let v : ∀ {m : SimplexCategoryᵒᵖ}, (A : SSet.{u}).obj m → Fin 2 :=
    fun z ↦ stdSimplex.asOrderHom z.1.1 0
  have hb : ∀ {m : SimplexCategoryᵒᵖ} (z : (A : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom z.1.1 i = 0) ∨ ∀ i, stdSimplex.asOrderHom z.1.1 i = 1 :=
    fun z ↦ eq_or_eq_of_mem_boundary_one z.2
  have hv : ∀ {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (z : (A : SSet.{u}).obj m),
      v ((A : SSet.{u}).map φ z) = v z := fun {m m'} φ z ↦ by
    change stdSimplex.asOrderHom z.1.1 (φ.unop.toOrderHom 0) = stdSimplex.asOrderHom z.1.1 0
    rcases hb z with e | e <;> exact (e _).trans (e 0).symm
  let f' : (A : SSet.{u}) ⟶ S :=
    { app := fun m ↦ ↾fun z ↦ if v z = 0 then f.app m z.1.2 else l.app m z.1.2
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change (if v ((A : SSet.{u}).map φ z) = 0 then f.app m' (C.map φ z.1.2)
          else l.app m' (C.map φ z.1.2)) =
          S.map φ (if v z = 0 then f.app m z.1.2 else l.app m z.1.2)
        rw [hv]
        split_ifs <;> exact NatTrans.naturality_apply _ φ _ }
  let h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S :=
    { app := fun m ↦ ↾fun z ↦
        if v z.2 = 0 then H'.cylinder.app m (z.1, z.2.1.2) else l.app m z.2.1.2
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change (if v ((A : SSet.{u}).map φ z.2) = 0 then
            H'.cylinder.app m'
              (((((Δ[1] : SSet.{u}) ⊗ C).map φ (z.1, z.2.1.2)) :
                ((Δ[1] : SSet.{u}) ⊗ C).obj m'))
          else l.app m' (C.map φ z.2.1.2)) = S.map φ
            (if v z.2 = 0 then H'.cylinder.app m (z.1, z.2.1.2) else l.app m z.2.1.2)
        rw [hv]
        split_ifs
        · exact NatTrans.naturality_apply H'.cylinder φ
            ((z.1, z.2.1.2) : ((Δ[1] : SSet.{u}) ⊗ C).obj m)
        · exact NatTrans.naturality_apply l φ _ }
  have hh : IsPointwiseInvertible h := fun c ↦ by
    have e : v ((A : SSet.{u}).σ 0 c) = v c := hv _ c
    by_cases hc : v c = 0
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (if_pos (e.trans hc)).symm
        (hH'.cylinder c.1.2)
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (S.σ 0 (l.app _ c.1.2)))
        (Eq.trans ?_ (if_neg fun h ↦ hc (e.symm.trans h)).symm) (isEquivalenceEdge_σ _)
      exact (NatTrans.naturality_apply l (SimplexCategory.σ (0 : Fin 1)).op c.1.2).symm
  have h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ K.cylinder :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change (if v z = 0 then (atTime 0 C ≫ H'.cylinder).app m z.1.2 else l.app m z.1.2) = _
      rw [H'.atTime_zero_cylinder]
      rcases hb z with e | e
      · rw [if_pos (e 0)]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app K.atTime_zero_cylinder m)
            z.1.2).symm.trans
          (congrArg (K.cylinder.app m) (Prod.ext (stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ (e k).symm)))) rfl))
      · rw [if_neg (by rw [show v z = 1 from e 0]; decide)]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app K.atTime_one_cylinder m)
            z.1.2).symm.trans
          (congrArg (K.cylinder.app m) (Prod.ext (stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ (e k).symm)))) rfl))
  have h₁ : atTime 1 (A : SSet.{u}) ≫ h = f' :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change (if v z = 0 then (atTime 1 C ≫ H'.cylinder).app m z.1.2 else l.app m z.1.2) = _
      rw [H'.atTime_one_cylinder]
      rfl
  obtain ⟨L, hL, hLe⟩ :=
    exists_extension_of_homotopy_o hasEquivalenceHornFillers A f' K.cylinder h
      hh h₀ h₁
  refine IsPointwiseInvertible.exists_homotopy (h := L) (fun c ↦ hLe _ (hK.cylinder c)) ?_ ?_
  all_goals
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    have hm : ∀ t : Fin 2, (const (stdSimplex.obj₀Equiv.symm t)).app m c ∈
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun t hs ↦ by
      obtain ⟨i, hi⟩ := hs (1 - t)
      change t = 1 - t at hi
      fin_cases t <;> simp at hi
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL m) 
      ⟨(_, c), hm 0⟩).trans (if_pos ?_)
    rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL m) 
      ⟨(_, c), hm 1⟩).trans (if_neg ?_)
    exact (by decide : (1 : Fin 2) ≠ 0)

namespace AreEquivalentMaps

/-- Equivalent maps into a quasicategory are joined by one invertible homotopy. -/
theorem exists_homotopy (h : AreEquivalentMaps f g) : ∃ H : Homotopy f g, H.IsInvertible := by
  induction h with
  | rel _ _ h => exact h
  | refl f => exact ⟨Homotopy.constant f, Homotopy.isInvertible_constant f⟩
  | symm _ _ _ ih =>
    obtain ⟨H, hH⟩ := ih
    exact hH.exists_reverse
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨K, hK⟩ := ih'
    exact hH.exists_comp hK

/-- A map equivalent to a constant one has values in the core. -/
theorem range_le_core {x : S _⦋0⦌} (h : AreEquivalentMaps f (const x)) :
    Subcomplex.range f ≤ S.core := by
  obtain ⟨H, hH⟩ := h.symm.exists_homotopy
  rintro m _ ⟨a, rfl⟩ φ
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((atTime 1 C ≫ H.cylinder).app _
    (C.map φ.op a))) ?_ (hH.cylinder.isEquivalenceEdge_atTime_one _ ?_)
  · rw [H.atTime_one_cylinder]
    exact NatTrans.naturality_apply f φ.op a
  · rw [H.atTime_zero_cylinder]
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' (S.σ 0 x)) (by
      simp only [const, SimplicialObject.σ]
      exact congrArg (fun t ↦ (S.map t) x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      (isEquivalenceEdge_σ x)

end AreEquivalentMaps

end SSet
