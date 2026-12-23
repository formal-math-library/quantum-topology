import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# Cancellation of coCartesian edges over nerves

Let `q : X ⟶ N(E)` be any map to the nerve of a category and `P : E ⥤ B` a functor. An edge of
`X` that is coCartesian for the composite of `q` and `P` and lies over a morphism of `E` that is
coCartesian over `B` is coCartesian for `q`
(`SSet.isCocartesianEdge_of_comp_uliftFunctor_nerveMap`): fillers in the nerve of `E` of a left
horn that start with a coCartesian morphism are equal as soon as their images in `B` are.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

attribute [local instance] uliftCategory

/-- Two simplices of the nerve of `E` are equal if they agree on the left horn, its first edge is
a morphism that is coCartesian over `B`, and their images in the nerve of `B` are equal. -/
theorem nerve_hom_ext_of_hornZero {E B : Type u} [Category.{0} E] [Category.{0} B] (P : E ⥤ B)
    {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    {n : ℕ} {a b : (Δ[n + 2] : SSet.{u}) ⟶ nerve E}
    (ha : (Λ[n + 2, 0].ι ≫ a).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = ComposableArrows.mk₁ f)
    (h : Λ[n + 2, 0].ι ≫ a = Λ[n + 2, 0].ι ≫ b) (hP : a ≫ nerveMap P = b ≫ nerveMap P) :
    a = b := by
  cases n with
  | zero =>
    apply yonedaEquiv.injective
    have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
      Subtype.ext (stdSimplex.ext _ _ (by decide))
    have key (c : (Δ[2] : SSet.{u}) ⟶ nerve E) (i : Fin 3) :
        (nerve E).δ i (yonedaEquiv c) = yonedaEquiv (stdSimplex.δ i ≫ c) := by
      obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective c
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h₂ (c : (Δ[2] : SSet.{u}) ⟶ nerve E) :
        (nerve E).δ 2 (yonedaEquiv c) = (Λ[2, 0].ι ≫ c).app _ (yonedaEquiv horn₂₀.ι₀₁) := by
      rw [key, ← yonedaEquiv_comp, ← Category.assoc, horn.ι_ι]
    have h₁ (c : (Δ[2] : SSet.{u}) ⟶ nerve E) :
        (nerve E).δ 1 (yonedaEquiv c) = (Λ[2, 0].ι ≫ c).app _ (yonedaEquiv horn₂₀.ι₀₂) := by
      rw [key, ← yonedaEquiv_comp, ← Category.assoc, horn.ι_ι]
    refine InfinityCat.eq_of_δ_eq_of_isCoCartesian P f hf _ _ ?_ ?_ ?_ ?_
    · rw [h₂, ← he]; exact ha
    · rw [h₂, ← h, ← he]; exact ha
    · rw [h₁, h₁, h]
    · rw [key, key, ← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, hP]
  | succ n =>
    exact InfinityCat.hom_ext_of_subcomplex _ (InfinityCat.hornZeroSpine n)
      (InfinityCat.hornZeroSpine_map_ι n) h

variable {E B : Type} [Category.{0} E] [Category.{0} B] {X : SSet.{u}}

/-- An edge of `X` over a morphism of `E` that is coCartesian over `B` is coCartesian for the map
`q` to the nerve of `E` as soon as it is coCartesian for the composite map to the nerve of
`B`. -/
theorem isCocartesianEdge_of_comp_uliftFunctor_nerveMap
    (q : X ⟶ uliftFunctor.{u}.obj (nerve E)) (P : E ⥤ B) {x y : E} (f : x ⟶ y)
    (hf : ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f ≫ w = P.map g →
      ∃! h : y ⟶ z, P.map h = w ∧ f ≫ h = g)
    {e : X _⦋1⦌} (he : q.app _ e = ULift.up (ComposableArrows.mk₁ f))
    (hc : IsCocartesianEdge (q ≫ uliftFunctor.{u}.map (nerveMap P)) e) :
    IsCocartesianEdge q e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l, hl, hr⟩⟩ := hc n σ (τ ≫ uliftFunctor.{u}.map (nerveMap P)) hσ
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨⟨l, hl, ?_⟩⟩⟩
  have key : (l ≫ q) ≫ nerveULiftInv E = τ ≫ nerveULiftInv E := by
    refine nerve_hom_ext_of_hornZero (ULift.downFunctor ⋙ P ⋙ ULift.upFunctor)
      (x := ULift.up.{u} x) (y := ULift.up.{u} y) f
      (fun z g w hw => hf (z := z.down) g w hw) ?_ ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, hl]
      change (nerveULiftInv E).app _ (q.app _ (σ.app _ _)) = _
      rw [hσ, he]
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    · rw [← Category.assoc, ← Category.assoc, hl, sq.w, Category.assoc]
    · have step (c : (Δ[n + 2] : SSet.{u}) ⟶ uliftFunctor.{u}.obj (nerve E)) :
          (c ≫ nerveULiftInv E) ≫ nerveMap (ULift.downFunctor ⋙ P ⋙ ULift.upFunctor) =
            (c ≫ uliftFunctor.{u}.map (nerveMap P)) ≫ nerveULiftInv B := rfl
      exact (step _).trans ((congrArg (fun φ => φ ≫ nerveULiftInv B)
        ((Category.assoc l q _).trans hr)).trans (step _).symm)
  have h := congrArg (fun φ => φ ≫ nerveULiftHom E) key
  simpa only [Category.assoc, nerveULiftInv_hom, Category.comp_id] using h

end SSet
