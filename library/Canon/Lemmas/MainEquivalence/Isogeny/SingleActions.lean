import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.LanglandsTheory.Hecke.FirstColour
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Maps of families that keep the action of one colour

A map of coCartesian fibrations over a category that keeps the coCartesian edges over two arrows
keeps those over the composite.  In an operation on a module the first colour acts alone, and then
the others.  So a map of families keeps the coCartesian edges over all operations when it does so
over those in which at most one colour acts.

## Main results

* `InfinityCat.isCoCartesianEdge_app_composite`: edges over composites.
* `MainEquivalence.isCoCartesianEdge_app_of_single_acts`: operations on modules.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat LanglandsStatement LanglandsTheory.Hecke
  LanglandsStatement.ModuleOperation

/-- **Edges over composites**: a map of coCartesian fibrations keeps the coCartesian edges over the
composite of two arrows when it keeps those over both. -/
theorem InfinityCat.isCoCartesianEdge_app_composite {D : Type u} [Category.{0} D] {A B : SSet.{u}}
    {p : A ⟶ nerve D} {q : B ⟶ nerve D} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {F : A ⟶ B} (hF : F ≫ q = p) {x y z : D} {f : x ⟶ y} {g : y ⟶ z}
    (h₁ : ∀ e, IsCoCartesianEdge p e → p.app _ e = ComposableArrows.mk₁ f →
      IsCoCartesianEdge q (F.app _ e))
    (h₂ : ∀ e, IsCoCartesianEdge p e → p.app _ e = ComposableArrows.mk₁ g →
      IsCoCartesianEdge q (F.app _ e)) {e : A _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hf : p.app _ e = ComposableArrows.mk₁ (f ≫ g)) : IsCoCartesianEdge q (F.app _ e) := by
  have := hp.1
  have src {a b : D} (u : a ⟶ b) :
      (nerve D).δ 1 (ComposableArrows.mk₁ u) = ComposableArrows.mk₀ a := ComposableArrows.ext₀ rfl
  have tgt {a b : D} (u : a ⟶ b) :
      (nerve D).δ 0 (ComposableArrows.mk₁ u) = ComposableArrows.mk₀ b := ComposableArrows.ext₀ rfl
  obtain ⟨e₁, hs₁, hb₁, hc₁⟩ := hp.2 (A.δ 1 e) (ComposableArrows.mk₁ f) (by
    rw [δ_naturality_apply, hf, src, src])
  obtain ⟨e₂, hs₂, hb₂, hc₂⟩ := hp.2 (A.δ 0 e₁) (ComposableArrows.mk₁ g) (by
    rw [δ_naturality_apply, hb₁, src, tgt])
  obtain ⟨t, ht₂, ht₀, ht⟩ := exists_triangle_over p e₁ e₂ hs₂.symm (ComposableArrows.mk₂ f g)
    (by rw [nerve.δ₂_mk₂_eq, hb₁]) (by rw [nerve.δ₀_mk₂_eq, hb₂])
  have h := IsCoCartesianEdge.comp_triangle hq.1 (F.app _ t)
    (by rw [← δ_naturality_apply, ht₂]; exact h₁ e₁ hc₁ hb₁)
    (by rw [← δ_naturality_apply, ht₀]; exact h₂ e₂ hc₂ hb₂)
  refine SatakeTheory.isCoCartesianEdge_app_of_same_source (b := 𝟙 _)
    (hF.trans (Category.comp_id p).symm) hp hq (w := A.δ 1 t) he
    (IsCoCartesianEdge.comp_triangle hp.1 t (ht₂ ▸ hc₁) (ht₀ ▸ hc₂)) ?_ ?_
    (by rwa [δ_naturality_apply])
  · exact hs₁.symm.trans ((congrArg (fun z => A.δ 1 z) ht₂.symm).trans
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t))
  · rw [δ_naturality_apply, ht, nerve.δ₁_mk₂_eq, hf]

namespace MainEquivalence

/-- **Operations on a module**: a map of families keeps the coCartesian edges when it keeps those
over the operations in which at most one colour acts. -/
theorem isCoCartesianEdge_app_of_single_acts {A B : SSet.{u + 1}}
    {p : A ⟶ nerve HeckeActionOperad.{u + 1}} {q : B ⟶ nerve HeckeActionOperad.{u + 1}}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {F : A ⟶ B} (hF : F ≫ q = p)
    (h : ∀ {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z), Z.scalars.card = 0 →
      (actingInputs ⟨Y, Z, f⟩).Subsingleton → ∀ e, IsCoCartesianEdge p e →
        p.app _ e = ComposableArrows.mk₁ f → IsCoCartesianEdge q (F.app _ e))
    {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z) (hY : Y.scalars.card = 0)
    (hZ : Z.scalars.card = 0) {e : A _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hf : p.app _ e = ComposableArrows.mk₁ f) : IsCoCartesianEdge q (F.app _ e) := by
  generalize hn : (actingInputs ⟨Y, Z, f⟩).ncard = n
  induction n using Nat.strong_induction_on generalizing Y e with
  | _ n ih =>
    rcases (actingInputs ⟨Y, Z, f⟩).eq_empty_or_nonempty with h₀ | h₀
    · exact h f hZ (h₀ ▸ Set.subsingleton_empty) e he hf
    obtain ⟨a, ha, hmin⟩ := exists_first_acting h₀
    have key {x} (hx : x ∈ actingInputs ⟨Y, _, eraseFirst a⟩) : x = a :=
      by_contra fun h => by simpa [eraseFirst, h] using hx.1
    refine isCoCartesianEdge_app_composite hp hq hF (f := eraseFirst a) (g := laterHom a ha)
      (h _ hY fun x hx x' hx' => (key hx).trans (key hx').symm)
      (fun e he hf => ih _ ?_ (laterHom a ha) hY he hf rfl) he
      (hf.trans (congrArg ComposableArrows.mk₁ (eraseFirst_laterHom a ha hmin).symm))
    exact hn ▸ Set.ncard_lt_ncard (actingInputs_later_ssubset a ha) (Set.toFinite _)

end MainEquivalence
