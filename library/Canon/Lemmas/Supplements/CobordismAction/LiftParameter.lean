import Canon.Lemmas.HigherCat.CoherentParameter
import Canon.Lemmas.Supplements.CobordismAction.LiftComposition

/-!
# Lifts with a parameter

Let `p : E ⟶ D` and `p' : E' ⟶ D'` be maps of diagrams of spaces, and let `m : E ⊗ H ⟶ E'` lie over
`m' : D ⊗ H ⟶ D'`.  A lift along `p` whose shape has a map to the diagram `H` of parameters gives a
lift along `p'`.

## Main definition

* `Supplements.liftSpace.withParameter`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D E' D' H H' : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}
  (m : E ⊗ H ⟶ E') (m' : D ⊗ H ⟶ D') (hm : m ≫ p' = p ▷ H ≫ m') {S A B S' A' B' : K ⥤ SSet.{u}}

/-- The data of a transformation, with a parameter. -/
def liftData.withParameter (i : S ⟶ A) (c : A ⟶ H) :
    hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) ⟶
      hoPullback (coherentNat.postcomp S p') (coherentNat.precomp i D') :=
  hoPullback.map (coherentNat.withParameter (i ≫ c) m) (coherentNat.withParameter c m')
    (coherentNat.withParameter (i ≫ c) m')
    (by rw [coherentNat.postcomp_withParameter, coherentNat.withParameter_postcomp, hm])
    (coherentNat.withParameter_precomp i c m').symm

/-- Taking the data commutes with adding a parameter. -/
theorem liftData_withParameter (i : S ⟶ A) (c : A ⟶ H) :
    liftData p i ≫ liftData.withParameter m m' hm i c =
      coherentNat.withParameter c m ≫ liftData p' i := by
  unfold liftData liftData.withParameter
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ (coherentNat.withParameter_precomp i c m).symm ?_
  rw [coherentNat.postcomp_withParameter, coherentNat.withParameter_postcomp, hm]

/-- Lifts along `p`, with a parameter, as lifts along `p'`. -/
def liftSpace.withParameter (i : S ⟶ A) (r : A ⟶ B) (c : B ⟶ H) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B E') _⦋0⦌} (hz : (coherentNat.withParameter c m).app _ z = z') :
    liftSpace p i r z ⟶ liftSpace p' i r z' :=
  hoPullback.map (coherentNat.withParameter (r ≫ c) m) (𝟙 _)
    (liftData.withParameter m m' hm i (r ≫ c)) (liftData_withParameter m m' hm i (r ≫ c)) (by
      rw [SSet.const_comp, Category.id_comp, ← hz, ← NatTrans.comp_app_apply,
        ← NatTrans.comp_app_apply, Category.assoc, liftData_withParameter, ← Category.assoc,
        ← Category.assoc, coherentNat.withParameter_precomp])

/-- Adding a parameter depends on the maps alone. -/
theorem liftSpace.withParameter_congr {m₁ m₂ : E ⊗ H ⟶ E'} {m₁' m₂' : D ⊗ H ⟶ D'} (e : m₁ = m₂)
    (e' : m₁' = m₂') (h₁ : m₁ ≫ p' = p ▷ H ≫ m₁') (h₂ : m₂ ≫ p' = p ▷ H ≫ m₂') (i : S ⟶ A)
    (r : A ⟶ B) {c₁ c₂ : B ⟶ H} (hc : c₁ = c₂) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B E') _⦋0⦌} (hz₁ : (coherentNat.withParameter c₁ m₁).app _ z = z')
    (hz₂ : (coherentNat.withParameter c₂ m₂).app _ z = z') :
    liftSpace.withParameter m₁ m₁' h₁ i r c₁ hz₁ =
      liftSpace.withParameter m₂ m₂' h₂ i r c₂ hz₂ := by
  subst e e' hc
  rfl

section Restrict

variable {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A)
  (b : B' ⟶ B)

/-- Data restrict and take a parameter in either order. -/
theorem liftData.restrict_withParameter (k : i' ≫ a = s ≫ i) (c : A ⟶ H) :
    liftData.restrict p s a k ≫ liftData.withParameter m m' hm i' (a ≫ c) =
      liftData.withParameter m m' hm i c ≫ liftData.restrict p' s a k := by
  have e : i' ≫ a ≫ c = s ≫ i ≫ c := by rw [← Category.assoc, k, Category.assoc]
  unfold liftData.restrict liftData.withParameter
  rw [hoPullback.map_comp, hoPullback.map_comp]
  simp only [coherentNat.withParameter_precomp, e]

/-- Lifts restrict and take a parameter in either order. -/
theorem liftSpace.restrict_withParameter (k : i' ≫ a = s ≫ i) (k' : r' ≫ b = a ≫ r) (c : B ⟶ H)
    {z : (coherentNat B E) _⦋0⦌} {z₁ : (coherentNat B' E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    {z₁' : (coherentNat B' E') _⦋0⦌} (hz : (coherentNat.precomp b E).app _ z = z₁)
    (hz' : (coherentNat.precomp b E').app _ z' = z₁')
    (he : (coherentNat.withParameter c m).app _ z = z')
    (he' : (coherentNat.withParameter (b ≫ c) m).app _ z₁ = z₁') :
    liftSpace.restrict p s a b k k' hz ≫ liftSpace.withParameter m m' hm i' r' (b ≫ c) he' =
      liftSpace.withParameter m m' hm i r c he ≫ liftSpace.restrict p' s a b k k' hz' := by
  have e : r' ≫ b ≫ c = a ≫ r ≫ c := by rw [← Category.assoc, k', Category.assoc]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  simp only [coherentNat.withParameter_precomp, e]
  congr 1
  exact liftData.restrict_withParameter m m' hm s a k (r ≫ c)

end Restrict

section Targets

variable (i : S ⟶ A) (r : A ⟶ B)

/-- Data may take the parameter after a map of targets. -/
theorem liftData.postcomp_withParameter {E₁ D₁ : K ⥤ SSet.{u}} {p₁ : E₁ ⟶ D₁} (e : E₁ ⟶ E)
    (d : D₁ ⟶ D) (h : p₁ ≫ d = e ≫ p) (h' : (e ▷ H ≫ m) ≫ p' = p₁ ▷ H ≫ d ▷ H ≫ m') (c : A ⟶ H) :
    liftData.postcomp e d h i ≫ liftData.withParameter m m' hm i c =
      liftData.withParameter (e ▷ H ≫ m) (d ▷ H ≫ m') h' i c := by
  unfold liftData.postcomp liftData.withParameter
  rw [hoPullback.map_comp]
  simp only [coherentNat.postcomp_withParameter]

/-- Lifts may take the parameter after a map of targets. -/
theorem liftSpace.postcomp_withParameter {E₁ D₁ : K ⥤ SSet.{u}} {p₁ : E₁ ⟶ D₁} (e : E₁ ⟶ E)
    (d : D₁ ⟶ D) (h : p₁ ≫ d = e ≫ p) (h' : (e ▷ H ≫ m) ≫ p' = p₁ ▷ H ≫ d ▷ H ≫ m') (c : B ⟶ H)
    {z : (coherentNat B E₁) _⦋0⦌} {z₁ : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z₁)
    (hz' : (coherentNat.withParameter c m).app _ z₁ = z')
    (hz'' : (coherentNat.withParameter c (e ▷ H ≫ m)).app _ z = z') :
    liftSpace.postcomp e d h i r hz ≫ liftSpace.withParameter m m' hm i r c hz' =
      liftSpace.withParameter (e ▷ H ≫ m) (d ▷ H ≫ m') h' i r c hz'' := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  unfold liftSpace.withParameter
  simp only [coherentNat.postcomp_withParameter, Category.comp_id]
  congr 1
  exact liftData.postcomp_withParameter m m' hm i e d h h' (r ≫ c)

/-- A map of parameters may be applied to the parameter or to the pairings. -/
theorem liftData.withParameter_comp {m : E ⊗ H' ⟶ E'} {m' : D ⊗ H' ⟶ D'}
    (hm : m ≫ p' = p ▷ H' ≫ m') (k : H ⟶ H') (h : (E ◁ k ≫ m) ≫ p' = p ▷ H ≫ D ◁ k ≫ m')
    (c : A ⟶ H) : liftData.withParameter m m' hm i (c ≫ k) =
      liftData.withParameter (E ◁ k ≫ m) (D ◁ k ≫ m') h i c := by
  unfold liftData.withParameter
  simp only [← coherentNat.withParameter_comp, Category.assoc]

/-- A map of parameters may be applied to the parameter or to the pairings. -/
theorem liftSpace.withParameter_comp {m : E ⊗ H' ⟶ E'} {m' : D ⊗ H' ⟶ D'}
    (hm : m ≫ p' = p ▷ H' ≫ m') (k : H ⟶ H') (h : (E ◁ k ≫ m) ≫ p' = p ▷ H ≫ D ◁ k ≫ m')
    (c : B ⟶ H) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.withParameter (c ≫ k) m).app _ z = z')
    (hz' : (coherentNat.withParameter c (E ◁ k ≫ m)).app _ z = z') :
    liftSpace.withParameter m m' hm i r (c ≫ k) hz =
      liftSpace.withParameter (E ◁ k ≫ m) (D ◁ k ≫ m') h i r c hz' := by
  unfold liftSpace.withParameter
  simp only [← coherentNat.withParameter_comp, Category.assoc]
  congr 1
  simpa only [Category.assoc] using liftData.withParameter_comp i hm k h (r ≫ c)

/-- Data do not depend on a parameter that is not used. -/
theorem liftData.withParameter_fst {e : E ⟶ E'} {d : D ⟶ D'} (h : p ≫ d = e ≫ p')
    (h' : (fst E H ≫ e) ≫ p' = p ▷ H ≫ fst D H ≫ d) (c : A ⟶ H) :
    liftData.withParameter (fst _ _ ≫ e) (fst _ _ ≫ d) h' i c = liftData.postcomp e d h i := by
  unfold liftData.withParameter liftData.postcomp
  simp only [coherentNat.withParameter_fst]

/-- Lifts do not depend on a parameter that is not used. -/
theorem liftSpace.withParameter_fst {e : E ⟶ E'} {d : D ⟶ D'} (h : p ≫ d = e ≫ p')
    (h' : (fst E H ≫ e) ≫ p' = p ▷ H ≫ fst D H ≫ d) (c : B ⟶ H) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B E') _⦋0⦌} (hz : (coherentNat.postcomp B e).app _ z = z')
    (hz' : (coherentNat.withParameter c (fst _ _ ≫ e)).app _ z = z') :
    liftSpace.withParameter (fst _ _ ≫ e) (fst _ _ ≫ d) h' i r c hz' =
      liftSpace.postcomp e d h i r hz := by
  unfold liftSpace.withParameter liftSpace.postcomp
  simp only [coherentNat.withParameter_fst, liftData.withParameter_fst i h]
  rfl

end Targets

end Supplements

end
