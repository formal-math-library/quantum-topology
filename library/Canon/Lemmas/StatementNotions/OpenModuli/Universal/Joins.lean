/-
The values of discs that feed discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Agree
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Functor

/-!
# The values of composites of two discs

The functor of a system of discs sends a disc that feeds a disc to the composite of the chains of
these discs.

## Main results

* `StatementNotions.OpenModuli.Universal.DiscSystem.functor_map_joinHom`
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal.DiscSystem

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  TheoryCalabiYau

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [Field K] [CharZero K] {d : ℤ}
  (D : DiscSystem S K d)

/-- The value of a disc. -/
theorem functor_map_discCell (g : Disc L) : D.functor.map (discCell g :
    (openObject g.source : Open K d L) ⟶ openObject g.target) = (g.weight : K) • D.disc g := by
  let f : (sequence g.source : ChainCategory S K d) ⟶ sequence g.target := D.value (discCell g)
  have h := congrArg D.value (appendHom_discHom (K := K) (d := d) g [])
  simp only [value_comp, value_appendHom, value_discHom, value_tensorHom_id] at h
  have h' : beside [] f = (g.weight : K) • beside [] (D.disc g) := by
    refine (congrArg (unjoin [] g.source ≫ ·) h.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) unjoin_join).trans
      (Category.id_comp _))
  rw [beside_nil, beside_nil] at h'
  exact h'

/-- The value of a disc between intervals. -/
theorem functor_map_betweenHom (g : Disc L) (a b : List (L × L)) :
    D.functor.map (betweenHom g a b : (openObject ((a ++ g.source) ++ b) : Open K d L) ⟶ _) =
      (g.weight : K) • between a (D.disc g) b := by
  have h : ∀ {A B C E : ChainCategory S K d} (f : A ⟶ B) (r : K) (g : B ⟶ C) (h : C ⟶ E),
      f ≫ (r • g) ≫ h = r • (f ≫ g ≫ h) := fun f r g h => by
    rw [Linear.smul_comp, Linear.comp_smul]
  exact (value_comp _ _).trans ((congrArg₂ (· ≫ ·) (value_permHom _) ((value_comp _ _).trans
    (congrArg₂ (· ≫ ·) (value_discHom _ _) (value_permHom _)))).trans (h _ _ _ _))

/-- **The value of a disc that feeds a disc.** -/
theorem functor_map_joinHom (g h : Disc L) (a b : List (L × L))
    (e : (a ++ g.target) ++ b = h.source) :
    D.functor.map (joinHom g h a b e : (openObject ((a ++ g.source) ++ b) : Open K d L) ⟶ _) =
      ((g.weight * h.weight : ℤ) : K) • (between a (D.disc g) b ≫ same e ≫ D.disc h) := by
  have key : ∀ {A B C E : ChainCategory S K d} (r s : K) (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E),
      (r • f) ≫ g ≫ (s • h) = (r * s) • (f ≫ g ≫ h) := fun r s f g h => by
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]
  rw [Int.cast_mul]
  exact (value_comp _ _).trans ((congrArg₂ (· ≫ ·) (D.functor_map_betweenHom g a b)
    ((value_comp _ _).trans (congrArg₂ (· ≫ ·) (value_permHom _)
      (D.functor_map_discCell h)))).trans (key _ _ _ _ _))

end StatementNotions.OpenModuli.Universal.DiscSystem

end
