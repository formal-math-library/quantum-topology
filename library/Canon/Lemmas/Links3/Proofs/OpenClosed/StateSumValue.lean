/-
The value of the datum of a surface is its value in the official open-closed theory.
-/
import Canon.Lemmas.Links3.Proofs.OpenClosed.StateSumEval

/-!
# The value of a surface without outgoing boundary

The state sum gives a value to the combinatorial datum of an open-closed surface with elements of a
knowledgeable Frobenius algebra on its circles and intervals.  For a surface without outgoing
boundary this is the value of the official theory of the algebra on the product of the elements.

## Main results

* `Published3.Links.StateSumValue.value_eq_theory_map`: the two values agree.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.StateSum OpenClosedWord
open Published3.KnowledgeableFrobenius SymmetricWord Published3.Links.StateSumEval

universe w v u

namespace Published3.Links.StateSumValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V) {ν : Type w} [DecidableEq ν] {X : ν → V} {l : OpenClosedWord}

/-- Let `f` be a surface without outgoing boundary, and let elements of `C` and `A` be given on its
incoming circles and intervals, each of which may be used once.  The value of the datum of `f` on
these elements is the value of the theory of `K` on `f`, at the product of the elements. -/
theorem value_eq_theory_map {f : l ⟶ 𝟙_ OpenClosedWord}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l (𝟙_ _)) (HomIntervals l (𝟙_ _))} (h : HasData f d)
    {P : HomCircles l (𝟙_ _) → Multi X K.C} {Q : HomIntervals l (𝟙_ _) → Multi X K.A}
    (hP : ∀ c, Multi.tensor (P c) (P c) = 0) (hQ : ∀ a, Multi.tensor (Q a) (Q a) = 0) :
    value K d P Q = Multi.map (eqToHom (states_eq K l.seq).symm ≫ (theory K).map f)
      (wordArgs K l.seq (fun c => P (.inl c)) fun a => Q (.inl a)) := by
  have hg {A B Y : V} (e : A = B) (g : B ⟶ Y) :
      eqToHom e.symm ≫ eqToHom e ≫ g ≫ eqToHom rfl = g := by
    subst e
    simp
  have he := eval_spec K d (fun c => hP (.inl c)) (fun a => hQ (.inl a))
    (fun c => hP (.inr c)) fun a => hQ (.inr a)
  refine .trans ?_ (congrArg (Multi.map · _)
    ((congrArg (eqToHom _ ≫ ·) (theory_map_eq K h)).trans (hg (states_eq K l.seq) (eval K d))).symm)
  refine .trans ?_ (he.symm.trans (map_pairing_nil K _ _ _))
  exact congrArg₂ (value K d) (Sum.elim_comp_inl_inr P).symm (Sum.elim_comp_inl_inr Q).symm

end Published3.Links.StateSumValue
