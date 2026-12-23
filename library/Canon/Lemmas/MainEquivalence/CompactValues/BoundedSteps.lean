import Canon.Lemmas.MainEquivalence.TStructure.TruncationTower

/-!
# Towers of truncations with bounded steps

Let an object be the telescope of its truncations in a tower, and let it and the steps between the
truncations be bounded below by one constant, for a t-structure that is read on functors which see
only finitely many steps.  Then the truncations are bounded below by the same constant.  So a value
of an exact functor that compact objects approximate is a retract of the value of a truncation.

## Main results

* `SatakeTheory.MainEquivalence.ge_truncLE_of_steps`: the bound.
* `SatakeTheory.MainEquivalence.exists_retract_truncLE`: the retract.
-/

universe w v v' v₁ u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {τ : ℕ → TStructure C} (hτ : ∀ m n, (τ m).ge n = (τ m).ge 0)
  (hmono : ∀ m, (τ (m + 1)).ge 0 ≤ (τ m).ge 0)
  {t : TStructure C} {ι : Type*} {H : ι → C ⥤ AddCommGrpCat.{v₁}} (h : IsReadOn t H)
  [∀ i, (H i).IsHomological] (hH : ∀ i, ∃ m, ∀ G, (τ m).ge 0 G → IsZero ((H i).obj G))
  {R : C} {b : ℤ} (hR : t.ge b R) (hQ : ∀ m Q, (τ m).ge 0 Q → (τ (m + 1)).le 0 Q →
    (∃ (s : ((τ m).truncLE 0).obj R ⟶ ((τ (m + 1)).truncLE 0).obj R) (g : _ ⟶ Q) (δ : _),
      Triangle.mk s g δ ∈ distTriang C) → t.ge (b - 1) Q)

include hτ hmono h hH hR hQ

/-- **Truncations are bounded below** if the object and the steps between them are. -/
theorem ge_truncLE_of_steps (m : ℕ) : t.ge b (((τ m).truncLE 0).obj R) := by
  refine (h.ge_iff _ _).2 fun i j hj => ?_
  obtain ⟨N, hN⟩ := hH i
  let _ := Functor.ShiftSequence.tautological (H i) ℤ
  have key (m : ℕ) (hm : N ≤ m) : IsZero ((H i).obj ((((τ m).truncLE 0).obj R)⟦j⟧)) := by
    have hz (j : ℤ) : IsZero ((H i).obj ((((τ m).truncGE 1).obj R)⟦j⟧)) := by
      have := (τ m).isGE_truncGE_obj R 1 1 le_rfl
      have h' := ((τ m).isGE_shift (((τ m).truncGE 1).obj R) 1 j (1 - j) (by lia)).ge
      rw [hτ] at h'
      exact hN _ (antitone_nat_of_succ_le (f := fun m => (τ m).ge 0) hmono hm _ h')
    have : IsIso ((H i).map ((((τ m).truncLEι 0).app R)⟦j⟧' )) :=
      isIso_map_mor₁ (H i) ((τ m).triangleLEGE_distinguished 0 1 rfl R) (hz (j - 1)) (hz j)
    exact ((h.ge_iff _ _).1 hR i j hj).of_iso (asIso ((H i).map ((((τ m).truncLEι 0).app R)⟦j⟧' )))
  obtain hm | hm := le_total N m
  · exact key m hm
  · induction hm using Nat.decreasingInduction with
    | self => exact key _ le_rfl
    | of_succ m hm ih =>
      obtain ⟨s, Q, g, δ, -, hT, h₁, h₂⟩ := exists_truncLE_step hτ hmono m R
      have : Mono (((H i).shift j).map s) :=
        ((H i).homologySequence_mono_shift_map_mor₁_iff _ hT (j - 1) j (by lia)).2
          (((h.ge_iff _ _).1 (hQ m Q h₁ h₂ ⟨s, g, δ, hT⟩) i (j - 1) (by lia)).eq_of_src _ _)
      change IsZero (((H i).shift j).obj _) at ih ⊢
      exact IsZero.of_mono (((H i).shift j).map s) ih

variable [HasCoproducts.{w} C] [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]

/-- **A value of an exact functor is a retract of the value of a truncation**, if the steps between
the truncations have a common lower bound and compact objects approximate the value. -/
theorem exists_retract_truncLE {T : TStructure D} {a : ℤ}
    (hF : ∀ X, t.ge b X → T.ge (a + 2) (F.obj X)) {P N : D} {p : P ⟶ F.obj R} {q : F.obj R ⟶ N}
    {δ : N ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk p q δ ∈ distTriang D) (hP : factorsFiniteSums.{w} D P)
    (hN : T.le a N) : ∃ m, t.ge b (((τ m).truncLE 0).obj R) ∧
      Nonempty (Retract (F.obj R) (F.obj (((τ m).truncLE 0).obj R))) := by
  choose s _ _ _ hs _ _ _ using fun m => exists_truncLE_step hτ hmono m R
  obtain ⟨_, hR'⟩ := exists_telescope_truncLE_of_tower.{w} hτ hmono h hH R s hs
  have hge := ge_truncLE_of_steps hτ hmono h hH hR hQ
  have := h.isClosedUnderColimitsOfShape_ge (ULift.{w} ℕ) b
  obtain ⟨m, hm⟩ := exists_retract_of_telescope F hR' T (T.ge _ |>.prop_of_iso
    (PreservesCoproduct.iso F fun m : ULift.{w} ℕ => ((τ m.down).truncLE 0).obj R)
    (hF _ ((t.ge b).prop_colimit _ fun m => hge m.as.down))) hT hP hN
  exact ⟨m, hge m, hm⟩

end SatakeTheory.MainEquivalence
