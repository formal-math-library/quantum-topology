/-
Admissible triangulations: tetrahedra without gluings, opposite orientation, disjoint unions.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Cocycles
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Vanishing
import Canon.QuantumTeichmuller.LeveledMoves

/-!
# Operations on admissible triangulations

Tetrahedra without gluings are admissible, and so are the opposite of an admissible triangulation
and the disjoint union of two.

## Main results

* `StatementNotions.isAdmissibleTriangulation_of_forall_boundary`
* `StatementNotions.IsAdmissibleTriangulation.reverse`
* `StatementNotions.IsAdmissibleTriangulation.disjointUnion`
-/

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation

namespace StatementNotions

variable {X Y : OrderedTriangulation}

/-- Tetrahedra without gluings are admissible. -/
theorem isAdmissibleTriangulation_of_forall_boundary (hX : ∀ s, X.partner s = s) :
    IsAdmissibleTriangulation X := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => funext fun e => hw.2 e ?_
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s.1 := by
    by_contra! h
    have h4 := Finset.card_le_card (fun i _ => h i : Finset.univ ⊆ s.1)
    rw [s.2, Finset.card_univ, Fintype.card_fin] at h4
    omega
  exact fun h => h t i s (hX _) hi rfl

/-- The opposite of an admissible triangulation is admissible. -/
theorem IsAdmissibleTriangulation.reverse (hX : IsAdmissibleTriangulation X) :
    IsAdmissibleTriangulation X.reverse :=
  hX

/-- A function of the edges of a triangulation that vanishes on those of another one along a map of
the tetrahedra that keeps the gluings vanishes there. -/
theorem IsRelativeCocycle.apply_eq_zero {w : Y.Edge → ℤ} (hw : IsRelativeCocycle Y w)
    (hX : IsAdmissibleTriangulation X) (f : X.Tet → Y.Tet) (hf : Function.Injective f)
    (h : ∀ s : X.Tet × Fin 4, Y.partner (f s.1, s.2) = (f (X.partner s).1, (X.partner s).2))
    (t : X.Tet) (s : TuraevViro.TetEdge) : w (Y.edge (f t) s) = 0 := by
  let ι : X.Edge → Y.Edge := Quot.lift (fun x => Y.edge (f x.1) x.2)
    fun x y ⟨i, j, k, h0, h1, h2⟩ => Quot.sound ⟨i, j, k, by
      rw [h (x.1, i)]
      exact fun h' => h0 (Prod.ext (hf (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :)), by
      rw [h (x.1, i), h1], by rwa [h (x.1, i)]⟩
  have hι : IsRelativeCocycle X (w ∘ ι) := by
    refine ⟨fun t a b c hab hbc => hw.1 (f t) a b c hab hbc, fun e he => hw.2 _ fun hi => he ?_⟩
    intro t i s hp hs hts
    exact hi (f t) i s (by rw [h (t, i), hp]) hs (congrArg ι hts)
  exact congrFun (hX.eq_zero hι) (X.edge t s)

/-- The disjoint union of two admissible triangulations is admissible. -/
theorem IsAdmissibleTriangulation.disjointUnion (hX : IsAdmissibleTriangulation X)
    (hY : IsAdmissibleTriangulation Y) : IsAdmissibleTriangulation (X.disjointUnion Y) := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => funext fun e => ?_
  obtain ⟨⟨t | t, s⟩, rfl⟩ := Quot.exists_rep e
  · exact hw.apply_eq_zero hX Sum.inl Sum.inl_injective (fun _ => rfl) t s
  · exact hw.apply_eq_zero hY Sum.inr Sum.inr_injective (fun _ => rfl) t s

end StatementNotions
