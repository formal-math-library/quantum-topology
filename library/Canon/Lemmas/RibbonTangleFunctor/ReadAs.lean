import Canon.Lemmas.RibbonTangleFunctor.Picture
import Canon.Lemmas.RibbonTangleFunctor.Rebracketing
import Canon.Lemmas.RibbonTangleFunctor.Rows

/-!
# Ribbon tangles that are read as expressions

A ribbon tangle is read as an expression in elementary graphs if a picture of the tangle can be
deformed into the drawing of the expression. The ends of the tangle are then the words of the two
rows of the expression.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsReadAs`: a ribbon tangle is read as an expression.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsReadAs.source_eq`,
  `ComparisonTheorems.RibbonTangleFunctor.IsReadAs.target_eq`: the ends of the tangle.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB RibbonTangle

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

variable {V : Type u}

/-- The word of a row consists of the letters of the row with the opposite directions. -/
theorem word_eq_map_ends (X : FreeMonoidalCategory (V × Bool)) :
    word X = (ends X).map fun a => (a.1, !a.2) := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp [word, ends, ihX, ihY]

/-- A list of letters that is read off a row at increasing places is the word of the row, and the
places are those of the row. -/
theorem eq_word_of_isReading {l : List (V × Bool)} {X : FreeMonoidalCategory (V × Bool)}
    {y : Fin l.length → ℝ} (hy : RibbonTangle.IsReading l (boundary X) y) (hmono : StrictMono y) :
    l = word X ∧ ∀ (k : Fin l.length) (hk : k.1 < (places X).length),
      y k = ((places X)[k.1].app (1 / 2, 1 / 2)).2 := by
  have hp : (places X).length = (ends X).length := length_places X
  have hlt : ∀ {n : ℕ} (h : (places X).length = n), StrictMono fun j : Fin n =>
      (((places X)[j.1]'(h ▸ j.2)).app (1 / 2, 1 / 2)).2 := fun h i j hij =>
    app_snd_lt (isRect_of_mem_places X _ (List.getElem_mem _))
      (isRect_of_mem_places X _ (List.getElem_mem _))
      (List.pairwise_iff_getElem.1 (pairwise_places X) i.1 j.1 _ _ hij)
  have hrange : ∀ {n : ℕ} (h : (places X).length = n) (h' : (ends X).length = n),
      range y = range fun j : Fin n => (((places X)[j.1]'(h ▸ j.2)).app (1 / 2, 1 / 2)).2 := by
    intro n h h'
    have h1 := congrArg (fun S => (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => a.1.2) '' S)
      (hy.symm.trans (boundary_pts_fin X h' h))
    rwa [← range_comp, ← range_comp] at h1
  have hlen : (ends X).length = l.length := by
    have h1 := congrArg (fun S : Set ℝ => Nat.card S) (hrange hp rfl)
    simp only [Nat.card_range_of_injective hmono.injective,
      Nat.card_range_of_injective (hlt hp).injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h1
    exact h1.symm
  have hyk := (hmono.range_inj (hlt (hp.trans hlen))).1 (hrange (hp.trans hlen) hlen)
  refine ⟨?_, fun k hk => congrFun hyk k⟩
  rw [word_eq_map_ends]
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun k h1 h2 => ?_
  have h3 : ((1 / 2, y ⟨k, h1⟩), (1, 0), l[k].1, !l[k].2) ∈ (boundary X).pts := by
    rw [hy]
    exact ⟨⟨k, h1⟩, rfl⟩
  rw [boundary_pts_fin X hlen (hp.trans hlen)] at h3
  obtain ⟨j, hj⟩ := h3
  have h4 : j = ⟨k, h1⟩ := by
    refine hmono.injective ?_
    rw [congrFun hyk j]
    exact congrArg (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => a.1.2) hj
  subst h4
  have h5 := congrArg (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => a.2.2) hj
  simp only at h5
  rw [List.getElem_map, h5]
  simp

/-- A chart for the boundary of a row is a chart for the word of the row. It sends the ends of the
edges to the places of the row. -/
theorem eq_word_of_isLevelChart {l : List (V × Bool)} {X : FreeMonoidalCategory (V × Bool)}
    {top : Bool} {u : ℝ × ℝ → ℝ} (h : IsLevelChart l (boundary X) top u)
    (hu : StrictMono fun x => u (x, level top)) :
    l = word X ∧ ∀ (k : ℕ) (hk : k < l.length) (hk' : k < (places X).length),
      u (edgeEnd k l[k].2, level top) = ((places X)[k].app (1 / 2, 1 / 2)).2 := by
  obtain ⟨y, hy, h1⟩ := h
  have h2 := eq_word_of_isReading hy fun i j hij => by
    rw [← (h1 i).self_of_nhds, ← (h1 j).self_of_nhds]
    exact hu (edgeEnd_lt hij _ _)
  exact ⟨h2.1, fun k hk hk' => (h1 ⟨k, hk⟩).self_of_nhds.trans (h2.2 ⟨k, hk⟩ hk')⟩

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : FreeMonoidalCategory (V × Bool)} {K : RibbonTangle V} {E : RibbonDiagramB V X Y}

/-- The ribbon tangle `K` is read as the expression `E`: a picture of `K` can be deformed into the
drawing of `E`. -/
def IsReadAs (K : RibbonTangle V) (E : RibbonDiagramB V X Y) : Prop :=
  ∃ D D' : Diagram (boundary X) (boundary Y), K.IsPicture D ∧ D'.figure = E.figure ∧
    D.IsDeformableTo D'

/-- The ends at the bottom of a tangle that is read as an expression. -/
theorem IsReadAs.source_eq (h : IsReadAs K E) : K.source = word X := by
  obtain ⟨D, -, ⟨u, N, hu, -⟩, -⟩ := h
  exact (eq_word_of_isLevelChart hu.bottom (hu.strictMono _)).1

/-- The ends at the top of a tangle that is read as an expression. -/
theorem IsReadAs.target_eq (h : IsReadAs K E) : K.target = word Y := by
  obtain ⟨D, -, ⟨u, N, hu, -⟩, -⟩ := h
  exact (eq_word_of_isLevelChart hu.top (hu.strictMono _)).1

end ComparisonTheorems.RibbonTangleFunctor

end
