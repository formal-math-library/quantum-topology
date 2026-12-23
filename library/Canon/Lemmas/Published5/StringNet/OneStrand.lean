import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# One vertical strand of the cylinder

## Main results

* `Published5.StringNet.exists_strand`: a vertical strand is a coloured graph.
* `Published5.StringNet.edge_strand`, `mem_support_strand`: its edge and its points.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {a b : ℝ} {X : C} {S : ColouredGraph C orientation (univ : Set Cylinder)}

/-- A strand on the cylinder is a coloured graph. -/
theorem exists_strand (h : a ≠ b) (X : C) : ∃ G : ColouredGraph C orientation (univ : Set Cylinder),
    G.toGraphData = strands [vertical a b (0, X)] := by
  obtain ⟨G, hG⟩ := exists_segments [((⟨0, a⟩ : ℂ), (⟨0, b⟩ : ℂ), X)]
    (List.forall_mem_singleton.2 fun e => h (congrArg Complex.im e))
    (List.forall_mem_singleton.2 (by norm_num)) (List.pairwise_singleton _ _)
  exact ⟨G, hG.trans (strands_map_segmentStrand _).symm⟩

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem vertical_apply (a b : ℝ) (x : ℝ × C) (t : ℝ) :
    (vertical a b x).1 t = proj ⟨x.1, a + t * (b - a)⟩ :=
  congrArg proj (Complex.ext (by rw [lineMap_re]; simp) (lineMap_im _ _ _))

/-- The edges of a strand. -/
theorem edge_strand (hS : S.toGraphData = strands [vertical a b (0, X)]) :
    ∀ e, S.colour e = X ∧ ∀ t, S.edge e t = proj ⟨0, a + t * (b - a)⟩ := by
  rw [hS]
  intro e
  obtain rfl : e = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨rfl, vertical_apply a b (0, X)⟩

/-- The points of a strand that runs downwards. -/
theorem mem_support_strand (hba : b < a) (hS : S.toGraphData = strands [vertical a b (0, X)])
    {x : Cylinder} : x ∈ S.support ↔ x.1 = 0 ∧ x.2 ∈ Icc b a := by
  rw [hS]
  constructor
  · intro hx
    obtain ⟨p, hp, t, ht, rfl⟩ := exists_of_mem_support_strands hx
    obtain rfl := List.mem_singleton.1 hp
    rw [vertical_apply]
    exact ⟨rfl, show b ≤ a + t * (b - a) by nlinarith [ht.2],
      show a + t * (b - a) ≤ a by nlinarith [ht.1]⟩
  · rintro ⟨h0, h1, h2⟩
    have hd : 0 < a - b := sub_pos.2 hba
    refine .inr (mem_iUnion.2 ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (a - x.2) / (a - b),
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩)
    refine (vertical_apply a b (0, X) _).trans (Prod.ext h0.symm ?_)
    change a + (a - x.2) / (a - b) * (b - a) = x.2
    field_simp
    ring

end Published5.StringNet
